#!/usr/bin/env python3
"""Check the finite certificates and examples in Equitable three-list coloring of subcubic graphs.

The base check reads graph6 records and verifies both polynomial computations.
Supply --geng to independently enumerate the two orders with nauty. The optional
--extended K N regenerates one of the four larger census rows. Python 3.8+.
"""

import argparse
import json
import os
import random
import subprocess
import tempfile
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import factorial, prod
from pathlib import Path

DATA = Path(__file__).resolve().parent
if hasattr(int, "bit_count"):
    popcount = int.bit_count
else:

    def popcount(mask):
        return bin(mask).count("1")


def require(test, message):
    if not test:
        raise AssertionError(message)


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def graph(n, edges):
    adj = [0] * n
    for u, v in edges:
        require(0 <= u < n and 0 <= v < n and u != v, "invalid edge")
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return adj


def from_graph6(line):
    n = ord(line[0]) - 63
    require(
        0 < n <= 62 and len(line) == 1 + (n * (n - 1) // 2 + 5) // 6,
        "bad graph6 length",
    )
    data = [ord(x) - 63 for x in line[1:]]
    require(all(0 <= x < 64 for x in data), "bad graph6 character")
    edges = ((u, v) for v in range(n) for u in range(v))
    return graph(
        n, (uv for i, uv in enumerate(edges) if data[i // 6] & (32 >> (i % 6)))
    )


def components(adj, subset=None):
    left = (1 << len(adj)) - 1 if subset is None else subset
    while left:
        reach = frontier = left & -left
        while frontier:
            v = (frontier & -frontier).bit_length() - 1
            frontier ^= 1 << v
            new = adj[v] & left & ~reach
            reach |= new
            frontier |= new
        yield reach
        left ^= reach


def edges_of(adj):
    return [(v, u) for v, mask in enumerate(adj) for u in vertices(mask) if v < u]


def forbidden_component(adj, k):
    for part in components(adj):
        nodes = list(vertices(part))
        if len(nodes) == k + 1 and all(popcount(adj[v]) == k for v in nodes):
            return True
        if k % 2 and len(nodes) == 2 * k:
            shore = adj[nodes[0]]
            other = part ^ shore
            if popcount(shore) == k and all(
                adj[v] == (other if shore & (1 << v) else shore) for v in nodes
            ):
                return True
    return False


def edge_maximal(adj, k):
    low = [v for v, mask in enumerate(adj) if popcount(mask) < k]
    for u, v in combinations(low, 2):
        if adj[u] & (1 << v):
            continue
        new = adj[:]
        new[u] |= 1 << v
        new[v] |= 1 << u
        if not forbidden_component(new, k):
            return False
    return True


# Finite base: the two independent coefficient calculations and the archive.
BASE = {9: ("12:13", 123, 28, 1), 12: ("16:18", 4830, 356, 4)}


def complete_blocks(adj, blocks):
    result = adj[:]
    assigned = 0
    for block in blocks:
        require(block and not (assigned & block), "overlapping blocks")
        assigned |= block
        for v in vertices(block):
            result[v] |= block ^ (1 << v)
    require(assigned == (1 << len(adj)) - 1, "incomplete block partition")
    return result


def grid_evaluation(adj, k, domains, find_one=False):
    """For the certificate compute ((k-1)!)**n times the interpolation sum."""
    n = len(adj)
    if not find_one:
        require(
            sum(popcount(mask) - 1 for mask in domains)
            == sum(popcount(mask) for mask in adj) // 2,
            "degree mismatch",
        )
    scale = factorial(k - 1)
    weights = {}
    for mask in set(domains):
        require(0 < mask < 1 << k, "invalid interpolation set")
        for c in vertices(mask):
            denom = prod(c - x for x in vertices(mask) if x != c)
            require(scale % denom == 0, "invalid integer scaling")
            weights[mask, c] = scale // denom
    colors = [-1] * n

    def visit(left, allowed, weight):
        if not left:
            return tuple(colors) if find_one else weight
        v = min(
            vertices(left),
            key=lambda x: (popcount(allowed[x]), -popcount(left & adj[x])),
        )
        remaining = left ^ (1 << v)
        total = 0
        for c in vertices(allowed[v]):
            colors[v] = c
            narrowed = allowed[:]
            for w in vertices(adj[v] & remaining):
                narrowed[w] &= ~(1 << c)
            term = weight
            if not find_one:
                term *= weights[domains[v], c]
                for w in vertices(adj[v] & ~left):
                    term *= c - colors[w] if w < v else colors[w] - c
            value = visit(remaining, narrowed, term)
            if find_one:
                if value is not None:
                    return value
            else:
                total += value
        colors[v] = -1
        return None if find_one else total

    return visit((1 << n) - 1, domains, 1)


def independent_coefficient(adj, degrees):
    """Multiply the linear factors, discarding monomials unable to reach the target.

    A key packs the exponent vector in equal-width fields. Once the last edge
    incident with a vertex has been processed, its exponent must be exact.
    """
    width = max(1, max(degrees, default=0).bit_length())
    field = (1 << width) - 1
    shifts = [width * v for v in range(len(adj))]
    increments = [1 << shift for shift in shifts]
    remaining = [popcount(mask) for mask in adj]
    terms = {0: 1}
    for u, v in edges_of(adj):
        remaining[u] -= 1
        remaining[v] -= 1
        next_terms = {}
        for power, coefficient in terms.items():
            du = degrees[u] - ((power >> shifts[u]) & field)
            dv = degrees[v] - ((power >> shifts[v]) & field)
            if 1 <= du <= remaining[u] + 1 and dv <= remaining[v]:
                key = power + increments[u]
                next_terms[key] = next_terms.get(key, 0) - coefficient
            if 1 <= dv <= remaining[v] + 1 and du <= remaining[u]:
                key = power + increments[v]
                next_terms[key] = next_terms.get(key, 0) + coefficient
        terms = {p: value for p, value in next_terms.items() if value}
    target = sum(d * inc for d, inc in zip(degrees, increments))
    return terms.get(target, 0)


def vertex_mask(nodes, n):
    require(
        isinstance(nodes, list)
        and len(nodes) == len(set(nodes))
        and all(type(v) is int and 0 <= v < n for v in nodes),
        "invalid vertex set",
    )
    return sum(1 << v for v in nodes)


def check_record(row):
    adj = from_graph6(row["graph6"])
    n = len(adj)
    require(
        n in BASE
        and max(map(popcount, adj)) <= 3
        and not forbidden_component(adj, 3)
        and edge_maximal(adj, 3),
        "inadmissible base row",
    )
    if "component" in row:
        part = vertex_mask(row["component"], n)
        require(
            set(row) == {"graph6", "component"}
            and 0 < popcount(part) < n
            and popcount(part) % 3 == 0
            and part in components(adj),
            "invalid component split",
        )
        return "split"
    require(
        set(row) == {"graph6", "triples", "exponents", "coefficient"}, "unknown record"
    )
    blocks = [vertex_mask(sites, n) for sites in row["triples"]]
    require(
        len(blocks) == n // 3 and all(popcount(b) == 3 for b in blocks),
        "invalid triples",
    )
    host = complete_blocks(adj, blocks)
    d = row["exponents"]
    require(
        len(d) == n
        and all(type(x) is int and 0 <= x <= 2 for x in d)
        and sum(d) == len(edges_of(host)),
        "invalid target exponents",
    )
    value = row["coefficient"]
    require(type(value) is int and value != 0, "invalid coefficient")
    interpolation = grid_evaluation(host, 3, [(1 << (x + 1)) - 1 for x in d])
    require(interpolation == 2**n * value, "grid interpolation: " + row["graph6"])
    require(
        independent_coefficient(host, d) == value,
        "polynomial multiplication: " + row["graph6"],
    )
    return "coefficient"


def verify_archive():
    """Validate each stored witness. Exhaustive coverage is checked separately by geng."""
    records = json.loads((DATA / "certificates_base.json").read_text(encoding="utf-8"))
    labels = {row["graph6"] for row in records}
    require(len(labels) == len(records), "duplicate graph6 record")
    counts = Counter()
    for row in records:
        counts[ord(row["graph6"][0]) - 63, check_record(row)] += 1
    base = {}
    for n, (_, generated, certificates, splits) in BASE.items():
        require(
            (counts[n, "coefficient"], counts[n, "split"]) == (certificates, splits),
            "base coverage",
        )
        base[str(n)] = {
            "coefficients_by_both_methods": counts[n, "coefficient"],
            "component_splits": counts[n, "split"],
            "expected_geng_classes": generated,
        }
    return labels, base


# Isomorph-free enumeration and discovery of fresh witnesses with geng.
def propose_blocks(adj, k, rng):
    left = set(range(len(adj)))
    blocks = []
    while len(left) > k:
        root = rng.choice(sorted(left))
        candidates = []
        for other in combinations(sorted(left - {root}), k - 1):
            group = (root,) + other
            mask = sum(1 << v for v in group)
            edges = sum(popcount(adj[v] & mask) for v in group) // 2
            candidates.append((edges + 1.8 * rng.random(), mask))
        mask = max(candidates)[1]
        blocks.append(mask)
        left.difference_update(vertices(mask))
    blocks.append(sum(1 << v for v in left))
    return tuple(sorted(blocks))


def coefficient_witness(adj, k, attempts, grids_per_block):
    n = len(adj)
    rng = random.Random(sum(mask * 1009**v for v, mask in enumerate(adj)))
    full = (1 << k) - 1
    tried = set()
    for _ in range(attempts):
        blocks = propose_blocks(adj, k, rng)
        if blocks in tried:
            continue
        tried.add(blocks)
        require(len(blocks) == (n + k - 1) // k, "wrong number of blocks")
        augmented = complete_blocks(adj, blocks)
        slack = (k - 1) * n - sum(popcount(x) for x in augmented) // 2
        if slack < 0:
            continue
        coloring = grid_evaluation(augmented, k, [full] * n, find_one=True)
        if coloring is None:
            continue
        drops = [(v, c) for v in range(n) for c in range(k) if c != coloring[v]]
        for _ in range(grids_per_block if slack else 1):
            domains = [full] * n
            for v, c in rng.sample(drops, slack):
                domains[v] ^= 1 << c
            value = grid_evaluation(augmented, k, domains)
            if value:
                require(value % factorial(k - 1) ** n == 0, "nonintegral coefficient")
                return blocks, domains, value // factorial(k - 1) ** n
    return None


def enumerate_graphs(geng, options):
    """Drain and check geng, including when a row fails validation."""
    with subprocess.Popen(
        [str(geng), "-q", *options], stdout=subprocess.PIPE, text=True
    ) as process:
        try:
            for line in process.stdout:
                yield line.strip()
        finally:
            process.stdout.close()
        require(process.wait() == 0, "geng did not finish successfully")


def discover_row(line):
    adj = from_graph6(line)
    n = len(adj)
    for part in components(adj):
        if popcount(part) < n and popcount(part) % 3 == 0:
            return {"graph6": line, "component": list(vertices(part))}
    result = coefficient_witness(adj, 3, 72, 6) or coefficient_witness(adj, 3, 3500, 24)
    require(result is not None, "no fresh witness: " + line)
    blocks, domains, value = result
    return {
        "graph6": line,
        "triples": [list(vertices(b)) for b in blocks],
        "exponents": [popcount(d) - 1 for d in domains],
        "coefficient": value,
    }


def isomorphic(left, right):
    """Exact fallback when a different geng build labels representatives differently."""
    if len(left) != len(right):
        return False

    def profiles(adj):
        return [tuple(sorted(popcount(adj[w]) for w in vertices(row))) for row in adj]

    a, b = profiles(left), profiles(right)
    if sorted(a) != sorted(b):
        return False
    order = sorted(range(len(left)), key=lambda v: (a.count(a[v]), -len(a[v]), v))
    mapping = {}

    def extend(i, used):
        if i == len(order):
            return True
        v = order[i]
        for w in range(len(right)):
            if used & (1 << w) or a[v] != b[w]:
                continue
            if all(
                (left[v] >> u) & 1 == (right[w] >> z) & 1 for u, z in mapping.items()
            ):
                mapping[v] = w
                if extend(i + 1, used | (1 << w)):
                    return True
                del mapping[v]
        return False

    return extend(0, 0)


def check_geng(geng, stored):
    fresh = set()
    for n, (edges, expected, certificates, splits) in BASE.items():
        counts = Counter()
        for line in enumerate_graphs(geng, ["-D3", str(n), edges]):
            counts["raw"] += 1
            adj = from_graph6(line)
            require(
                len(adj) == n and max(map(popcount, adj)) <= 3, "wrong geng parameters"
            )
            if forbidden_component(adj, 3) or not edge_maximal(adj, 3):
                continue
            require(line not in fresh, "duplicate maximal representative")
            fresh.add(line)
            counts[check_record(discover_row(line))] += 1
        require(
            (counts["raw"], counts["coefficient"], counts["split"])
            == (expected, certificates, splits),
            "independent census disagrees",
        )
    unmatched = set(stored - fresh)
    for line in sorted(fresh - stored):
        adj = from_graph6(line)
        found = next(
            (s for s in sorted(unmatched) if isomorphic(adj, from_graph6(s))), None
        )
        require(found is not None, "enumerated graph absent from archive")
        unmatched.remove(found)
    require(not unmatched, "stored graph absent from enumeration")


EXTENDED = {
    (3, 15): ("21:22", 75351, 9010, 114),
    (3, 18): (None, 42110, 41396, 86),
    (4, 12): ("21:24", 1038706, 15876, 6),
    (4, 14): (None, 88193, 88171, 6),
}


def extended_case(geng, k, n):
    edges, raw, certified, split = EXTENDED[k, n]
    options = [f"-D{k}", str(n), edges] if edges else [f"-D{k}", f"-d{k}", str(n)]
    counts = Counter()
    for line in enumerate_graphs(geng, options):
        counts["raw"] += 1
        adj = from_graph6(line)
        require(
            len(adj) == n and all(popcount(s) <= k for s in adj),
            "extended degree bound",
        )
        if edges is None:
            require(all(popcount(s) == k for s in adj), "extended regularity")
        if forbidden_component(adj, k) or (edges and not edge_maximal(adj, k)):
            continue
        if any(popcount(p) < n and popcount(p) % k == 0 for p in components(adj)):
            counts["split"] += 1
            continue
        witness = coefficient_witness(adj, k, 72, 6) or coefficient_witness(
            adj, k, 3500, 24
        )
        require(witness is not None, "no coefficient: " + line)
        blocks, domains, value = witness
        require(
            value
            and len(blocks) == (n + k - 1) // k
            and all(popcount(b) <= k for b in blocks)
            and len(domains) == n
            and all(0 < domain < 1 << k for domain in domains),
            "invalid extended witness",
        )
        counts["coefficient"] += 1
    require(
        (counts["raw"], counts["coefficient"], counts["split"])
        == (raw, certified, split),
        "extended counts disagree",
    )
    return dict(counts)


# Fixed-exterior and local diagnostics. Graphs are lists of adjacency bit masks.
def fits(adj, lists, colors, cap=None):
    return (
        len(colors) == len(adj)
        and all(c in ls for c, ls in zip(colors, lists))
        and all(
            colors[v] != colors[w]
            for v, mask in enumerate(adj)
            for w in vertices(mask)
            if w < v
        )
        and (cap is None or max(Counter(colors).values(), default=0) <= cap)
    )


def exact_coloring(adj, lists, cap, incumbent=None, reserve=None):
    """Independent solver, optionally fixing all vertices outside a reserve."""
    n = len(adj)
    if reserve is None:
        reserve = (1 << n) - 1
    colors = [-1 if reserve & (1 << v) else incumbent[v] for v in range(n)]
    loads = Counter(c for c in colors if c >= 0)
    if any(q > cap for q in loads.values()):
        return None

    def visit(left):
        if not left:
            require(fits(adj, lists, colors, cap), "invalid search witness")
            return tuple(colors)
        choices = {}
        for v in vertices(left):
            seen = {colors[w] for w in vertices(adj[v])}
            choices[v] = [c for c in lists[v] if loads[c] < cap and c not in seen]
        v = min(choices, key=lambda x: (len(choices[x]), -popcount(adj[x])))
        for c in choices[v]:
            colors[v] = c
            loads[c] += 1
            witness = visit(left ^ (1 << v))
            if witness is not None:
                return witness
            loads[c] -= 1
            colors[v] = -1
        return None

    return visit(reserve)


def moves(adj, lists, colors):
    arcs = {c: set() for ls in lists for c in ls}
    for v, c in enumerate(colors):
        blocked = {colors[w] for w in vertices(adj[v])}
        arcs[c].update(set(lists[v]) - blocked - {c})
    return arcs


def reachable(arcs, source):
    todo = [source]
    seen = {source}
    while todo:
        for dest in arcs[todo.pop()] - seen:
            seen.add(dest)
            todo.append(dest)
    return seen


def free_at(adj, lists, c, v):
    return set(lists[v]) - {c[v]} - {c[w] for w in vertices(adj[v])}


def diagnostics_graphs():
    # Color 0 is the source, and color 1 is full on the nine- and twelve-vertex graphs.
    nine = graph(
        9,
        [
            (0, 4),
            (0, 6),
            (1, 5),
            (1, 7),
            (2, 4),
            (2, 8),
            (3, 5),
            (3, 6),
            (4, 6),
            (5, 7),
        ],
    )
    nine_colors = (0, 0, 0, 0, 2, 2, 1, 1, 1)
    nine_lists = [(0, 1, 2)] * 9

    edges = [(i, 4 + j) for i in range(4) for j in (i, (i + 1) % 4)]
    eight = graph(8, edges + [(4, 6), (5, 7)])
    eight_lists = [(0, 1 + i, 1 + (i + 1) % 4) for i in range(4)]
    eight_lists += [(0, 1 + i, 1 + (i + 2) % 4) for i in range(4)]
    eight_colors = (0, 0, 0, 0, 1, 2, 3, 4)

    groups = [(0, 1, 5), (2, 3, 6), (4, 7, 8)]
    links = [(0, 5), (1, 6), (2, 7), (3, 8), (4, 5)]
    twelve = graph(
        12, links + [(9 + i, v) for i, group in enumerate(groups) for v in group]
    )
    varied = [(0, 1, 2)] * 12
    for i, group in enumerate(groups):
        for v in (*group, 9 + i):
            varied[v] = (0, 1, 2 + i)
    twelve_colors = (0,) * 5 + (1,) * 4
    return [
        (nine, nine_lists, nine_colors),
        (eight, eight_lists, eight_colors),
        (twelve, varied, twelve_colors + (2, 3, 4)),
        (twelve, [(0, 1, 2)] * 12, twelve_colors + (2, 2, 2)),
    ]


def example_moves(fixtures):
    adj, lists, c = fixtures[0]
    require(reachable(moves(adj, lists, c), 0) == {0}, "initial reach")
    first = list(c)
    first[8] = 2
    require(
        fits(adj, lists, first) and reachable(moves(adj, lists, first), 0) == {0, 1},
        "nine-vertex rotation",
    )
    first[2] = 1
    require(fits(adj, lists, first, 3), "nine-vertex completion")
    for i, (adj, lists, c) in enumerate(fixtures[1:]):
        cap = (len(c) + 2) // 3
        require(fits(adj, lists, c) and not fits(adj, lists, c, cap), "initial loads")
        require(not any(moves(adj, lists, c).values()), "unexpected move")
        for a, b in combinations(range(len(c)), 2):
            require(
                exact_coloring(adj, lists, cap, c, (1 << a) | (1 << b)) is None,
                "shorter frozen repair",
            )
        changed = list(c)
        z, a, b = (4, 3, 0) if i == 0 else (9, 0, 1)
        changed[z], changed[a], changed[b] = 0, c[z], c[z]
        require(fits(adj, lists, changed, cap), "three-vertex repair")
    return {"rerooted_order": 9, "frozen_examples": len(fixtures) - 1}


def longer_exchange():
    edges = [
        (0, 5),
        (0, 6),
        (1, 7),
        (1, 8),
        (2, 9),
        (2, 10),
        (4, 5),
        (3, 6),
        (0, 7),
        (2, 8),
        (4, 9),
        (3, 10),
        (1, 11),
        (11, 7),
        (11, 8),
        (10, 6),
        (5, 9),
    ]
    adj = graph(12, edges)
    c = (0, 0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4)
    lists = [
        (0, 1, 2),
        (0, 2, 4),
        (0, 2, 3),
        (0, 1, 3),
        (0, 1, 3),
        (0, 1, 3),
        (0, 1, 3),
        (0, 2, 4),
        (0, 2, 4),
        (0, 1, 3),
        (0, 1, 3),
        (0, 2, 4),
    ]
    require(
        fits(adj, lists, c)
        and c.count(0) == 5
        and not any(moves(adj, lists, c).values()),
        "invalid frozen coloring",
    )
    for triple in combinations(range(12), 3):
        reserve = sum(1 << v for v in triple)
        require(exact_coloring(adj, lists, 4, c, reserve) is None, "three-site repair")
    repair = (2, 0, 0, 0, 0, 1, 1, 4, 4, 3, 3, 2)
    require(
        sum(a != b for a, b in zip(c, repair)) == 4 and fits(adj, lists, repair, 4),
        "four-site witness",
    )
    return adj, lists, c


def bicliques():
    result = {}
    for k in (3, 4):
        adj = graph(2 * k, product(range(k), range(k, 2 * k)))
        shores = list(combinations_with_replacement(range(k + 1), k))
        tested = bad = 0
        for i, left in enumerate(shores):
            for right in shores[i:]:
                omissions = left + right
                lists = [
                    tuple(c for c in range(k + 1) if c != omit) for omit in omissions
                ]
                feasible = exact_coloring(adj, lists, 2) is not None
                require(
                    feasible == (k % 2 == 0 or len(set(omissions)) > 1),
                    "biclique classification",
                )
                tested += 1
                bad += not feasible
        result[str(k)] = {"assignments": tested, "infeasible": bad}
    return result


def hole_search(adj, lists, partial):
    goal = Counter(x for x in partial if x >= 0)
    todo = [tuple(partial)]
    seen = set(todo)
    while todo:
        state = todo.pop()
        hole = state.index(-1)
        neighbor_colors = {state[w] for w in vertices(adj[hole])}
        available = set(lists[hole]) - neighbor_colors
        if available:
            result = list(state)
            result[hole] = min(available)
            require(
                fits(adj, lists, result) and not (goal - Counter(result)),
                "hole histogram",
            )
            return True
        for w in vertices(adj[hole]):
            moved = list(state)
            moved[w], moved[hole] = -1, state[w]
            key = tuple(moved)
            if key not in seen:
                todo.append(key)
                seen.add(key)
    return False


def check_holes():
    tests = 0
    rng = random.Random(4138)
    for k in (3, 4):
        star = graph(k + 1, ((0, v) for v in range(1, k + 1)))
        biclique = graph(2 * k, product(range(k), range(k, 2 * k)))
        complete = graph(k + 1, combinations(range(k + 1), 2))
        common = tuple(range(k))
        require(
            not hole_search(complete, [common] * (k + 1), [-1, *common]), "clique test"
        )
        require(hole_search(star, [common] * (k + 1), [-1, *common]), "blocked star")
        for _ in range(180):
            # The hole sees one neighbour in each listed colour. Other vertices
            # carry actual listed colours. The far shore sees distinct near names.
            c = [-1] + [rng.randrange(k, 2 * k) for _ in range(k - 1)] + list(common)
            lists = [common]
            for v in range(1, 2 * k):
                pot = sorted(set(range(2 * k)) - {c[v]})
                lists.append((c[v], *rng.sample(pot, k - 1)))
            require(hole_search(biclique, lists, c), "uncapped seed extension")
            tests += 1
    return {
        "biclique_partial_colorings": tests,
        "blocked_stars": 2,
        "exceptional_cliques": 2,
    }


def check_list_representatives():
    rng = random.Random(9103)
    checked = 0
    for k in (3, 4):
        common = tuple(range(k))
        for i in range(120):
            m = 5 + i % 3
            n = k * m
            lists = [common] * n
            if i % 3 == 0:
                alternate = tuple(sorted(rng.sample(range(2 * k), k)))
                lists = [rng.choice([common, alternate]) for v in range(n)]
            elif i % 3 == 1:
                for v in rng.sample(range(n), k + 1 + (k % 2)):
                    lists[v] = tuple(sorted(rng.sample(range(2 * k), k)))
            else:
                # Choose lists freely on the closed neighbourhood of the
                # outside vertex. The other lists are forced by concentration.
                for v in [0] + rng.sample(range(1, n), k):
                    lists[v] = tuple(sorted(rng.sample(range(3 * k), k)))
            reps = []
            part_of_rep = []
            representative = []
            for part in range(k):
                by_list = {}
                for ls in lists[part * m : (part + 1) * m]:
                    if ls not in by_list:
                        by_list[ls] = len(reps)
                        reps.append(ls)
                        part_of_rep.append(part)
                    representative.append(by_list[ls])
            require(len(reps) <= 2 * k + 1 + (k % 2), "too many representatives")
            template = graph(
                len(reps),
                (
                    (u, v)
                    for u, v in combinations(range(len(reps)), 2)
                    if part_of_rep[u] != part_of_rep[v]
                ),
            )
            witness = exact_coloring(template, reps, len(reps))
            require(witness is not None, "list representatives lack a colouring")
            host = graph(
                n, ((u, v) for u, v in combinations(range(n), 2) if u // m != v // m)
            )
            require(
                fits(host, lists, [witness[x] for x in representative], m),
                "copying representatives broke a list, edge or capacity",
            )
            checked += 1
    # At nine representatives, three identical list types in each of three
    # parts need not work. This tests the stated odd threshold at its boundary.
    template = graph(
        9, ((u, v) for u, v in combinations(range(9), 2) if u // 3 != v // 3)
    )
    bad = [(0, 1, 2), (0, 1, 3), (0, 2, 3)] * 3
    require(exact_coloring(template, bad, 9) is None, "expected K(3,3,3) obstruction")
    return {"assignments": checked, "tripartite_obstructions": 1}


def diamond_mode(lists):
    a, b, x, y = (set(row) for row in lists)
    if a != b or max(len(x - a), len(y - a)) >= 2:
        return "four", set()
    options = ((x | y) - a) | (x & y & a)
    if len(options) >= 3:
        return "proxy", options
    external = (x | y) - a
    require(
        len(external) == 1 and len(x & y & a) == 1 and x != y, "unclassified diamond"
    )
    return "edge", external


def check_diamonds():
    # Fix the first centre list by renaming. A boundary colour outside the
    # whole five-name palette is equivalent here to an absent boundary.
    palette = range(5)
    triples = list(combinations(palette, 3))
    counts = Counter()
    for other, x, y in product(triples, repeat=3):
        lists = [(0, 1, 2), other, x, y]
        mode, options = diamond_mode(lists)
        local = []
        for a, b, i, j in product(*lists):
            if a != b and {a, b}.isdisjoint((i, j)):
                local.append((i, j))
        for left, right in product(range(-1, 5), repeat=2):
            pairs = {(i, j) for i, j in local if i != left and j != right}
            four = any(i != j for i, j in pairs)
            if mode == "four":
                require(four, "four-colour diamond lift")
            elif mode == "proxy":
                for t in options - {left, right}:
                    require(four or (t, t) in pairs, "proxy histogram lift")
            else:
                (p,) = options
                require(four == ((left, right) != (p, p)), "shortcut obstruction")
                if not four:
                    require(len(pairs) == 1, "forced common tip")
            counts[mode] += 1
    return dict(counts)


def check_triangles():
    triples = list(combinations(range(5), 3))
    total = bad = 0
    for a, b in product(triples, repeat=2):
        lists = ((0, 1, 2), a, b)
        for boundary in product(range(-1, 5), repeat=3):
            sets = [set(row) - {blocked} for row, blocked in zip(lists, boundary)]
            obstruction = sets[0] == sets[1] == sets[2] and len(sets[0]) == 2
            sdr = any(len(set(p)) == 3 for p in product(*sets))
            require(sdr != obstruction, "triangle Hall test")
            if obstruction:
                for i, j in combinations(range(3), 2):
                    if lists[i] == lists[j]:
                        require(boundary[i] == boundary[j], "equal-list shortcut")
            total += 1
            bad += obstruction
    # All three distinct colours blocked, even though the exterior is rainbow.
    example = [(0, 1, i) for i in (2, 3, 4)]
    require(
        all(set(row) - {c} == {0, 1} for row, c in zip(example, (2, 3, 4))),
        "three different outside colours",
    )
    return {"boundaries": total, "hall_failures": bad}


def boundary_coefficient():
    edges = [(i, j) for i in range(3) for j in range(3, 6) if (i, j) != (0, 3)]
    edges += [(0, 1), (3, 5)]
    degrees = (1, 2, 2, 1, 2, 2)
    domains = [range(d + 1) for d in degrees]
    terms = Counter()
    for point in product(*domains):
        num = prod(point[j] - point[i] for i, j in edges)
        if num:
            den = prod(
                point[v] - a
                for v, domain in enumerate(domains)
                for a in domain
                if a != point[v]
            )
            terms[Fraction(num, den)] += 1
    require(
        terms == {2: 2, -1: 2}
        and independent_coefficient(graph(6, edges), degrees) == 2,
        "boundary coefficient",
    )
    cases = [
        ({(0, 4)}, (0, 1, 4, 5), (2, 3, 2, 3, 2, 3, 2, 3), 6),
        ({(0, 4), (1, 5)}, (0, 1, 2, 6), (2, 2, 3, 3, 2, 2, 3, 3), -4),
        ({(0, 4), (0, 5)}, (0, 1, 4, 6), (1, 3, 2, 3, 2, 2, 3, 3), -3),
    ]
    for omitted, block, d, expected in cases:
        host = graph(
            8, [(i, j) for i in range(4) for j in range(4, 8) if (i, j) not in omitted]
        )
        mask = sum(1 << v for v in block)
        h = complete_blocks(host, [mask, 255 ^ mask])
        require(
            all(d[v] < popcount(host[v]) for v in range(8))
            and sum(d) == sum(popcount(row) for row in h) // 2,
            "quartic residual degrees",
        )
        value = grid_evaluation(h, 4, [(1 << (x + 1)) - 1 for x in d])
        require(
            value == expected * 6**8 and independent_coefficient(h, d) == expected,
            "quartic boundary coefficient",
        )
    host = graph(
        8, [(i, j) for i in range(4) for j in range(4, 8) if j != i + 4 or i == 3]
    )
    ls = [tuple(range(4 if v in (3, 7) else 3)) for v in range(8)]
    require(
        exact_coloring(host, ls, 2) is None,
        "three missing matching edges should obstruct fixed boundary",
    )
    return {
        "subcubic": 2,
        "quartic": [value for _, _, _, value in cases],
        "three_missing_independent_edges_infeasible": True,
    }


def check_polynomials():
    known = [("KCOeeOskaYDc", 4), ("N??CAAAKAWH_BOKOEA?", 3)]
    for s, k in known:
        adj = from_graph6(s)
        witness = coefficient_witness(adj, k, 3500, 24)
        require(witness is not None, "missing example coefficient")
        blocks, domains, value = witness
        actual = independent_coefficient(
            complete_blocks(adj, blocks), [popcount(mask) - 1 for mask in domains]
        )
        require(value == actual, "interpolation disagrees with direct multiplication")
    return 2


def rank_test(adj, lists, c, cap, reserve, parts):
    loads = Counter(c)
    (large,) = [a for a, size in loads.items() if size == cap + 1]
    full = [a for a, size in loads.items() if size == cap]
    avail = {
        v: set(lists[v]) - {c[w] for w in vertices(adj[v] & ~reserve)}
        for v in vertices(reserve)
    }
    for mask in range(1 << len(full)):
        target = {large} | {full[i] for i in vertices(mask)}
        gain = 0
        for part in parts:
            # All matchings into names outside target, including unmatched vertices.
            possible = {frozenset()}
            for v in vertices(part):
                possible |= {
                    used | {a} for used in possible for a in avail[v] - target - used
                }
            rank = max(map(len, possible))
            gain += rank - sum(c[v] not in target for v in vertices(part))
        if gain < 1:
            return False
    return True


def check_ranks(fixtures):
    counts = Counter()
    for adj, lists, c in fixtures:
        k = len(lists[0])
        cap = (len(c) + k - 1) // k
        b = sum(size == cap for size in Counter(c).values())
        for reserve in range(1 << len(adj)):
            parts = list(components(adj, reserve))
            if any((adj[v] & p) != (p ^ (1 << v)) for p in parts for v in vertices(p)):
                continue
            predicted = rank_test(adj, lists, c, cap, reserve, parts)
            actual = exact_coloring(adj, lists, cap, c, reserve) is not None
            require(predicted == actual, "rank cut disagrees with exact colouring")
            counts[k, b, actual] += 1
    return [
        {"k": k, "full": b, "feasible": ok, "reserves": count}
        for (k, b, ok), count in sorted(counts.items())
    ]


def check_reserves():
    fixtures = diagnostics_graphs()
    rng = random.Random(7819)
    for b in range(3):
        c = (0,) * 4 + tuple(a for a in range(1, b + 1) for _ in range(3))
        c += tuple(range(b + 1, b + 1 + 12 - len(c)))
        rows = [
            (a, *rng.sample([p for p in range(max(c) + 3) if p != a], 3)) for a in c
        ]
        pairs = [(u, v) for u, v in combinations(range(12), 2) if c[u] != c[v]]
        rng.shuffle(pairs)
        adj = [0] * 12
        for u, v in pairs:
            if max(popcount(adj[u]), popcount(adj[v])) < 4:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
        fixtures.append((adj, rows, c))
    return check_ranks(fixtures)


# Alternating paths, charge, and changes made in the original coloring.
def star_and_budget_checks():
    # Exhaust every local third-neighbour colour and every centre list of this palette.
    checked = 0
    for b in (0, 1):
        for rest in ((), (0,), (1,), (3,), (4,)):
            neighbors = (0, 0) + rest
            for ls in combinations(range(6), 3):
                if 2 not in ls:
                    continue
                full_other = {1} if b else set()
                free_small = set(ls) - {0, 2} - full_other - set(neighbors)
                rule = (
                    bool(free_small)
                    or (0 in ls and neighbors.count(0) == 2)
                    or (b and 1 in ls and 1 not in neighbors)
                )
                require(rule, "two-solo star lacks the indicated move")
                checked += 1
    local_counts = Counter()
    for payers in product(range(2), repeat=3):
        possible_edges = [
            (i + 1, j + 1)
            for i, j in combinations(range(3), 2)
            if payers[i] != payers[j]
        ]
        for solo in product((False, True), repeat=3):
            if sum(solo) < 2:
                continue
            for mask in range(1 << len(possible_edges)):
                cross = [possible_edges[i] for i in vertices(mask)]
                local = graph(4, [(0, v) for v in (1, 2, 3)] + cross)
                if any(popcount(local[i + 1]) + (not solo[i]) > 3 for i in range(3)):
                    continue
                stuck_type = payers == (1, 1, 1) and sum(solo) == 2
                if len(set(payers)) == 2 and sum(solo) == 2:
                    x, y = [i for i in range(3) if solo[i]]
                    stuck_type |= payers[x] != payers[y] and (x + 1, y + 1) in cross
                old = (2,) + payers
                # A weak payer has a second, fixed C neighbour. Other available
                # choices are unnecessary for each of the asserted star repairs.
                options = [(0, 1, 2)] + [
                    (a, 2) if flag else (a,) for a, flag in zip(payers, solo)
                ]
                delta = []
                for new in product(*options):
                    if fits(local, options, new):
                        delta.append(
                            tuple(new.count(c) - old.count(c) for c in range(3))
                        )
                for m in range(5, 9):
                    for small in range(1, m - 2):
                        initial = (m + 1, m, small)
                        energy = sum(q * q for q in initial)
                        possible = False
                        for shifts in delta:
                            sizes = [a + b for a, b in zip(initial, shifts)]
                            if max(sizes) <= m or (
                                sum(max(q - m, 0) for q in sizes) == 1
                                and sum(q * q for q in sizes) < energy
                            ):
                                possible = True
                                break
                        require(
                            possible or stuck_type,
                            "unclassified high-charge obstruction",
                        )
                        local_counts[stuck_type, possible] += 1
    require(
        local_counts[True, False] and local_counts[False, True],
        "missing boundary cases",
    )
    for k in (3, 4):
        for m in range(1, 11):
            for n in range(k * (m - 1) + 1, k * m + 1):
                for r in range(1, n - m + 1):
                    for other in range((n - m - r) // m + 1):
                        small = n - (other + 1) * m - r
                        require(
                            other <= k - 2 and small <= (k - 1 - other) * m - r,
                            "capacity bound",
                        )
    return {
        "solo_cases": checked,
        "high_charge": {str(key): value for key, value in sorted(local_counts.items())},
    }


def high_charge_reroots():
    # Vertex 0 is small, 1 and 2 are solo F payers, and 3 also sees
    # the second occurrence of the small colour at vertex 4.
    k, m = 3, 6
    before = [2, 1, 1, 1, 2] + [0] * 7 + [1] * 3 + [3, 4, 5]
    cases = 0
    for mask in range(4):
        payers = [i + 1 for i in vertices(mask)]
        path = [5]
        for i, payer in enumerate(payers):
            path.extend((payer, 6 + i))
        adj = graph(
            len(before), [(0, 1), (0, 2), (0, 3), (3, 4)] + list(zip(path, path[1:]))
        )
        lists = [tuple(sorted({0, 1, a})) if a >= 2 else (0, 1, 2) for a in before]
        require(
            all(len(ls) == k for ls in lists) and fits(adj, lists, before),
            "bad reroot seed",
        )
        heavy = sum(1 << v for v, a in enumerate(before) if a in (0, 1))
        require(
            sum(1 << v for v in path) in set(components(adj, heavy)),
            "not a heavy component",
        )
        after = before[:]
        for v in path:
            after[v] = 1 - after[v]
        require(
            fits(adj, lists, after) and after.count(1) == m + 1 and after.count(0) == m,
            "invalid heavy rerooting",
        )
        initial_energy = sum(q * q for q in Counter(after).values())
        repaired = False
        for star in product(*(lists[v] for v in range(4))):
            changed = list(star) + after[4:]
            if not fits(adj, lists, changed):
                continue
            counts = Counter(changed)
            if max(counts.values()) <= m or (
                sum(max(q - m, 0) for q in counts.values()) == 1
                and sum(q * q for q in counts.values()) < initial_energy
            ):
                repaired = True
                break
        require(repaired, "no star exchange after a majority rerooting")
        cases += 1
    possible_caps = []
    for cap in range(5, 31):
        for qr in range(1, cap + 2):
            for qf in range(cap + 1):
                h = 6 + 2 * (qr + qf)
                if 2 * h <= cap + qf:
                    possible_caps.append(cap)
    require(min(possible_caps) == 16, "triangle-free charge bound")
    return {"intersections": cases, "minimum_feasible_cap": min(possible_caps)}


def frozen_cuts(adj, lists, c):
    k, n = len(lists[0]), len(adj)
    require(not any(moves(adj, lists, c).values()), "seed is not frozen")
    cap = (n + k - 1) // k
    loads = Counter(c)
    heavy = sorted(a for a in loads if loads[a] >= cap)
    count = 0
    for mask in range(1, 1 << len(heavy)):
        family = {heavy[i] for i in vertices(mask)}
        mass = sum(loads[a] for a in family)
        if max(loads[a] for a in family) <= cap:
            continue
        signed = 0
        swaps = 0
        for a in family:
            for b in set(c) - family:
                part = sum(1 << v for v in range(n) if c[v] in (a, b))
                for v in vertices(part):
                    degree = popcount(adj[v] & part)
                    require(degree <= 2, "frozen bichromatic branch")
                    if degree == 2:
                        require(
                            (b if c[v] == a else a) in lists[v],
                            "forbidden internal flip",
                        )
                    if degree == 1:
                        signed += 1 if c[v] == a and b in lists[v] else -1
                for group in components(adj, part):
                    changed = list(c)
                    for v in vertices(group):
                        changed[v] = b if c[v] == a else a
                    if changed.count(a) == loads[a] - 1 and fits(adj, lists, changed):
                        swaps += 1
        require(
            signed >= 2 * (k * mass - len(family) * n) > 0 and swaps,
            "frozen cut failed",
        )
        count += 1
    return count


def incidence_state(k, cap, rng, mode):
    t = cap + 1
    colors = [0] * t
    while len(colors) < k * cap:
        max_size = cap - 1 if mode else cap - 2
        size = rng.randint(1, max_size)
        colors += [max(colors) + 1] * min(size, k * cap - len(colors))
    if len(set(colors)) < k:
        return None
    degrees = [0] * len(colors)
    lists = []
    edges = []
    for y in range(t):
        possible = {}
        for z in range(t, len(colors)):
            if degrees[z] < k:
                possible.setdefault(colors[z], []).append(z)
        if len(possible) < k - 1:
            return None
        chosen = rng.sample(sorted(possible), k - 1)
        attached = [rng.choice(possible[name]) for name in chosen]
        extra = [z for name in chosen for z in possible[name] if z not in attached]
        if extra and rng.randrange(5):
            attached.append(rng.choice(extra))
        for z in attached:
            edges.append((y, z))
            degrees[y] += 1
            degrees[z] += 1
        lists.append((0, *chosen))
    pairs = [
        (u, v)
        for u, v in combinations(range(t, len(colors)), 2)
        if colors[u] != colors[v]
    ]
    rng.shuffle(pairs)
    for u, v in pairs:
        if degrees[u] < k and degrees[v] < k and rng.randrange(4):
            edges.append((u, v))
            degrees[u] += 1
            degrees[v] += 1
    adj = graph(len(colors), edges)
    for v in range(t, len(colors)):
        blocked = sorted({colors[w] for w in vertices(adj[v])})
        if rng.randrange(4) and len(blocked) >= k - 1:
            other = rng.sample(blocked, k - 1)
        else:
            pot = sorted(set(range(max(colors) + 3)) - {colors[v]})
            other = rng.sample(pot, k - 1)
        lists.append((colors[v], *other))
    return adj, lists, colors


def endpoint_diagnostics(adj, lists, c, result):
    k, n = len(lists[0]), len(adj)
    cap = (n + k - 1) // k
    loads = Counter(c)
    require(
        loads[0] == cap + 1 and all(q < cap for a, q in loads.items() if a),
        "unexpected b=0 seed",
    )
    arcs = moves(adj, lists, c)
    require(not arcs[0], "source has direct transfer")
    signed = repairs = 0
    for target in set(c) - {0}:
        neighbors = {}
        destinations = {}
        for z, name in enumerate(c):
            if name != target:
                continue
            seen = {c[w] for w in vertices(adj[z])}
            free = set(lists[z]) - seen - {0, target}
            for y in vertices(adj[z]):
                if c[y] != 0:
                    continue
                # A split leaf carries its original vertex and the incident payer.
                endpoint = (z, y if free else -1)
                payer = (y, -1)
                neighbors.setdefault(payer, set()).add(endpoint)
                neighbors.setdefault(endpoint, set()).add(payer)
                if free:
                    destinations[endpoint] = free
        require(
            all(len(ns) <= 2 for ns in neighbors.values()), "auxiliary graph branches"
        )
        remaining = set(neighbors)
        while remaining:
            start = next(iter(remaining))
            group = {start}
            stack = [start]
            while stack:
                for u in neighbors[stack.pop()] - group:
                    group.add(u)
                    stack.append(u)
            remaining -= group
            ends = [u for u in group if len(neighbors[u]) == 1]
            if not ends:
                continue
            require(len(ends) == 2, "not a path")
            good = [
                u
                for u in ends
                if u in destinations or (c[u[0]] == 0 and target in lists[u[0]])
            ]
            signed += 2 * len(good) - 2
            if len(good) != 2:
                continue
            loose = {u[0]: destinations[u] for u in ends if u in destinations}
            changed = list(c)
            for v, _ in group:
                if v not in loose:
                    changed[v] = target if c[v] == 0 else 0
            accepted = False
            for choices in product(*loose.values()):
                for v, name in zip(loose, choices):
                    changed[v] = name
                require(fits(adj, lists, changed), "improper alternating change")
                if max(Counter(changed).values()) <= cap:
                    require(changed.count(0) == loads[0] - 1, "wrong transfer size")
                    kind = (
                        "same-end"
                        if len(loose) == 1 and all(u in destinations for u in ends)
                        else len(loose)
                    )
                    result[k, str(kind)] += 1
                    accepted = True
                    break
            if not accepted:
                require(len(loose) == 2, "unexpected capacity failure")
                v = next(iter(loose))
                (d,) = loose[v]
                partial = list(c)
                partial[v] = d
                require(
                    loads[d] == cap - 1
                    and partial.count(d) == cap
                    and fits(adj, lists, partial),
                    "no transition to b=1",
                )
                moved = Counter(changed)
                alternative = Counter(partial)
                alternative[0] -= 1
                alternative[d] += 1
                require(
                    moved == alternative and moved[d] == cap + 1 and moved[0] == cap,
                    "the two rerootings must interchange the heavy loads",
                )
                result[k, "to-full"] += 1
            repairs += 1
    require(repairs and signed >= 2 * (k * loads[0] - n) > 0, "endpoint count failed")


def alternating_checks(fixtures):
    long_fixture = longer_exchange()
    edges = [(i, 4 + (3 * i + j) % 8) for i in range(4) for j in range(3)]
    edges += [(4 + i, 4 + (i + 1) % 8) for i in range(8)]
    quartic = graph(12, edges)
    colors = [0] * 4 + list(range(1, 9))
    lists = [
        tuple([colors[v]] + sorted({colors[w] for w in vertices(ns)}))
        for v, ns in enumerate(quartic)
    ]
    require(all(len(ls) == 4 for ls in lists), "quartic frozen lists")
    frozen = [*fixtures[1:4], long_fixture, (quartic, lists, colors)]
    cut_count = sum(frozen_cuts(*state) for state in frozen)
    rng = random.Random(25903)
    result = Counter()
    states = 0
    for k in (3, 4, 5):
        for i in range(1300):
            state = incidence_state(k, rng.randrange(3, 8), rng, i % 2)
            if state is not None:
                endpoint_diagnostics(*state, result)
                states += 1
    for state in (fixtures[1], long_fixture, (quartic, lists, colors)):
        endpoint_diagnostics(*state, result)
    return {
        "random_states": states,
        "fixed_states": 3,
        "frozen_cuts": cut_count,
        "good_paths": [
            {"k": k, "endpoint_type": str(kind), "count": count}
            for (k, kind), count in sorted(result.items())
        ],
    }


def good_paths(adj, lists, c, source, targets=None):
    """Return (target, internal vertex IDs, original flexible endpoint IDs)."""
    groups = []
    flex_seen = set()
    for target in set(c) - {source} if targets is None else targets:
        net, flex = {}, set()
        for z, a in enumerate(c):
            if a != target:
                continue
            loose = bool(free_at(adj, lists, c, z) - {source})
            for y in vertices(adj[z]):
                if c[y] != source:
                    continue
                u, w = (y, -1), (z, y if loose else -1)
                net.setdefault(u, set()).add(w)
                net.setdefault(w, set()).add(u)
                if loose:
                    flex.add(w)
                    flex_seen.add(z)
        require(all(len(q) <= 2 for q in net.values()), "path graph degree")
        left = set(net)
        while left:
            u = min(left)
            comp, stack = {u}, [u]
            while stack:
                add = net[stack.pop()] - comp
                comp.update(add)
                stack.extend(add)
            left -= comp
            ends = [v for v in comp if len(net[v]) == 1]
            if ends and all(
                v in flex or (c[v[0]] == source and target in lists[v[0]]) for v in ends
            ):
                loose = frozenset(v[0] for v in ends if v in flex)
                groups.append(
                    (target, sorted(v[0] for v in comp if v[0] not in loose), loose)
                )
    if targets is None:
        zero = sum(
            a != source and all(c[w] != source for w in vertices(adj[v]))
            for v, a in enumerate(c)
        )
        require(
            len(groups)
            >= len(flex_seen) + len(lists[0]) * c.count(source) - len(c) + zero,
            "distinct-flexible-site and zero-degree surplus",
        )
    return groups


def collective(adj, lists, start, m, counts):
    c = list(start)
    while max(Counter(c).values()) > m:
        (source,) = [a for a, q in Counter(c).items() if q > m]
        r = c.count(source) - m
        require(
            all(q <= m - r - 1 for a, q in Counter(c).items() if a != source),
            "induction slack",
        )
        direct = [
            (v, d)
            for v, a in enumerate(c)
            if a == source
            for d in free_at(adj, lists, c, v)
        ]
        if direct:
            v, d = min(direct)
            c[v] = d
            counts["direct"] += 1
            continue
        paths = good_paths(adj, lists, c, source)
        single = next((p for p in paths if len(p[2]) < 2), None)
        if single:
            selected = [single]
            counts["single_path"] += 1
        else:
            incidence = {}
            for i, (_, _, ends) in enumerate(paths):
                for v in ends:
                    incidence.setdefault(v, set()).add(i)
            left = set(range(len(paths)))
            while left:
                i = min(left)
                ordered, seen, fringe = [], {i}, [i]
                while fringe:
                    j = fringe.pop()
                    ordered.append(j)
                    for v in paths[j][2]:
                        nxt = incidence[v] - seen
                        seen.update(nxt)
                        fringe.extend(sorted(nxt))
                left -= seen
                ends = set().union(*(paths[j][2] for j in seen))
                if len(seen) > len(ends):
                    break
            else:
                raise AssertionError("no dense component")
            selected = [paths[j] for j in ordered[:r]]
            counts["whole_component" if len(ordered) < r else "connected_prefix"] += 1
        target = selected[0][0]
        ends = set().union(*(p[2] for p in selected))
        before = c[:]
        for v in ends:
            c[v] = min(free_at(adj, lists, before, v) - {source})
        for name, inside, _ in selected:
            require(name == target, "joined paths of different colours")
            for v in inside:
                require(c[v] == before[v], "overlapping path interiors")
                c[v] = target if before[v] == source else source
        d = len(selected)
        require(
            fits(adj, lists, c) and c.count(source) == m + r - d, "collective exchange"
        )
        if d == r:
            require(max(Counter(c).values()) <= m, "last capacity")
        else:
            require(
                all(q <= m - (r - d) - 1 for a, q in Counter(c).items() if a != source),
                "residual induction hypothesis",
            )
    require(fits(adj, lists, c, m), "collective repair did not finish")
    return c


def endpoint_fixture(f, disjoint):
    if disjoint:
        edges = [
            (v + i, v + j) for v in range(0, f, 4) for i, j in combinations(range(4), 2)
        ]
    else:
        edges = [(i, (i + 1) % f) for i in range(f)] + [
            (i, i + f // 2) for i in range(f // 2)
        ]
    t = len(edges)
    c = [0] * t + [2] * f + list(range(3, 3 + t))
    ls = [(0, 2, 3 + i) for i in range(t)] + [(2, 0, 1)] * f
    ls += [(3 + i, 0, 3 + (i + 1) % t) for i in range(t)]
    links = [(i, t + z) for i, e in enumerate(edges) for z in e]
    links += [(i, t + f + i) for i in range(t)]
    links += [(t + f + i, t + f + (i + 1) % t) for i in range(t)]
    return graph(len(c), links), ls, c


def check_collective():
    counts = Counter()
    for f, disjoint in [(f, False) for f in (6, 12, 18, 24, 30, 36)] + [
        (48, True),
        (60, True),
    ]:
        adj, ls, c = endpoint_fixture(f, disjoint)
        require(
            fits(adj, ls, c) and all(popcount(d) <= 3 for d in adj), "endpoint fixture"
        )
        collective(adj, ls, c, (len(c) + 2) // 3, counts)
    for m in (8, 10, 12):
        # The first ten vertices are two independent F-stars with distinct colours.
        c = [2, 1, 1, 1, 2, 3, 1, 1, 1, 3] + [0] * (m + 1) + [1] * (m - 6)
        c.extend(range(4, 4 + 3 * m - len(c)))
        ls = [(0, 1, a) if a >= 2 else (0, 1, 4) for a in c]
        for z, y in ((0, 2), (5, 3)):
            for i in range(z, z + 5):
                ls[i] = (0, 1, y)
        adj = graph(
            3 * m, [(z, z + i) for z in (0, 5) for i in (1, 2, 3)] + [(3, 4), (8, 9)]
        )
        b = c[:]
        for z in (0, 5):
            b[z], b[z + 1], b[z + 2] = 0, c[z], c[z]
        require(
            fits(adj, ls, b) and b.count(1) == m - 4 and b.count(0) == m + 3,
            "paired stars",
        )
        collective(adj, ls, b, m, counts)
    rng = random.Random(91835)
    eligible = 0
    for k in (3, 4, 5):
        for _ in range(150):
            inst = incidence_state(k, rng.randint(4, 8), rng, 0)
            if inst:
                adj, ls, c = inst
                collective(adj, ls, c, (len(c) + k - 1) // k, counts)
                eligible += 1
    require(
        all(
            counts[s] > 0
            for s in ("direct", "single_path", "connected_prefix", "whole_component")
        ),
        "untested batch branch",
    )
    return {
        "random_states": eligible,
        "endpoint_networks": 8,
        "double_star_states": 3,
        "exchange_steps": dict(counts),
    }


def selected_change(adj, rows, c, paths, local, prefer_small):
    """Apply moves simultaneously, using free destinations of the ORIGINAL colouring."""
    target = paths[0][0]
    changed = dict(local)
    ends = set().union(*(p[2] for p in paths))
    for name, inside, _ in paths:
        require(name == target, "different targets in a batch")
        for v in inside:
            require(v not in changed, "repeated path or local vertex")
            changed[v] = target if c[v] == 0 else 0
    for v in ends:
        require(v not in changed, "local move touches a flexible end")
        opts = free_at(adj, rows, c, v) - {0, target}
        changed[v] = min(opts - {1} if prefer_small and opts - {1} else opts)
    final = c[:]
    for v, a in changed.items():
        final[v] = a
    require(fits(adj, rows, final), "conflict after simultaneous changes")
    return final


def check_bicyclic_switch():
    # The five edge vertices encode K4 minus one edge on four flexible vertices.
    f, m = 4, 10
    e = list(combinations(range(f), 2))[:-1]
    c = [0] * len(e) + [2] * f + [1] * (m - 1) + [0] * (m + 1 - len(e))
    c.extend(range(3, 3 + 3 * m - len(c)))
    adj = graph(len(c), [(i, len(e) + z) for i, pair in enumerate(e) for z in pair])
    ls = [(0, 1, a) if a >= 2 else (0, 1, 2) for a in c]
    b = c[:]
    b[: len(e)] = [2] * len(e)
    b[len(e) : len(e) + f] = [1] * f
    require(
        fits(adj, ls, c)
        and fits(adj, ls, b)
        and (b.count(0), b.count(1), b.count(2)) == (m - f, m - 1 + f, f + 1),
        "bicyclic loads",
    )
    paths = good_paths(adj, ls, c, 0, {2})
    require(
        len(paths) == len(e) and all(len(ends) == 2 for _, _, ends in paths),
        "missing bicyclic paths",
    )
    require(
        selected_change(adj, ls, c, paths, {}, False) == b, "incorrect joint reversal"
    )
    collective(adj, ls, b, m, Counter())
    return {"paths": len(e), "original_flexible_ends": f}


def check_incident_families():
    # Parallel paths and paths with one distinct original end are both allowed.
    sites = frozenset(range(4))
    edges = [frozenset(x) for t in (1, 2) for x in combinations(sites, t)]
    cases = Counter()
    for size in (2, 3, 4, 5):
        for family in combinations_with_replacement(edges, size):
            used = frozenset.union(*family)
            if len(used) >= size:
                continue
            seen = {0}
            while True:
                nxt = seen | {
                    j for i in seen for j in range(size) if family[j] & family[i]
                }
                if nxt == seen:
                    break
                seen = nxt
            if len(seen) != size:
                continue
            for mask in range(1 << len(used)):
                forced = {v for j, v in enumerate(sorted(used)) if mask >> j & 1}
                if any(not forced & e for e in family):
                    continue
                pairs = [
                    (i, j)
                    for i, j in combinations(range(size), 2)
                    if family[i] & family[j]
                ]
                pair = next(
                    (
                        (i, j)
                        for i, j in pairs
                        if len((family[i] | family[j]) & forced) <= 2
                    ),
                    None,
                )
                if pair is not None:
                    ends = family[pair[0]] | family[pair[1]]
                    require(
                        len(ends) <= 3
                        and 1 <= len(ends & forced) <= 2
                        and len(ends - forced) <= 2,
                        "one-star capacity",
                    )
                    cases["one star"] += 1
                else:
                    triple = next(
                        (
                            t
                            for t in combinations(range(size), 3)
                            if sum(i in t and j in t for i, j in pairs) >= 2
                        ),
                        None,
                    )
                    require(triple is not None, "no connected triple")
                    ends = frozenset.union(*(family[i] for i in triple))
                    require(ends <= forced and 3 <= len(ends) <= 4, "two-star capacity")
                    cases["two stars"] += 1
    require(
        all(cases[k] for k in ("one star", "two stars")), "missing incidence branch"
    )
    return dict(cases)


def finish_joint_fixture(c, rows, m, f_count, slack):
    # Saturate the common target where the histogram permits it.
    for a, total in ((0, m + 1), (1, f_count)):
        while c.count(a) < total:
            c.append(a)
            rows.append((0, 1, 2))
    while len(c) < 3 * m:
        a = 2 if c.count(2) < m - slack else max(c) + 1
        c.append(a)
        rows.append((0, 1, a))
    return (
        len(c) == 3 * m
        and c.count(0) == m + 1
        and c.count(1) == f_count
        and all(q <= m - slack for a, q in Counter(c).items() if a not in (0, 1))
    )


def joint_star_fixture(m, b, shades, optional, mode, single_end):
    # Five real split paths on four original sites. Some can meet the two stars.
    c = [2] * 4
    rows = [(2, 0, 4) if i in optional else (2, 0, 1) for i in range(4)]
    links, stars = [], []
    for shade in shades:
        z = len(c)
        c.extend((shade, 1, 1, 1, shade))
        rows.extend([(shade, 0, 1)] * 5)
        stars.append((z, z + 1, z + 2))
        links.extend(((z, z + 1), (z, z + 2), (z, z + 3), (z + 3, z + 4)))
    helpers = (len(c), len(c) + 1)
    c.extend((1, 1))
    rows.extend([(0, 1, 2)] * 2)
    pairs = [(0,) if single_end else (0, 1), (1, 2), (2, 3), (0, 1), (2, 3)]
    for i, pair in enumerate(pairs):
        r = len(c)
        c.append(0)
        rows.append((0, 2, 1))
        links.extend((r, v) for v in pair)
        block = helpers[i % 2]
        if mode and i == 0:
            block = stars[0][1]
        if mode == 2 and i == 2:
            block = stars[1][1]
        links.append((r, block))
    if mode == 2 and 3 in optional and shades[1] != 2:
        links.append((stars[1][2], 3))
    if not finish_joint_fixture(c, rows, m, m + b - 1, 2 + b):
        return None
    adj = graph(len(c), links)
    require(
        fits(adj, rows, c) and max(popcount(q) for q in adj) <= 3, "joint star fixture"
    )
    paths = good_paths(adj, rows, c, 0, {2})
    require(len(paths) == len(pairs), "missing planted path")
    return adj, rows, c, stars, paths


def check_joint_stars():
    counts = Counter()
    for m, b, shades, flag, mode, single in product(
        (9, 10, 12, 14),
        (0, 1),
        ((2, 2), (2, 4), (4, 2), (4, 4), (3, 4)),
        range(16),
        range(3),
        (False, True),
    ):
        optional = {i for i in range(4) if flag >> i & 1}
        if not b and (optional or single):
            continue
        state = joint_star_fixture(m, b, shades, optional, mode, single)
        if state is None:
            continue
        adj, rows, c, stars, paths = state
        forced = {
            v
            for _, _, e in paths
            for v in e
            if free_at(adj, rows, c, v) - {0, 2} == {1}
        }
        paths = [p for p in paths if p[2] & forced]
        full_sites = set().union(*(p[2] for p in paths))
        reserved = stars if b else stars[:1]
        excluded, cut_sites = set(), set()
        for z, y1, y2 in reserved:
            for y in (y1, y2):
                for w in vertices(adj[y]):
                    if c[w] == 0:
                        for i, (target, inside, _) in enumerate(paths):
                            if target == c[z] and w in inside:
                                excluded.add(i)
                                counts["R contact"] += 1
                    elif b and w in full_sites:
                        cut_sites.add(w)
        if cut_sites:
            counts["flex contact"] += 1
            excluded.update(i for i, p in enumerate(paths) if p[2] & cut_sites)
        limit = 8 if b else 4
        require(
            len(excluded) - len(cut_sites) <= limit, "reservation exceeds its budget"
        )
        clean = [p for i, p in enumerate(paths) if i not in excluded]
        for size in (2, 3) if b else (2,):
            for bunch in combinations(clean, size):
                joined = sum(bool(x[2] & y[2]) for x, y in combinations(bunch, 2))
                if joined < size - 1:
                    continue
                ends = set().union(*(p[2] for p in bunch))
                if size == 2 and b and len(ends & forced) > 2:
                    continue
                if size == 3 and (not ends <= forced or len(ends) < 3):
                    continue
                for chosen in combinations(reserved, size - 1):
                    local = {
                        v: a
                        for z, y, w in chosen
                        for v, a in ((z, 0), (y, c[z]), (w, c[z]))
                    }
                    out = selected_change(adj, rows, c, bunch, local, True)
                    require(
                        fits(adj, rows, out, m) and out.count(0) == m,
                        "joint star capacity",
                    )
                    counts[(b, size)] += 1
    require(
        all(
            counts[k] > 0 for k in ((0, 2), (1, 2), (1, 3), "R contact", "flex contact")
        ),
        "missing star tests",
    )
    return {
        "one_full_pair": counts[1, 2],
        "one_full_triple": counts[1, 3],
        "none_full_pair": counts[0, 2],
        "source_contacts": counts["R contact"],
        "flexible_contacts": counts["flex contact"],
    }


def append_site(colors, lists, color, row):
    vertex = len(colors)
    colors.append(color)
    lists.append(row)
    return vertex


def check_buffered_transfers():
    totals = Counter()
    for m, kind, (shade, dest), touch, lengthen in product(
        (8, 10, 12),
        ("one vertex", "free centre", "solo pair", "mixed swap"),
        ((2, 3), (3, 2), (3, 4)),
        range(4),
        (False, True),
    ):
        c = [2] * 4
        rows = [(2, 1, 0)] * 4
        links, roots = [], []

        for i, (a, b) in enumerate(((0, 1), (1, 2), (2, 3), (0, 1), (2, 3))):
            r = append_site(c, rows, 0, (0, 2, 1))
            roots.append(r)
            links.append((a, r))
            if i == 4 and lengthen:
                mid = append_site(c, rows, 2, (2, 0, 1))
                f = append_site(c, rows, 1, (0, 1, 2))
                other = append_site(c, rows, 0, (0, 2, 1))
                links.extend(((mid, f), (r, mid), (mid, other), (other, b)))
            else:
                links.append((r, b))
        y = append_site(c, rows, 1, (1, shade, dest))
        if kind == "one vertex":
            local = {y: dest}
        else:
            z = append_site(
                c,
                rows,
                shade,
                (shade, dest, 0) if kind == "free centre" else (shade, 1, 0),
            )
            links.append((y, z))
            if shade != 2 and touch & 1:
                u = roots[0]
                rows[u] = (0, 2, shade)
            else:
                u = append_site(c, rows, 0, (0, shade, 1))
            links.append((u, z))
            if kind == "free centre":
                w = append_site(c, rows, 1, (1, shade, 0))
                local = {z: dest, y: shade}
            else:
                w = append_site(c, rows, 1, (1, shade, 0))
                local = (
                    {z: 1, w: shade, y: shade}
                    if kind == "solo pair"
                    else {z: 0, u: shade, y: shade}
                )
            links.append((w, z))
        if touch & 2:
            links.extend(((roots[1], y), (roots[2], y)))
        if not finish_joint_fixture(c, rows, m, m - 1, 2):
            continue
        adj = graph(len(c), links)
        require(
            fits(adj, rows, c) and max(popcount(d) for d in adj) <= 3, "buffer fixture"
        )
        paths = [
            p
            for p in good_paths(adj, rows, c, 0, {2})
            if len(p[2]) == 2
            and all(free_at(adj, rows, c, v) - {0, 2} == {1} for v in p[2])
        ]
        clean = 0
        for path in paths:
            target, inside, ends = path
            if (set(inside) | ends) & local.keys():
                continue
            if any(
                a == target and any(c[v] == 0 and adj[w] >> v & 1 for v in inside)
                for w, a in local.items()
            ):
                continue
            out = selected_change(adj, rows, c, [path], local, False)
            require(fits(adj, rows, out, m) and out.count(0) == m, "buffer capacity")
            totals[kind] += 1
            clean += 1
        require(clean and len(paths) - clean <= 4, "buffered path loss")
    require(len(totals) == 4, "untested one-unit transfer")
    return dict(totals)


def one_step(adj, lists, colors, source):
    """Enumerate distinct outcomes, giving direct moves priority."""
    results = set()
    for v, color in enumerate(colors):
        if color == source:
            for dest in free_at(adj, lists, colors, v):
                new = list(colors)
                new[v] = dest
                results.add(tuple(new))
    if results:
        return results
    for target, inside, ends in good_paths(adj, lists, colors, source):
        ends = sorted(ends)
        options = [sorted(free_at(adj, lists, colors, v) - {source}) for v in ends]
        new = list(colors)
        for v in inside:
            new[v] = target if colors[v] == source else source
        for destinations in product(*options):
            for v, color in zip(ends, destinations):
                new[v] = color
            require(fits(adj, lists, new), "invalid single-path exchange")
            results.add(tuple(new))
    return results


def original_star_batches(adj, rows, c, m):
    # Check the original-path construction on the selected connected stress graphs too.
    singles = sum(fits(adj, rows, out, m) for out in one_step(adj, rows, c, 0))
    if any(free_at(adj, rows, c, v) for v, a in enumerate(c) if a == 0):
        return singles, 0, 0
    paths = good_paths(adj, rows, c, 0)
    clean = []
    for target, inside, ends in paths:
        if target == 1:
            continue
        if any(adj[y] >> v & 1 for y in (1, 2) for v in ends):
            continue
        if target == c[0] and any(
            c[v] == 0 and adj[y] >> v & 1 for y in (1, 2) for v in inside
        ):
            continue
        clean.append((target, inside, ends))
    paired = capped = 0
    for p, q in combinations(clean, 2):
        if p[0] != q[0]:
            continue
        local = {0: 0, 1: c[0], 2: c[0]}
        out = selected_change(adj, rows, c, (p, q), local, True)
        require(out.count(0) == m, "original path pair source load")
        paired += 1
        capped += fits(adj, rows, out, m)
    return singles, paired, capped


# Each fixture records the bipartite flag, graph6, lists and original colors.
# Vertex 0 is the star center, 1 and 2 its solo leaves, and 3 its weak leaf.
PLANTED_STARS = (
    (
        False,
        "KsCia?g??H_Y",
        "012 012 012 012 210 021 031 031 012 013 102 301",
        "211120000013",
    ),
    (
        False,
        "NsC?Q@OI???J@_HG?HO",
        "012 012 012 012 210 031 012 031 031 012 013 103 130 301 310",
        "211120000001133",
    ),
    (
        False,
        "QsCO@?GO@O??@A?D?[A?g@__B@?",
        "012 012 012 012 210 031 031 041 021 013 021 013 103 140 103 301 301 410",
        "211120000000111334",
    ),
    (
        False,
        "TsD??@W?@?@????Q?aO?g?`?d??Ca?E?_?IG",
        "012 012 012 012 201 031 041 014 021 031 014 021 014 103 102 104 104 301 310 410 401",
        "211120000000011113344",
    ),
    (
        False,
        "WsCW???A@?G?O?G??S?E_?@O@G?@C??BGCO??IA?AG@?OOO",
        "012 012 012 012 201 032 051 041 041 013 041 041 015 013 103 102 140 130 150 301 304 401 403 510",
        "211120000000001111133445",
    ),
    (
        False,
        "]sC?A?_???G?E?G???????A_@O?HO?CA?AC??CG?W?_?GD??G???CCC?@?COG?g??@GO?A@?A?",
        "012 012 012 012 201 051 061 013 013 041 014 015 021 061 015 041 103 150 104 105 140 140 102 310 346 401 431 510 501 630",
        "211120000000000011111113344556",
    ),
    (
        True,
        "KsCIb?GG?H?Y",
        "012 012 012 012 210 012 013 031 021 031 102 301",
        "211120000013",
    ),
    (
        True,
        "NsCGB@?A@_?o@C?I_K_",
        "012 012 012 012 201 021 012 031 031 021 031 130 103 301 301",
        "211120000001133",
    ),
    (
        True,
        "QsC?R?OO?O???a@@?O`GG?Co@__",
        "012 012 012 012 201 013 021 041 014 031 021 031 130 103 104 301 301 410",
        "211120000000111334",
    ),
    (
        True,
        "TsD@?O?A@???C??S?C_CC@A?AA_@_OGQ@?CO",
        "012 012 012 012 210 014 031 021 013 023 041 041 031 140 130 140 103 301 301 401 401",
        "211120000000011113344",
    ),
    (
        True,
        "WsCH???S??@?O????@WGG@@?@_?CO??oO@_A?_S??EGCK??",
        "012 012 012 012 210 012 014 031 031 013 031 012 014 041 102 104 103 104 130 301 301 410 401 501",
        "211120000000001111133445",
    ),
    (
        True,
        "]sC?O??C????G?O?C??O??@G@?O?K?KO???O?GO?CO??E?C??p?@A?C?C_CAI????OA_??O_G?",
        "012 012 012 012 201 051 012 015 031 061 014 014 031 031 061 012 105 130 105 105 140 104 160 301 310 410 401 501 510 610",
        "211120000000000011111113344556",
    ),
)


def check_planted_stars():
    results = []
    for bipartite, graph6, encoded_lists, initial in PLANTED_STARS:
        adj = from_graph6(graph6)
        rows = [tuple(map(int, row)) for row in encoded_lists.split()]
        c = list(map(int, initial))
        n = len(adj)
        m = n // 3
        require(
            len(list(components(adj))) == 1
            and max(map(popcount, adj)) <= 3
            and not forbidden_component(adj, 3),
            "invalid star graph",
        )
        require(
            len(rows) == n
            and all(len(set(row)) == 3 for row in rows)
            and fits(adj, rows, c),
            "invalid initial lists or coloring",
        )
        require(
            c.count(0) == m + 1 and c.count(1) == m and c[:4] == [2, 1, 1, 1],
            "invalid initial star loads",
        )
        require(
            set(vertices(adj[0])) == {1, 2, 3}
            and [sum(c[w] == 2 for w in vertices(adj[v])) for v in (1, 2, 3)]
            == [1, 1, 2],
            "star does not have two solo leaves and one weak leaf",
        )
        moved = c[:]
        moved[:3] = [0, 2, 2]
        require(
            fits(adj, rows, moved)
            and all(1 in free_at(adj, rows, moved, v) for v in (1, 2)),
            "invalid star move or inverse",
        )
        if bipartite:
            require(
                exact_coloring(adj, [(0, 1)] * n, n) is not None, "nonbipartite star"
            )
        witness = exact_coloring(adj, rows, m)
        require(witness is not None, "no capped coloring on star fixture")
        row = {
            "order": n,
            "bipartite_construction": bipartite,
            "frozen_vertices": sum(not free_at(adj, rows, c, v) for v in range(n)),
        }
        if not bipartite:
            steps = one_step(adj, rows, moved, 0)
            require(
                steps
                and all(fits(adj, rows, d) and d.count(0) == m + 1 for d in steps),
                "invalid first return",
            )
            row["exact_inverse"] = tuple(c) in steps
            require(row["exact_inverse"] == (n >= 15), "inverse outcome changed")
            row["first_steps"] = len(steps)
            singles, pairs, capped = original_star_batches(adj, rows, c, m)
            require(pairs == capped, "uncapped compatible pair")
            row.update(original_single_repairs=singles, original_star_pairs=pairs)
            distance = next(
                d
                for d in range(1, n + 1)
                if any(
                    exact_coloring(adj, rows, m, c, sum(1 << v for v in sites))
                    is not None
                    for sites in combinations(range(n), d)
                    if any(c[v] == 0 for v in sites)
                )
            )
            require(distance == (3 if n == 30 else 2), "unexpected star distance")
            row["repair_distance"] = distance
            if n >= 18:
                f = next(v for v in range(4, n) if c[v] == 1)
                rows[f] = (max(c) + 1, 0, 1)
                moved[f] = rows[f][0]
                require(
                    fits(adj, rows, moved), "invalid star with near-full second color"
                )
                collective(adj, rows, moved, m, Counter())
        results.append(row)
    return results


def planted(n, rng):
    m = (n + 2) // 3
    # 0=z, 1,2=solo leaves, 3=weak leaf, 4=second C-neighbour.
    c = [2, 1, 1, 1, 2] + [0] * (m + 1) + [1] * (m - 3)
    while len(c) < n:
        c.extend([max(c) + 1] * min(2, n - len(c)))
    moved = c[:]
    moved[:3] = [0, 2, 2]
    pairs = [(0, 1), (0, 2), (0, 3), (3, 4)]
    adj = graph(n, pairs)

    def legal(v, w):
        return (
            v != w
            and not (adj[v] >> w & 1)
            and popcount(adj[v]) < 3
            and popcount(adj[w]) < 3
            and c[v] != c[w]
            and moved[v] != moved[w]
        )

    def put(v, w):
        adj[v] |= 1 << w
        adj[w] |= 1 << v

    roots = [v for v in range(n) if c[v] == 0]
    rng.shuffle(roots)
    # First block both alternatives at the old R vertices, before and after
    # the change, wherever the residual degree sequence permits it.
    for v in roots:
        for pool in (
            [w for w in range(n) if c[w] >= 2],
            [w for w in range(n) if c[w] == 1 and w not in (1, 2)],
        ):
            cand = [w for w in pool if legal(v, w)]
            if cand:
                put(v, rng.choice(cand))
    rest = list(combinations(range(n), 2))
    rng.shuffle(rest)
    for v, w in rest:
        if legal(v, w) and not (v in (1, 2) and c[w] == 2):
            put(v, w)
    if len(list(components(adj))) != 1:
        return None
    lists = []
    for v, cur in enumerate(c):
        if v <= 3:
            lists.append((0, 1, 2))
            continue
        seen = {c[w] for w in vertices(adj[v])}
        seen2 = {moved[w] for w in vertices(adj[v])}
        alternatives = sorted(set(c) - {cur})
        rng.shuffle(alternatives)
        alternatives.sort(
            key=lambda a: (a in seen and a in seen2, a in seen), reverse=True
        )
        lists.append((cur, *alternatives[:2]))
    return adj, lists, c, moved


def check_star_orders():
    """Exercise the initial star move at every order, including both rounding residues."""
    rng = random.Random(733813)
    orders = []
    for n in range(12, 31):
        cap = (n + 2) // 3
        for attempt in range(100):
            state = planted(n, rng)
            if state is None:
                continue
            adj, lists, colors, moved = state
            if not (
                sum(colors[w] == 2 for w in vertices(adj[3])) >= 2
                and all(
                    sum(colors[w] == 2 for w in vertices(adj[v])) == 1 for v in (1, 2)
                )
            ):
                continue
            require(
                len(adj) == n
                and len(list(components(adj))) == 1
                and max(map(popcount, adj)) <= 3,
                "invalid planted graph",
            )
            require(
                colors.count(0) == cap + 1
                and colors.count(1) == cap
                and fits(adj, lists, colors)
                and fits(adj, lists, moved)
                and moved.count(0) == cap + 2
                and moved.count(1) == cap - 2,
                "invalid star at rounded cap",
            )
            require(
                all(1 in free_at(adj, lists, moved, v) for v in (1, 2)),
                "leaves cannot return",
            )
            require(
                exact_coloring(adj, lists, cap) is not None,
                "no capped coloring on planted graph",
            )
            orders.append(n)
            break
        else:
            raise AssertionError("no connected planted star at order " + str(n))
    return orders


# Structural examples, the density equality case, and both types of subdivisions.
def claw_host(base, counts):
    adj_edges = [
        e for v in range(len(base)) for e in combinations(range(3 * v, 3 * v + 3), 2)
    ]
    port = {
        (u, v): 3 * u + i
        for u, mask in enumerate(base)
        for i, v in enumerate(vertices(mask))
    }
    size = 3 * len(base)
    for (u, v), count in zip(edges_of(base), counts):
        t = port[u, v]
        for _ in range(count):
            a, b, x, y = range(size, size + 4)
            adj_edges.extend([(t, x), (a, b), (a, x), (a, y), (b, x), (b, y)])
            t = y
            size += 4
        adj_edges.append((t, port[v, u]))
    return graph(size, adj_edges)


def check_claw_hosts():
    rng = random.Random(8710)
    tested = 0
    for n in (4, 6, 8, 10):
        base = graph(
            n,
            [(i, (i + 1) % n) for i in range(n)]
            + [(i, i + n // 2) for i in range(n // 2)],
        )
        for chains in (1, 2):
            counts = [int(i % 3 == 0) * chains for i in range(len(edges_of(base)))]
            adj = claw_host(base, counts)
            require(
                all(
                    popcount(mask) == 3 and any(adj[x] & mask for x in vertices(mask))
                    for mask in adj
                ),
                "not a claw-free cubic graph",
            )
            for palette in (3, 4, 6):
                ls = [tuple(rng.sample(range(palette), 3)) for _ in adj]
                c = exact_coloring(adj, ls, (len(adj) + 2) // 3)
                require(
                    c is not None and fits(adj, ls, c, (len(adj) + 2) // 3),
                    "claw-free host",
                )
                tested += 1
    return {"diamond_chain_hosts": 8, "assignments": tested}


def forest_check(adj, blocks):
    owner = {v: i for i, b in enumerate(blocks) for v in b}
    require(
        len(owner) == len(adj)
        and len(blocks) == (len(adj) + 2) // 3
        and all(1 <= len(b) <= 3 for b in blocks),
        "invalid equitable blocks",
    )
    outside = graph(
        len(adj), [(v, w) for v, w in edges_of(adj) if owner[v] != owner[w]]
    )
    for part in components(outside):
        degrees = [popcount(outside[v]) for v in vertices(part)]
        require(
            max(degrees) <= 2 and sum(degrees) == 2 * (len(degrees) - 1),
            "cycle between blocks",
        )


def cycle_extension(r, with_chords, rng):
    size = 2 * r
    edges = [(v, (v + 1) % size) for v in range(size)]
    bound = [3 if v % 2 == 0 else 2 for v in range(size)]
    blocks = []
    if r % 3 == 0:
        interval = list(range(size))
    elif r % 3 == 1:
        blocks.append((size, 0, 1))
        edges.append((0, size))
        bound.append(2)
        interval = list(range(2, size))
    else:
        blocks.append((0, size, size + 1))
        edges += [(0, size), (size, size + 1)]
        bound.extend((2, 3))
        interval = list(range(1, size))
    blocks.extend(tuple(interval[j : j + 3]) for j in range(0, len(interval), 3))
    n = len(bound)
    original = graph(n, edges)
    if with_chords:
        spare = [v for v in range(n) if bound[v] == 3 and popcount(original[v]) < 3]
        rng.shuffle(spare)
        for a, b in zip(spare[::2], spare[1::2]):
            edges.append((a, b))
        original = graph(n, edges)
    outside = [bound[v] - popcount(original[v]) for v in range(n)]
    private = {b for a, b, c in blocks if bound[b] == 2}
    indices = [v for v in range(n) if v not in private]
    smaller = {v: i for i, v in enumerate(indices)}
    aug_edges = [p for p in edges_of(original) if private.isdisjoint(p)]
    aug_edges += [(a, c) for a, b, c in blocks]
    adj = graph(len(indices), [(smaller[v], smaller[w]) for v, w in aug_edges])
    require(
        all(popcount(adj[i]) + outside[v] <= 3 for i, v in enumerate(indices)),
        "degree list bound lost",
    )
    for palette in (3, 4, 6):
        ls = [tuple(rng.sample(range(palette), 3)) for v in range(n)]
        forbidden = [{rng.randrange(palette) for _ in range(d)} for d in outside]
        avail = [tuple(sorted(set(ls[v]) - forbidden[v])) for v in indices]
        require(
            all(len(row) >= popcount(adj[i]) for i, row in enumerate(avail)),
            "short list",
        )
        result = exact_coloring(adj, avail, len(adj))
        require(result is not None, "uncolourable cyclic block")
        c = {v: result[i] for i, v in enumerate(indices)}
        for a, b, d in blocks:
            if b in private:
                c[b] = next(t for t in ls[b] if t not in (c[a], c[d]))
        solution = [c[v] for v in range(n)]
        require(
            fits(original, ls, solution, n // 3)
            and all(c[v] not in forbidden[v] for v in range(n))
            and all(len({c[v] for v in p}) == 3 for p in blocks),
            "failed boundary lift",
        )


def cycle_representatives(cycles, owner, lower):
    def assign(i, taken):
        if i == len(cycles):
            return []
        for v in cycles[i]:
            j = owner[v]
            if j not in taken:
                tail = assign(i + 1, taken | {j})
                if tail is not None:
                    return [(j, lower[v])] + tail
        return None

    return assign(0, set())


def check_density():
    rng = random.Random(267011)
    for r in range(2, 24):
        for chords in (False, True):
            cycle_extension(r, chords, rng)
    cases = ((2, 2), (3, 3), (4,), (2, 4, 6), (5, 7), (2, 2, 3, 5, 8), (4, 5, 7, 10))
    for lens in cases:
        s = sum(lens)
        cycles, links, lower, start = [], [], {}, 0
        for length in lens:
            cycle = list(range(start, start + length))
            cycles.append(cycle)
            for i, u in enumerate(cycle):
                w = s + u
                lower[u] = w
                links += [(u, w), (w, cycle[(i + 1) % length])]
            start += length
        perm = list(range(s))
        rng.shuffle(perm)
        blocks = [list(pair) for pair in zip(perm[::2], perm[1::2])]
        adj = graph(2 * s, links + [tuple(b) for b in blocks])
        owner = {v: i for i, b in enumerate(blocks) for v in b}

        reps = cycle_representatives(cycles, owner, lower)
        require(reps is not None, "cycle to matching Hall assignment")
        for j, w in reps:
            blocks[j].append(w)
        blocks.extend([] for _ in range((2 * s + 2) // 3 - len(blocks)))
        free = iter(sorted(set(range(2 * s)) - {v for p in blocks for v in p}))
        for b in blocks:
            while len(b) < 3:
                w = next(free, None)
                if w is None:
                    break
                b.append(w)
        forest_check(adj, blocks)
        host = graph(
            2 * s, edges_of(adj) + [p for b in blocks for p in combinations(b, 2)]
        )
        for k in (3, 4, 6):
            ls = [tuple(rng.sample(range(k), 3)) for _ in adj]
            require(
                exact_coloring(host, ls, (2 * s + 2) // 3) is not None,
                "density endpoint witness",
            )
    return {
        "fixed_exterior_lifts": 22 * 2 * 3,
        "equality_graphs": len(cases),
        "equality_assignments": 3 * len(cases),
    }


def check_marked_biclique():
    triples = list(combinations(range(5), 3))
    adj = graph(5, product(range(2), range(2, 5)))
    checked = 0
    # Colour 0 is the marked name. All list multisets on each shore.
    for first in combinations_with_replacement(triples, 2):
        for second in combinations_with_replacement(triples, 3):
            lists = first + second
            ok = any(
                p.count(0) <= 1
                and max(Counter(p).values()) <= 2
                and set(p[:2]).isdisjoint(p[2:])
                for p in product(*lists)
            )
            require(ok and len(adj) == 5, "marked K(2,3)")
            checked += 1
    return checked


def check_perfect_matchings():
    """Subdivide just a specified perfect matching. Include a K4 component."""
    rng = random.Random(631929)
    tested = 0
    for n in (2, 4, 6, 8, 10, 12, 16):
        matching = [(v, v + n // 2) for v in range(n // 2)]
        rim = {(min(v, (v + 1) % n), max(v, (v + 1) % n)) for v in range(n)}
        direct = sorted(rim - set(matching))
        for sparse in (False, True):
            edges = direct[::2] if sparse else direct
            host = graph(n, edges + matching)
            size = 3 * n // 2
            pieces = [(u, v, n + i) for i, (u, v) in enumerate(matching)]
            result = graph(size, edges + [(w, z) for u, v, z in pieces for w in (u, v)])
            for palette in (3, 4, 7):
                rows = [tuple(rng.sample(range(palette), 3)) for _ in range(size)]
                if forbidden_component(host, 3) and n == 4:
                    colors = exact_coloring(result, rows, 2)
                else:
                    original = exact_coloring(host, rows[:n], n)
                    require(original is not None, "missing original list coloring")
                    colors = list(original)
                    for u, v, z in pieces:
                        colors.append(
                            next(a for a in rows[z] if a not in (colors[u], colors[v]))
                        )
                    require(
                        all(len({colors[v] for v in piece}) == 3 for piece in pieces),
                        "matching triple not rainbow",
                    )
                require(
                    colors is not None and fits(result, rows, colors, n // 2),
                    "matching lift",
                )
                tested += 1
    return {"matching_subdivisions": tested}


def path_factor(adj):
    choices = [[] for _ in adj]

    def walk(path):
        if len(path) >= 3 and path[0] < path[-1]:
            for v in path:
                choices[v].append(tuple(path))
        if len(path) < 5:
            for w in vertices(adj[path[-1]]):
                if w not in path:
                    walk(path + [w])

    for start in range(len(adj)):
        walk([start])

    def cover(left):
        if not left:
            return []
        v = min(left, key=lambda u: sum(left.issuperset(p) for p in choices[u]))
        for p in choices[v]:
            if left.issuperset(p):
                suffix = cover(left.difference(p))
                if suffix is not None:
                    return [p] + suffix
        return None

    return cover(set(range(len(adj))))


def subdivision_blocks(base):
    paths = path_factor(base)
    require(paths is not None, "missing regular path factor")
    edges = edges_of(base)
    n = len(base)
    middle = {e: n + i for i, e in enumerate(edges)}
    factor = {tuple(sorted((a, b))) for path in paths for a, b in zip(path, path[1:])}
    other = graph(n, set(edges) - factor)
    chosen = {}
    for mask in components(other):
        part = list(vertices(mask))
        ends = [v for v in part if popcount(other[v]) == 1]
        require(all(1 <= popcount(other[v]) <= 2 for v in part), "complement degree")
        start = ends[0] if ends else part[0]
        order = [start]
        while len(order) < len(part):
            order.append(next(v for v in vertices(other[order[-1]]) if v not in order))
        chosen.update(zip(order, order[1:]))
        chosen[order[-1]] = order[-2] if ends else order[0]
    groups = {}
    for v, w in chosen.items():
        z = middle[tuple(sorted((v, w)))]
        groups.setdefault(z, [z]).append(v)
    blocks = list(groups.values())
    size = n + len(edges)
    cap = (size + 2) // 3
    require(len(blocks) <= cap, "too many prescribed groups")
    blocks.extend([] for _ in range(cap - len(blocks)))
    singles = iter(sorted(set(range(size)) - {v for block in blocks for v in block}))
    for block in blocks:
        while len(block) < 3:
            v = next(singles, None)
            if v is None:
                break
            block.append(v)
    require(
        sorted(v for block in blocks for v in block) == list(range(size)), "partition"
    )
    where = {v: i for i, b in enumerate(blocks) for v in b}
    adj = graph(size, ((v, z) for e, z in middle.items() for v in e))
    forest = graph(size, [(v, w) for v, w in edges_of(adj) if where[v] != where[w]])
    for mask in components(forest):
        deg = [popcount(forest[v]) for v in vertices(mask)]
        require(max(deg) <= 2 and sum(deg) == 2 * (len(deg) - 1), "interblock cycle")
    complete = graph(
        size, edges_of(adj) + [p for b in blocks for p in combinations(b, 2)]
    )
    return adj, complete


def check_subdivisions():
    cases = []
    for length in range(4, 22, 2):
        cycle = [(v, (v + 1) % length) for v in range(length)]
        chords = [(v, v + length // 2) for v in range(length // 2)]
        cases.append(graph(length, cycle + chords))
    petersen = [(i, (i + 1) % 5) for i in range(5)] + [
        (5 + i, 5 + (i + 2) % 5) for i in range(5)
    ]
    cases.append(graph(10, petersen + [(i, 5 + i) for i in range(5)]))
    # A simple cubic graph without a perfect matching: three once-subdivided
    # K4's, their new vertices adjacent to one central vertex.
    edges = []
    for i in range(3):
        v = 1 + 5 * i
        edges.extend(
            (v + a, v + b) for a, b in combinations(range(4), 2) if (a, b) != (0, 1)
        )
        edges += [(v, v + 4), (v + 1, v + 4), (0, v + 4)]
    cases.append(graph(16, edges))
    rng = random.Random(4567)
    for base in cases:
        adj, larger = subdivision_blocks(base)
        for d in (3, 4, 6):
            lists = [tuple(rng.sample(range(d), 3)) for _ in adj]
            result = exact_coloring(larger, lists, (len(adj) + 2) // 3)
            require(
                result is not None and fits(adj, lists, result, (len(adj) + 2) // 3),
                "subdivision",
            )
    return {"fully_subdivided_cubic_hosts": len(cases), "assignments": 3 * len(cases)}


def check_regular_families():
    rng = random.Random(14327)
    cubic_hosts = []
    for order in (4, 6, 8, 10):
        cycle = [(i, (i + 1) % order) for i in range(order)]
        matching = [(i, i + order // 2) for i in range(order // 2)]
        cubic_hosts.append((graph(order, cycle + matching), [v for u, v in cycle]))
    petersen = [(i, (i + 1) % 5) for i in range(5)]
    petersen += [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
    petersen += [(i, i + 5) for i in range(5)]
    cubic_hosts.append(
        (graph(10, petersen), [(i + 1) % 5 for i in range(5)] + list(range(5)))
    )
    for base, selected in cubic_hosts:
        order = len(base)
        ports = {}
        for u, neighbors in enumerate(base):
            end_neighbors = sorted(set(vertices(neighbors)) - {selected[u]})
            ports[u, selected[u]] = 3 * u + 1
            for v, offset in zip(end_neighbors, (0, 2)):
                ports[u, v] = 3 * u + offset
        middle_end, end_end = [], []
        for u, neighbors in enumerate(base):
            for v in vertices(neighbors & ((1 << u) - 1)):
                p, q = ports[u, v], ports[v, u]
                if q % 3 == 1:
                    p, q = q, p
                (middle_end if p % 3 == 1 else end_end).append((p, q))
        require(len(middle_end) == order == 2 * len(end_end), "port matching")
        rng.shuffle(middle_end)
        joins = []
        for i, (p, q) in enumerate(end_end):
            joins.extend([(p, middle_end[2 * i][1]), (q, middle_end[2 * i + 1][1])])
        n = 3 * order
        internal = [(v, v + 1) for v in range(n) if v % 3 != 2]
        all_edges = internal + middle_end + end_end + joins
        host = graph(n, all_edges)
        forest = graph(n, [(v, w) for v, w in all_edges if v // 3 != w // 3])
        require(
            all(popcount(a) == 3 for a in host) and len(list(components(host))) == 1,
            "cubic host",
        )
        for part in components(forest):
            degrees = [popcount(forest[v]) for v in vertices(part)]
            require(
                max(degrees) <= 2 and sum(degrees) == 2 * (len(degrees) - 1),
                "inter-triple edges must form paths",
            )
        augmented = complete_blocks(host, [7 << (3 * i) for i in range(order)])
        for j in range(4):
            lists = [tuple(rng.sample(range(3 + j), 3)) for v in range(n)]
            require(
                exact_coloring(augmented, lists, order) is not None,
                "cubic triple lists",
            )
    quartic_hosts = 0
    for s in (4, 5, 6):
        stars = [[] for _ in range(2 * s)]
        for i in range(s):
            for j in range(4):
                e = 4 * i + j
                stars[i].append(e)
                stars[s + (i + j) % s].append(e)
        line_graph = graph(
            4 * s, (edge for star in stars for edge in combinations(star, 2))
        )
        for j in range(4):
            for star in stars:
                rng.shuffle(star)
            host = graph(
                4 * s,
                ((star[h], star[(h + 1) % 4]) for star in stars for h in range(4)),
            )
            require(
                all(popcount(a) == 4 for a in host)
                and len(list(components(host))) == 1,
                "quartic host",
            )
            require(
                all(
                    not (host[v] & host[w])
                    for v in range(4 * s)
                    for w in vertices(host[v])
                ),
                "quartic host must be triangle-free",
            )
            lists = [tuple(rng.sample(range(4 + j), 4)) for v in range(4 * s)]
            witness = exact_coloring(line_graph, lists, s)
            require(
                witness is not None and fits(host, lists, witness, s),
                "quartic edge lists",
            )
            quartic_hosts += 1
    return {"cubic_hosts": len(cubic_hosts), "quartic_cyclic_choices": quartic_hosts}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--geng", metavar="EXECUTABLE", help="regenerate the minimal exhaustive census"
    )
    parser.add_argument(
        "--extended",
        nargs=2,
        type=int,
        metavar=("K", "N"),
        help="run a longer context census with --geng (3 15, 3 18, 4 12, or 4 14)",
    )
    args = parser.parse_args()
    if args.extended:
        if not args.geng or tuple(args.extended) not in EXTENDED:
            parser.error("--extended requires --geng and one of the documented pairs")
        print(json.dumps(extended_case(args.geng, *args.extended), sort_keys=True))
        return
    labels, base = verify_archive()
    if args.geng:
        check_geng(args.geng, labels)
        print("Independently regenerated 123 and 4,830 isomorphism classes.")
    summary = {
        "base": base,
        "diagnostics": {
            "alternating_path_splitting": check_collective(),
            "near_full_transfer": check_bicyclic_switch(),
            "single_path_endpoints": alternating_checks(diagnostics_graphs()),
            "short_exchanges": example_moves(diagnostics_graphs()),
            "majority_path_rerooting": high_charge_reroots(),
            "additional_coefficient_examples": check_polynomials(),
            "fully_subdivided_cubic_hosts": check_subdivisions(),
            "planted_star_orders": check_star_orders(),
            "bicliques": bicliques(),
            "one_hole_domination": check_holes(),
            "boundary_coefficients": boundary_coefficient(),
            "diamond": check_diamonds(),
            "triangle": check_triangles(),
            "concentration": check_list_representatives(),
            "charge": star_and_budget_checks(),
            "clique_reserve_cuts": check_reserves(),
            "incident_path_families": check_incident_families(),
            "reserved_stars": check_joint_stars(),
            "buffered_transfers": check_buffered_transfers(),
            "claw_free": check_claw_hosts(),
            "density": check_density(),
            "marked_biclique": check_marked_biclique(),
            "perfect_matching": check_perfect_matchings(),
            "regular_families": check_regular_families(),
            "planted_stars": check_planted_stars(),
            "frozen_obstruction": {
                "order": 12,
                "three_vertex_subsets_exhausted": 220,
                "distance": 4,
            },
        },
    }
    target = DATA / "summary.json"
    contents = json.dumps(summary, indent=2, sort_keys=True) + "\n"
    if not target.exists() or target.read_text(encoding="utf-8") != contents:
        with tempfile.NamedTemporaryFile(
            "w", encoding="utf-8", dir=DATA, delete=False
        ) as stream:
            stream.write(contents)
        try:
            os.chmod(stream.name, 0o644)
            os.replace(stream.name, target)
        finally:
            if os.path.exists(stream.name):
                os.unlink(stream.name)
    print(
        "Verified 384 coefficients by both methods, five splits, and all diagnostics."
    )


if __name__ == "__main__":
    main()
