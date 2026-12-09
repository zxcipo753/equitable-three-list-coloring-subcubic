# Equitable three-list coloring of subcubic graphs

**Qian Peng and Peiwei Wu · December 9, 2026**  
Correspondence goes to Qian Peng at `qianpeng@student.unimelb.edu.au`. [Qian Peng's ORCID](https://orcid.org/0009-0009-2486-2485) · [Peiwei Wu's ORCID](https://orcid.org/0009-0008-3096-1669)

[Read the paper](paper/equitable_three_list_coloring.pdf) · [LaTeX source](paper/equitable_three_list_coloring.tex) · [Citation metadata](CITATION.cff)

Every finite simple graph of maximum degree at most three with no component isomorphic to $K_4$ or $K_{3,3}$ is equitably 3-choosable. From any three-element lists one can choose a proper coloring in which each color occurs at most $\lceil |V(G)|/3\rceil$ times. The lists may use arbitrarily many colors, and the graph may be disconnected. This proves the degree-three case of Conjecture 1.2 of Kostochka, Pelsmajer and West. [Original conjecture](https://doi.org/10.1002/jgt.10137)

The proof counts alternating paths in the original coloring, then combines several path switches with a recoloring on one or two stars. Independent proofs cover claw-free subcubic graphs without a $K_4$ component, subcubic graphs of maximum average degree at most $5/2$, and graphs obtained by subdividing a perfect matching of a subcubic graph once. At general list size $k$, the paper characterizes the bad assignments on $K_{k,k}$ and proves an alternating-path repair theorem and a matching criterion for recoloring a union of cliques.

## Reproduce the finite base

Run the following commands from the repository root. The default check uses Python 3.8 or later and its standard library.

```sh
OMP_NUM_THREADS=1 PYTHONHASHSEED=17 python3 verification/verify_equitable_three_list.py
```

The checker reads every graph, verifies admissibility and maximality, and checks each component split. For every coefficient it reconstructs the completed graph and compares the recorded integer against both Lagrange grid interpolation and direct multiplication. Each certificate applies to every assignment of three-element lists on its graph. A row with a split gives the vertex set of a proper component whose order is divisible by three. [Certificate archive](verification/certificates_base.json) · [Verifier](verification/verify_equitable_three_list.py) · [Deterministic results](verification/summary.json)

| Order | Edge range | Isomorphism classes | Maximal admissible | Component splits | Coefficient certificates |
|---:|---:|---:|---:|---:|---:|
| 9 | 12–13 | 123 | 29 | 1 | 28 |
| 12 | 16–18 | 4,830 | 360 | 4 | 356 |

To check that the archive covers every required isomorphism class, pass the executable name or location of nauty's `geng`. This invocation independently enumerates both rows, finds fresh coefficient witnesses, checks them by both methods, and matches the included graphs to the archive. The release was checked with nauty 2.8.9. [Nauty and Traces](https://pallini.di.uniroma1.it/)

```sh
OMP_NUM_THREADS=1 PYTHONHASHSEED=91 python3 verification/verify_equitable_three_list.py --geng geng
shasum -a 256 -c SHA256SUMS.txt
```

Both modes write the same summary. Its diagnostics include the signed endpoint count, shared flexible sites, simultaneous transfers, reductions with fixed exterior colors, structural families, planted stars at every order from 12 through 30, and the frozen 12-vertex coloring at distance four from the nearest capped coloring. The analytic proof of the all-orders theorem uses the finite base through order twelve. The diagnostics illustrate the recoloring arguments.

## Extended census

Four additional rows reproduce the checks through order 19 at three lists and order 14 at four lists. These longer runs report their own counts to standard output. The paper gives the rounding and nonregular reductions for the intermediate orders.

```sh
python3 verification/verify_equitable_three_list.py --geng geng --extended 3 15
python3 verification/verify_equitable_three_list.py --geng geng --extended 3 18
python3 verification/verify_equitable_three_list.py --geng geng --extended 4 12
python3 verification/verify_equitable_three_list.py --geng geng --extended 4 14
```

## Build the manuscript

The TeX source contains the bibliography and both TikZ figures. Build it with Tectonic.

```sh
SOURCE_DATE_EPOCH=1796774400 tectonic paper/equitable_three_list_coloring.tex
```

The manuscript, code and data are distributed under the [MIT License](LICENSE).
