# Size-Ramsey for bounded degree graphs via containers

A Lean 4 formalization of the main results of "Size-Ramsey for bounded-degree graphs via
containers" by Campos, Dahia, Marciano and Mota
([arXiv:2612.15401](https://arxiv.org/abs/2612.15401)): an upper bound for the multicolor
size-Ramsey numbers of graphs of bounded degree, Conlon's conjecture on the threshold for partition
universality of binomial random graphs, and its extension to graphs of bounded maximum 2-density.
It also proves the matching lower bound for Conlon's conjecture, which follows from the random
Ramsey theorem of Rödl and Ruciński, through the proof of its 0-statement by Nenadov and Steger.
Every proof is checked by Lean.

## Results

**Theorem 1** (`multicolour_sizeRamsey_bdd_deg_le`, and `multicolour_sizeRamseyNumber_bdd_deg_le`
for the size-Ramsey number `SimpleGraph.sizeRamseyNumber H t`). Let $\Delta \ge 3$ and $t \ge 2$. If $H$ is a
graph on $n$ vertices with maximum degree at most $\Delta$, then

$$\hat r_t(H) \le C \thinspace n^{2 - \frac{2(\Delta - 1)}{\Delta^2 + \Delta - 4}} (\log n)^3,$$

where the $t$-color size-Ramsey number $\hat r_t(H)$ is the least number of edges of a graph $G$
such that every coloring of the edges of $G$ with $t$ colors has a color class that contains a copy
of $H$, the constant is $C = C(\Delta, t) = A(2\Delta + 128, \Delta + t)$ for the Ackermann
function $A$, given by $A(0, n) = n + 1$, $A(m + 1, 0) = A(m, 1)$ and
$A(m + 1, n + 1) = A(m, A(m + 1, n))$, and $\log$ is the natural logarithm.

**Theorem 2** (`bin_random_graph_bdd_deg_partition_univ_thr_le`). Let $\Delta \ge 2$ and $t \ge 2$,
and let $n$ and $N$ be natural numbers. If $N \ge C n$ and $p \in [0, 1]$ satisfies
$p \ge C N^{-2/(\Delta + 2)}$, then with probability at least

$$1 - e^{-p n^2 / C}$$

the binomial random graph $G(N, p)$ is $t$-partition universal for the graphs on $n$ vertices with
maximum degree at most $\Delta$, where a graph is $t$-partition universal for a family of graphs if
every coloring of its edges with $t$ colors has a color class that contains a copy of every graph
of the family, and $C = C(\Delta, t)$ is as in Theorem 1.

**Theorem 3** (`bin_random_graph_m₂_dens_bdd_deg_partition_univ_thr_le`). Let $\Delta \ge 2$,
$t \ge 2$, $\theta \ge 1$ and $n \ge 3$, and let $C$ be as in Theorem 1. If $N \ge C n$ and
$p \in [0, 1]$ satisfies $p \ge C N^{-1/\theta} (\log N)^3$, then with probability at least

$$1 - e^{-p n^2 / C}$$

the binomial random graph $G(N, p)$ is $t$-partition universal for the graphs $H$ on $n$ vertices
with maximum degree at most $\Delta$ and $m_2(H) \le \theta$, where

$$m_2(H) = \max \left\lbrace \frac{e(H[S]) - 1}{\left\lvert S \right\rvert - 2} \mid S \subseteq V(H), \left\lvert S \right\rvert \ge 3 \right\rbrace$$

is the maximum 2-density of $H$.

**Theorem 4** (`le_bin_random_graph_bdd_deg_partition_univ_thr`). Let $\Delta \ge 2$, $t \ge 2$
and $n \ge \Delta + 1$, and let $c = c(\Delta) = 1 / A(64, \Delta)$. If $p \in [0, 1]$ satisfies
$p \le c N^{-2/(\Delta + 2)}$, then with probability at most

$$N^{-1/(\Delta + 2)} / c$$

the binomial random graph $G(N, p)$ is $t$-partition universal for the graphs on $n$ vertices with
maximum degree at most $\Delta$. This is the lower bound for Conlon's conjecture, so that
$N^{-2/(\Delta + 2)}$ is the threshold of Theorem 2. One of these graphs is a clique on
$\Delta + 1$ vertices, and the 0-statement of the random Ramsey theorem of Rödl and Ruciński says
that the edges of $G(N, p)$ then usually have a 2-coloring without a monochromatic clique on
$\Delta + 1$ vertices. The proof of the 0-statement follows Nenadov and Steger,
[A short proof of the random Ramsey theorem](https://doi.org/10.1017/S0963548314000832),
Combinatorics, Probability and Computing 25 (2016), for the clique on $\Delta + 1$ vertices.

[`Challenge.lean`](BddDegreeSizeRamseyViaContainersPalomar/Challenge.lean) states the four
theorems with `sorry`, under the names above followed by a prime, together with the definitions of
the constants $C$ and $c$ and of the maximum 2-density, copied from the library.
[`Solution.lean`](BddDegreeSizeRamseyViaContainersPalomar/Solution.lean) proves each of them by the
library theorem of the same name without the prime.

## Files

| File in `BddDegreeSizeRamseyViaContainers/` | Contents |
| --- | --- |
| `Basic.lean` | The constants $C$ and $c$, the constants of the proofs, and the bounds of the latter by $C$ |
| `Analysis/Log.lean` | Comparisons of logarithms, powers and binomial sums |
| `Computability/Ackermann.lean` | Bounds by the Ackermann function of sums, products, powers and iterates |
| `Probability/Binomial.lean` | Chernoff bounds for random subsets and the union bound for binomial random graphs |
| `SimpleGraph/` | Size-Ramsey numbers, maximum 2-density, decompositions into small regular components, unions of graphs without cliques, copy and clique hypergraphs, regular pairs and counting lemmas |
| `SimpleGraph/MonoClique/` | 2-colorings without monochromatic cliques: closed pairs, the reduction to graphs whose pairs are all closed, and colorings of sparse graphs |
| `RandomRamsey/` | The 0-statement of the random Ramsey theorem for cliques: building sequences, the process that grows them, the first moment bounds and the assembly |
| `Supersaturation/` | Supersaturation for families of graphs and for covers of small weight |
| `Container/BoundedDegree.lean` | Containers for the graphs without a copy of a graph of bounded degree |
| `Container/CliqueFree.lean` | Containers for the graphs without a clique |
| `BinomialRandomGraph/Universality.lean` | The proof of Theorem 2 |
| `BinomialRandomGraph/TwoDensity.lean` | The proof of Theorem 3 |
| `BinomialRandomGraph.lean` | Theorems 2, 3 and 4 |
| `SizeRamsey.lean` | Theorem 1, and the random clique graph built from a decomposition of the complete graph into cliques |

[`main.annotations.jsonl`](main.annotations.jsonl) links the
[paper](https://arxiv.org/abs/2612.15401) to the Lean that formalizes it, in the
[Literature Links](https://github.com/mathlib-initiative/literature-links) format: its statements,
the definitions in its text and the steps of its proofs. A statement is located by its LaTeX label,
a proof step by its lines in `main.tex` of the arXiv v1 source, and a definition by the bytes of its
defining clause or display there (pinned by the file's `sha256`). A proof step has kind
`proof_step` and the id of its statement followed by `.s01`, `.s02` and so on. Lean ends without
a version refer to this repository at the commit that holds the file.

[`scripts/paper-overlay/`](scripts/paper-overlay) turns these annotations into an annotated copy of
the paper, with the viewer of
[seifert-van-kampen-tauceti](https://github.com/mathlib-initiative/seifert-van-kampen-tauceti): the
arXiv PDF with a box on every statement, definition and proof step, each linked to its Lean code.
The [Annotated paper](.github/workflows/paper-overlay.yml) workflow builds and checks it, and
deploys it to GitHub Pages from `main` once the repository is public. To build it locally (Python
3.11 or later with `pymupdf`), run

```sh
python3 scripts/paper-overlay/build.py _site
python3 -m http.server 8123 --bind 127.0.0.1 -d _site
```

and open <http://127.0.0.1:8123/>. The build uses the arXiv PDF kept in the folder (`paper.pdf`,
CC BY 4.0, pinned by its `sha256` in `paper.json`) and `positions.json`, which records where every
annotation lands in it; it needs neither TeX nor the LaTeX source. A box covers exactly the source
an annotation selects: `locate.py` downloads the arXiv source, compiles it with tectonic with an
invisible marker at both ends of every annotated span, and records where each one lands. After
adding an annotation or changing where one points in the LaTeX source, run
`python3 scripts/paper-overlay/locate.py` (it needs tectonic and biber) and commit `positions.json`;
the build refuses an annotation whose LaTeX location `positions.json` was not made for.

The formalization uses the hypergraph container theorems of Campos and Cheng and of Campos and
Samotij from [HypergraphContainers](https://github.com/gdahia/HypergraphContainers), the graph
removal lemma from [HypergraphRemovalLemma](https://github.com/gdahia/HypergraphRemovalLemma),
the existence of decompositions of complete graphs into cliques from
[ExistenceOfSteinerSystems](https://github.com/gdahia/ExistenceOfSteinerSystems), and multicolor
Ramsey numbers from [TauCeti](https://github.com/TauCetiProject/TauCeti).

[formalization.yaml](formalization.yaml) records the sources, the differences from them, the scope,
and the use of AI coding agents.

## Verification

`Challenge.lean` imports only Mathlib, publicly: the modules
`Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling`,
`Mathlib.Combinatorics.SimpleGraph.Copy`, `Mathlib.Computability.Ackermann`,
`Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs` and `Mathlib.Tactic.TypeStar`, the
last for the `Type*` binder. It defines `SimpleGraph.m₂Density` as in
`BddDegreeSizeRamseyViaContainers.SimpleGraph.TwoDensity` and the
constants `C Δ t = ack (2 * Δ + 128) (Δ + t)` and `c Δ = 1 / ack 64 Δ` as in
`BddDegreeSizeRamseyViaContainers.Basic`, so that their elaborated terms agree. It states
Theorems 1 to 4 with `sorry`.
`comparator.json` names these four theorems, `BddDegreeSizeRamseyViaContainersPalomar.Challenge`
and `BddDegreeSizeRamseyViaContainersPalomar.Solution` as the modules to compare, no definitions,
and `propext`, `Quot.sound` and `Classical.choice` as the permitted axioms. The two modules sit in
`BddDegreeSizeRamseyViaContainersPalomar/` rather than at the root, so that they do not clash with
the `Challenge` and `Solution` modules of other Palomar submissions.

## Build

The Lean and Mathlib versions are pinned in `lean-toolchain`, `lakefile.toml` and
`lake-manifest.json`.

```sh
lake exe cache get
lake build
```

The default build includes the library and the solution. `lake build Challenge` builds the
statements, with the expected `sorry` warnings.

CI also runs `scripts/check-lean-sources.py`, `scripts/validate-formalization.rb` and
`scripts/verify-comparator.sh`. The last one needs Linux with `bwrap`.
