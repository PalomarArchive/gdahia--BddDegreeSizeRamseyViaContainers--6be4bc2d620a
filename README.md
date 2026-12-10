# Size-Ramsey for bounded degree graphs via containers

A Lean 4 formalization of the main results of "Size-Ramsey for bounded-degree graphs via
containers" by Campos, Dahia, Marciano and Mota
([arXiv:2612.15401](https://arxiv.org/abs/2612.15401)): an upper bound for the multicolor
size-Ramsey numbers of graphs of bounded degree, Conlon's conjecture on the threshold for partition
universality of binomial random graphs, and its extension to graphs of bounded maximum 2-density. Every proof is checked by Lean.

## Results

**Theorem 1** (`multicolour_sizeRamsey_bdd_deg_le`). Let $\Delta \ge 3$ and $t \ge 2$. If $H$ is a
graph on $n$ vertices with maximum degree at most $\Delta$, then

$$\hat r_t(H) \le C_1 \thinspace n^{2 - \frac{2(\Delta - 1)}{\Delta^2 + \Delta - 4}} (\log n)^3,$$

where the $t$-color size-Ramsey number $\hat r_t(H)$ is the least number of edges of a graph $G$
such that every coloring of the edges of $G$ with $t$ colors has a color class that contains a copy
of $H$, the constant $C_1 = C_1(\Delta, t)$ is an explicit definition, and $\log$ is the natural
logarithm.

**Theorem 2** (`bin_random_graph_bdd_deg_partition_univ_thr_le`). Let $\Delta \ge 2$ and $t \ge 2$,
and let $n$ and $N$ be natural numbers. If $N \ge C_2 n$ and $p \in [0, 1]$ satisfies
$p \ge C_2 N^{-2/(\Delta + 2)}$, then with probability at least

$$1 - e^{-c p n^2}$$

the binomial random graph $G(N, p)$ is $t$-partition universal for the graphs on $n$ vertices with
maximum degree at most $\Delta$, where a graph is $t$-partition universal for a family of graphs if
every coloring of its edges with $t$ colors has a color class that contains a copy of every graph
of the family, and the constants $C_2 = C_2(\Delta, t)$ and $c = c(\Delta, t)$ are explicit
definitions.

**Theorem 3** (`bin_random_graph_m₂_dens_bdd_deg_partition_univ_thr_le`). Let $\Delta \ge 2$,
$t \ge 2$, $\theta \ge 1$ and $n \ge 3$, and let $C_2$ and $c$ be as in Theorem 2. If
$N \ge C_2 n$ and $p \in [0, 1]$ satisfies $p \ge C_2 N^{-1/\theta} (\log N)^3$, then with
probability at least

$$1 - e^{-c p n^2}$$

the binomial random graph $G(N, p)$ is $t$-partition universal for the graphs $H$ on $n$ vertices
with maximum degree at most $\Delta$ and $m_2(H) \le \theta$, where

$$m_2(H) = \max \left\lbrace \frac{e(H[S]) - 1}{\left\lvert S \right\rvert - 2} \mid S \subseteq V(H), \left\lvert S \right\rvert \ge 3 \right\rbrace$$

is the maximum 2-density of $H$.

[`Challenge.lean`](BddDegreeSizeRamseyViaContainersPalomar/Challenge.lean) states the three
theorems with `sorry`, under the names above followed by a prime, together with the definitions of
the constants $C_1$, $C_2$ and $c$ and of the maximum 2-density, copied from the library.
[`Solution.lean`](BddDegreeSizeRamseyViaContainersPalomar/Solution.lean) proves each of them by the
library theorem of the same name without the prime.

## Files

| File in `BddDegreeSizeRamseyViaContainers/` | Contents |
| --- | --- |
| `Basic.lean` | The constants $C_1$, $C_2$ and $c$ and the constants of the proofs from which they are built |
| `Analysis/Log.lean` | Comparisons of logarithms, powers and binomial sums |
| `Probability/Binomial.lean` | Chernoff bounds for random subsets and the union bound for binomial random graphs |
| `SimpleGraph/` | Maximum 2-density, decompositions into small regular components, unions of graphs without cliques, copy and clique hypergraphs, regular pairs and counting lemmas |
| `Supersaturation/` | Supersaturation for families of graphs and for covers of small weight |
| `Container/BoundedDegree.lean` | Containers for the graphs without a copy of a graph of bounded degree |
| `Container/CliqueFree.lean` | Containers for the graphs without a clique |
| `BinomialRandomGraph/Universality.lean` | The proof of Theorem 2 |
| `BinomialRandomGraph/TwoDensity.lean` | The proof of Theorem 3 |
| `BinomialRandomGraph.lean` | Theorems 2 and 3 |
| `SizeRamsey.lean` | Theorem 1, and the random clique graph built from a decomposition of the complete graph into cliques |

[`main.annotations.jsonl`](main.annotations.jsonl) links the statements of the
[paper](https://arxiv.org/abs/2612.15401) to the Lean declarations that formalize them.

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
`Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling`, `Mathlib.Combinatorics.SimpleGraph.Copy`,
`Mathlib.Combinatorics.SimpleGraph.Regularity.Bound`, `Mathlib.Computability.Ackermann`,
`Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs` and `Mathlib.Tactic.TypeStar`, the
last for the `Type*` binder. It defines `SimpleGraph.m₂Density` as in
`BddDegreeSizeRamseyViaContainers.SimpleGraph.TwoDensity`, and the constants `C₁`, `C₂` and `c`
together with the constants they are built from as in `BddDegreeSizeRamseyViaContainers.Basic`, in
the same order, so that their elaborated terms agree. It states Theorems 1 to 3 with `sorry`.
`comparator.json` names these three theorems, `BddDegreeSizeRamseyViaContainersPalomar.Challenge`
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
