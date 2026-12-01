# Size-Ramsey numbers and partition universality for graphs of bounded degree

Lean 4 statements of an upper bound for the multicolor size-Ramsey numbers of graphs of bounded
degree, and of Conlon's conjecture on the threshold for partition universality of binomial random
graphs.

The $t$-color size-Ramsey number $\hat r_t(H)$ of a graph $H$ is the least number of edges of a
graph $G$ such that every coloring of the edges of $G$ with $t$ colors has a color class that
contains a copy of $H$. In Lean, a coloring is a `SimpleGraph.EdgeLabeling G (Fin t)`, its color
classes are the graphs `χ.labelGraph i`, and a copy of $H$ in $G$ is `H ⊑ G`. The binomial
random graph $G_{N,p}$ is `SimpleGraph.binomialRandom (Fin N) p`, written `G(Fin N, p)`.

## Results

Each result has its own constants, defined outside the statements and depending only on $\Delta$
and $t$. Their values are not given yet: their definitions are a `sorry`.

**Upper bound for size-Ramsey numbers for bounded degree graphs**
(`multicolour_sizeRamsey_bdd_deg_le`). Let $\Delta, t \in \mathbb{N}$, and let
$C_1 = C_1(\Delta, t)$ (`C₁ Δ r`). Every graph $H$ on $n$ vertices with maximum degree at most
$\Delta$ satisfies

$$\hat r_t(H) \le C_1 n^{2 - \frac{2(\Delta - 1)}{\Delta^2 + \Delta - 4}} (\log n)^3.$$

**Conlon's conjecture: the threshold for partition universality of the binomial random graph**
(`bin_random_graph_bdd_deg_partition_univ_thr_le`). Let $\Delta, t \in \mathbb{N}$, and let
$C_2 = C_2(\Delta, t)$ (`C₂ Δ t`). For every $n \in \mathbb{N}$, if $N \ge C_2 n$ and
$p \ge C_2 N^{-2/(\Delta + 2)}$, then with high probability every coloring of the edges of
$G(N, p)$ with $t$ colors has a color class that contains every graph on $n$ vertices with
maximum degree at most $\Delta$.

**Extended Roedl–Rucinski**
(`bin_random_graph_m₂_dens_bdd_deg_partition_univ_thr_le`). Let $\Delta, t \in \mathbb{N}$,
and let $C_2 = C_2(\Delta, t)$ (`C₂ Δ t`). For every $n \ge 3$ and $\theta \ge 1$, if
$N \ge C_2 n$ and $p \ge C_2 N^{-1/\theta} (\log N)^3$, then with high probability every
coloring of the edges of $G(N, p)$ with $t$ colors has a color class that contains every graph
$H$ on $n$ vertices with maximum degree at most $\Delta$ and $m_2(H) \le \theta$.

[Challenge.lean](BddDegreeSizeRamseyViaContainersPalomarPalomar/Challenge.lean) contains both
statements, under the library names with a prime and with `sorry` placeholders.
[Solution.lean](BddDegreeSizeRamseyViaContainersPalomarPalomar/Solution.lean) derives them from the
library theorems without the prime.

## Files

| Files in `BddDegreeSizeRamseyViaContainersPalomar/` | Contents |
| --- | --- |
| `SizeRamsey.lean` | The constant `C₁` and the upper bound on the size-Ramsey numbers |
| `BinomialRandomGraph.lean` | The constants `C₂`, `c` and `n₀`, and Conjecture 2.9 |

## Build

The Lean and Mathlib versions are pinned in `lean-toolchain`, `lakefile.toml` and
`lake-manifest.json`.

```sh
lake exe cache get
lake build
```

The default build includes the library and the solution. `lake build Challenge` builds the
challenge, and its `sorry` warnings are expected.

## Verification

CI also runs `scripts/check-lean-sources.py`, `scripts/validate-formalization.rb` and
`scripts/verify-comparator.sh`. The last one needs Linux with `bwrap`.
