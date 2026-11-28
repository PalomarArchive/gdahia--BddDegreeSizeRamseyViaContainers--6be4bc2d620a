# Size-Ramsey numbers and partition universality for graphs of bounded degree

Lean 4 statements of an upper bound for the multicolor size-Ramsey numbers of graphs of bounded
degree, and of Conjecture 2.9 on the partition universality of sparse random graphs. The proofs
are not written yet: the library theorems end in `sorry`.

The $r$-color size-Ramsey number $\hat r_r(H)$ of a graph $H$ is the least number of edges of a
graph $G$ such that every coloring of the edges of $G$ with $r$ colors has a color class that
contains a copy of $H$. In Lean, a coloring is a `SimpleGraph.EdgeLabeling G (Fin r)`, its color
classes are the graphs `χ.labelGraph i`, and a copy of $H$ in $G$ is `H ⊑ G`. The binomial
random graph $G_{N,p}$ is `SimpleGraph.binomialRandom (Fin N) p`, written `G(Fin N, p)`.

## Results

Each result has its own constants, defined outside the statements and depending only on $\Delta$
and $r$. Their values are not given yet: their definitions are a `sorry`.

**Size-Ramsey numbers**
(`exists_ncard_edgeSet_le_forall_edgeLabeling_exists_isContained`). Let $\Delta \ge 2$ and
$r \ge 2$ be integers, and let $C_1 = C_1(\Delta, r)$ (`C₁ Δ r`). Every graph $H$ on $n$ vertices
with maximum degree at most $\Delta$ satisfies

$$\hat r_r(H) \le C_1 n^{2 - \frac{2(\Delta - 1)}{\Delta^2 + \Delta - 4}} (\log n)^3.$$

**Conjecture 2.9**
(`one_sub_exp_le_binomialRandom_real_forall_edgeLabeling_exists_forall_isContained`). Let
$\Delta \ge 2$ and $r \ge 2$ be integers, and let $C_2 = C_2(\Delta, r)$ (`C₂ Δ r`),
$c = c(\Delta, r)$ (`c Δ r`) and $n_0 = n_0(\Delta, r)$ (`n₀ Δ r`). For every $n \ge n_0$, with
$N = \lceil C_2 n \rceil$ and $p \ge C_2 N^{-2/(\Delta + 2)}$, with probability at least
$1 - e^{-c p n^2}$ every coloring of the edges of $G_{N,p}$ with $r$ colors has a color class that
contains every graph on $n$ vertices with maximum degree at most $\Delta$.

This replaces the conjecture's "asymptotically almost surely" by an explicit bound on the
probability.
[formalization.yaml](formalization.yaml) lists how the Lean statements read the informal ones.

[Challenge.lean](BoundedDegreeSizeRamseyAndUniversalityPalomar/Challenge.lean) contains both
statements, under the library names with a prime and with `sorry` placeholders.
[Solution.lean](BoundedDegreeSizeRamseyAndUniversalityPalomar/Solution.lean) derives them from the
library theorems without the prime.

## Files

| Files in `BoundedDegreeSizeRamseyAndUniversality/` | Contents |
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

`Challenge.lean` imports only the Mathlib modules `Mathlib.Analysis.SpecialFunctions.Pow.Real`,
`Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling`,
`Mathlib.Combinatorics.SimpleGraph.Copy` and
`Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs`, and defines only the constants `C₁`,
`C₂`, `c` and `n₀`.
[comparator.json](comparator.json) names its two theorems,
`BoundedDegreeSizeRamseyAndUniversalityPalomar.Challenge` and
`BoundedDegreeSizeRamseyAndUniversalityPalomar.Solution` as the modules to compare, and `propext`,
`Classical.choice` and `Quot.sound` as the permitted axioms. The two modules sit in
`BoundedDegreeSizeRamseyAndUniversalityPalomar/` rather than at the root, so that they do not clash
with the `Challenge` and `Solution` modules of other projects.

CI also runs `scripts/check-lean-sources.py`, `scripts/validate-formalization.rb` and
`scripts/verify-comparator.sh`. The last one needs Linux with `bwrap`.
