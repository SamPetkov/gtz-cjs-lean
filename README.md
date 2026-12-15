# Selecting a well-conditioned square submatrix

**Samuil Petkov** · École normale supérieure, Université PSL

Let $U$ be a real $n \times 3$ matrix with orthonormal columns and $n \ge 4$. One can choose three rows so the resulting square matrix $B$ is invertible and

$$
\lVert B^{-1} \rVert_2 \le \sqrt{\frac{9+\sqrt{41}}{12}}\,\sqrt{n}.
$$

The same bound holds when $U$ has $n-3$ columns and we select $n-3$ rows. [Two short Lean examples](lean/CheckStatements.lean) state these conclusions in coordinates and bound the squared norm of the inverse applied to every vector.

<!-- mathematical-illustration -->
## Which three measurements would you keep out of six?

Suppose six readings together preserve the length of every three-dimensional signal. Keep the wrong three and a unit signal can shrink to about 0.141. In the example below, swapping the last reading raises the shortest possible output to 0.600. When we recover the signal, the reciprocal of this minimum tells us how much measurement error can grow in the worst case.

What can we guarantee for **every** real matrix with $n\ge 4$ rows and three orthonormal columns? The Lean proof reduces the choice to at most six weighted rows, picks one, then uses Sun’s rank-two result for the remaining pair. The resulting bound on error amplification is about $1.133\sqrt n$. The GTZ conjecture asks for $\sqrt n$.

![A unit input rotates while two choices of three rows map it to a thin ellipse and a rounder one.](docs/intuition/motion.gif)

This slice of a six-row example contains both worst directions, so the two inscribed circles show the true minimum lengths for these selections. [Reproduce the animation](docs/intuition/make_motion.py)
<!-- /mathematical-illustration -->

## How to find the rows

1. A [Carathéodory reduction](lean/GtzCjs/Caratheodory.lean) represents the weighted frame with at most $r(r+1)/2$ rows at rank $r$.
2. A tangent-line estimate selects a row for a [Schur-complement step](lean/GtzCjs/SchurCjs.lean). This reduces the dimension, with [rank two](lean/GtzCjs/RankTwo.lean) as the base case.
3. [Duality](lean/GtzCjs/Duality.lean) transfers the selection estimate to complementary ranks.

The companion to *Constructive Square-Root Upper Bounds for the Real Goreinov–Tyrtyshnikov–Zamarashkin Conjecture at Ranks Three through Six* includes the weighted induction through rank six. The smaller coefficient $1.132672$ uses a separate analytic argument with [rational witnesses](anc/verify_gtz_cjs.py). It lies outside this Lean development. The proposed sharp coefficient 1 remains open. Exploratory floating-point runs in the archive do not certify bounds.

## Reproduce the checks

Install Git, [Elan](https://github.com/leanprover/elan) and Python 3.10 or later. Run these commands from the repository root. The Python check uses the standard library. The first Lake run downloads dependencies.

~~~sh
python -B -O anc/verify_gtz_cjs.py
cd lean
lake exe cache get
lake build GtzCjs
lake env lean -DwarningAsError=true CheckStatements.lean
~~~

The [manifest](lean/lake-manifest.json) pins Lean **4.33.1** with [Mathlib at 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). Compare the [source hashes and 9 axiom reports](checks/lean-4.33.1.txt) and [arithmetic output](checks/arithmetic.txt). All 9 probes report only `propext`, `Classical.choice` and `Quot.sound`. The [historical package](repro_bundle/) preserves the Lean 4.32.0 sources, pin checks and version changes. Use the extracted `lean/` directory above for the current replay.

## Errata and deviations

[The coverage record](docs/ERRATA-AND-DEVIATIONS.md) lists two differences in formulation or scope and zero reported source errors.

## Citation and reuse

Cite Samuil Petkov, the manuscript named above and the commit used for a reproduction. This is a standalone snapshot of an AI-assisted project. Lean and Mathlib retain their own licenses. No separate license is granted here for the original materials.
