# Errata and deviations

The reference is the accompanying manuscript of 14 December 2026 named in the [README](../README.md). The [statement checks](../lean/CheckStatements.lean) apply the two exported Lean bounds to the coordinate formulations in its introduction.

**0 source errata recorded · 2 documented differences.** This comparison concerns the statements above. We count a defect only when the text can be shown to assert a false statement.

1. **Norm convention.** The two introductory inverse-norm bounds appear as pointwise quadratic inequalities in `gtz_unweighted_three` and `gtz_unweighted_corank_three`. Orthonormality is a Gram matrix equality.

2. **Scope.** The sharper analysis in Section 5 and the exploratory calculations in Section 7 are outside the formalized CJS argument.
