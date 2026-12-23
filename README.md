# The sharp amount of correlation shrinkage that prevents re-entry under a common position limit (Lean 4)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

There are `n ≥ 3` assets of equal volatility with correlation matrix `R` and expected returns `μ`. At risk
tolerance `t > 0` the portfolio `w(t)` maximizes `t μᵀw - (1/2) wᵀSw` over the weights with sum `1` and
`0 ≤ w_j ≤ c`. The position limit satisfies `1/(n-1) ≤ c < 1`, and `S = δ I + (1 - δ) R` with `0 < δ ≤ 1`.

An asset re-enters if its weight is positive, then zero, then positive again at some `0 < t₁ < t₂ < t₃`. The
shrinkage `δ` is safe for `(n, c)` if no asset re-enters for any correlation matrix `R` and any `μ`.

Put `m = ⌈1/c⌉ - 1`, `r = 1 - mc` and `f = n - 1 - m`. Then `Θ` is

- `f(2/r - 4)` if `r ≤ 1/4`, or if `f = 1` and `r ≤ 1/3`;
- `f/(4r²)` if `f ≥ 2` and `r > 1/4`;
- `(1 - r)²/(2r²)` if `f = 1` and `r > 1/3`.

**Theorem.** Let `n ≥ 3`, `1/(n-1) ≤ c < 1` and `0 < δ ≤ 1`. If `(n, c) ≠ (3, 1/2)`, then `δ` is safe if and only if
`δ ≥ Θ/(1 + Θ)`. If `(n, c) = (3, 1/2)`, then `δ` is safe. If `c ≥ 3/4`, then `δ` is safe if and only if `δ = 1` or
`δ/(1 - δ) ≥ (n-2)(4c-2)/(1-c)`.

Limits of the result: the threshold is a worst case over all correlation matrices and all returns, so a particular
matrix may need less shrinkage. Unequal volatilities, unequal limits and other shrinkage targets are not covered. One
isolated zero between two positive weights counts as re-entry.

## Scope and Verified Claims

All **12 of 12** compared theorems are proved under the hypotheses stated below. They are declared in
`Challenge.lean`, exported in `Solution.lean` and listed in `comparator.json`. There is no `sorry`
outside `Challenge.lean`, no `native_decide` and no external proof assumption. The proved theorems use only the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

| # | Theorem in `ShrinkageThresholdReentryUnderPositionL` | Statement |
|---|---|---|
| 1 | `existsUnique_isOpt` | For n >= 3, real c >= 1/(n-1), 0 < delta <= 1, a correlation matrix R, any mu in R^n and any real t, the matrix S = delta I + (1-delta) R is positive definite and exactly one w maximizes t mu'w - (1/2) w'Sw over the w with sum 1 and 0 <= w_j <= c. |
| 2 | `parameter_ranges` | For n >= 3 and 1/(n-1) <= c < 1, the numbers m = ceil(1/c) - 1, r = 1 - mc and f = n - 1 - m satisfy m >= 1, 0 < r <= c, r <= 1/2 and f >= 1. |
| 3 | `theta_cases` | For n >= 3 and 1/(n-1) <= c < 1, Theta > 0. At least one of the cases (a) r <= 1/4, or f = 1 and r <= 1/3; (b) f >= 2 and r > 1/4; (c) f = 1 and r > 1/3 holds. Theta is f(2/r - 4) in (a), f/(4r^2) in (b) and (1-r)^2/(2r^2) in (c). Case (c) forces n = 3 and 1/2 <= c < 2/3. |
| 4 | `reentry_shrinkage_threshold` | For n >= 3 and 1/(n-1) <= c < 1 and 0 < delta <= 1: if (n, c) is not (3, 1/2), delta is safe if and only if delta >= Theta/(1+Theta); if (n, c) = (3, 1/2), delta is safe; if c >= 3/4, delta is safe if and only if delta = 1 or delta/(1-delta) >= (n-2)(4c-2)/(1-c). |
| 5 | `large_limits` | For n >= 3 and 3/4 <= c < 1, Theta = (n-2)(4c-2)/(1-c), delta = 1 is safe, and for 0 < delta < 1, delta is safe if and only if delta/(1-delta) >= (n-2)(4c-2)/(1-c). |
| 6 | `least_safe_shrinkage` | For n >= 3: if 1/(n-1) <= c < 1 and (n, c) is not (3, 1/2), Theta/(1+Theta) is the least safe delta in (0, 1]. For fixed n the infimum of the safe delta in (0, 1] tends to 1 as c tends to 1 from below. |
| 7 | `one_way_exit` | For n >= 3 and 1/(n-1) <= c < 1, (n, c) not (3, 1/2), Theta/(1+Theta) <= delta <= 1, a correlation matrix R, any mu and any asset i: if the optimal weight of asset i is 0 at some t0 > 0, it is 0 at every t >= t0. |
| 8 | `exceptional_heldTimes` | For (n, c) = (3, 1/2), 0 < delta <= 1, a correlation matrix R, any mu and any asset i, the set of t > 0 at which the optimal weight of asset i is positive is empty, or (0, b) with b > 0, or (a, infinity) with a >= 0. |
| 9 | `witness_one` | For n >= 3 and 1/(n-1) <= c < 1, not both f = 1 and r > 1/3, and 0 < delta < Theta/(1+Theta), the explicit matrix W1 is a correlation matrix. With the explicit returns for theta = delta/(1-delta), the optimal weight of the first asset is 0 at an explicit t* > 0 and positive at every other t > 0. |
| 10 | `witness_two` | For n = 3, 1/2 < c < 2/3, a = c/(2(1-c)), 0 < delta < Theta/(1+Theta) and theta = delta/(1-delta): 1/2 < a < 1, Theta = 2a^2 and 2a(1-a) < 2a^2. If theta > 2a(1-a), the explicit matrix W2 is a correlation matrix, and with the explicit returns for theta the optimal weight of the first asset is 0 at an explicit t* > 0 and positive at every other t > 0. If theta <= 2a(1-a), then for every theta' with 2a(1-a) < theta' < 2a^2 and b = (theta'-theta)/(1+theta') the same holds for the correlation matrix bI + (1-b)W2, with the returns and t* computed from theta'. |
| 11 | `four_asset_instance` | For n = 4 and c = 1/2: m = 1, r = 1/2, f = 2, Theta = 2 and the threshold is 2/3. For delta = 1/2, an explicit correlation matrix and mu = (1/3, 1, 0, 0), the optimal portfolios at t = 1/4, 3/8 and 1/2 are given exactly, and delta = 1/2 is not safe. |
| 12 | `three_asset_instance` | For n = 3 and c = 3/4 the threshold is 4/5. For delta = 3/4, an explicit correlation matrix and mu = (0, 12, -1), the optimal portfolios at t = 1/40, 1/20 and 3/40 are given exactly, and delta = 3/4 is not safe. |

## Layout

- `Challenge.lean`, `Solution.lean`, `comparator.json`: specification with placeholders, proof export and comparator
  configuration.
- `ShrinkageThresholdReentryUnderPositionL/Defs.lean`: the definitions, repeated verbatim in `Challenge.lean`.
- `ShrinkageThresholdReentryUnderPositionL/Exchange.lean`: the first-order optimality condition, with a separate limit for each asset.
- `ShrinkageThresholdReentryUnderPositionL/Existence.lean`: existence, uniqueness and continuity of the optimal portfolio.
- `ShrinkageThresholdReentryUnderPositionL/Parameters.lean`: the numbers m, r, f and the cases of Theta.
- `ShrinkageThresholdReentryUnderPositionL/EntryGap.lean`: the entry gap of one asset, its sign, its continuity and its pieces.
- `ShrinkageThresholdReentryUnderPositionL/Slopes.lean`: the bound on the slope of the entry gap.
- `ShrinkageThresholdReentryUnderPositionL/Safety.lean`: one-way exit at and above the threshold.
- `ShrinkageThresholdReentryUnderPositionL/Exception.lean`: the pair (3, 1/2).
- `ShrinkageThresholdReentryUnderPositionL/Rescaling.lean`: rescaled time and the criterion used for both witnesses.
- `ShrinkageThresholdReentryUnderPositionL/WitnessOne.lean`: the witness W1.
- `ShrinkageThresholdReentryUnderPositionL/WitnessTwo.lean`: the witness W2.
- `ShrinkageThresholdReentryUnderPositionL/Identity.lean`: full shrinkage, delta = 1.
- `ShrinkageThresholdReentryUnderPositionL/Instances.lean`: the two numerical instances.
- `ShrinkageThresholdReentryUnderPositionL/Main.lean`: the main theorem, the range 3/4 <= c < 1 and the least safe shrinkage.
- `ShrinkageThresholdReentryUnderPositionL/Sanity.lean`: a passing and a failing test for each definition in `Challenge.lean`,
  and witnesses for the hypotheses of the compared theorems.
- `ShrinkageThresholdReentryUnderPositionL/Verify.lean`: `#print axioms` for the listed declarations.

## Prior Work

- Alberto González-Sanz, Marcel Nutz, Andrés Riveros Valdevenito, *[Monotonicity in Quadratically Regularized Linear Programs](https://arxiv.org/abs/2408.07871)*. For one fixed polytope, characterizes when the solution path never leaves a face it has reached. This gives a sufficient test for one fixed covariance matrix, and much of the sufficiency half of the present theorem follows from it. It has no uniform bound over all correlation matrices, no constants that depend on the position limit and no exceptional pair.
- Trevor Hastie, Jonathan Taylor, Robert Tibshirani, Guenther Walther, *[Forward stagewise regression and the monotone lasso](https://arxiv.org/abs/0705.0269)*. Tests when every lasso path has monotone coefficients, through diagonal dominance of signed inverse Gram matrices. It has neither the budget constraint nor the common upper limit.
- Thomas Schmelzer, Trevor Hastie, *[The Critical Line Algorithm and the Constrained LASSO: One Curve, Two Literatures](https://arxiv.org/abs/2609.25704)*. Shows that a mean-variance program with a gross-exposure constraint and the constrained lasso trace the same piecewise linear curve.
- Thomas Schmelzer, *[cvxcla: an operator-based critical line algorithm for the exact mean-variance frontier](https://arxiv.org/abs/2612.22982)*. Computes a single mean-variance frontier exactly by the critical line algorithm.
- Thomas Schmelzer, *[cvxcla](https://doi.org/10.5281/zenodo.22209208)*. Software that computes the entire efficient frontier of one portfolio problem as a finite list of turning points. Only its description was read.
- Petter Tøndel, Tor Arne Johansen, Alberto Bemporad, *[Further Results on Multiparametric Quadratic Programming](https://doi.org/10.1109/CDC.2003.1273111)*. Concerns the computation of parametric quadratic programs and the handling of degeneracy.

- Thomas Schmelzer, [The Efficient Frontier from a LASSO Solver](https://arxiv.org/abs/2609.37108). Section 8 reports assets leaving and returning on a long-only frontier.
- Johannes Wiesel, Xingyu Xu, [Support monotonicity for quadratically regularized optimal transport](https://arxiv.org/abs/2611.30214). Interior support inclusion for smooth transport problems.
- Jong-Shi Pang, Ikuyo Kaneko, Wayne P. Hallman, [On the solution of some (parametric) linear complementarity problems with applications to portfolio selection, structural engineering and actuarial graduation](https://doi.org/10.1007/BF01582119). The report formulates the capped frontier with individual limits. The journal abstract compares algorithms.
- Richard W. Cottle, [Monotone solutions of the parametric linear complementarity problem](https://doi.org/10.1007/BF01584990). Asks when all solution coordinates are nondecreasing for every direction and nonnegative starting vector.
- Nimrod Megiddo, [On monotonicity in parametric linear complementarity problems](https://doi.org/10.1007/BF01593769). Studies continuous selections and gives a criterion for all directions at a fixed regular pair.

The cited passages concern individual paths, fixed matrices or monotone coordinates. Here the threshold is uniform over correlation matrices.

## Verification

```sh
lake build ShrinkageThresholdReentryUnderPositionL Solution
lake env lean ShrinkageThresholdReentryUnderPositionL/Verify.lean
```

Companion archive page: https://mathdiscoveries.org/results/sharp-shrinkage-threshold-against-re-entry

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
