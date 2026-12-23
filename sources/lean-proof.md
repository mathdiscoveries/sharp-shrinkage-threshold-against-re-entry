# The proof as it is checked in Lean

Lean follows `proof.md` with a few changes of form. This file lists the changes, then names the theorem that carries each
step. All names are in the namespace `ShrinkageThresholdReentryUnderPositionL`.

## What is done differently

1. **No rescaling in the safety half.** Sections 1 and 2 of `proof.md` use `S = theta I + R` in rescaled time and treat
   `delta = 1` separately. Lean keeps `S = delta I + (1-delta) R` and writes the condition as `(1-delta) Theta <= delta`
   (`threshold_le_iff`). This covers `delta = 1` in the same argument. The rescaling (`isOptB_rescaled`) is used only
   for the witnesses.
2. **One problem with separate limits.** The full and the reduced problem are both instances of a problem with a limit
   `b j` for each asset (`IsOptB`). The reduced problem has limit `0` for asset `i` (`redCap`).
3. **Quadratic forms instead of vectors.** `proof.md` writes `R_ab = z_a·z_b` and works with `Z = sum_a w0_a z_a`. Lean
   uses `y^2 = w0' R w0` for `|Z|^2` and `(R w0)_a` for `z_a·Z`. The bound `|z_a·Z| <= |Z|` is `corr_abs_le`.
4. **Continuity of the entry gap.** `proof.md` compares one-sided limits at the end of a piece. Lean bounds the change of
   `min_P g` by the largest change of a gradient, once every asset held at `t0` is still held at `t` (`minHeld_sub_le`).
   The portfolio is continuous because `delta |v(t) - v(t')|^2 <= (t - t') mu'(v(t) - v(t'))` (`isOptB_stability`,
   `continuous_isOptB`).
5. **From pieces to the whole half-line.** Lean compares the entry gap at two times with the same capped and the same
   zero assets, through the extrapolation `w0` of the two portfolios to time `0` (`gap_difference`). A continuous
   function that is nonincreasing between any two times with the same pattern, with finitely many patterns, is
   nonincreasing (`antitoneOn_of_pieces`).
6. **Step 1 without the variable k.** From `y^2 <= (1-rho) y + rho pbar` Lean gets `rho (y - pbar) <= y - y^2` and
   `y - pbar <= 2y`, and bounds `y - pbar` from these two (`step_one`).
7. **Witnesses without a formula for the entry gap.** Lean writes down the optimal portfolio of the reduced problem at
   each time and compares the gradient of asset 1 with that of one held asset (`vanishesOnlyAt_of_reduced`). At `t = T`
   no held asset has a smaller gradient, and at every other time one has. For W1 the portfolio before `T` is
   `max(X(t), (1 - fc)/m)` on `U`. This also covers `(n-1)c = 1`, so that case is not separate.
8. **W1 is a correlation matrix.** Lean writes `R = u u' + kappa (f diag(1_F) - 1_F 1_F')` with `u = 1` on `{1} ∪ U`,
   `u = k` on `F`, `kappa = (1-k^2)/(f-1)` for `f > 1` and `kappa = 0` for `f = 1`, and uses the Cauchy-Schwarz
   inequality on `F` (`oneCorr_apply`, `oneCorr_isCorr`). This is the Gram matrix of the vectors in `proof.md`.
9. **W2 is a correlation matrix.** The quadratic form is `(x_1 + a x_2 + (1-2a^2) x_3)^2 + (1-a^2)(x_2 - 2a x_3)^2`, which
   is the Gram form of the three plane vectors in `proof.md` (`twoCorr_isCorr`).

## Where each step is proved

| Step of `proof.md` | Theorem | File |
|---|---|---|
| S is positive definite, existence and uniqueness | `shrunk_posDef`, `existsUnique_isOpt`, `existsUnique_reduced` | `Existence` |
| Rescaled time | `shrunk_eq_smul`, `isOptB_rescaled`, `lt_threshold` | `Rescaling` |
| Elementary facts on m, r, f and the case f = 1, r > 1/3 | `parameter_ranges`, `residual_le_of_numOther`, `case_c_forces` | `Parameters` |
| Theta > 0 and its cases | `theta_cases` | `Parameters` |
| The KKT condition | `isOptB_iff_exchange` | `Exchange` |
| Lemma 1 | `weight_eq_zero_iff` | `EntryGap` |
| Pieces are intervals and v is affine on them | `piece_affine`, with uniqueness from `isOptB_unique` | `EntryGap`, `Existence` |
| Continuity of v | `continuous_isOptB` | `Existence` |
| Lemma 2 | `continuousOn_entryGap` | `EntryGap` |
| Slope formulas (1) and (2) | `gap_difference`, `entryGap_le_of_samePattern` | `Safety` |
| Inequality (3), averaging over F | `IsPiece.average`, `corr_abs_le` | `Slopes` |
| Step 1, with Chebyshev's inequality | `IsPiece.chebyshev`, `step_one` | `Slopes` |
| Step 2 | `step_two`, `IsPiece.bound` | `Slopes` |
| x G(x) and G are nonincreasing | `mul_stepBound_antitone`, `stepBound_antitone` | `Slopes` |
| u <= m | `capped_le` | `Slopes` |
| Step 3, inequality (4) and the cases | `step_three_general`, `theta_eq_stepBound`, `step_three` | `Slopes` |
| Proposition 3 | `IsPiece.slope_nonneg` | `Slopes` |
| Conclusion of Section 2, with delta = 1 | `entryGap_antitoneOn`, `one_way_exit` | `Safety` |
| Section 3 | `affine_pos_set`, `exceptional_heldTimes` | `Exception` |
| 4.1: R is a correlation matrix | `oneCorr_isCorr` | `WitnessOne` |
| 4.1: eta = (r/f)(Theta - theta) | `oneGain_eq` | `WitnessOne` |
| 4.1: gradients, the reduced problem, the conclusion | `grad_one`, `isOptB_one`, `witness_one` | `WitnessOne` |
| 4.2: a, Theta = 2a^2, R is a correlation matrix | `twoCos_spec`, `theta_two`, `twoCorr_isCorr` | `WitnessTwo` |
| 4.2: main range | `grad_two`, `isOptB_two`, `vanishes_two` | `WitnessTwo` |
| 4.2: remaining range | `shrunk_shrunk`, `shrunk_isCorr`, `witness_two` | `WitnessTwo` |
| Part 1 | `not_safe_below`, `safe_iff` | `Main` |
| Part 2 | `safe_exceptional` | `Main` |
| Section 5, part 3 | `theta_large`, `large_limits`, `least_safe_shrinkage` | `Main` |
| Parts 1, 2 and 3 together | `reentry_shrinkage_threshold` | `Main` |
| The two numerical instances | `four_asset_instance`, `three_asset_instance` | `Instances` |

`Identity` has a short direct proof that `delta = 1` is safe for every `n` and every `c > 0`. The tests use it, and so
does `large_limits`.
