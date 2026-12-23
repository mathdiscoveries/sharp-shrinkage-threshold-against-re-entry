/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ShrinkageThresholdReentryUnderPositionL.Main
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests of the definitions and witnesses for the hypotheses

Every definition in `Challenge.lean` has a test that holds and one that fails. Every theorem of
`Challenge.lean` that has hypotheses has a witness that satisfies all of them.
-/

@[expose] public section

namespace ShrinkageThresholdReentryUnderPositionL.Sanity

open Matrix ShrinkageThresholdReentryUnderPositionL

/-! ## Portfolios -/

/-- Perfect positive and negative correlations are allowed. -/
theorem isCorr_holds : IsCorr !![1, 1, -1; 1, 1, -1; -1, -1, 1] :=
  isCorr_three

/-- The diagonal must be `1`. -/
theorem isCorr_fails_diagonal : ¬ IsCorr !![2, 0; 0, 1] := by
  intro h
  have := h.2 0
  norm_num at this

/-- The matrix must be positive semidefinite. -/
theorem isCorr_fails_posSemidef : ¬ IsCorr !![1, 2; 2, 1] := by
  intro h
  have := h.1.dotProduct_mulVec_nonneg ![1, -1]
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this

/-- The matrix must be symmetric. -/
theorem isCorr_fails_symmetry : ¬ IsCorr !![1, 1 / 2; 0, 1] := by
  intro h
  have := (isSymm_of_posSemidef h.1).apply 0 1
  norm_num at this

/-- Shrinkage by `3/4` divides every correlation by four and keeps the unit diagonal. -/
theorem shrunk_holds :
    Shrunk (3 / 4) !![1, 1, -1; 1, 1, -1; -1, -1, 1] =
      !![1, 1 / 4, -1 / 4; 1 / 4, 1, -1 / 4; -1 / 4, -1 / 4, 1] :=
  shrunk_three

/-- Partial shrinkage does not give the identity matrix. -/
theorem shrunk_fails : Shrunk (3 / 4) !![1, 1, -1; 1, 1, -1; -1, -1, 1] ≠ 1 := by
  rw [shrunk_three]
  intro h
  have := congrFun (congrFun h 0) 1
  norm_num at this

/-- A portfolio may touch both bounds, `0` and the position limit. -/
theorem feas_holds : Feas (3 / 4) ![0, 3 / 4, 1 / 4] := by
  refine ⟨by norm_num [Fin.sum_univ_three], fun j => ?_⟩
  fin_cases j <;> norm_num

/-- A weight above the position limit is not allowed. -/
theorem feas_fails_limit : ¬ Feas (3 / 4) ![0, 1, 0] := by
  intro h
  have := (h.2 1).2
  norm_num at this

/-- The budget must be spent exactly. -/
theorem feas_fails_budget : ¬ Feas (3 / 4) ![0, 1 / 2, 1 / 4] := by
  intro h
  have := h.1
  norm_num [Fin.sum_univ_three] at this

/-- Short positions are not allowed. -/
theorem feas_fails_short : ¬ Feas (3 / 4) ![-1 / 4, 3 / 4, 1 / 2] := by
  intro h
  have := (h.2 0).1
  norm_num at this

/-- Here `t μᵀw = 4` and `(1/2) wᵀSw = 3/8`. -/
theorem obj_holds : obj !![1, 1 / 2; 1 / 2, 1] ![1, 3] 2 ![1 / 2, 1 / 2] = 29 / 8 := by
  norm_num [obj, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The risk term is not dropped. -/
theorem obj_fails : obj !![1, 1 / 2; 1 / 2, 1] ![1, 3] 2 ![1 / 2, 1 / 2] ≠ 4 := by
  rw [obj_holds]
  norm_num

/-- The vertex `(0, 3/4, 1/4)` is optimal at `t = 1/20` in the three-asset instance. -/
theorem isOpt_holds :
    IsOpt (3 / 4) !![1, 1 / 4, -1 / 4; 1 / 4, 1, -1 / 4; -1 / 4, -1 / 4, 1]
      ![0, 12, -1] (1 / 20) ![0, 3 / 4, 1 / 4] :=
  three_asset_instance.2.2.2.2.1

/-- The same vertex is feasible but not optimal at `t = 1/40`. -/
theorem isOpt_fails :
    ¬ IsOpt (3 / 4) !![1, 1 / 4, -1 / 4; 1 / 4, 1, -1 / 4; -1 / 4, -1 / 4, 1]
      ![0, 12, -1] (1 / 40) ![0, 3 / 4, 1 / 4] := by
  intro h
  have := h.2 _ three_asset_instance.2.2.2.1.1
  norm_num [obj, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this

/-- Full shrinkage is safe for three assets with limit `3/4`. -/
theorem safe_holds : Safe 3 (3 / 4) 1 :=
  safe_one 3 (by norm_num)

/-- Shrinkage `3/4` is not safe for three assets with limit `3/4`. -/
theorem safe_fails : ¬ Safe 3 (3 / 4) (3 / 4) :=
  three_asset_instance.2.2.2.2.2.2

/-- Three uncorrelated assets with limit `3/4` and `μ = (0, 10, 1)`. The vertex `(0, 3/4, 1/4)` is
optimal at every `t ≥ 1`. -/
theorem isOpt_uncorrelated {t : ℝ} (ht : 1 ≤ t) :
    IsOpt (3 / 4) (1 : Matrix (Fin 3) (Fin 3) ℝ) ![0, 10, 1] t ![0, 3 / 4, 1 / 4] := by
  refine isOpt_of_multiplier Matrix.PosSemidef.one feas_holds (t - 1 / 4) (fun j => ?_) fun j => ?_
  · fin_cases j <;> simp [grad]
    linarith
  · fin_cases j <;> simp [grad]
    linarith

/-- In the three-asset instance asset `0` is held at `t = 1/40`. -/
theorem heldTimes_holds :
    1 / 40 ∈ heldTimes (3 / 4) !![1, 1 / 4, -1 / 4; 1 / 4, 1, -1 / 4; -1 / 4, -1 / 4, 1]
      ![0, 12, -1] 0 :=
  ⟨by norm_num, _, three_asset_instance.2.2.2.1, by norm_num⟩

/-- With uncorrelated assets and `μ = (0, 10, 1)` asset `0` is not held at `t = 2`. -/
theorem heldTimes_fails :
    ¬ (2 ∈ heldTimes (3 / 4) (1 : Matrix (Fin 3) (Fin 3) ℝ) ![0, 10, 1] 0) := by
  rintro ⟨-, w, hw, hpos⟩
  exact hpos.ne' (one_way_exit_identity (by norm_num) one_pos one_le_two
    (isOpt_uncorrelated le_rfl) hw (by simp))

/-- In the four-asset instance the weight of asset `0` is zero at `t = 3/8` and positive at every
other `t > 0`. -/
theorem vanishesOnlyAt_holds :
    VanishesOnlyAt (1 / 2) (Shrunk (1 / 2) !![1, 1, 0, 0; 1, 1, 0, 0; 0, 0, 1, -1; 0, 0, -1, 1])
      ![1 / 3, 1, 0, 0] 0 (3 / 8) := by
  refine ⟨by norm_num, ⟨_, four_asset_instance.2.2.2.1, by simp⟩, fun t ht hne => ?_⟩
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨![1 / 8 - t / 3, 1 / 8 + t, 3 / 8 - t / 3, 3 / 8 - t / 3],
      isOpt_four (-(3 / 8 - t / 3) / 2) (by ring) ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        ⟨fun _ => by linarith, fun _ => by linarith⟩ ⟨fun _ => by linarith, fun _ => by linarith⟩
        ⟨fun _ => by linarith, fun _ => by linarith⟩ ⟨fun _ => by linarith, fun _ => by linarith⟩,
      ?_⟩
    simp only [Matrix.cons_val]
    linarith
  rcases le_total t (9 / 4) with h' | h'
  · refine ⟨![4 * t / 15 - 1 / 10, 1 / 2, 3 / 10 - 2 * t / 15, 3 / 10 - 2 * t / 15],
      isOpt_four (-(3 / 10 - 2 * t / 15) / 2) (by ring) ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        ⟨fun _ => by linarith, fun _ => by linarith⟩ ⟨fun _ => by linarith, fun _ => by linarith⟩
        ⟨fun _ => by linarith, fun _ => by linarith⟩ ⟨fun _ => by linarith, fun _ => by linarith⟩,
      ?_⟩
    simp only [Matrix.cons_val]
    linarith
  · refine ⟨![1 / 2, 1 / 2, 0, 0],
      isOpt_four 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        ⟨fun _ => by linarith, fun h => absurd h (lt_irrefl _)⟩
        ⟨fun _ => by linarith, fun h => absurd h (lt_irrefl _)⟩
        ⟨fun _ => by norm_num, fun _ => by norm_num⟩ ⟨fun _ => by norm_num, fun _ => by norm_num⟩,
      ?_⟩
    simp

/-- With uncorrelated assets no weight vanishes at a single risk tolerance only. -/
theorem vanishesOnlyAt_fails (i : Fin 3) (s : ℝ) :
    ¬ VanishesOnlyAt (3 / 4) (1 : Matrix (Fin 3) (Fin 3) ℝ) ![0, 10, 1] i s := by
  rintro ⟨hs, ⟨w₀, hw₀, hi⟩, h⟩
  obtain ⟨w, hw, hpos⟩ := h (s + 1) (by linarith) (by linarith)
  exact hpos.ne' (one_way_exit_identity (by norm_num) hs (by linarith) hw₀ hw hi)

/-! ## The threshold -/

/-- `⌈1 / (2/5)⌉ - 1 = ⌈5/2⌉ - 1 = 2`. -/
theorem numCapped_holds : numCapped (2 / 5) = 2 := by
  norm_num [numCapped]

/-- When `1/c` is an integer, `m` is `1/c - 1` and not `1/c`. -/
theorem numCapped_fails : numCapped (1 / 2) ≠ 2 := by
  rw [numCapped_half]
  norm_num

theorem residual_holds : residual (2 / 5) = 1 / 5 := by
  norm_num [residual, numCapped_holds]

/-- When `1/c` is an integer, `r` is `c` and not `0`. -/
theorem residual_fails : residual (1 / 2) ≠ 0 := by
  rw [residual_half]
  norm_num

theorem numOther_holds : numOther 4 (1 / 2) = 2 :=
  numOther_four_half

/-- The first asset is not counted in `f`. -/
theorem numOther_fails : numOther 4 (1 / 2) ≠ 3 := by
  rw [numOther_four_half]
  norm_num

theorem numCapped_seven_tenths : numCapped (7 / 10) = 1 := by
  norm_num [numCapped]

theorem numCapped_three_fifths : numCapped (3 / 5) = 1 := by
  norm_num [numCapped]

/-- Case (a) with `r ≤ 1/4`. -/
theorem theta_holds_case_a : Theta 3 (3 / 4) = 4 :=
  theta_three_three_quarters

/-- Case (a) with `f = 1` and `1/4 < r ≤ 1/3`. -/
theorem theta_holds_case_a' : Theta 3 (7 / 10) = 8 / 3 := by
  norm_num [Theta, residual, numOther, numCapped_seven_tenths]

/-- Case (b). -/
theorem theta_holds_case_b : Theta 4 (1 / 2) = 2 :=
  theta_four_half

/-- Case (c). -/
theorem theta_holds_case_c : Theta 3 (3 / 5) = 9 / 8 := by
  norm_num [Theta, residual, numOther, numCapped_three_fifths]

/-- In case (c) the value is not that of formula (a), which would be `1`. -/
theorem theta_fails : Theta 3 (3 / 5) ≠ 1 := by
  rw [theta_holds_case_c]
  norm_num

theorem odds_holds : odds (3 / 4) = 3 := by
  norm_num [odds]

theorem odds_fails : odds (1 / 2) ≠ 1 / 2 := by
  norm_num [odds]

/-! ## The witness W1 -/

theorem oneCos_holds : oneCos 4 (1 / 2) = 0 := by
  norm_num [oneCos, numOther_four_half, residual_half]

/-- For `f = 1` the value is `-1`, not `(2r - 1) / (2r)`, which is `-2/3` here. -/
theorem oneCos_fails : oneCos 3 (7 / 10) ≠ -2 / 3 := by
  norm_num [oneCos, numOther, numCapped_seven_tenths]

/-- For `n = 4` and `c = 1/2` the matrix of W1 is that of the four-asset instance. -/
theorem oneCorr_holds :
    oneCorr 4 (1 / 2) = !![1, 1, 0, 0; 1, 1, 0, 0; 0, 0, 1, -1; 0, 0, -1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [oneCorr, numCapped_half, numOther_four_half, oneCos_holds]

theorem oneCorr_fails : oneCorr 4 (1 / 2) ≠ 1 := by
  rw [oneCorr_holds]
  intro h
  have := congrFun (congrFun h 0) 1
  norm_num at this

theorem oneGain_holds : oneGain 4 (1 / 2) 1 = 1 / 4 := by
  norm_num [oneGain, residual_half, numOther_four_half, oneCos_holds]

/-- `η` vanishes at `θ = Θ = 2` and not below. -/
theorem oneGain_fails : oneGain 4 (1 / 2) 1 ≠ 0 := by
  rw [oneGain_holds]
  norm_num

theorem oneReturns_holds : oneReturns 4 (1 / 2) 1 = ![1 / 3, 1, 0, 0] := by
  ext j
  fin_cases j <;> norm_num [oneReturns, oneGain_holds, numCapped_half]

theorem oneReturns_fails : oneReturns 4 (1 / 2) 1 ≠ ![1, 1, 0, 0] := by
  rw [oneReturns_holds]
  intro h
  have := congrFun h 0
  norm_num at this

theorem oneTime_holds : oneTime 4 (1 / 2) 1 = 3 / 8 := by
  norm_num [oneTime, oneGain_holds]

theorem oneTime_fails : oneTime 4 (1 / 2) 1 ≠ 3 / 4 := by
  rw [oneTime_holds]
  norm_num

/-- The conclusion of `witness_one` for `n = 4`, `c = 1/2` and `δ = 1/2`. -/
theorem witness_one_four_half :
    IsCorr (oneCorr 4 (1 / 2)) ∧
      VanishesOnlyAt (1 / 2) (Shrunk (1 / 2) (oneCorr 4 (1 / 2)))
        (oneReturns 4 (1 / 2) (odds (1 / 2))) 0 (oneTime 4 (1 / 2) (odds (1 / 2))) := by
  have h : odds (1 / 2) = 1 := by norm_num [odds]
  rw [h, oneCorr_holds, oneReturns_holds, oneTime_holds]
  exact ⟨isCorr_four, vanishesOnlyAt_holds⟩

/-! ## The witness W2 -/

theorem twoCos_holds : twoCos (3 / 5) = 3 / 4 := by
  norm_num [twoCos]

theorem twoCos_fails : twoCos (3 / 5) ≠ 3 / 2 := by
  rw [twoCos_holds]
  norm_num

theorem twoCorr_holds :
    twoCorr (3 / 5) = !![1, 3 / 4, -1 / 8; 3 / 4, 1, -3 / 4; -1 / 8, -3 / 4, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [twoCorr, twoCos_holds]

theorem twoCorr_fails : twoCorr (3 / 5) ≠ 1 := by
  rw [twoCorr_holds]
  intro h
  have := congrFun (congrFun h 0) 1
  norm_num at this

theorem twoGain_holds : twoGain (3 / 5) 1 = 1 / 20 := by
  norm_num [twoGain, twoCos_holds]

/-- `η` vanishes at `θ = Θ = 9/8` and not below. -/
theorem twoGain_fails : twoGain (3 / 5) 1 ≠ 0 := by
  rw [twoGain_holds]
  norm_num

theorem twoScale_holds : twoScale (3 / 5) 1 = 11 / 20 := by
  norm_num [twoScale, twoCos_holds]

theorem twoScale_fails : twoScale (3 / 5) 1 ≠ 0 := by
  rw [twoScale_holds]
  norm_num

theorem twoReturns_holds : twoReturns (3 / 5) 1 = ![1 / 11, 1, 0] := by
  rw [twoReturns, twoGain_holds, twoScale_holds]
  norm_num

theorem twoReturns_fails : twoReturns (3 / 5) 1 ≠ ![1, 1, 0] := by
  rw [twoReturns_holds]
  intro h
  have := congrFun h 0
  norm_num at this

theorem twoTime_holds : twoTime (3 / 5) 1 = 11 / 40 := by
  norm_num [twoTime, twoScale_holds]

theorem twoTime_fails : twoTime (3 / 5) 1 ≠ 11 / 20 := by
  rw [twoTime_holds]
  norm_num

/-! ## Witnesses for the hypotheses -/

theorem existsUnique_isOpt_nonvacuous :
    ∃ (n : ℕ), ∃ _ : 3 ≤ n, ∃ (c : ℝ), ∃ _ : 1 / ((n : ℝ) - 1) ≤ c, ∃ (δ : ℝ), ∃ _ : 0 < δ,
      ∃ _ : δ ≤ 1, ∃ (R : Matrix (Fin n) (Fin n) ℝ), ∃ _ : IsCorr R, ∃ (_ : Fin n → ℝ),
      ∃ (_ : ℝ), True :=
  ⟨3, le_rfl, 3 / 4, by norm_num, 3 / 4, by norm_num, by norm_num, _, isCorr_three,
    ![0, 12, -1], 1, trivial⟩

/-- The limit is the lower endpoint `1 / (n - 1) = 1/2`. -/
theorem parameter_ranges_nonvacuous :
    ∃ (n : ℕ), ∃ _ : 3 ≤ n, ∃ (c : ℝ), ∃ _ : 1 / ((n : ℝ) - 1) ≤ c, ∃ _ : c < 1, True :=
  ⟨3, le_rfl, 1 / 2, by norm_num, by norm_num, trivial⟩

theorem theta_cases_nonvacuous :
    ∃ (n : ℕ), ∃ _ : 3 ≤ n, ∃ (c : ℝ), ∃ _ : 1 / ((n : ℝ) - 1) ≤ c, ∃ _ : c < 1, True :=
  ⟨3, le_rfl, 3 / 5, by norm_num, by norm_num, trivial⟩

theorem reentry_shrinkage_threshold_nonvacuous :
    ∃ (n : ℕ), ∃ _ : 3 ≤ n, ∃ (c : ℝ), ∃ _ : 1 / ((n : ℝ) - 1) ≤ c, ∃ _ : c < 1, ∃ (δ : ℝ),
      ∃ _ : 0 < δ, ∃ _ : δ ≤ 1, True :=
  ⟨4, by norm_num, 1 / 2, by norm_num, by norm_num, 1 / 2, by norm_num, by norm_num, trivial⟩

/-- The hypotheses of the theorem, `(n, c) ≠ (3, 1/2)` and `c ≥ 3/4` hold together. -/
theorem reentry_shrinkage_threshold_large_nonvacuous :
    ∃ (n : ℕ), ∃ _ : 3 ≤ n, ∃ (c : ℝ), ∃ _ : 1 / ((n : ℝ) - 1) ≤ c, ∃ _ : c < 1, ∃ (δ : ℝ),
      ∃ _ : 0 < δ, ∃ _ : δ ≤ 1, ∃ _ : ¬ (n = 3 ∧ c = 1 / 2), ∃ _ : 3 / 4 ≤ c, True :=
  ⟨3, le_rfl, 3 / 4, by norm_num, by norm_num, 1 / 2, by norm_num, by norm_num, by norm_num,
    le_rfl, trivial⟩

theorem large_limits_nonvacuous :
    ∃ (n : ℕ), ∃ _ : 3 ≤ n, ∃ (c : ℝ), ∃ _ : 3 / 4 ≤ c, ∃ _ : c < 1, True :=
  ⟨3, le_rfl, 3 / 4, le_rfl, by norm_num, trivial⟩

theorem least_safe_shrinkage_nonvacuous : ∃ (n : ℕ), ∃ _ : 3 ≤ n, True :=
  ⟨3, le_rfl, trivial⟩

/-- For the correlation matrix `R` of `isCorr_three`, full shrinkage `δ = 1` gives `S = I`. With
limit `3/4` and `μ = (0, 10, 1)`, asset `0` has weight zero at `t₀ = 1` and at `t = 2`. -/
theorem one_way_exit_nonvacuous :
    ∃ (n : ℕ), ∃ _ : 3 ≤ n, ∃ (c : ℝ), ∃ _ : 1 / ((n : ℝ) - 1) ≤ c, ∃ _ : c < 1,
      ∃ _ : ¬ (n = 3 ∧ c = 1 / 2), ∃ (δ : ℝ), ∃ _ : Theta n c / (1 + Theta n c) ≤ δ,
      ∃ _ : δ ≤ 1, ∃ (R : Matrix (Fin n) (Fin n) ℝ), ∃ _ : IsCorr R, ∃ (μ : Fin n → ℝ),
      ∃ (i : Fin n), ∃ (t₀ : ℝ), ∃ (t : ℝ), ∃ _ : 0 < t₀, ∃ _ : t₀ ≤ t, ∃ (w₀ : Fin n → ℝ),
      ∃ (w : Fin n → ℝ), ∃ _ : IsOpt c (Shrunk δ R) μ t₀ w₀, ∃ _ : IsOpt c (Shrunk δ R) μ t w,
      ∃ _ : w₀ i = 0, True := by
  refine ⟨3, le_rfl, 3 / 4, by norm_num, by norm_num, by norm_num, 1, ?_, le_rfl, _,
    isCorr_three, ![0, 10, 1], 0, 1, 2, one_pos, one_le_two, ![0, 3 / 4, 1 / 4],
    ![0, 3 / 4, 1 / 4], ?_, ?_, by simp, trivial⟩
  · rw [theta_three_three_quarters]
    norm_num
  · rw [shrunk_one]
    exact isOpt_uncorrelated le_rfl
  · rw [shrunk_one]
    exact isOpt_uncorrelated one_le_two

theorem exceptional_heldTimes_nonvacuous :
    ∃ (δ : ℝ), ∃ _ : 0 < δ, ∃ _ : δ ≤ 1, ∃ (R : Matrix (Fin 3) (Fin 3) ℝ), ∃ _ : IsCorr R,
      ∃ (_ : Fin 3 → ℝ), ∃ (_ : Fin 3), True :=
  ⟨1 / 2, by norm_num, by norm_num, _, isCorr_three, ![0, 10, 1], 0, trivial⟩

theorem witness_one_nonvacuous :
    ∃ (n : ℕ), ∃ _ : 3 ≤ n, ∃ (c : ℝ), ∃ _ : 1 / ((n : ℝ) - 1) ≤ c, ∃ _ : c < 1,
      ∃ _ : ¬ (numOther n c = 1 ∧ 1 / 3 < residual c), ∃ (δ : ℝ), ∃ _ : 0 < δ,
      ∃ _ : δ < Theta n c / (1 + Theta n c), True := by
  refine ⟨4, by norm_num, 1 / 2, by norm_num, by norm_num, ?_, 1 / 2, by norm_num, ?_, trivial⟩
  · rw [numOther_four_half]
    norm_num
  · rw [theta_four_half]
    norm_num

/-- Here `θ = 1` lies in the main range `3/8 < θ < 9/8`. -/
theorem witness_two_nonvacuous :
    ∃ (c : ℝ), ∃ _ : 1 / 2 < c, ∃ _ : c < 2 / 3, ∃ (δ : ℝ), ∃ _ : 0 < δ,
      ∃ _ : δ < Theta 3 c / (1 + Theta 3 c), True := by
  refine ⟨3 / 5, by norm_num, by norm_num, 1 / 2, by norm_num, ?_, trivial⟩
  rw [theta_holds_case_c]
  norm_num

/-- Here `θ = 1/3` lies in the remaining range `0 < θ ≤ 3/8`, and `θ' = 1`. -/
theorem witness_two_remaining_nonvacuous :
    ∃ (c : ℝ), ∃ _ : 1 / 2 < c, ∃ _ : c < 2 / 3, ∃ (δ : ℝ), ∃ _ : 0 < δ,
      ∃ _ : δ < Theta 3 c / (1 + Theta 3 c), ∃ _ : odds δ ≤ 2 * twoCos c * (1 - twoCos c),
      ∃ (θ' : ℝ), ∃ _ : 2 * twoCos c * (1 - twoCos c) < θ', ∃ _ : θ' < 2 * twoCos c ^ 2,
      True := by
  refine ⟨3 / 5, by norm_num, by norm_num, 1 / 4, by norm_num, ?_, ?_, 1, ?_, ?_, trivial⟩
  · rw [theta_holds_case_c]
    norm_num
  all_goals
    rw [twoCos_holds]
    norm_num [odds]

end ShrinkageThresholdReentryUnderPositionL.Sanity
