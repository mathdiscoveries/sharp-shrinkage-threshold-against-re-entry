/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ShrinkageThresholdReentryUnderPositionL.Existence
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Two numerical instances

Four assets with position limit `1/2` and three assets with position limit `3/4`.
-/

@[expose] public section

namespace ShrinkageThresholdReentryUnderPositionL

open Matrix

/-- Three optimal portfolios that hold, drop and hold asset `i` show that `δ` is not safe. -/
theorem not_safe_of_isOpt {n : ℕ} {c δ : ℝ} {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsCorr R)
    {μ : Fin n → ℝ} (i : Fin n) {t₁ t₂ t₃ : ℝ} {w₁ w₂ w₃ : Fin n → ℝ} (h₀ : 0 < t₁)
    (h₁ : t₁ < t₂) (h₂ : t₂ < t₃) (hw₁ : IsOpt c (Shrunk δ R) μ t₁ w₁)
    (hw₂ : IsOpt c (Shrunk δ R) μ t₂ w₂) (hw₃ : IsOpt c (Shrunk δ R) μ t₃ w₃)
    (hi₁ : 0 < w₁ i) (hi₂ : w₂ i = 0) (hi₃ : 0 < w₃ i) : ¬ Safe n c δ := fun h =>
  h R hR μ i t₁ t₂ t₃ w₁ w₂ w₃ h₀ h₁ h₂ hw₁ hw₂ hw₃ ⟨hi₁, hi₂, hi₃⟩

theorem numCapped_half : numCapped (1 / 2) = 1 := by
  norm_num [numCapped]

theorem numCapped_three_quarters : numCapped (3 / 4) = 1 := by
  norm_num [numCapped]

theorem residual_half : residual (1 / 2) = 1 / 2 := by
  norm_num [residual, numCapped_half]

theorem residual_three_quarters : residual (3 / 4) = 1 / 4 := by
  norm_num [residual, numCapped_three_quarters]

theorem numOther_four_half : numOther 4 (1 / 2) = 2 := by
  norm_num [numOther, numCapped_half]

theorem numOther_three_three_quarters : numOther 3 (3 / 4) = 1 := by
  norm_num [numOther, numCapped_three_quarters]

theorem theta_four_half : Theta 4 (1 / 2) = 2 := by
  rw [Theta, residual_half, numOther_four_half]
  norm_num

theorem theta_three_three_quarters : Theta 3 (3 / 4) = 4 := by
  rw [Theta, residual_three_quarters, numOther_three_three_quarters]
  norm_num

theorem isCorr_four : IsCorr !![1, 1, 0, 0; 1, 1, 0, 0; 0, 0, 1, -1; 0, 0, -1, 1] := by
  refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_, fun j => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, star_trivial, Matrix.of_apply,
      Matrix.cons_val]
    nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 2 - x 3)]
  · fin_cases j <;> simp

theorem isCorr_three : IsCorr !![1, 1, -1; 1, 1, -1; -1, -1, 1] := by
  refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_, fun j => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, star_trivial, Matrix.of_apply,
      Matrix.cons_val]
    nlinarith [sq_nonneg (x 0 + x 1 - x 2)]
  · fin_cases j <;> simp

theorem shrunk_four :
    Shrunk (1 / 2) !![1, 1, 0, 0; 1, 1, 0, 0; 0, 0, 1, -1; 0, 0, -1, 1] =
      !![1, 1 / 2, 0, 0; 1 / 2, 1, 0, 0; 0, 0, 1, -1 / 2; 0, 0, -1 / 2, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Shrunk]

theorem shrunk_three :
    Shrunk (3 / 4) !![1, 1, -1; 1, 1, -1; -1, -1, 1] =
      !![1, 1 / 4, -1 / 4; 1 / 4, 1, -1 / 4; -1 / 4, -1 / 4, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Shrunk]

/-- Optimality check for the four-asset instance, with the budget multiplier `ν`. -/
theorem isOpt_four {t w₀ w₁ w₂ w₃ : ℝ} (ν : ℝ) (hsum : w₀ + w₁ + w₂ + w₃ = 1)
    (h₀ : 0 ≤ w₀ ∧ w₀ ≤ 1 / 2) (h₁ : 0 ≤ w₁ ∧ w₁ ≤ 1 / 2) (h₂ : 0 ≤ w₂ ∧ w₂ ≤ 1 / 2)
    (h₃ : 0 ≤ w₃ ∧ w₃ ≤ 1 / 2)
    (g₀ : (0 < w₀ → ν ≤ t * (1 / 3) - (w₀ + 1 / 2 * w₁)) ∧
      (w₀ < 1 / 2 → t * (1 / 3) - (w₀ + 1 / 2 * w₁) ≤ ν))
    (g₁ : (0 < w₁ → ν ≤ t - (1 / 2 * w₀ + w₁)) ∧ (w₁ < 1 / 2 → t - (1 / 2 * w₀ + w₁) ≤ ν))
    (g₂ : (0 < w₂ → ν ≤ -(w₂ - 1 / 2 * w₃)) ∧ (w₂ < 1 / 2 → -(w₂ - 1 / 2 * w₃) ≤ ν))
    (g₃ : (0 < w₃ → ν ≤ -(-(1 / 2) * w₂ + w₃)) ∧ (w₃ < 1 / 2 → -(-(1 / 2) * w₂ + w₃) ≤ ν)) :
    IsOpt (1 / 2) (Shrunk (1 / 2) !![1, 1, 0, 0; 1, 1, 0, 0; 0, 0, 1, -1; 0, 0, -1, 1])
      ![1 / 3, 1, 0, 0] t ![w₀, w₁, w₂, w₃] := by
  have e₀ : grad (Shrunk (1 / 2) !![1, 1, 0, 0; 1, 1, 0, 0; 0, 0, 1, -1; 0, 0, -1, 1])
      ![1 / 3, 1, 0, 0] t ![w₀, w₁, w₂, w₃] = ![t * (1 / 3) - (w₀ + 1 / 2 * w₁),
        t - (1 / 2 * w₀ + w₁), -(w₂ - 1 / 2 * w₃), -(-(1 / 2) * w₂ + w₃)] := by
    rw [shrunk_four]
    ext j
    fin_cases j <;> simp [grad, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring
  refine isOpt_of_multiplier (shrunk_posSemidef (by norm_num) (by norm_num) isCorr_four)
    ⟨by simpa [Fin.sum_univ_four] using hsum, fun j => ?_⟩ ν (fun j => ?_) fun j => ?_
  · fin_cases j
    exacts [h₀, h₁, h₂, h₃]
  · rw [e₀]
    fin_cases j
    exacts [g₀.1, g₁.1, g₂.1, g₃.1]
  · rw [e₀]
    fin_cases j
    exacts [g₀.2, g₁.2, g₂.2, g₃.2]

/-- Optimality check for the three-asset instance, with the budget multiplier `ν`. -/
theorem isOpt_three {t w₀ w₁ w₂ : ℝ} (ν : ℝ) (hsum : w₀ + w₁ + w₂ = 1)
    (h₀ : 0 ≤ w₀ ∧ w₀ ≤ 3 / 4) (h₁ : 0 ≤ w₁ ∧ w₁ ≤ 3 / 4) (h₂ : 0 ≤ w₂ ∧ w₂ ≤ 3 / 4)
    (g₀ : (0 < w₀ → ν ≤ -(w₀ + 1 / 4 * w₁ - 1 / 4 * w₂)) ∧
      (w₀ < 3 / 4 → -(w₀ + 1 / 4 * w₁ - 1 / 4 * w₂) ≤ ν))
    (g₁ : (0 < w₁ → ν ≤ t * 12 - (1 / 4 * w₀ + w₁ - 1 / 4 * w₂)) ∧
      (w₁ < 3 / 4 → t * 12 - (1 / 4 * w₀ + w₁ - 1 / 4 * w₂) ≤ ν))
    (g₂ : (0 < w₂ → ν ≤ -t - (-(1 / 4) * w₀ - 1 / 4 * w₁ + w₂)) ∧
      (w₂ < 3 / 4 → -t - (-(1 / 4) * w₀ - 1 / 4 * w₁ + w₂) ≤ ν)) :
    IsOpt (3 / 4) !![1, 1 / 4, -1 / 4; 1 / 4, 1, -1 / 4; -1 / 4, -1 / 4, 1]
      ![0, 12, -1] t ![w₀, w₁, w₂] := by
  have e₀ : grad !![1, 1 / 4, -1 / 4; 1 / 4, 1, -1 / 4; -1 / 4, -1 / 4, 1]
      ![0, 12, -1] t ![w₀, w₁, w₂] = ![-(w₀ + 1 / 4 * w₁ - 1 / 4 * w₂),
        t * 12 - (1 / 4 * w₀ + w₁ - 1 / 4 * w₂), -t - (-(1 / 4) * w₀ - 1 / 4 * w₁ + w₂)] := by
    ext j
    fin_cases j <;> simp [grad, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  have hS := shrunk_posSemidef (δ := 3 / 4) (by norm_num) (by norm_num) isCorr_three
  rw [shrunk_three] at hS
  refine isOpt_of_multiplier hS
    ⟨by simpa [Fin.sum_univ_three] using hsum, fun j => ?_⟩ ν (fun j => ?_) fun j => ?_
  · fin_cases j
    exacts [h₀, h₁, h₂]
  · rw [e₀]
    fin_cases j
    exacts [g₀.1, g₁.1, g₂.1]
  · rw [e₀]
    fin_cases j
    exacts [g₀.2, g₁.2, g₂.2]

/-- **Four assets, limit `1/2`.** Here `m = 1`, `r = 1/2`, `f = 2`, `Θ = 2` and the threshold is
`2/3`. For `δ = 1/2`, the displayed correlation matrix and `μ = (1/3, 1, 0, 0)`, the optimal
portfolios at `t = 1/4`, `3/8` and `1/2` are as displayed, so `δ = 1/2` is not safe. -/
theorem four_asset_instance :
    (numCapped (1 / 2) = 1 ∧ residual (1 / 2) = 1 / 2 ∧ numOther 4 (1 / 2) = 2 ∧
      Theta 4 (1 / 2) = 2 ∧ Theta 4 (1 / 2) / (1 + Theta 4 (1 / 2)) = 2 / 3) ∧
    IsCorr !![1, 1, 0, 0; 1, 1, 0, 0; 0, 0, 1, -1; 0, 0, -1, 1] ∧
    IsOpt (1 / 2) (Shrunk (1 / 2) !![1, 1, 0, 0; 1, 1, 0, 0; 0, 0, 1, -1; 0, 0, -1, 1])
      ![1 / 3, 1, 0, 0] (1 / 4) ![1 / 24, 3 / 8, 7 / 24, 7 / 24] ∧
    IsOpt (1 / 2) (Shrunk (1 / 2) !![1, 1, 0, 0; 1, 1, 0, 0; 0, 0, 1, -1; 0, 0, -1, 1])
      ![1 / 3, 1, 0, 0] (3 / 8) ![0, 1 / 2, 1 / 4, 1 / 4] ∧
    IsOpt (1 / 2) (Shrunk (1 / 2) !![1, 1, 0, 0; 1, 1, 0, 0; 0, 0, 1, -1; 0, 0, -1, 1])
      ![1 / 3, 1, 0, 0] (1 / 2) ![1 / 30, 1 / 2, 7 / 30, 7 / 30] ∧
    ¬ Safe 4 (1 / 2) (1 / 2) := by
  have o₁ := isOpt_four (t := 1 / 4) (w₀ := 1 / 24) (w₁ := 3 / 8) (w₂ := 7 / 24) (w₃ := 7 / 24)
    (-7 / 48) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have o₂ := isOpt_four (t := 3 / 8) (w₀ := 0) (w₁ := 1 / 2) (w₂ := 1 / 4) (w₃ := 1 / 4)
    (-1 / 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have o₃ := isOpt_four (t := 1 / 2) (w₀ := 1 / 30) (w₁ := 1 / 2) (w₂ := 7 / 30) (w₃ := 7 / 30)
    (-7 / 60) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨⟨numCapped_half, residual_half, numOther_four_half, theta_four_half, ?_⟩, isCorr_four,
    o₁, o₂, o₃, ?_⟩
  · rw [theta_four_half]
    norm_num
  · exact not_safe_of_isOpt isCorr_four 0 (by norm_num) (by norm_num) (by norm_num) o₁ o₂ o₃
      (by norm_num) (by norm_num) (by norm_num)

/-- **Three assets, limit `3/4`.** The threshold is `4/5`. For `δ = 3/4` and the correlation matrix
with `R₁₂ = 1` and `R₁₃ = R₂₃ = -1`, the matrix `S` has unit diagonal, `S₁₂ = 1/4` and
`S₁₃ = S₂₃ = -1/4`. With `μ = (0, 12, -1)` the optimal portfolios at `t = 1/40`, `1/20` and `3/40`
are as displayed, so `δ = 3/4` is not safe. -/
theorem three_asset_instance :
    Theta 3 (3 / 4) / (1 + Theta 3 (3 / 4)) = 4 / 5 ∧
    IsCorr !![1, 1, -1; 1, 1, -1; -1, -1, 1] ∧
    Shrunk (3 / 4) !![1, 1, -1; 1, 1, -1; -1, -1, 1] =
      !![1, 1 / 4, -1 / 4; 1 / 4, 1, -1 / 4; -1 / 4, -1 / 4, 1] ∧
    IsOpt (3 / 4) !![1, 1 / 4, -1 / 4; 1 / 4, 1, -1 / 4; -1 / 4, -1 / 4, 1]
      ![0, 12, -1] (1 / 40) ![23 / 170, 91 / 170, 28 / 85] ∧
    IsOpt (3 / 4) !![1, 1 / 4, -1 / 4; 1 / 4, 1, -1 / 4; -1 / 4, -1 / 4, 1]
      ![0, 12, -1] (1 / 20) ![0, 3 / 4, 1 / 4] ∧
    IsOpt (3 / 4) !![1, 1 / 4, -1 / 4; 1 / 4, 1, -1 / 4; -1 / 4, -1 / 4, 1]
      ![0, 12, -1] (3 / 40) ![1 / 200, 3 / 4, 49 / 200] ∧
    ¬ Safe 3 (3 / 4) (3 / 4) := by
  have o₁ := isOpt_three (t := 1 / 40) (w₀ := 23 / 170) (w₁ := 91 / 170) (w₂ := 28 / 85)
    (-127 / 680) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have o₂ := isOpt_three (t := 1 / 20) (w₀ := 0) (w₁ := 3 / 4) (w₂ := 1 / 4)
    (-9 / 80) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have o₃ := isOpt_three (t := 3 / 40) (w₀ := 1 / 200) (w₁ := 3 / 4) (w₂ := 49 / 200)
    (-105 / 800) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨?_, isCorr_three, shrunk_three, o₁, o₂, o₃, ?_⟩
  · rw [theta_three_three_quarters]
    norm_num
  · rw [← shrunk_three] at o₁ o₂ o₃
    exact not_safe_of_isOpt isCorr_three 0 (by norm_num) (by norm_num) (by norm_num) o₁ o₂ o₃
      (by norm_num) (by norm_num) (by norm_num)

end ShrinkageThresholdReentryUnderPositionL
