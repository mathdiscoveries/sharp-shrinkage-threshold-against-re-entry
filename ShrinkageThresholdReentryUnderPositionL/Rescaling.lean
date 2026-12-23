/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import ShrinkageThresholdReentryUnderPositionL.EntryGap
public import ShrinkageThresholdReentryUnderPositionL.Parameters
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rescaled time and the shape of a witness

For `δ < 1` and `θ = δ / (1 - δ)` the matrix `S = δ I + (1 - δ) R` is `(1 - δ)(θ I + R)`. The
problem at `t` for `S` is the problem at `(1 + θ) t` for `θ I + R`. To show that asset `i` has
weight zero at one time only, it is enough to know the optimal portfolios of the reduced problem.
-/

@[expose] public section

namespace ShrinkageThresholdReentryUnderPositionL

open Matrix

variable {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} {c δ θ t : ℝ} {b μ : Fin n → ℝ} {i : Fin n}

/-- The rescaled matrix `θ I + R`. -/
def rescaled (θ : ℝ) (R : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  θ • (1 : Matrix (Fin n) (Fin n) ℝ) + R

theorem rescaled_mulVec (θ : ℝ) (R : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (j : Fin n) :
    (rescaled θ R *ᵥ x) j = θ * x j + (R *ᵥ x) j := by
  simp [rescaled, Matrix.add_mulVec, Matrix.smul_mulVec]

theorem rescaled_posDef (hθ : 0 < θ) (hR : IsCorr R) : (rescaled θ R).PosDef :=
  (Matrix.PosDef.one.smul hθ).add_posSemidef hR.1

theorem odds_pos (hδ₀ : 0 < δ) (hδ₁ : δ < 1) : 0 < odds δ :=
  div_pos hδ₀ (sub_pos.2 hδ₁)

theorem one_add_odds (hδ₁ : δ < 1) : 1 + odds δ = (1 - δ)⁻¹ := by
  have : 1 - δ ≠ 0 := (sub_pos.2 hδ₁).ne'
  unfold odds
  field_simp
  ring

/-- If `Θ > 0` and `δ < Θ / (1 + Θ)`, then `δ < 1` and `θ < Θ`. -/
theorem lt_threshold {Θ : ℝ} (hΘ : 0 < Θ) (hδ : δ < Θ / (1 + Θ)) : δ < 1 ∧ odds δ < Θ := by
  have h1 : δ * (1 + Θ) < Θ := (lt_div_iff₀ (by linarith)).1 hδ
  have h2 : δ < 1 := by
    by_contra h
    push Not at h
    nlinarith
  refine ⟨h2, ?_⟩
  rw [odds, div_lt_iff₀ (sub_pos.2 h2)]
  linarith

theorem shrunk_eq_smul (hδ₁ : δ < 1) (R : Matrix (Fin n) (Fin n) ℝ) :
    Shrunk δ R = (1 - δ) • rescaled (odds δ) R := by
  have : 1 - δ ≠ 0 := (sub_pos.2 hδ₁).ne'
  rw [Shrunk, rescaled, smul_add, smul_smul, odds]
  congr 2
  field_simp

/-- For `δ < 1`, the problem for `δ I + (1 - δ) R` at `t` is the problem for `θ I + R` at
`(1 + θ) t`. -/
theorem isOptB_rescaled (hδ₁ : δ < 1) {w : Fin n → ℝ} :
    IsOptB b (Shrunk δ R) μ t w ↔ IsOptB b (rescaled (odds δ) R) μ ((1 + odds δ) * t) w := by
  have h0 : 0 < 1 - δ := sub_pos.2 hδ₁
  have hobj : ∀ v, obj (Shrunk δ R) μ t v =
      (1 - δ) * obj (rescaled (odds δ) R) μ ((1 + odds δ) * t) v := by
    intro v
    rw [shrunk_eq_smul hδ₁, one_add_odds hδ₁]
    simp only [obj, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    field_simp
  refine and_congr_right fun _ => forall_congr' fun v => imp_congr_right fun _ => ?_
  rw [hobj, hobj]
  exact mul_le_mul_iff_right₀ h0

/-- The criterion used for both witnesses, in the rescaled time, for `n ≥ 3`, `1 / (n - 1) ≤ c`,
`0 < δ < 1` and a correlation matrix `R`. If at `T > 0` the reduced optimal
portfolio has no held asset with a smaller gradient than asset `i`, and at every other time it has
one, then the weight of asset `i` vanishes only at `T / (1 + θ)`. -/
theorem vanishesOnlyAt_of_reduced (hn : 3 ≤ n) (hc₁ : 1 / ((n : ℝ) - 1) ≤ c) (hδ₀ : 0 < δ)
    (hδ₁ : δ < 1) (hR : IsCorr R) {T : ℝ} (hT : 0 < T)
    (h0 : ∃ v, IsOptB (redCap c i) (rescaled (odds δ) R) μ T v ∧ ∀ l, 0 < v l →
      grad (rescaled (odds δ) R) μ T v i ≤ grad (rescaled (odds δ) R) μ T v l)
    (h1 : ∀ s, 0 < s → s ≠ T → ∃ v l, IsOptB (redCap c i) (rescaled (odds δ) R) μ s v ∧
      0 < v l ∧ grad (rescaled (odds δ) R) μ s v l < grad (rescaled (odds δ) R) μ s v i) :
    VanishesOnlyAt c (Shrunk δ R) μ i (T / (1 + odds δ)) := by
  have hθ := odds_pos hδ₀ hδ₁
  have hθ1 : 0 < 1 + odds δ := by linarith
  have hS := rescaled_posDef hθ hR
  have hc := (limit_pos hn hc₁).le
  refine ⟨div_pos hT hθ1, ?_, fun t ht hne => ?_⟩
  · obtain ⟨v, hv, hmin⟩ := h0
    refine ⟨v, (isOptB_rescaled (b := fun _ => c) hδ₁).2 ?_, hv.1.apply_self⟩
    rw [mul_div_cancel₀ _ hθ1.ne']
    exact hv.full hS.posSemidef hc hmin
  · have hne' : (1 + odds δ) * t ≠ T := by
      intro e
      apply hne
      rw [← e]
      field_simp
    obtain ⟨v, l, hv, hl, hlt⟩ := h1 _ (mul_pos hθ1 ht) hne'
    obtain ⟨w, hw⟩ := exists_isOptB (b := fun _ => c) (rescaled (odds δ) R) μ
      ((1 + odds δ) * t) ⟨v, hv.1.feas hc⟩
    exact ⟨w, (isOptB_rescaled (b := fun _ => c) hδ₁).2 hw, weight_pos_of_gap hS hc hv hw hl hlt⟩

end ShrinkageThresholdReentryUnderPositionL
