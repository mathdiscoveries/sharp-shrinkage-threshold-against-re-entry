/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import ShrinkageThresholdReentryUnderPositionL.EntryGap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The exceptional pair `(n, c) = (3, 1/2)`

In the reduced problem, where the weight of asset `i` is fixed at `0`, the other two weights must
both equal the limit `1/2`. The entry gap is then affine in `1/t`.
-/

@[expose] public section

namespace ShrinkageThresholdReentryUnderPositionL

open Matrix

/-- Where an affine function of `t` is positive on `(0, ∞)`. -/
theorem affine_pos_set (D K : ℝ) :
    {t : ℝ | 0 < t ∧ 0 < D * t + K} = ∅ ∨
      (∃ b : ℝ, 0 < b ∧ {t : ℝ | 0 < t ∧ 0 < D * t + K} = Set.Ioo 0 b) ∨
      ∃ a : ℝ, 0 ≤ a ∧ {t : ℝ | 0 < t ∧ 0 < D * t + K} = Set.Ioi a := by
  rcases lt_trichotomy D 0 with hD | hD | hD
  · rcases le_or_gt K 0 with hK | hK
    · refine Or.inl (Set.eq_empty_iff_forall_notMem.2 ?_)
      rintro t ⟨h1, h2⟩
      nlinarith
    · refine Or.inr (Or.inl ⟨K / -D, div_pos hK (by linarith), Set.ext fun t => ?_⟩)
      refine and_congr_right fun _ => ?_
      rw [lt_div_iff₀ (by linarith)]
      constructor <;> intro h <;> linarith
  · subst hD
    rcases le_or_gt K 0 with hK | hK
    · refine Or.inl (Set.eq_empty_iff_forall_notMem.2 ?_)
      rintro t ⟨-, h2⟩
      linarith
    · exact Or.inr (Or.inr ⟨0, le_rfl, Set.ext fun t =>
        ⟨fun h => h.1, fun h => ⟨h, by linarith⟩⟩⟩)
  · refine Or.inr (Or.inr ⟨max 0 (-K / D), le_max_left _ _, Set.ext fun t => ?_⟩)
    rw [Set.mem_Ioi, max_lt_iff]
    refine and_congr_right fun _ => ?_
    rw [div_lt_iff₀ hD]
    constructor <;> intro h <;> linarith

theorem fin_three_others (i : Fin 3) :
    ∃ a b : Fin 3, a ≠ i ∧ b ≠ i ∧ a ≠ b ∧ ∀ j, j = i ∨ j = a ∨ j = b := by
  revert i
  decide

theorem sum_fin_three {i a b : Fin 3} (hai : a ≠ i) (hbi : b ≠ i) (hab : a ≠ b)
    (hall : ∀ j, j = i ∨ j = a ∨ j = b) (f : Fin 3 → ℝ) : ∑ j, f j = f i + f a + f b := by
  have : (Finset.univ : Finset (Fin 3)) = {i, a, b} := by
    ext j
    simpa using hall j
  rw [this, Finset.sum_insert (by simp [hai.symm, hbi.symm]), Finset.sum_insert (by simp [hab]),
    Finset.sum_singleton, add_assoc]

/-- **The exception.** Let `(n, c) = (3, 1/2)` and `0 < δ ≤ 1`. For every correlation matrix `R`,
all `μ` and every asset `i`, the set of `t > 0` at which asset `i` is held is empty, or `(0, b)` for
some `b > 0`, or `(a, ∞)` for some `a ≥ 0`. -/
theorem exceptional_heldTimes (δ : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : IsCorr R) (μ : Fin 3 → ℝ) (i : Fin 3) :
    heldTimes (1 / 2) (Shrunk δ R) μ i = ∅ ∨
      (∃ b : ℝ, 0 < b ∧ heldTimes (1 / 2) (Shrunk δ R) μ i = Set.Ioo 0 b) ∨
      ∃ a : ℝ, 0 ≤ a ∧ heldTimes (1 / 2) (Shrunk δ R) μ i = Set.Ioi a := by
  have hS := shrunk_posDef hδ₀ hδ₁ hR
  obtain ⟨a, b, hai, hbi, hab, hall⟩ := fin_three_others i
  have hsum := sum_fin_three hai hbi hab hall
  have hc₁ : 1 / (((3 : ℕ) : ℝ) - 1) ≤ 1 / 2 := by norm_num
  choose v hv _ using fun t => existsUnique_reduced le_rfl hc₁ hS μ i t
  -- the reduced portfolio is `1/2` on the two other assets
  have hvi : ∀ t, v t i = 0 := fun t => (hv t).1.apply_self
  have hvab : ∀ t, v t a = 1 / 2 ∧ v t b = 1 / 2 := by
    intro t
    have h1 := (hv t).1.1
    have h2 := ((hv t).1.2 a).2
    have h3 := ((hv t).1.2 b).2
    rw [hsum, hvi] at h1
    simp only [redCap, hai, hbi, ite_false] at h2 h3
    constructor <;> linarith
  have hRv : ∀ t j, (R *ᵥ v t) j = 1 / 2 * R j a + 1 / 2 * R j b := by
    intro t j
    rw [Matrix.mulVec, dotProduct, hsum, hvi, (hvab t).1, (hvab t).2]
    ring
  set K := δ * (1 / 2) + (1 - δ) * (1 / 2 + 1 / 2 * R a b) with hK
  set L := (1 - δ) * (1 / 2 * R i a + 1 / 2 * R i b) with hL
  have hga : ∀ t, grad (Shrunk δ R) μ t (v t) a = t * μ a - K := by
    intro t
    rw [grad, shrunk_mulVec, hRv, (hvab t).1, hR.2 a]
    ring
  have hgb : ∀ t, grad (Shrunk δ R) μ t (v t) b = t * μ b - K := by
    intro t
    rw [grad, shrunk_mulVec, hRv, (hvab t).2, hR.2 b, (isSymm_of_posSemidef hR.1).apply a b]
    ring
  have hgi : ∀ t, grad (Shrunk δ R) μ t (v t) i = t * μ i - L := by
    intro t
    rw [grad, shrunk_mulVec, hRv, hvi]
    ring
  have hset : heldTimes (1 / 2) (Shrunk δ R) μ i =
      {t : ℝ | 0 < t ∧ 0 < (μ i - min (μ a) (μ b)) * t + (K - L)} := by
    ext t
    refine and_congr_right fun ht => ?_
    have hmin : t * min (μ a) (μ b) = min (t * μ a) (t * μ b) := by
      rw [mul_min_of_nonneg _ _ ht.le]
    have hheld : minHeld (grad (Shrunk δ R) μ t (v t)) (v t) = t * min (μ a) (μ b) - K := by
      obtain ⟨l, hl, hlv, hlmin⟩ := minHeld_spec (hv t).1 (grad (Shrunk δ R) μ t (v t))
      have h1 := hlmin a (by rw [(hvab t).1]; norm_num)
      have h2 := hlmin b (by rw [(hvab t).2]; norm_num)
      rw [hlv, hmin]
      rw [hga] at h1
      rw [hgb] at h2
      rcases hall l with rfl | rfl | rfl
      · exact absurd (hvi t) hl.ne'
      · rw [hga] at h2 ⊢
        rw [min_eq_left (by linarith)]
      · rw [hgb] at h1 ⊢
        rw [min_eq_right (by linarith)]
    have hgap : 0 < (μ i - min (μ a) (μ b)) * t + (K - L) ↔
        ¬ entryGap (Shrunk δ R) μ i t (v t) ≤ 0 := by
      rw [entryGap_nonpos_iff ht, hheld, hgi, not_le]
      constructor <;> intro h <;> linarith
    rw [hgap]
    constructor
    · rintro ⟨w, hw, hpos⟩ h
      exact hpos.ne' ((weight_eq_zero_iff hS (by norm_num) ht (hv t) hw).2 h)
    · intro h
      obtain ⟨w, hw, -⟩ := (existsUnique_isOpt 3 le_rfl _ hc₁ δ hδ₀ hδ₁ R hR μ t).2
      refine ⟨w, hw, lt_of_le_of_ne (hw.1.2 i).1 fun e => h ?_⟩
      exact (weight_eq_zero_iff hS (by norm_num) ht (hv t) hw).1 e.symm
  rw [hset]
  exact affine_pos_set _ _

end ShrinkageThresholdReentryUnderPositionL
