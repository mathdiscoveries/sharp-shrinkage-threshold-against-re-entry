/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ShrinkageThresholdReentryUnderPositionL.Exchange
import Mathlib.Tactic.Linarith

/-!
# Full shrinkage

For `δ = 1` the shrunk matrix is the identity. An asset that is dropped is never bought back.
-/

@[expose] public section

namespace ShrinkageThresholdReentryUnderPositionL

open Matrix

variable {n : ℕ} {c : ℝ}

theorem shrunk_one (R : Matrix (Fin n) (Fin n) ℝ) : Shrunk 1 R = 1 := by
  simp [Shrunk]

/-- For uncorrelated assets and `c > 0`, an asset with zero optimal weight at `t₀ > 0` has zero
optimal weight at every `t ≥ t₀`. -/
theorem one_way_exit_identity (hc : 0 < c) {μ : Fin n → ℝ} {i : Fin n} {t₀ t : ℝ} (ht₀ : 0 < t₀)
    (ht : t₀ ≤ t) {w₀ w : Fin n → ℝ} (hw₀ : IsOpt c 1 μ t₀ w₀) (hw : IsOpt c 1 μ t w)
    (hi : w₀ i = 0) : w i = 0 := by
  by_contra hne
  have hpos : 0 < w i := lt_of_le_of_ne (hw.1.2 i).1 (Ne.symm hne)
  have hle : ∀ l, w₀ l ≤ w l := by
    intro l
    rcases (hw₀.1.2 l).1.eq_or_lt with h | h
    · rw [← h]
      exact (hw.1.2 l).1
    rcases (hw.1.2 l).2.eq_or_lt with h' | h'
    · rw [h']
      exact (hw₀.1.2 l).2
    have h₁ := hw₀.exchange Matrix.isSymm_one h (hi ▸ hc : w₀ i < c)
    have h₂ := hw.exchange Matrix.isSymm_one hpos h'
    simp only [grad, Matrix.one_mulVec, hi] at h₁ h₂
    have h₃ : 0 < t₀ * (μ l - μ i) := by linarith
    have h₄ : 0 ≤ μ l - μ i := (pos_of_mul_pos_right h₃ ht₀.le).le
    have h₅ := mul_le_mul_of_nonneg_right ht h₄
    linarith
  have hlt : ∑ l, w₀ l < ∑ l, w l :=
    Finset.sum_lt_sum (fun l _ => hle l) ⟨i, Finset.mem_univ i, hi ▸ hpos⟩
  rw [hw₀.1.1, hw.1.1] at hlt
  exact lt_irrefl _ hlt

/-- Full shrinkage `δ = 1` is safe for every `n` and every `c > 0`. -/
theorem safe_one (n : ℕ) (hc : 0 < c) : Safe n c 1 := by
  intro R _ μ i t₁ t₂ t₃ w₁ w₂ w₃ h₁ h₂ h₃ _ hw₂ hw₃ ⟨_, hi₂, hi₃⟩
  rw [shrunk_one] at hw₂ hw₃
  exact hi₃.ne' (one_way_exit_identity hc (h₁.trans h₂) h₃.le hw₂ hw₃ hi₂)

end ShrinkageThresholdReentryUnderPositionL
