/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ShrinkageThresholdReentryUnderPositionL.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The parameters `m`, `r`, `f` and the cases of `Θ`

Here `m = numCapped c`, `r = residual c` and `f = numOther n c`, with `n ≥ 3` and
`1 / (n - 1) ≤ c < 1`.
-/

@[expose] public section

namespace ShrinkageThresholdReentryUnderPositionL

variable {n : ℕ} {c : ℝ}

theorem limit_pos (hn : 3 ≤ n) (hc₁ : 1 / ((n : ℝ) - 1) ≤ c) : 0 < c := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  exact lt_of_lt_of_le (one_div_pos.2 (by linarith)) hc₁

/-- `m c < 1 ≤ (m + 1) c` for `c > 0`. -/
theorem numCapped_spec (hc : 0 < c) :
    (numCapped c : ℝ) * c < 1 ∧ 1 ≤ ((numCapped c : ℝ) + 1) * c := by
  have h1 := Int.ceil_lt_add_one (1 / c)
  have h2 := Int.le_ceil (1 / c)
  have e : (numCapped c : ℝ) = (⌈1 / c⌉ : ℝ) - 1 := by simp [numCapped]
  rw [e]
  constructor
  · rw [← lt_div_iff₀ hc]
    linarith
  · rw [← div_le_iff₀ hc]
    linarith

/-- For `n ≥ 3` and `1 / (n - 1) ≤ c < 1`: `m ≥ 1`, `0 < r ≤ c`, `r ≤ 1/2` and `f ≥ 1`, where
`m = numCapped c`, `r = residual c` and `f = numOther n c`. -/
theorem parameter_ranges (n : ℕ) (hn : 3 ≤ n) (c : ℝ) (hc₁ : 1 / ((n : ℝ) - 1) ≤ c)
    (hc₂ : c < 1) :
    1 ≤ numCapped c ∧ 0 < residual c ∧ residual c ≤ c ∧ residual c ≤ 1 / 2 ∧
      1 ≤ numOther n c := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hc := limit_pos hn hc₁
  obtain ⟨h1, h2⟩ := numCapped_spec hc
  have hm : 1 ≤ numCapped c := by
    have : (1 : ℝ) < numCapped c + 1 := by
      by_contra h
      push Not at h
      nlinarith
    have h' : (0 : ℝ) < numCapped c := by linarith
    exact_mod_cast h'
  have hm' : (1 : ℝ) ≤ numCapped c := by exact_mod_cast hm
  have hr : residual c ≤ c := by
    unfold residual
    linarith
  have hf : (numCapped c : ℝ) < n - 1 := by
    have h3 : 1 ≤ c * ((n : ℝ) - 1) := (div_le_iff₀ (by linarith)).1 hc₁
    by_contra h
    push Not at h
    nlinarith
  have hf' : numCapped c < (n : ℤ) - 1 := by exact_mod_cast hf
  have hf'' : (numCapped c : ℝ) + 1 ≤ (n : ℝ) - 1 := by exact_mod_cast hf'
  refine ⟨hm, by unfold residual; linarith, hr, ?_, by unfold numOther; linarith⟩
  have h4 : c ≤ numCapped c * c := by nlinarith
  unfold residual at hr ⊢
  linarith

/-- `f` is an integer, so `f ≥ 1` gives `f = 1` or `f ≥ 2`. -/
theorem numOther_eq_one_or (h : 1 ≤ numOther n c) : numOther n c = 1 ∨ 2 ≤ numOther n c := by
  have e : numOther n c = (((n : ℤ) - 1 - numCapped c : ℤ) : ℝ) := by simp [numOther]
  rw [e] at h ⊢
  have h' : (1 : ℤ) ≤ (n : ℤ) - 1 - numCapped c := by exact_mod_cast h
  rcases h'.eq_or_lt with h'' | h''
  · left
    rw [← h'']
    simp
  · right
    exact_mod_cast h''

/-- If `n ≥ 3`, `r ≤ c` and `f = 1`, then `(n - 1) r ≤ 1`. -/
theorem residual_le_of_numOther (hn : 3 ≤ n) (hr : residual c ≤ c) (hf : numOther n c = 1) :
    ((n : ℝ) - 1) * residual c ≤ 1 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : (numCapped c : ℝ) = n - 2 := by
    unfold numOther at hf
    linarith
  have e : residual c = 1 - ((n : ℝ) - 2) * c := by rw [residual, hm]
  nlinarith

/-- For `n ≥ 3` and `1 / (n - 1) ≤ c < 1`, case (c) (`f = 1` and `r > 1/3`) forces `n = 3`,
`r = 1 - c` and `1/2 ≤ c < 2/3`. -/
theorem case_c_forces (hn : 3 ≤ n) (hc₁ : 1 / ((n : ℝ) - 1) ≤ c) (hc₂ : c < 1)
    (hf : numOther n c = 1) (hr : 1 / 3 < residual c) :
    n = 3 ∧ residual c = 1 - c ∧ 1 / 2 ≤ c ∧ c < 2 / 3 := by
  obtain ⟨-, -, hrc, -, -⟩ := parameter_ranges n hn c hc₁ hc₂
  have h := residual_le_of_numOther hn hrc hf
  have h3 : (n : ℝ) < 4 := by nlinarith
  have h3' : n = 3 := by
    have : n < 4 := by exact_mod_cast h3
    omega
  subst h3'
  have hm : (numCapped c : ℝ) = 1 := by
    unfold numOther at hf
    push_cast at hf
    linarith
  have e : residual c = 1 - c := by rw [residual, hm, one_mul]
  rw [e] at hr hrc
  exact ⟨rfl, e, by linarith, by linarith⟩

/-- For `n ≥ 3` and `1 / (n - 1) ≤ c < 1`, `Θ > 0`. One of the cases (a), (b), (c) of the
definition of `Θ` holds, `Θ` has the stated value in each, and case (c) forces `n = 3` and
`1/2 ≤ c < 2/3`. -/
theorem theta_cases (n : ℕ) (hn : 3 ≤ n) (c : ℝ) (hc₁ : 1 / ((n : ℝ) - 1) ≤ c) (hc₂ : c < 1) :
    0 < Theta n c ∧
    ((residual c ≤ 1 / 4 ∨ (numOther n c = 1 ∧ residual c ≤ 1 / 3)) ∨
      (2 ≤ numOther n c ∧ 1 / 4 < residual c) ∨ (numOther n c = 1 ∧ 1 / 3 < residual c)) ∧
    (residual c ≤ 1 / 4 ∨ (numOther n c = 1 ∧ residual c ≤ 1 / 3) →
      Theta n c = numOther n c * (2 / residual c - 4)) ∧
    (2 ≤ numOther n c ∧ 1 / 4 < residual c →
      Theta n c = numOther n c / (4 * residual c ^ 2)) ∧
    (numOther n c = 1 ∧ 1 / 3 < residual c →
      Theta n c = (1 - residual c) ^ 2 / (2 * residual c ^ 2) ∧
        n = 3 ∧ 1 / 2 ≤ c ∧ c < 2 / 3) := by
  obtain ⟨-, hr0, -, hr2, hf⟩ := parameter_ranges n hn c hc₁ hc₂
  have ha : residual c ≤ 1 / 4 ∨ (numOther n c = 1 ∧ residual c ≤ 1 / 3) →
      Theta n c = numOther n c * (2 / residual c - 4) := fun h => by rw [Theta, ite_eq_left h]
  have hb : 2 ≤ numOther n c ∧ 1 / 4 < residual c →
      Theta n c = numOther n c / (4 * residual c ^ 2) := by
    rintro ⟨h1, h2⟩
    have h : ¬ (residual c ≤ 1 / 4 ∨ (numOther n c = 1 ∧ residual c ≤ 1 / 3)) := by
      rintro (h | h)
      · linarith
      · linarith [h.1]
    rw [Theta, ite_eq_right h, ite_eq_left h1]
  have hc' : numOther n c = 1 ∧ 1 / 3 < residual c →
      Theta n c = (1 - residual c) ^ 2 / (2 * residual c ^ 2) := by
    rintro ⟨h1, h2⟩
    have h : ¬ (residual c ≤ 1 / 4 ∨ (numOther n c = 1 ∧ residual c ≤ 1 / 3)) := by
      rintro (h | h)
      · linarith
      · linarith [h.2]
    rw [Theta, ite_eq_right h, ite_eq_right (by linarith)]
  have hex : (residual c ≤ 1 / 4 ∨ (numOther n c = 1 ∧ residual c ≤ 1 / 3)) ∨
      (2 ≤ numOther n c ∧ 1 / 4 < residual c) ∨ (numOther n c = 1 ∧ 1 / 3 < residual c) := by
    rcases le_or_gt (residual c) (1 / 4) with h | h
    · exact Or.inl (Or.inl h)
    rcases numOther_eq_one_or hf with h1 | h1
    · rcases le_or_gt (residual c) (1 / 3) with h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ⟨h1, h⟩)
  refine ⟨?_, hex, ha, hb, fun h => ⟨hc' h, ?_⟩⟩
  · rcases hex with h | h | h
    · rw [ha h]
      have h3 : residual c ≤ 1 / 3 := by
        rcases h with h | h
        · linarith
        · exact h.2
      have h4 : 6 ≤ 2 / residual c := by
        rw [le_div_iff₀ hr0]
        linarith
      exact mul_pos (by linarith) (by linarith)
    · rw [hb h]
      have := h.1
      positivity
    · rw [hc' h]
      have : 0 < 1 - residual c := by linarith
      positivity
  · obtain ⟨h1, -, h2, h3⟩ := case_c_forces hn hc₁ hc₂ h.1 h.2
    exact ⟨h1, h2, h3⟩

/-- For `Θ > 0`, `δ ≥ Θ / (1 + Θ)` is the same as `(1 - δ) Θ ≤ δ`. -/
theorem threshold_le_iff {θ δ : ℝ} (hθ : 0 < θ) : θ / (1 + θ) ≤ δ ↔ (1 - δ) * θ ≤ δ := by
  rw [div_le_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

end ShrinkageThresholdReentryUnderPositionL
