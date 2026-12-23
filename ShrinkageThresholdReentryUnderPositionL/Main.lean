/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ShrinkageThresholdReentryUnderPositionL.Exception
public import ShrinkageThresholdReentryUnderPositionL.Identity
public import ShrinkageThresholdReentryUnderPositionL.Instances
public import ShrinkageThresholdReentryUnderPositionL.Safety
public import ShrinkageThresholdReentryUnderPositionL.WitnessOne
public import ShrinkageThresholdReentryUnderPositionL.WitnessTwo
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The sharp shrinkage threshold

Let `n ≥ 3`, `1 / (n - 1) ≤ c < 1` and `0 < δ ≤ 1`. For `(n, c) ≠ (3, 1/2)`, `δ` is safe if and only
if `δ ≥ Θ / (1 + Θ)`. For `(n, c) = (3, 1/2)` every such `δ` is safe. For `3/4 ≤ c < 1`, `δ` is safe
if and only if `δ = 1` or `δ / (1 - δ) ≥ (n - 2)(4c - 2) / (1 - c)`.
-/

@[expose] public section

namespace ShrinkageThresholdReentryUnderPositionL

open Matrix Filter Topology

variable {n : ℕ} {c δ : ℝ}

/-- A weight that vanishes at one time only shows that `δ` is not safe. -/
theorem not_safe_of_vanishesOnlyAt {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsCorr R)
    {μ : Fin n → ℝ} {i : Fin n} {s : ℝ} (h : VanishesOnlyAt c (Shrunk δ R) μ i s) :
    ¬ Safe n c δ := by
  obtain ⟨hs, ⟨w₂, hw₂, hi₂⟩, h⟩ := h
  obtain ⟨w₁, hw₁, hi₁⟩ := h (s / 2) (by linarith) (by linarith)
  obtain ⟨w₃, hw₃, hi₃⟩ := h (2 * s) (by linarith) (by linarith)
  exact not_safe_of_isOpt hR i (by linarith) (by linarith) (by linarith) hw₁ hw₂ hw₃ hi₁ hi₂ hi₃

/-- Let `n ≥ 3`, `1 / (n - 1) ≤ c < 1`, `(n, c) ≠ (3, 1/2)` and `0 < δ < Θ / (1 + Θ)`. Then `δ` is
not safe. -/
theorem not_safe_below (hn : 3 ≤ n) (hc₁ : 1 / ((n : ℝ) - 1) ≤ c) (hc₂ : c < 1)
    (hne : ¬ (n = 3 ∧ c = 1 / 2)) (hδ₀ : 0 < δ) (hδ : δ < Theta n c / (1 + Theta n c)) :
    ¬ Safe n c δ := by
  by_cases hcase : numOther n c = 1 ∧ 1 / 3 < residual c
  · obtain ⟨h3, -, hc3, hc4⟩ := case_c_forces hn hc₁ hc₂ hcase.1 hcase.2
    subst h3
    have hc5 : 1 / 2 < c := lt_of_le_of_ne hc3 fun e => hne ⟨rfl, e.symm⟩
    obtain ⟨⟨-, -, -, hlt⟩, h1, h2⟩ := witness_two c hc5 hc4 δ hδ₀ hδ
    rcases le_or_gt (odds δ) (2 * twoCos c * (1 - twoCos c)) with h | h
    · obtain ⟨θ', h3, h4⟩ := exists_between hlt
      obtain ⟨hR, hv⟩ := h2 h θ' h3 h4
      exact not_safe_of_vanishesOnlyAt hR hv
    · obtain ⟨hR, hv⟩ := h1 h
      exact not_safe_of_vanishesOnlyAt hR hv
  · obtain ⟨hR, hv⟩ := witness_one n hn c hc₁ hc₂ hcase δ hδ₀ hδ
    exact not_safe_of_vanishesOnlyAt hR hv

/-- Let `n ≥ 3`, `1 / (n - 1) ≤ c < 1`, `(n, c) ≠ (3, 1/2)` and `0 < δ ≤ 1`. Then `δ` is safe if and
only if `δ ≥ Θ / (1 + Θ)`. -/
theorem safe_iff (hn : 3 ≤ n) (hc₁ : 1 / ((n : ℝ) - 1) ≤ c) (hc₂ : c < 1)
    (hne : ¬ (n = 3 ∧ c = 1 / 2)) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    Safe n c δ ↔ Theta n c / (1 + Theta n c) ≤ δ := by
  constructor
  · intro h
    by_contra hlt
    exact not_safe_below hn hc₁ hc₂ hne hδ₀ (not_le.1 hlt) h
  · intro h R hR μ i t₁ t₂ t₃ w₁ w₂ w₃ h₁ h₂ h₃ _ hw₂ hw₃ ⟨_, hi₂, hi₃⟩
    exact hi₃.ne' (one_way_exit n hn c hc₁ hc₂ hne δ h hδ₁ R hR μ i t₂ t₃ (h₁.trans h₂) h₃.le
      w₂ w₃ hw₂ hw₃ hi₂)

/-- For `(n, c) = (3, 1/2)` every `0 < δ ≤ 1` is safe. -/
theorem safe_exceptional (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) : Safe 3 (1 / 2) δ := by
  intro R hR μ i t₁ t₂ t₃ w₁ w₂ w₃ h₁ h₂ h₃ hw₁ hw₂ hw₃ ⟨hi₁, hi₂, hi₃⟩
  have m₁ : t₁ ∈ heldTimes (1 / 2) (Shrunk δ R) μ i := ⟨h₁, w₁, hw₁, hi₁⟩
  have m₃ : t₃ ∈ heldTimes (1 / 2) (Shrunk δ R) μ i := ⟨h₁.trans (h₂.trans h₃), w₃, hw₃, hi₃⟩
  have m₂ : t₂ ∈ heldTimes (1 / 2) (Shrunk δ R) μ i := by
    rcases exceptional_heldTimes δ hδ₀ hδ₁ R hR μ i with h | ⟨b, -, h⟩ | ⟨a, -, h⟩
    · rw [h] at m₁
      exact absurd m₁ (Set.notMem_empty _)
    · rw [h] at m₃ ⊢
      exact ⟨h₁.trans h₂, h₃.trans m₃.2⟩
    · rw [h] at m₁ ⊢
      exact lt_trans m₁ h₂
  obtain ⟨-, w, hw, hpos⟩ := m₂
  have e : w₂ = w := isOptB_unique (b := fun _ => (1 / 2 : ℝ)) (shrunk_posDef hδ₀ hδ₁ hR) hw hw₂
  rw [e] at hi₂
  exact hpos.ne' hi₂

/-! ## The range `3/4 ≤ c < 1` -/

theorem lower_of_large (hn : 3 ≤ n) (hc : 3 / 4 ≤ c) : 1 / ((n : ℝ) - 1) ≤ c := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- `Θ = (n - 2)(4c - 2) / (1 - c)` for `n ≥ 3` and `3/4 ≤ c < 1`. -/
theorem theta_large (hn : 3 ≤ n) (hc : 3 / 4 ≤ c) (hc₂ : c < 1) :
    Theta n c = ((n : ℝ) - 2) * (4 * c - 2) / (1 - c) := by
  have hc₁ := lower_of_large hn hc
  obtain ⟨hm1, -, -, -, -⟩ := parameter_ranges n hn c hc₁ hc₂
  have hm : (numCapped c : ℝ) = 1 := by
    have h1 := (numCapped_spec (by linarith : 0 < c)).1
    have h2 : (numCapped c : ℝ) < 2 := by
      by_contra h
      push Not at h
      nlinarith
    have h3 : numCapped c < 2 := by exact_mod_cast h2
    have h4 : numCapped c = 1 := by omega
    rw [h4]
    norm_num
  have hr : residual c = 1 - c := by rw [residual, hm, one_mul]
  have hne : 1 - c ≠ 0 := by linarith
  rw [(theta_cases n hn c hc₁ hc₂).2.2.1 (Or.inl (by rw [hr]; linarith)), hr, numOther, hm]
  field_simp
  ring

/-- For `δ < 1` and `Θ > 0`, `δ ≥ Θ / (1 + Θ)` is the same as `δ / (1 - δ) ≥ Θ`. -/
theorem threshold_le_iff_odds {Θ : ℝ} (hΘ : 0 < Θ) (hδ₁ : δ < 1) :
    Θ / (1 + Θ) ≤ δ ↔ Θ ≤ δ / (1 - δ) := by
  rw [threshold_le_iff hΘ, le_div_iff₀ (sub_pos.2 hδ₁), mul_comm]

theorem not_exceptional_of_large (hc : 3 / 4 ≤ c) : ¬ (n = 3 ∧ c = 1 / 2) := by
  rintro ⟨-, h⟩
  linarith

/-- **Large limits.** Let `n ≥ 3` and `3/4 ≤ c < 1`. Then `Θ = (n - 2)(4c - 2) / (1 - c)`, `δ = 1`
is safe, and for `0 < δ < 1`, `δ` is safe if and only if
`δ / (1 - δ) ≥ (n - 2)(4c - 2) / (1 - c)`. -/
theorem large_limits (n : ℕ) (hn : 3 ≤ n) (c : ℝ) (hc₁ : 3 / 4 ≤ c) (hc₂ : c < 1) :
    Theta n c = ((n : ℝ) - 2) * (4 * c - 2) / (1 - c) ∧ Safe n c 1 ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 →
        (Safe n c δ ↔ ((n : ℝ) - 2) * (4 * c - 2) / (1 - c) ≤ δ / (1 - δ)) := by
  have hlow := lower_of_large hn hc₁
  refine ⟨theta_large hn hc₁ hc₂, safe_one n (by linarith), fun δ hδ₀ hδ₁ => ?_⟩
  rw [← theta_large hn hc₁ hc₂, safe_iff hn hlow hc₂ (not_exceptional_of_large hc₁) hδ₀ hδ₁.le]
  exact threshold_le_iff_odds (theta_cases n hn c hlow hc₂).1 hδ₁

/-! ## The theorem -/

/-- **Main theorem.** Let `n ≥ 3`, `1 / (n - 1) ≤ c < 1` and `0 < δ ≤ 1`. If
`(n, c) ≠ (3, 1/2)`, then `δ` is safe for `(n, c)` if and only if `δ ≥ Θ / (1 + Θ)`. If
`(n, c) = (3, 1/2)`, then `δ` is safe. If `c ≥ 3/4`, then `δ` is safe if and only if `δ = 1` or
`δ / (1 - δ) ≥ (n - 2)(4c - 2) / (1 - c)`. -/
theorem reentry_shrinkage_threshold (n : ℕ) (hn : 3 ≤ n) (c : ℝ)
    (hc₁ : 1 / ((n : ℝ) - 1) ≤ c) (hc₂ : c < 1) (δ : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    (¬ (n = 3 ∧ c = 1 / 2) → (Safe n c δ ↔ Theta n c / (1 + Theta n c) ≤ δ)) ∧
    (n = 3 ∧ c = 1 / 2 → Safe n c δ) ∧
    (3 / 4 ≤ c →
      (Safe n c δ ↔ δ = 1 ∨ ((n : ℝ) - 2) * (4 * c - 2) / (1 - c) ≤ δ / (1 - δ))) := by
  refine ⟨fun hne => safe_iff hn hc₁ hc₂ hne hδ₀ hδ₁, ?_, fun hc => ?_⟩
  · rintro ⟨rfl, rfl⟩
    exact safe_exceptional hδ₀ hδ₁
  · obtain ⟨-, h1, h2⟩ := large_limits n hn c hc hc₂
    rcases hδ₁.eq_or_lt with h | h
    · subst h
      exact ⟨fun _ => Or.inl rfl, fun _ => h1⟩
    · rw [h2 δ hδ₀ h]
      exact ⟨Or.inr, fun h' => h'.resolve_left h.ne⟩

/-- **The least safe shrinkage.** Let `n ≥ 3`. For `1 / (n - 1) ≤ c < 1` with
`(n, c) ≠ (3, 1/2)`, the least safe `δ` in `(0, 1]` is `Θ / (1 + Θ)`. For fixed `n` it tends to `1`
as `c` tends to `1` from below. -/
theorem least_safe_shrinkage (n : ℕ) (hn : 3 ≤ n) :
    (∀ c : ℝ, 1 / ((n : ℝ) - 1) ≤ c → c < 1 → ¬ (n = 3 ∧ c = 1 / 2) →
      IsLeast {δ : ℝ | 0 < δ ∧ δ ≤ 1 ∧ Safe n c δ} (Theta n c / (1 + Theta n c))) ∧
    Tendsto (fun c : ℝ => sInf {δ : ℝ | 0 < δ ∧ δ ≤ 1 ∧ Safe n c δ}) (𝓝[<] 1) (𝓝 1) := by
  have hleast : ∀ c : ℝ, 1 / ((n : ℝ) - 1) ≤ c → c < 1 → ¬ (n = 3 ∧ c = 1 / 2) →
      IsLeast {δ : ℝ | 0 < δ ∧ δ ≤ 1 ∧ Safe n c δ} (Theta n c / (1 + Theta n c)) := by
    intro c hc₁ hc₂ hne
    have hΘ := (theta_cases n hn c hc₁ hc₂).1
    have h0 : 0 < Theta n c / (1 + Theta n c) := div_pos hΘ (by linarith)
    have h1 : Theta n c / (1 + Theta n c) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    refine ⟨⟨h0, h1, (safe_iff hn hc₁ hc₂ hne h0 h1).2 le_rfl⟩, ?_⟩
    rintro δ ⟨hδ₀, hδ₁, hs⟩
    exact (safe_iff hn hc₁ hc₂ hne hδ₀ hδ₁).1 hs
  refine ⟨hleast, ?_⟩
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  -- near `1` the least safe value is a quotient that is continuous at `c = 1`
  have hlim : Tendsto (fun c : ℝ => ((n : ℝ) - 2) * (4 * c - 2) /
      ((1 - c) + ((n : ℝ) - 2) * (4 * c - 2))) (𝓝[<] 1) (𝓝 1) := by
    have hden : (1 - (1 : ℝ)) + ((n : ℝ) - 2) * (4 * 1 - 2) ≠ 0 := by
      have : 0 < ((n : ℝ) - 2) * (4 * 1 - 2) := by nlinarith
      linarith
    have hcont : ContinuousAt (fun c : ℝ => ((n : ℝ) - 2) * (4 * c - 2) /
        ((1 - c) + ((n : ℝ) - 2) * (4 * c - 2))) 1 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) hden
    have hval : ((n : ℝ) - 2) * (4 * 1 - 2) / ((1 - 1) + ((n : ℝ) - 2) * (4 * 1 - 2)) = 1 := by
      rw [sub_self, zero_add]
      refine div_self ?_
      have : 0 < ((n : ℝ) - 2) * (4 * 1 - 2) := by nlinarith
      exact this.ne'
    have h := hcont.tendsto
    rw [hval] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (3 / 4 : ℝ) < 1 by norm_num)] with c hc
  have hc₁ := hc.1.le
  rw [(hleast c (lower_of_large hn hc₁) hc.2 (not_exceptional_of_large hc₁)).csInf_eq,
    theta_large hn hc₁ hc.2]
  have h1 : 0 < 1 - c := by linarith [hc.2]
  have h2 : 0 < ((n : ℝ) - 2) * (4 * c - 2) := mul_pos (by linarith) (by linarith)
  have h3 : (1 - c) + ((n : ℝ) - 2) * (4 * c - 2) ≠ 0 := by linarith
  have h4 : 1 + ((n : ℝ) - 2) * (4 * c - 2) / (1 - c) ≠ 0 := by positivity
  field_simp

end ShrinkageThresholdReentryUnderPositionL
