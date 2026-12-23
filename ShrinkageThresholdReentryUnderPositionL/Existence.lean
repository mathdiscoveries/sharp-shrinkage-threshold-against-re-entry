/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ShrinkageThresholdReentryUnderPositionL.Exchange
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Existence, uniqueness and continuity of the optimal portfolio

The full problem and the reduced problem are treated together, with a limit `b j` for each asset.
-/

@[expose] public section

namespace ShrinkageThresholdReentryUnderPositionL

open Matrix Filter Topology

variable {n : ℕ} {S R : Matrix (Fin n) (Fin n) ℝ} {c δ t : ℝ} {b μ : Fin n → ℝ}

/-! ## The shrunk matrix -/

theorem shrunk_mulVec (δ : ℝ) (R : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (j : Fin n) :
    (Shrunk δ R *ᵥ x) j = δ * x j + (1 - δ) * (R *ᵥ x) j := by
  simp [Shrunk, Matrix.add_mulVec, Matrix.smul_mulVec]

/-- Shrinkage by `0 ≤ δ ≤ 1` keeps a correlation matrix positive semidefinite. -/
theorem shrunk_posSemidef (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hR : IsCorr R) :
    (Shrunk δ R).PosSemidef :=
  (Matrix.PosSemidef.one.smul hδ₀).add (hR.1.smul (sub_nonneg.2 hδ₁))

/-- `S = δ I + (1 - δ) R` is positive definite for `0 < δ ≤ 1`. -/
theorem shrunk_posDef (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hR : IsCorr R) : (Shrunk δ R).PosDef :=
  (Matrix.PosDef.one.smul hδ₀).add_posSemidef (hR.1.smul (sub_nonneg.2 hδ₁))

/-- For a correlation matrix `R` and `δ ≤ 1`, the quadratic form of `S` is at least `δ` times the
sum of squares. -/
theorem shrunk_coercive (hδ₁ : δ ≤ 1) (hR : IsCorr R) (x : Fin n → ℝ) :
    δ * (x ⬝ᵥ x) ≤ x ⬝ᵥ Shrunk δ R *ᵥ x := by
  have h : 0 ≤ x ⬝ᵥ R *ᵥ x := by simpa using hR.1.dotProduct_mulVec_nonneg x
  have h' := mul_nonneg (sub_nonneg.2 hδ₁) h
  have : x ⬝ᵥ Shrunk δ R *ᵥ x = δ * (x ⬝ᵥ x) + (1 - δ) * (x ⬝ᵥ R *ᵥ x) := by
    simp [Shrunk, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add]
  linarith

/-! ## Existence -/

theorem continuous_obj (S : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ) (t : ℝ) :
    Continuous (obj S μ t) := by
  unfold obj dotProduct Matrix.mulVec dotProduct
  fun_prop

theorem isCompact_feasB (b : Fin n → ℝ) : IsCompact {w | FeasB b w} := by
  have h : {w | FeasB b w} = Set.Icc 0 b ∩ {w | (∑ j, w j) = 1} := by
    ext w
    simp only [FeasB, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Icc, Pi.le_def, Pi.zero_apply]
    exact ⟨fun h => ⟨⟨fun j => (h.2 j).1, fun j => (h.2 j).2⟩, h.1⟩,
      fun h => ⟨h.2, fun j => ⟨h.1.1 j, h.1.2 j⟩⟩⟩
  rw [h]
  exact isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)

theorem exists_isOptB (S : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ) (t : ℝ)
    (h : ∃ w, FeasB b w) : ∃ w, IsOptB b S μ t w := by
  obtain ⟨w, hw, hmax⟩ := (isCompact_feasB b).exists_isMaxOn h (continuous_obj S μ t).continuousOn
  exact ⟨w, hw, fun v hv => hmax hv⟩

/-- For `n ≥ 3` and `1 / (n - 1) ≤ c`, the equal-weight portfolio of all assets but one shows that
the reduced problem is feasible. -/
theorem exists_feasB_redCap (hn : 3 ≤ n) (hc : 1 / ((n : ℝ) - 1) ≤ c) (i : Fin n) :
    ∃ w, FeasB (redCap c i) w := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n - 1 := by linarith
  refine ⟨fun j => if j = i then 0 else 1 / ((n : ℝ) - 1), ?_, fun j => ?_⟩
  · rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), ite_eq_left rfl, add_zero,
      Finset.sum_congr rfl (fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj)), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
    field_simp
  · by_cases h : j = i
    · simp [redCap, h]
    · simp only [redCap, h, ite_false]
      exact ⟨by positivity, hc⟩

theorem FeasB.feas (hc : 0 ≤ c) {i : Fin n} {w : Fin n → ℝ} (h : FeasB (redCap c i) w) :
    Feas c w := by
  refine ⟨h.1, fun j => ⟨(h.2 j).1, (h.2 j).2.trans ?_⟩⟩
  unfold redCap
  split_ifs <;> simp [hc]

theorem FeasB.apply_self {i : Fin n} {w : Fin n → ℝ} (h : FeasB (redCap c i) w) : w i = 0 :=
  le_antisymm (by simpa [redCap] using (h.2 i).2) (h.2 i).1

theorem Feas.feasB {i : Fin n} {w : Fin n → ℝ} (h : Feas c w) (hi : w i = 0) :
    FeasB (redCap c i) w := by
  refine ⟨h.1, fun j => ⟨(h.2 j).1, ?_⟩⟩
  by_cases hj : j = i
  · simp [redCap, hj, hi]
  · simpa [redCap, hj] using (h.2 j).2

/-! ## Stability and uniqueness -/

/-- Two optimal portfolios at `t` and `t'` satisfy
`(w' - w)ᵀ S (w' - w) ≤ (t' - t) μᵀ(w' - w)`. -/
theorem isOptB_stability (hS : S.IsSymm) {t' : ℝ} {w w' : Fin n → ℝ} (h : IsOptB b S μ t w)
    (h' : IsOptB b S μ t' w') :
    (w' - w) ⬝ᵥ S *ᵥ (w' - w) ≤ (t' - t) * (μ ⬝ᵥ (w' - w)) := by
  have h1 := h.grad_dot_nonpos hS h'.1
  have h2 := h'.grad_dot_nonpos hS h.1
  have e : ∀ (s : ℝ) (x y : Fin n → ℝ),
      grad S μ s x ⬝ᵥ y = s * (μ ⬝ᵥ y) - (S *ᵥ x) ⬝ᵥ y := by
    intro s x y
    have : grad S μ s x = s • μ - S *ᵥ x := rfl
    rw [this, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [e] at h1 h2
  have h3 : w - w' = -(w' - w) := (neg_sub _ _).symm
  rw [h3, dotProduct_neg, dotProduct_neg] at h2
  have h4 : (w' - w) ⬝ᵥ S *ᵥ (w' - w) = (S *ᵥ w') ⬝ᵥ (w' - w) - (S *ᵥ w) ⬝ᵥ (w' - w) := by
    rw [dotProduct_comm, Matrix.mulVec_sub, sub_dotProduct]
  rw [h4]
  linarith

theorem isOptB_unique (hS : S.PosDef) {w w' : Fin n → ℝ} (h : IsOptB b S μ t w)
    (h' : IsOptB b S μ t w') : w' = w := by
  by_contra hne
  have h1 := isOptB_stability (isSymm_of_posSemidef hS.posSemidef) h h'
  have h2 := hS.dotProduct_mulVec_pos (sub_ne_zero.2 hne)
  simp only [star_trivial] at h2
  linarith [h1, h2, show (t - t) * (μ ⬝ᵥ (w' - w)) = 0 by ring]

/-- Let `n ≥ 3`, `1 / (n - 1) ≤ c`, `0 < δ ≤ 1` and let `R` be a correlation matrix. Then
`S = δ I + (1 - δ) R` is positive definite, and for all `μ` and every real `t` there is exactly one
optimal portfolio. -/
theorem existsUnique_isOpt (n : ℕ) (hn : 3 ≤ n) (c : ℝ) (hc : 1 / ((n : ℝ) - 1) ≤ c) (δ : ℝ)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (R : Matrix (Fin n) (Fin n) ℝ) (hR : IsCorr R) (μ : Fin n → ℝ)
    (t : ℝ) :
    (Shrunk δ R).PosDef ∧ ∃! w, IsOpt c (Shrunk δ R) μ t w := by
  have hS := shrunk_posDef hδ₀ hδ₁ hR
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hc0 : 0 ≤ c := le_trans (one_div_nonneg.2 (by linarith)) hc
  obtain ⟨v, hv⟩ := exists_feasB_redCap hn hc ⟨0, by omega⟩
  obtain ⟨w, hw⟩ := exists_isOptB (b := fun _ => c) (Shrunk δ R) μ t ⟨v, hv.feas hc0⟩
  exact ⟨hS, w, hw, fun w' hw' => isOptB_unique hS hw hw'⟩

/-- For `n ≥ 3`, `1 / (n - 1) ≤ c` and positive definite `S`, the reduced problem, in which asset
`i` is not held, has exactly one optimal portfolio. -/
theorem existsUnique_reduced (hn : 3 ≤ n) (hc : 1 / ((n : ℝ) - 1) ≤ c) (hS : S.PosDef)
    (μ : Fin n → ℝ) (i : Fin n) (t : ℝ) : ∃! v, IsOptB (redCap c i) S μ t v := by
  obtain ⟨v, hv⟩ := exists_isOptB S μ t (exists_feasB_redCap hn hc i)
  exact ⟨v, hv, fun v' hv' => isOptB_unique hS hv hv'⟩

/-! ## Continuity -/

theorem FeasB.le_one {w : Fin n → ℝ} (h : FeasB b w) (j : Fin n) : w j ≤ 1 := by
  rw [← h.1]
  exact Finset.single_le_sum (fun l _ => (h.2 l).1) (Finset.mem_univ j)

/-- If `S` is symmetric and `xᵀSx ≥ δ xᵀx` for all `x` and some `δ > 0`, the optimal portfolio
depends continuously on `t`. -/
theorem continuous_isOptB (hS : S.IsSymm) (hδ : 0 < δ)
    (hco : ∀ x : Fin n → ℝ, δ * (x ⬝ᵥ x) ≤ x ⬝ᵥ S *ᵥ x) {v : ℝ → Fin n → ℝ}
    (hv : ∀ t, IsOptB b S μ t (v t)) : Continuous v := by
  refine continuous_pi fun j => continuous_iff_continuousAt.2 fun t => ?_
  set K := ∑ l, |μ l| with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun l _ => abs_nonneg _
  have key : ∀ s, |v s j - v t j| ≤ Real.sqrt (K / δ * |s - t|) := by
    intro s
    refine Real.abs_le_sqrt ?_
    have h1 := (hco _).trans (isOptB_stability hS (hv t) (hv s))
    have h2 : (v s j - v t j) ^ 2 ≤ (v s - v t) ⬝ᵥ (v s - v t) := by
      have := Finset.single_le_sum (f := fun l => (v s - v t) l * (v s - v t) l)
        (fun l _ => mul_self_nonneg _) (Finset.mem_univ j)
      simpa [dotProduct, sq] using this
    have h3 : |μ ⬝ᵥ (v s - v t)| ≤ K := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      rw [abs_mul]
      refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩)
      · have := (hv t).1.le_one l
        have := ((hv s).1.2 l).1
        simp only [Pi.sub_apply]
        linarith
      · have := (hv s).1.le_one l
        have := ((hv t).1.2 l).1
        simp only [Pi.sub_apply]
        linarith
    have h4 : (s - t) * (μ ⬝ᵥ (v s - v t)) ≤ |s - t| * K := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    nlinarith
  have hlim : Tendsto (fun s => Real.sqrt (K / δ * |s - t|)) (𝓝 t) (𝓝 0) := by
    have : Continuous fun s => Real.sqrt (K / δ * |s - t|) := by fun_prop
    simpa using this.tendsto t
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun s => by simpa [Real.dist_eq] using key s) hlim

end ShrinkageThresholdReentryUnderPositionL
