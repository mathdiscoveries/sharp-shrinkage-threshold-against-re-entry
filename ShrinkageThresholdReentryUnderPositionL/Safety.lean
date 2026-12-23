/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import ShrinkageThresholdReentryUnderPositionL.EntryGap
public import ShrinkageThresholdReentryUnderPositionL.Slopes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-way exit at and above the threshold

Let `n ≥ 3`, `1 / (n - 1) ≤ c < 1` and let `R` be a correlation matrix. For
`Θ / (1 + Θ) ≤ δ ≤ 1` the entry gap is nonincreasing in `t`. An asset with zero optimal weight at
some `t₀ > 0` then has zero optimal weight at every `t ≥ t₀`. The case `δ = 1` is included.
-/

@[expose] public section

namespace ShrinkageThresholdReentryUnderPositionL

open Matrix Filter Topology

variable {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} {c δ : ℝ} {μ : Fin n → ℝ} {i : Fin n}

/-- For `t ≠ t'`, the value at time `0` of the affine function that is `v` at `t` and `v'` at
`t'`. -/
noncomputable def extrapolate (t t' : ℝ) (v v' : Fin n → ℝ) : Fin n → ℝ :=
  (t' - t)⁻¹ • (t' • v - t • v')

theorem extrapolate_apply (t t' : ℝ) (v v' : Fin n → ℝ) (a : Fin n) :
    extrapolate t t' v v' a = (t' - t)⁻¹ * (t' * v a - t * v' a) := by
  simp [extrapolate]

theorem mulVec_extrapolate (S : Matrix (Fin n) (Fin n) ℝ) (t t' : ℝ) (v v' : Fin n → ℝ)
    (a : Fin n) : (S *ᵥ extrapolate t t' v v') a =
      (t' - t)⁻¹ * (t' * (S *ᵥ v) a - t * (S *ᵥ v') a) := by
  simp [extrapolate, Matrix.mulVec_smul, Matrix.mulVec_sub]

theorem extrapolate_eq {t t' : ℝ} (h : t < t') {v v' : Fin n → ℝ} {a : Fin n} {x : ℝ}
    (hv : v a = x) (hv' : v' a = x) : extrapolate t t' v v' a = x := by
  have : t' - t ≠ 0 := (sub_pos.2 h).ne'
  rw [extrapolate_apply, hv, hv']
  field_simp

/-- Formula (1): between `t` and `t'` the quantity `(1/t)(g i - g j)` changes by the slope
`(S w₀) j - (S w₀) i` times the change of `1/t`. -/
theorem gap_difference (S : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ) {t t' : ℝ} (ht : 0 < t)
    (htt : t < t') (v v' : Fin n → ℝ) (i j : Fin n) :
    t⁻¹ * (grad S μ t v i - grad S μ t v j) - t'⁻¹ * (grad S μ t' v' i - grad S μ t' v' j) =
      (t⁻¹ - t'⁻¹) * ((S *ᵥ extrapolate t t' v v') j - (S *ᵥ extrapolate t t' v v') i) := by
  have h1 : t' - t ≠ 0 := (sub_pos.2 htt).ne'
  have h2 : t' ≠ 0 := (ht.trans htt).ne'
  have h3 := ht.ne'
  rw [mulVec_extrapolate, mulVec_extrapolate]
  unfold grad
  field_simp
  ring

/-- If the assets of `U` are at the limit `c` and one more asset is held, then `c |U| < 1`. -/
theorem capped_card_lt {b v : Fin n → ℝ} (hv : FeasB b v) {U : Finset (Fin n)}
    (hU : ∀ a ∈ U, v a = c) {k : Fin n} (hk : k ∉ U) (hpos : 0 < v k) : c * U.card < 1 := by
  have h1 : ∑ a ∈ insert k U, v a ≤ ∑ a, v a :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ => (hv.2 a).1
  rw [Finset.sum_insert hk, Finset.sum_congr rfl hU, Finset.sum_const, nsmul_eq_mul, hv.1] at h1
  linarith

/-- Let `n ≥ 3`, `1 / (n - 1) ≤ c < 1`, `0 < δ ≤ 1`, `(1 - δ) Θ ≤ δ` and let `R` be a correlation
matrix. The entry gap does not increase between two times `0 < t < t'` at which the reduced optimal
portfolio has the same pattern. -/
theorem entryGap_le_of_samePattern (hn : 3 ≤ n) (hc₁ : 1 / ((n : ℝ) - 1) ≤ c) (hc₂ : c < 1)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hΘ : (1 - δ) * Theta n c ≤ δ) (hR : IsCorr R) {t t' : ℝ}
    (ht : 0 < t) (htt : t < t') {v v' : Fin n → ℝ}
    (hv : IsOptB (redCap c i) (Shrunk δ R) μ t v)
    (hv' : IsOptB (redCap c i) (Shrunk δ R) μ t' v') (hp : SamePattern (redCap c i) v v') :
    entryGap (Shrunk δ R) μ i t' v' ≤ entryGap (Shrunk δ R) μ i t v := by
  classical
  have hS := isSymm_of_posSemidef (shrunk_posSemidef hδ₀.le hδ₁ hR)
  have hvi := hv.1.apply_self
  have hvi' := hv'.1.apply_self
  have hcap : ∀ a, a ≠ i → redCap c i a = c := fun a ha => by simp [redCap, ha]
  set w₀ := extrapolate t t' v v' with hw₀
  -- it is enough to find one asset `j` with a nonnegative slope
  have key : ∀ j, minHeld (grad (Shrunk δ R) μ t v) v ≤ grad (Shrunk δ R) μ t v j →
      minHeld (grad (Shrunk δ R) μ t' v') v' = grad (Shrunk δ R) μ t' v' j →
      0 ≤ (Shrunk δ R *ᵥ w₀) j - (Shrunk δ R *ᵥ w₀) i →
      entryGap (Shrunk δ R) μ i t' v' ≤ entryGap (Shrunk δ R) μ i t v := by
    intro j h1 h2 h3
    have h4 := gap_difference (Shrunk δ R) μ ht htt v v' i j
    have h5 : 0 ≤ t⁻¹ - t'⁻¹ := sub_nonneg.2 (inv_anti₀ ht htt.le)
    have h6 := mul_nonneg h5 h3
    have h7 := mul_le_mul_of_nonneg_left h1 (inv_pos.2 ht).le
    unfold entryGap
    rw [h2]
    linarith
  -- a choice of `U` and `F` that contains all assets held is a piece
  have piece : ∀ (U F : Finset (Fin n)) (q : ℝ), Disjoint U F → F.Nonempty →
      (∀ a ∈ U, a ≠ i ∧ v a = c) → (∀ a, a ∉ U → a ∉ F → v a = 0) →
      (∀ j ∈ F, (Shrunk δ R *ᵥ w₀) j = q) → IsPiece c δ R U F w₀ q := by
    intro U F q h1 h2 h3 h4 h5
    refine ⟨h1, h2, fun a ha => ?_, fun a ha ha' => ?_, ?_, h5⟩
    · obtain ⟨hai, hac⟩ := h3 a ha
      refine extrapolate_eq htt hac ?_
      have := (hp a).2.1
      rw [hcap a hai] at this
      exact this hac
    · exact extrapolate_eq htt (h4 a ha ha') ((hp a).1.1 (h4 a ha ha'))
    · have h6 : t' - t ≠ 0 := (sub_pos.2 htt).ne'
      simp only [hw₀, extrapolate_apply]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hv.1.1,
        hv'.1.1]
      field_simp
  set U := Finset.univ.filter fun a => a ≠ i ∧ v a = c with hU
  set F := Finset.univ.filter fun a => 0 < v a ∧ v a < c with hF
  have hUmem : ∀ a, a ∈ U ↔ a ≠ i ∧ v a = c := fun a => by simp [hU]
  have hFmem : ∀ a, a ∈ F ↔ 0 < v a ∧ v a < c := fun a => by simp [hF]
  have hzero : ∀ a, a ∉ U → a ∉ F → v a = 0 := by
    intro a h1 h2
    rw [hUmem, not_and] at h1
    rw [hFmem, not_and] at h2
    by_cases hai : a = i
    · rw [hai, hvi]
    by_contra h0
    have h3 := h2 (lt_of_le_of_ne (hv.1.2 a).1 (Ne.symm h0))
    exact h3 (lt_of_le_of_ne ((hv.1.2 a).2.trans_eq (hcap a hai)) (h1 hai))
  have hiU : i ∉ U := fun h => ((hUmem i).1 h).1 rfl
  obtain ⟨l, hl, hlv, hlmin⟩ := minHeld_spec hv.1 (grad (Shrunk δ R) μ t v)
  obtain ⟨l', hl', hlv', hlmin'⟩ := minHeld_spec hv'.1 (grad (Shrunk δ R) μ t' v')
  have hheld : ∀ a, 0 < v a → 0 < v' a := fun a ha =>
    lt_of_le_of_ne (hv'.1.2 a).1 fun e => ha.ne' ((hp a).1.2 e.symm)
  rcases F.eq_empty_or_nonempty with hFe | hFn
  · -- no free asset: every asset held is at the limit
    have hl0 : 0 < v l' := lt_of_le_of_ne (hv.1.2 l').1 fun e => hl'.ne' ((hp l').1.1 e.symm)
    have hli : l' ≠ i := fun e => hl0.ne' (e ▸ hvi)
    have hlU : l' ∈ U := by
      by_contra h
      exact hl0.ne' (hzero l' h (by simp [hFe]))
    have hP := piece (U.erase l') {l'} ((Shrunk δ R *ᵥ w₀) l')
      (Finset.disjoint_singleton_right.2 (Finset.notMem_erase l' U))
      (Finset.singleton_nonempty l') (fun a ha => (hUmem a).1 (Finset.mem_of_mem_erase ha))
      (fun a h1 h2 => hzero a
        (fun h => h1 (Finset.mem_erase.2 ⟨fun e => h2 (Finset.mem_singleton.2 e), h⟩))
        (by simp [hFe]))
      (fun j hj => by rw [Finset.mem_singleton.1 hj])
    refine key l' (hlv ▸ hlmin l' hl0) hlv' ?_
    exact hP.slope_nonneg hn hc₁ hc₂ hδ₀ hδ₁ hΘ hR
      (capped_card_lt hv.1 (fun a ha => ((hUmem a).1 (Finset.mem_of_mem_erase ha)).2)
        (Finset.notMem_erase l' U) hl0)
      (fun h => hiU (Finset.mem_of_mem_erase h)) (fun h => hli (Finset.mem_singleton.1 h).symm)
  · -- a free asset has the least gradient among the assets held, at both times
    obtain ⟨j, hj⟩ := hFn
    have hlt : ∀ a ∈ F, a ≠ i ∧ v a < redCap c i a ∧ v' a < redCap c i a := by
      intro a ha
      obtain ⟨h1, h2⟩ := (hFmem a).1 ha
      have hai : a ≠ i := fun e => h1.ne' (e ▸ hvi)
      have h3 : v a < redCap c i a := by rwa [hcap a hai]
      exact ⟨hai, h3, lt_of_le_of_ne (hv'.1.2 a).2 fun e => h3.ne ((hp a).2.2 e)⟩
    have hgeq : ∀ a ∈ F, grad (Shrunk δ R) μ t v a = grad (Shrunk δ R) μ t v j ∧
        grad (Shrunk δ R) μ t' v' a = grad (Shrunk δ R) μ t' v' j := by
      intro a ha
      have pa := ((hFmem a).1 ha).1
      have pj := ((hFmem j).1 hj).1
      exact ⟨le_antisymm (hv.exchange hS pj (hlt a ha).2.1) (hv.exchange hS pa (hlt j hj).2.1),
        le_antisymm (hv'.exchange hS (hheld j pj) (hlt a ha).2.2)
          (hv'.exchange hS (hheld a pa) (hlt j hj).2.2)⟩
    have hfree : ∀ a ∈ F, (Shrunk δ R *ᵥ w₀) a = (Shrunk δ R *ᵥ w₀) j := by
      intro a ha
      obtain ⟨h1, h2⟩ := hgeq a ha
      unfold grad at h1 h2
      rw [hw₀, mulVec_extrapolate, mulVec_extrapolate]
      congr 1
      have h3 : (Shrunk δ R *ᵥ v) a = (Shrunk δ R *ᵥ v) j + t * μ a - t * μ j := by linarith
      have h4 : (Shrunk δ R *ᵥ v') a = (Shrunk δ R *ᵥ v') j + t' * μ a - t' * μ j := by
        linarith
      rw [h3, h4]
      ring
    have hdis : Disjoint U F := Finset.disjoint_left.2 fun a h1 h2 =>
      ((hFmem a).1 h2).2.ne ((hUmem a).1 h1).2
    have hP := piece U F _ hdis ⟨j, hj⟩ (fun a ha => (hUmem a).1 ha) hzero hfree
    have pj := ((hFmem j).1 hj).1
    refine key j (hlv ▸ hlmin j pj) ?_ ?_
    · rw [hlv']
      exact le_antisymm (hlmin' j (hheld j pj)) (hv'.exchange hS hl' (hlt j hj).2.2)
    · exact hP.slope_nonneg hn hc₁ hc₂ hδ₀ hδ₁ hΘ hR
        (capped_card_lt hv.1 (fun a ha => ((hUmem a).1 ha).2) (Finset.disjoint_right.1 hdis hj) pj)
        hiU (fun h => ((hFmem i).1 h).1.ne' hvi)

/-- Let `n ≥ 3`, `1 / (n - 1) ≤ c < 1`, `0 < δ ≤ 1`, `(1 - δ) Θ ≤ δ` and let `R` be a correlation
matrix. The entry gap is nonincreasing in `t > 0`, that is, nondecreasing in `1/t`. -/
theorem entryGap_antitoneOn (hn : 3 ≤ n) (hc₁ : 1 / ((n : ℝ) - 1) ≤ c) (hc₂ : c < 1)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hΘ : (1 - δ) * Theta n c ≤ δ) (hR : IsCorr R)
    {v : ℝ → Fin n → ℝ} (hv : ∀ t, IsOptB (redCap c i) (Shrunk δ R) μ t (v t)) :
    AntitoneOn (fun t => entryGap (Shrunk δ R) μ i t (v t)) (Set.Ioi 0) := by
  have hS := isSymm_of_posSemidef (shrunk_posSemidef hδ₀.le hδ₁ hR)
  refine antitoneOn_of_pieces
    (continuousOn_entryGap hS hv (continuous_isOptB hS hδ₀ (shrunk_coercive hδ₁ hR) hv) i)
    (fun t => fun j => ((v t j = 0, v t j = redCap c i j) : Prop × Prop)) ?_
  intro t t' ht htt hpat
  refine entryGap_le_of_samePattern hn hc₁ hc₂ hδ₀ hδ₁ hΘ hR ht htt (hv t) (hv t') fun j => ?_
  have h := Prod.ext_iff.1 (congrFun hpat j)
  exact ⟨iff_of_eq h.1, iff_of_eq h.2⟩

set_option linter.unusedVariables false in
/-- **One-way exit.** Let `n ≥ 3`, `1 / (n - 1) ≤ c < 1`, `(n, c) ≠ (3, 1/2)` and
`Θ / (1 + Θ) ≤ δ ≤ 1`. For every correlation matrix `R`, all `μ` and every asset `i`, if the
optimal weight of asset `i` is zero at some `t₀ > 0`, it is zero at every `t ≥ t₀`. The proof does
not use `(n, c) ≠ (3, 1/2)`. -/
theorem one_way_exit (n : ℕ) (hn : 3 ≤ n) (c : ℝ) (hc₁ : 1 / ((n : ℝ) - 1) ≤ c) (hc₂ : c < 1)
    (hne : ¬ (n = 3 ∧ c = 1 / 2)) (δ : ℝ) (hδ : Theta n c / (1 + Theta n c) ≤ δ) (hδ₁ : δ ≤ 1)
    (R : Matrix (Fin n) (Fin n) ℝ) (hR : IsCorr R) (μ : Fin n → ℝ) (i : Fin n) (t₀ t : ℝ)
    (ht₀ : 0 < t₀) (ht : t₀ ≤ t) (w₀ w : Fin n → ℝ) (hw₀ : IsOpt c (Shrunk δ R) μ t₀ w₀)
    (hw : IsOpt c (Shrunk δ R) μ t w) (hi : w₀ i = 0) : w i = 0 := by
  have hΘ0 := (theta_cases n hn c hc₁ hc₂).1
  have hδ₀ : 0 < δ := lt_of_lt_of_le (div_pos hΘ0 (by linarith)) hδ
  have hS := shrunk_posDef hδ₀ hδ₁ hR
  have hc := (limit_pos hn hc₁).le
  choose v hv _ using fun t => existsUnique_reduced hn hc₁ hS μ i t
  have hanti := entryGap_antitoneOn hn hc₁ hc₂ hδ₀ hδ₁ ((threshold_le_iff hΘ0).1 hδ) hR hv
  have ht' : 0 < t := ht₀.trans_le ht
  rw [weight_eq_zero_iff hS hc ht' (hv t) hw]
  exact (hanti ht₀ ht' ht).trans ((weight_eq_zero_iff hS hc ht₀ (hv t₀) hw₀).1 hi)

end ShrinkageThresholdReentryUnderPositionL
