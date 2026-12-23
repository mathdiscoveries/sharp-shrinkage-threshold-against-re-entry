/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ShrinkageThresholdReentryUnderPositionL.Existence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# The entry gap

Fix an asset `i`. The reduced problem is the same problem with the weight of asset `i` fixed at `0`.
Let `v` be its optimal portfolio at `t > 0` and `g = tμ - Sv`. The entry gap is
`(1/t) (g i - min {g j : v j > 0})`. For positive definite `S` and `c ≥ 0`, asset `i` has weight
zero in the full problem if and only if the entry gap is at most `0`. For symmetric `S`, the entry
gap is continuous in `t > 0` whenever `v` is.
-/

@[expose] public section

namespace ShrinkageThresholdReentryUnderPositionL

open Matrix Filter Topology

variable {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} {c δ t : ℝ} {b μ : Fin n → ℝ} {i : Fin n}

/-- The infimum of `g` over the assets held by `v`. It is attained whenever `v` is feasible
(`minHeld_spec`). -/
noncomputable def minHeld (g v : Fin n → ℝ) : ℝ :=
  sInf (g '' {j | 0 < v j})

/-- The entry gap of asset `i` at `t`, for the optimal portfolio `v` of the reduced problem. -/
noncomputable def entryGap (S : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ) (i : Fin n) (t : ℝ)
    (v : Fin n → ℝ) : ℝ :=
  t⁻¹ * (grad S μ t v i - minHeld (grad S μ t v) v)

theorem minHeld_spec {v : Fin n → ℝ} (h : FeasB b v) (g : Fin n → ℝ) :
    ∃ l, 0 < v l ∧ minHeld g v = g l ∧ ∀ j, 0 < v j → g l ≤ g j := by
  obtain ⟨l, hl, hmin⟩ := h.exists_min g
  refine ⟨l, hl, IsLeast.csInf_eq ⟨⟨l, hl, rfl⟩, ?_⟩, hmin⟩
  rintro _ ⟨j, hj, rfl⟩
  exact hmin j hj

theorem entryGap_nonpos_iff (ht : 0 < t) (v : Fin n → ℝ) :
    entryGap S μ i t v ≤ 0 ↔ grad S μ t v i ≤ minHeld (grad S μ t v) v := by
  rw [entryGap]
  constructor
  · intro h
    by_contra hcon
    linarith [mul_pos (inv_pos.2 ht) (sub_pos.2 (not_le.1 hcon))]
  · intro h
    exact mul_nonpos_iff.2 (Or.inl ⟨(inv_pos.2 ht).le, sub_nonpos.2 h⟩)

/-! ## Lemma 1 -/

/-- If the full problem gives asset `i` weight zero, its optimal portfolio is also optimal in the
reduced problem. -/
theorem IsOpt.reduced (hc : 0 ≤ c) {w : Fin n → ℝ} (hw : IsOpt c S μ t w) (hi : w i = 0) :
    IsOptB (redCap c i) S μ t w :=
  ⟨hw.1.feasB hi, fun v hv => hw.2 v (hv.feas hc)⟩

/-- If no held asset `l` has `g l < g i`, the reduced optimal portfolio is optimal in the full
problem. -/
theorem IsOptB.full (hS : S.PosSemidef) (hc : 0 ≤ c) {v : Fin n → ℝ}
    (hv : IsOptB (redCap c i) S μ t v)
    (h : ∀ l, 0 < v l → grad S μ t v i ≤ grad S μ t v l) : IsOpt c S μ t v := by
  refine (isOptB_iff_exchange (b := fun _ => c) hS (hv.1.feas hc)).2 fun a l ha hl => ?_
  by_cases hai : a = i
  · rw [hai]
    exact h l hl
  · exact hv.exchange (isSymm_of_posSemidef hS) hl (by simpa [redCap, hai] using ha)

/-- **Lemma 1.** For positive definite `S`, `c ≥ 0` and `t > 0`, the optimal weight of asset `i` is
zero if and only if the entry gap at `t` is at most zero. -/
theorem weight_eq_zero_iff (hS : S.PosDef) (hc : 0 ≤ c) (ht : 0 < t) {v w : Fin n → ℝ}
    (hv : IsOptB (redCap c i) S μ t v) (hw : IsOpt c S μ t w) :
    w i = 0 ↔ entryGap S μ i t v ≤ 0 := by
  obtain ⟨l, hl, hlv, hmin⟩ := minHeld_spec hv.1 (grad S μ t v)
  rw [entryGap_nonpos_iff ht, hlv]
  constructor
  · intro hi
    have e : w = v := isOptB_unique hS hv (hw.reduced hc hi)
    subst e
    by_cases h : w i < c
    · exact hw.exchange (isSymm_of_posSemidef hS.posSemidef) hl h
    · have := (hw.1.2 l).2
      linarith
  · intro h
    have hv' := hv.full hS.posSemidef hc fun j hj => h.trans (hmin j hj)
    have e : w = v := isOptB_unique (b := fun _ => c) hS hv' hw
    rw [e]
    exact hv.1.apply_self

/-- If some held asset `l` of the reduced optimal portfolio has `g l < g i`, asset `i` is held in
the full problem. -/
theorem weight_pos_of_gap (hS : S.PosDef) (hc : 0 ≤ c) {v w : Fin n → ℝ}
    (hv : IsOptB (redCap c i) S μ t v) (hw : IsOpt c S μ t w) {l : Fin n} (hl : 0 < v l)
    (h : grad S μ t v l < grad S μ t v i) : 0 < w i := by
  refine lt_of_le_of_ne (hw.1.2 i).1 fun hi => ?_
  have e : w = v := isOptB_unique hS hv (hw.reduced hc hi.symm)
  subst e
  by_cases h' : w i < c
  · exact absurd (hw.exchange (isSymm_of_posSemidef hS.posSemidef) hl h') (not_le.2 h)
  · have := (hw.1.2 l).2
    linarith

/-! ## Lemma 2 -/

theorem continuous_grad {v : ℝ → Fin n → ℝ} (hv : Continuous v) (j : Fin n) :
    Continuous fun t => grad S μ t (v t) j := by
  unfold grad Matrix.mulVec dotProduct
  fun_prop

/-- If every asset held at `t₀` is held at `t`, the least gradient of a held asset changes by at
most the largest change of a gradient. -/
theorem minHeld_sub_le (hS : S.IsSymm) {t₀ t E : ℝ} {v₀ v : Fin n → ℝ}
    (hv₀ : IsOptB b S μ t₀ v₀) (hv : IsOptB b S μ t v) (hsub : ∀ j, 0 < v₀ j → 0 < v j)
    (hE : ∀ j, |grad S μ t v j - grad S μ t₀ v₀ j| ≤ E) :
    |minHeld (grad S μ t v) v - minHeld (grad S μ t₀ v₀) v₀| ≤ E := by
  obtain ⟨l₀, hl₀, e₀, hmin₀⟩ := minHeld_spec hv₀.1 (grad S μ t₀ v₀)
  obtain ⟨l, hl, e, hmin⟩ := minHeld_spec hv.1 (grad S μ t v)
  rw [e₀, e, abs_le]
  constructor
  · -- some asset held at `t₀` has gradient at `t` at most that of `l`
    obtain ⟨a, ha, hal⟩ : ∃ a, 0 < v₀ a ∧ grad S μ t v a ≤ grad S μ t v l := by
      by_cases h : 0 < v₀ l
      · exact ⟨l, h, le_rfl⟩
      by_contra hcon
      push Not at hcon
      have hcap : ∀ a, v₀ a ≤ v a := by
        intro a
        rcases (hv₀.1.2 a).1.eq_or_lt with h0 | h0
        · rw [← h0]
          exact (hv.1.2 a).1
        · by_contra hlt
          push Not at hlt
          exact absurd (hv.exchange hS hl (hlt.trans_le (hv₀.1.2 a).2)) (not_le.2 (hcon a h0))
      have hlt : ∑ a, v₀ a < ∑ a, v a :=
        Finset.sum_lt_sum (fun a _ => hcap a) ⟨l, Finset.mem_univ l, (not_lt.1 h).trans_lt hl⟩
      rw [hv₀.1.1, hv.1.1] at hlt
      exact lt_irrefl _ hlt
    have h1 := (abs_le.1 (hE a)).1
    have h2 := hmin₀ a ha
    linarith
  · have h1 := (abs_le.1 (hE l₀)).2
    have h2 := hmin l₀ (hsub l₀ hl₀)
    linarith

/-- **Lemma 2.** If `S` is symmetric and the optimal portfolio is continuous in `t`, the entry gap
is continuous on `(0, ∞)`. -/
theorem continuousOn_entryGap (hS : S.IsSymm) {v : ℝ → Fin n → ℝ}
    (hv : ∀ t, IsOptB b S μ t (v t)) (hcont : Continuous v) (i : Fin n) :
    ContinuousOn (fun t => entryGap S μ i t (v t)) (Set.Ioi 0) := by
  have hmin : Continuous fun t => minHeld (grad S μ t (v t)) (v t) := by
    refine continuous_iff_continuousAt.2 fun t₀ => ?_
    have hsub : ∀ᶠ t in 𝓝 t₀, ∀ j, 0 < v t₀ j → 0 < v t j := by
      refine eventually_all.2 fun j => ?_
      by_cases h : 0 < v t₀ j
      · filter_upwards [((continuous_apply j).comp hcont).continuousAt.eventually
          (lt_mem_nhds h)] with t ht _ using ht
      · exact Eventually.of_forall fun t h' => absurd h' h
    have hlim : Tendsto
        (fun t => ∑ j, |grad S μ t (v t) j - grad S μ t₀ (v t₀) j|) (𝓝 t₀) (𝓝 0) := by
      have hc : Continuous fun t => ∑ j, |grad S μ t (v t) j - grad S μ t₀ (v t₀) j| :=
        continuous_finsetSum _ fun j _ => ((continuous_grad hcont j).sub continuous_const).abs
      simpa using hc.tendsto t₀
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
    filter_upwards [hsub] with t ht
    rw [Real.dist_eq]
    exact minHeld_sub_le hS (hv t₀) (hv t) ht fun j =>
      Finset.single_le_sum (f := fun j => |grad S μ t (v t) j - grad S μ t₀ (v t₀) j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  refine ContinuousOn.mul (continuousOn_inv₀.mono fun t ht => (Set.mem_Ioi.1 ht).ne') ?_
  exact ((continuous_grad hcont i).sub hmin).continuousOn

/-! ## Pieces -/

/-- Two portfolios have the same assets at zero and the same assets at their limits. -/
def SamePattern (b v v' : Fin n → ℝ) : Prop :=
  ∀ j, (v j = 0 ↔ v' j = 0) ∧ (v j = b j ↔ v' j = b j)

/-- **Convex combinations within a piece.** Let `S` be positive semidefinite, let `v` be optimal at
`t` and `v'` optimal at `t'`, and let `v` and `v'` have the same pattern. For `x, y > 0` with
`x + y = 1`, the portfolio `x v + y v'` is optimal at `x t + y t'` and has the same pattern. If the
optimal portfolio is unique at every time, as for positive definite `S`, each piece is therefore an
interval on which the portfolio is affine. -/
theorem piece_affine (hS : S.PosSemidef) {t t' : ℝ} {v v' : Fin n → ℝ} (h : IsOptB b S μ t v)
    (h' : IsOptB b S μ t' v') (hp : SamePattern b v v') {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : x + y = 1) :
    IsOptB b S μ (x * t + y * t') (x • v + y • v') ∧ SamePattern b v (x • v + y • v') := by
  have hy' : y = 1 - x := by linarith
  have hzero : ∀ j, (x • v + y • v') j = 0 ↔ v j = 0 := by
    intro j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor
    · intro e
      have h1 := mul_nonneg hx.le (h.1.2 j).1
      have h2 := mul_nonneg hy.le (h'.1.2 j).1
      have h3 : x * v j = 0 := by linarith
      exact (mul_eq_zero.1 h3).resolve_left hx.ne'
    · intro e
      rw [e, (hp j).1.1 e]
      ring
  have hcap : ∀ j, (x • v + y • v') j = b j ↔ v j = b j := by
    intro j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor
    · intro e
      have h1 := mul_nonneg hx.le (sub_nonneg.2 (h.1.2 j).2)
      have h2 := mul_nonneg hy.le (sub_nonneg.2 (h'.1.2 j).2)
      have h3 : x * (b j - v j) = 0 := by
        have : x * (b j - v j) + y * (b j - v' j) = 0 := by
          rw [hy'] at e ⊢
          linarith
        linarith
      linarith [(mul_eq_zero.1 h3).resolve_left hx.ne']
    · intro e
      rw [e, (hp j).2.1 e, hy']
      ring
  have hfeas : FeasB b (x • v + y • v') := by
    refine ⟨?_, fun j => ?_⟩
    · simp [Finset.sum_add_distrib, ← Finset.mul_sum, h.1.1, h'.1.1, hxy]
    · have h1 := mul_nonneg hx.le (h.1.2 j).1
      have h2 := mul_nonneg hy.le (h'.1.2 j).1
      have h3 := mul_nonneg hx.le (sub_nonneg.2 (h.1.2 j).2)
      have h4 := mul_nonneg hy.le (sub_nonneg.2 (h'.1.2 j).2)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hy'] at h2 h4 ⊢
      constructor <;> linarith
  have hgrad : ∀ j, grad S μ (x * t + y * t') (x • v + y • v') j =
      x * grad S μ t v j + y * grad S μ t' v' j := by
    intro j
    simp only [grad, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  refine ⟨(isOptB_iff_exchange hS hfeas).2 fun a l ha hl => ?_, fun j =>
    ⟨(hzero j).symm, (hcap j).symm⟩⟩
  have hs := isSymm_of_posSemidef hS
  have ha1 : v a < b a := lt_of_le_of_ne (h.1.2 a).2 fun e => ha.ne ((hcap a).2 e)
  have ha2 : v' a < b a := lt_of_le_of_ne (h'.1.2 a).2 fun e => ha1.ne ((hp a).2.2 e)
  have hl1 : 0 < v l := lt_of_le_of_ne (h.1.2 l).1 fun e => hl.ne' ((hzero l).2 e.symm)
  have hl2 : 0 < v' l := lt_of_le_of_ne (h'.1.2 l).1 fun e => hl1.ne' ((hp l).1.2 e.symm)
  rw [hgrad, hgrad]
  exact add_le_add (mul_le_mul_of_nonneg_left (h.exchange hs hl1 ha1) hx.le)
    (mul_le_mul_of_nonneg_left (h'.exchange hs hl2 ha2) hy.le)

/-- A continuous function on `(0, ∞)` that is nonincreasing on each of finitely many pieces is
nonincreasing. -/
theorem antitoneOn_of_pieces {κ : Type} [Finite κ] {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ioi 0))
    (pat : ℝ → κ) (h : ∀ t t', 0 < t → t < t' → pat t = pat t' → f t' ≤ f t) :
    AntitoneOn f (Set.Ioi 0) := by
  intro a ha b _ hab
  have ha' : 0 < a := ha
  have hsub : Set.Icc a b ⊆ Set.Ioi 0 := fun x hx => ha'.trans_le hx.1
  have hclosed : IsClosed ({x | f x ≤ f a} ∩ Set.Icc a b) := by
    have := (hf.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := f a))
    rwa [Set.inter_comm] at this
  refine hclosed.Icc_subset_of_forall_exists_gt (le_refl (f a)) ?_ ⟨hab, le_rfl⟩
  rintro x ⟨hx, hxab⟩ y hy
  have hx0 : 0 < x := ha'.trans_le hxab.1
  -- one pattern occurs at points arbitrarily close to `x` on its right
  obtain ⟨k, hk⟩ : ∃ k, ∃ᶠ s in 𝓝[>] x, pat s = k := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ᶠ s in 𝓝[>] x, ∀ k, pat s ≠ k :=
      eventually_all.2 fun k => by simpa [Filter.not_frequently] using hcon k
    obtain ⟨s, hs⟩ := hall.exists
    exact hs _ rfl
  obtain ⟨z, hzk, hz⟩ := (hk.and_eventually (Ioc_mem_nhdsGT (Set.mem_Ioi.1 hy))).exists
  refine ⟨z, ?_, hz⟩
  have hfreq : ∃ᶠ s in 𝓝[>] x, f z ≤ f s := by
    refine (hk.and_eventually (Ioo_mem_nhdsGT hz.1)).mono ?_
    rintro s ⟨hsk, hs⟩
    exact h s z (hx0.trans hs.1) hs.2 (hsk.trans hzk.symm)
  have hlim : Tendsto f (𝓝[>] x) (𝓝 (f x)) :=
    ((hf.continuousAt (Ioi_mem_nhds hx0)).tendsto).mono_left nhdsWithin_le_nhds
  exact (ge_of_tendsto_of_frequently hlim hfreq).trans hx

end ShrinkageThresholdReentryUnderPositionL
