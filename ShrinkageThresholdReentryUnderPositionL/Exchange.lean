/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ShrinkageThresholdReentryUnderPositionL.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The exchange criterion

For a symmetric positive semidefinite `S`, a feasible `w` is optimal at `t` if and only if the
gradient `g = tμ - Sw` satisfies `g a ≤ g l` whenever `w a` is below its limit and `w l > 0`.

The limits may differ between assets here. The limit `c` for every asset gives the problem of
`IsOpt`, and the limits `redCap c i`, which are `0` for asset `i` and `c` for the others, give the
reduced problem in which asset `i` is not held.
-/

@[expose] public section

namespace ShrinkageThresholdReentryUnderPositionL

open Matrix

variable {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} {c t : ℝ} {b μ w : Fin n → ℝ}

/-- Feasible portfolios with the limit `b j` for asset `j`. -/
def FeasB (b w : Fin n → ℝ) : Prop :=
  (∑ j, w j) = 1 ∧ ∀ j, 0 ≤ w j ∧ w j ≤ b j

/-- `w` maximizes the objective over the feasible portfolios with the limits `b`. -/
def IsOptB (b : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ) (t : ℝ)
    (w : Fin n → ℝ) : Prop :=
  FeasB b w ∧ ∀ v, FeasB b v → obj S μ t v ≤ obj S μ t w

/-- The limits of the reduced problem: `0` for asset `i` and `c` for every other asset. -/
def redCap (c : ℝ) (i : Fin n) : Fin n → ℝ := fun j => if j = i then 0 else c

theorem isOpt_iff_isOptB : IsOpt c S μ t w ↔ IsOptB (fun _ => c) S μ t w := Iff.rfl

/-- The gradient `tμ - Sw` of the objective at `w`. -/
def grad (S : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ) (t : ℝ) (w : Fin n → ℝ) : Fin n → ℝ :=
  fun j => t * μ j - (S *ᵥ w) j

theorem isSymm_of_posSemidef (hS : S.PosSemidef) : S.IsSymm := by
  have h := hS.isHermitian
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h

/-- The objective is quadratic, so its expansion at `w` is exact. -/
theorem obj_add (hS : S.IsSymm) (μ : Fin n → ℝ) (t : ℝ) (w u : Fin n → ℝ) :
    obj S μ t (w + u) = obj S μ t w + grad S μ t w ⬝ᵥ u - (1 / 2) * (u ⬝ᵥ S *ᵥ u) := by
  have hs : w ⬝ᵥ S *ᵥ u = (S *ᵥ w) ⬝ᵥ u := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS.eq]
  have hs' : u ⬝ᵥ S *ᵥ w = (S *ᵥ w) ⬝ᵥ u := dotProduct_comm _ _
  have hg : grad S μ t w ⬝ᵥ u = t * (μ ⬝ᵥ u) - (S *ᵥ w) ⬝ᵥ u := by
    have : grad S μ t w = t • μ - S *ᵥ w := rfl
    rw [this, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  simp only [obj, Matrix.mulVec_add, add_dotProduct, dotProduct_add, hs, hs', hg]
  ring

/-- A multiplier `ν` for the budget bounds the first-order change towards any feasible `v`. -/
theorem grad_dot_nonpos (hw : FeasB b w) (ν : ℝ) (hpos : ∀ j, 0 < w j → ν ≤ grad S μ t w j)
    (hcap : ∀ j, w j < b j → grad S μ t w j ≤ ν) {v : Fin n → ℝ} (hv : FeasB b v) :
    grad S μ t w ⬝ᵥ (v - w) ≤ 0 := by
  have hsum : ∑ j, ν * (v - w) j = 0 := by
    rw [← Finset.mul_sum]
    simp [Finset.sum_sub_distrib, hv.1, hw.1]
  rw [← hsum]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Pi.sub_apply]
  rcases lt_trichotomy (v j) (w j) with h | h | h
  · have := hpos j (lt_of_le_of_lt (hv.2 j).1 h)
    nlinarith
  · simp [h]
  · have := hcap j (lt_of_lt_of_le h (hv.2 j).2)
    nlinarith

/-- Sufficiency, with an explicit multiplier `ν` for the budget. -/
theorem isOptB_of_multiplier (hS : S.PosSemidef) (hw : FeasB b w) (ν : ℝ)
    (hpos : ∀ j, 0 < w j → ν ≤ grad S μ t w j) (hcap : ∀ j, w j < b j → grad S μ t w j ≤ ν) :
    IsOptB b S μ t w := by
  refine ⟨hw, fun v hv => ?_⟩
  have hexp := obj_add (isSymm_of_posSemidef hS) μ t w (v - w)
  rw [add_sub_cancel] at hexp
  have hq : 0 ≤ (v - w) ⬝ᵥ S *ᵥ (v - w) := by
    simpa using hS.dotProduct_mulVec_nonneg (v - w)
  have hlin := grad_dot_nonpos hw ν hpos hcap hv
  linarith

/-- Sufficiency for a common limit `c`. -/
theorem isOpt_of_multiplier (hS : S.PosSemidef) (hw : Feas c w) (ν : ℝ)
    (hpos : ∀ j, 0 < w j → ν ≤ grad S μ t w j) (hcap : ∀ j, w j < c → grad S μ t w j ≤ ν) :
    IsOpt c S μ t w :=
  isOptB_of_multiplier (b := fun _ => c) hS hw ν hpos hcap

/-- Necessity of the exchange criterion. -/
theorem IsOptB.exchange (hS : S.IsSymm) (h : IsOptB b S μ t w) {l a : Fin n} (hl : 0 < w l)
    (ha : w a < b a) : grad S μ t w a ≤ grad S μ t w l := by
  classical
  rcases eq_or_ne l a with rfl | hla
  · exact le_rfl
  by_contra hlt
  rw [not_le] at hlt
  set d := grad S μ t w a - grad S μ t w l with hd
  have hd0 : 0 < d := sub_pos.2 hlt
  set u : Fin n → ℝ := Pi.single a 1 - Pi.single l 1 with hu
  set K := u ⬝ᵥ S *ᵥ u with hK
  have hgu : grad S μ t w ⬝ᵥ u = d := by
    simp [hu, hd, dotProduct_sub]
  -- move a small amount `ε` from asset `l` to asset `a`
  have key : ∀ ε : ℝ, 0 < ε → ε ≤ w l → ε ≤ b a - w a → ε * d ≤ ε ^ 2 / 2 * K := by
    intro ε hε h1 h2
    have hfeas : FeasB b (w + ε • u) := by
      refine ⟨?_, fun j => ?_⟩
      · simp [hu, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, h.1.1]
      · have hj := h.1.2 j
        rcases eq_or_ne j a with rfl | hja
        · simp only [hu, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same,
            Pi.single_eq_of_ne hla.symm, smul_eq_mul]
          constructor <;> linarith
        · rcases eq_or_ne j l with rfl | hjl
          · simp only [hu, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same,
              Pi.single_eq_of_ne hla, smul_eq_mul]
            constructor <;> linarith
          · simpa [hu, hja, hjl] using hj
    have hle := h.2 _ hfeas
    rw [obj_add hS, dotProduct_smul, hgu, Matrix.mulVec_smul, dotProduct_smul,
      smul_dotProduct, ← hK] at hle
    simp only [smul_eq_mul] at hle
    nlinarith
  have hK1 : 0 < |K| + 1 := by positivity
  set ε := min (min (w l) (b a - w a)) (d / (|K| + 1)) with hε
  have hε0 : 0 < ε := lt_min (lt_min hl (sub_pos.2 ha)) (div_pos hd0 hK1)
  have h3 := key ε hε0 ((min_le_left _ _).trans (min_le_left _ _))
    ((min_le_left _ _).trans (min_le_right _ _))
  have h4 : ε * (|K| + 1) ≤ d := (le_div_iff₀ hK1).1 (min_le_right _ _)
  have h5 : d ≤ ε / 2 * K := by
    have : ε * d ≤ ε * (ε / 2 * K) := by
      linarith [h3, show ε ^ 2 / 2 * K = ε * (ε / 2 * K) by ring]
    exact le_of_mul_le_mul_left this hε0
  have h6 : ε / 2 * K ≤ ε / 2 * |K| := mul_le_mul_of_nonneg_left (le_abs_self K) (by positivity)
  nlinarith [abs_nonneg K]

/-- Necessity for a common limit `c`. -/
theorem IsOpt.exchange (hS : S.IsSymm) (h : IsOpt c S μ t w) {l a : Fin n} (hl : 0 < w l)
    (ha : w a < c) : grad S μ t w a ≤ grad S μ t w l :=
  IsOptB.exchange (b := fun _ => c) hS h hl ha

/-- A feasible portfolio holds some asset. -/
theorem FeasB.exists_pos (h : FeasB b w) : ∃ l, 0 < w l := by
  by_contra hne
  push Not at hne
  have h0 : ∑ j, w j = 0 :=
    Finset.sum_eq_zero fun j _ => le_antisymm (hne j) (h.2 j).1
  rw [h.1] at h0
  exact one_ne_zero h0

/-- Among the assets held, one has the least gradient. -/
theorem FeasB.exists_min (h : FeasB b w) (g : Fin n → ℝ) :
    ∃ l, 0 < w l ∧ ∀ j, 0 < w j → g l ≤ g j := by
  have hne : (Finset.univ.filter fun p => 0 < w p).Nonempty := by
    obtain ⟨l, hl⟩ := h.exists_pos
    exact ⟨l, by simpa using hl⟩
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image _ g hne
  exact ⟨p, by simpa using hp, fun j hj => hmin j (by simpa using hj)⟩

/-- **The optimality condition.** A feasible `w` is optimal if and only if `g a ≤ g l` whenever
`w a` is below its limit and `w l > 0`. -/
theorem isOptB_iff_exchange (hS : S.PosSemidef) (hw : FeasB b w) :
    IsOptB b S μ t w ↔
      ∀ a l, w a < b a → 0 < w l → grad S μ t w a ≤ grad S μ t w l := by
  refine ⟨fun h a l ha hl => h.exchange (isSymm_of_posSemidef hS) hl ha, fun h => ?_⟩
  obtain ⟨p, hp, hmin⟩ := hw.exists_min (grad S μ t w)
  exact isOptB_of_multiplier hS hw _ hmin fun j hj => h j p hj hp

/-- The first-order change from an optimal portfolio towards a feasible one is not positive. -/
theorem IsOptB.grad_dot_nonpos (hS : S.IsSymm) (h : IsOptB b S μ t w) {v : Fin n → ℝ}
    (hv : FeasB b v) : grad S μ t w ⬝ᵥ (v - w) ≤ 0 := by
  obtain ⟨p, hp, hmin⟩ := h.1.exists_min (grad S μ t w)
  exact ShrinkageThresholdReentryUnderPositionL.grad_dot_nonpos h.1 _ hmin
    (fun j hj => h.exchange hS hp hj) hv

end ShrinkageThresholdReentryUnderPositionL
