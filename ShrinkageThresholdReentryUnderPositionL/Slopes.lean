/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ShrinkageThresholdReentryUnderPositionL.Existence
public import ShrinkageThresholdReentryUnderPositionL.Parameters
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The slope bound

On a piece with capped assets `U` and a nonempty set `F` of free assets, the entry gap is affine in
`1/t` with slope `q - (S w₀) i`. Here `w₀` is `c` on `U`, zero off `U ∪ F` and has total weight `1`,
and `(S w₀) j = q` for every `j` in `F`. This file shows that the slope is nonnegative if `n ≥ 3`,
`1 / (n - 1) ≤ c < 1`, `0 < δ ≤ 1`, `R` is a correlation matrix and `(1 - δ) Θ ≤ δ`.

If every held asset is capped, the entry gap need not be affine in `1/t`. For that case
`Safety.lean` applies the bound with one capped asset of least gradient taken as `F` and the other
capped assets as `U`.

With `y² = w₀ᵀ R w₀` and `p = R w₀`, the vector `Z = ∑ w₀ a z_a` of the written proof has length
`y`, and `p a = z_a · Z`.
-/

@[expose] public section

namespace ShrinkageThresholdReentryUnderPositionL

open Matrix

variable {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} {c δ : ℝ}

/-! ## Inequalities for a correlation matrix -/

theorem corr_expand (hR : IsCorr R) (w : Fin n → ℝ) (a : Fin n) (s : ℝ) :
    (w - Pi.single a s) ⬝ᵥ R *ᵥ (w - Pi.single a s) =
      w ⬝ᵥ R *ᵥ w - 2 * s * (R *ᵥ w) a + s ^ 2 := by
  have hs : w ⬝ᵥ R *ᵥ Pi.single a s = s * (R *ᵥ w) a := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (isSymm_of_posSemidef hR.1).eq,
      dotProduct_single, mul_comm]
  have h1 : (R *ᵥ Pi.single a s) a = s := by
    simp [Matrix.mulVec_single, hR.2 a]
  rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hs, single_dotProduct,
    single_dotProduct, h1]
  ring

theorem corr_nonneg (hR : IsCorr R) (w : Fin n → ℝ) : 0 ≤ w ⬝ᵥ R *ᵥ w := by
  simpa using hR.1.dotProduct_mulVec_nonneg w

/-- The Cauchy-Schwarz bound `|z_a · Z| ≤ |Z|` for a correlation matrix. -/
theorem corr_abs_le (hR : IsCorr R) (w : Fin n → ℝ) (a : Fin n) {y : ℝ} (hy : 0 ≤ y)
    (hyw : y ^ 2 = w ⬝ᵥ R *ᵥ w) : |(R *ᵥ w) a| ≤ y := by
  have h := corr_nonneg hR (w - Pi.single a ((R *ᵥ w) a))
  rw [corr_expand hR, ← hyw] at h
  exact abs_le_of_sq_le_sq (by nlinarith) hy

/-! ## The function `G` -/

/-- `G(x) = 2/x - 4` for `x ≤ 1/4` and `G(x) = 1 / (4x²)` for `x > 1/4`. -/
noncomputable def stepBound (x : ℝ) : ℝ :=
  if x ≤ 1 / 4 then 2 / x - 4 else 1 / (4 * x ^ 2)

theorem mul_stepBound_of_le {x : ℝ} (hx : 0 < x) (h : x ≤ 1 / 4) :
    x * stepBound x = 2 - 4 * x := by
  rw [stepBound, ite_eq_left h]
  field_simp

theorem mul_stepBound_of_ge {x : ℝ} (h : 1 / 4 ≤ x) : x * stepBound x = 1 / (4 * x) := by
  have hx : 0 < x := by linarith
  rcases h.eq_or_lt with h' | h'
  · rw [← h', stepBound]
    norm_num
  · rw [stepBound, ite_eq_right (not_le.2 h')]
    field_simp

/-- `x G(x)` is nonincreasing on `(0, ∞)`. -/
theorem mul_stepBound_antitone {x x' : ℝ} (hx : 0 < x) (h : x ≤ x') :
    x' * stepBound x' ≤ x * stepBound x := by
  rcases le_total x' (1 / 4) with h1 | h1
  · rw [mul_stepBound_of_le hx (h.trans h1), mul_stepBound_of_le (hx.trans_le h) h1]
    linarith
  have h1' : 1 / (4 * x') ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  rw [mul_stepBound_of_ge h1]
  rcases le_total x (1 / 4) with h2 | h2
  · rw [mul_stepBound_of_le hx h2]
    linarith
  · rw [mul_stepBound_of_ge h2]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)

theorem stepBound_nonneg {x : ℝ} (hx : 0 < x) (h : x ≤ 1) : 0 ≤ stepBound x := by
  have h1 : 1 * stepBound 1 ≤ x * stepBound x := mul_stepBound_antitone hx h
  have h2 : 1 * stepBound 1 = 1 / (4 * 1) := mul_stepBound_of_ge (by norm_num)
  have h3 : 0 < x * stepBound x := by
    rw [h2] at h1
    linarith
  exact (pos_of_mul_pos_right h3 hx.le).le

/-- `G` is nonincreasing on `(0, 1]`. -/
theorem stepBound_antitone {x x' : ℝ} (hx : 0 < x) (h : x ≤ x') (h' : x' ≤ 1) :
    stepBound x' ≤ stepBound x := by
  have h1 := mul_stepBound_antitone hx h
  have h2 := stepBound_nonneg (hx.trans_le h) h'
  have h3 : x * stepBound x' ≤ x * stepBound x := (mul_le_mul_of_nonneg_right h h2).trans h1
  exact le_of_mul_le_mul_left h3 hx

/-! ## The scalar inequalities of Steps 1 and 2 -/

/-- **Step 1.** If `ρ > 0`, `|p̄| ≤ y` and `y² ≤ (1 - ρ) y + ρ p̄`, then `y - p̄ ≤ ρ G(ρ)`. -/
theorem step_one {ρ y p : ℝ} (hρ : 0 < ρ) (hp : |p| ≤ y)
    (h : y ^ 2 ≤ (1 - ρ) * y + ρ * p) : y - p ≤ ρ * stepBound ρ := by
  have h1 : ρ * (y - p) ≤ y - y ^ 2 := by linarith
  have h2 : y - p ≤ 2 * y := by linarith [(abs_le.1 hp).1]
  rcases le_total ρ (1 / 4) with hc | hc
  · rw [mul_stepBound_of_le hρ hc]
    by_contra hlt
    push Not at hlt
    have h3 : 1 - 2 * ρ < y := by linarith
    have h4 : ρ * (2 - 4 * ρ) < ρ * (y - p) := mul_lt_mul_of_pos_left hlt hρ
    nlinarith
  · rw [mul_stepBound_of_ge hc, le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg (2 * y - 1)]

/-- **Step 2.** The bound for one free asset, when `r = 1 - mc`. If `r > 0`, `|p| ≤ y` and
`y² - 2 r p + r² ≤ (1 - r)²`, then `y - p ≤ (1 - r)² / (2r)`, and `y - p ≤ 2 - 4r` if `r ≤ 1/3`. -/
theorem step_two {r y p : ℝ} (hr : 0 < r) (hp : |p| ≤ y)
    (h : y ^ 2 - 2 * r * p + r ^ 2 ≤ (1 - r) ^ 2) :
    (r ≤ 1 / 3 → y - p ≤ r * (2 / r - 4)) ∧
      y - p ≤ r * ((1 - r) ^ 2 / (2 * r ^ 2)) := by
  have h1 : 2 * r * (y - p) ≤ (1 - r) ^ 2 - (y - r) ^ 2 := by linarith
  have h2 : y - p ≤ 2 * y := by linarith [(abs_le.1 hp).1]
  constructor
  · intro h3
    have e : r * (2 / r - 4) = 2 - 4 * r := by field_simp
    rw [e]
    rcases le_total y (1 - 2 * r) with h4 | h4
    · linarith
    · have h5 : 2 * r * (y - p) ≤ 2 * r * (2 - 4 * r) := by nlinarith
      exact le_of_mul_le_mul_left h5 (by linarith)
  · have e : r * ((1 - r) ^ 2 / (2 * r ^ 2)) = (1 - r) ^ 2 / (2 * r) := by field_simp
    rw [e, le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg (y - r)]

/-! ## Step 3: comparison of the bounds with `Θ` -/

/-- A piece with `u` capped assets has `u ≤ m`, because `c > 0` and `c u < 1`. -/
theorem capped_le (hc : 0 < c) {u : ℕ} (hu : c * u < 1) : (u : ℤ) ≤ numCapped c := by
  have h2 := (numCapped_spec hc).2
  have h : (u : ℝ) < numCapped c + 1 := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have h' : (u : ℤ) < numCapped c + 1 := by exact_mod_cast h
  omega

/-- Inequality (4): `φ G(ρ) ≤ f G(r)` with `ρ = 1 - c u`, for `n ≥ 3`, `1 / (n - 1) ≤ c < 1` and a
piece with `u` capped and `φ` free assets, `c u < 1` and `u + φ ≤ n - 1`. -/
theorem step_three_general (hn : 3 ≤ n) (hc₁ : 1 / ((n : ℝ) - 1) ≤ c) (hc₂ : c < 1) {u φ : ℕ}
    (hu : c * u < 1) (hφ : u + φ ≤ n - 1) :
    φ * stepBound (1 - c * u) ≤ numOther n c * stepBound (residual c) := by
  obtain ⟨hm, hr0, hrc, hr2, hf⟩ := parameter_ranges n hn c hc₁ hc₂
  have hc := limit_pos hn hc₁
  have hum : (u : ℝ) ≤ numCapped c := by exact_mod_cast capped_le hc hu
  obtain ⟨j, hj⟩ : ∃ j : ℝ, j = numCapped c - u := ⟨_, rfl⟩
  have hj0 : 0 ≤ j := by linarith
  have hφ' : (φ : ℝ) ≤ numOther n c + j := by
    have : ((u + φ : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hφ
    rw [Nat.cast_sub (by omega)] at this
    push_cast at this
    unfold numOther
    linarith
  have hρ : 1 - c * u = residual c + j * c := by
    unfold residual
    rw [hj]
    ring
  have hρ1 : 1 - c * u ≤ 1 := by
    have : 0 ≤ c * u := by positivity
    linarith
  have hle : (1 + j) * residual c ≤ 1 - c * u := by
    rw [hρ]
    nlinarith
  have hpos : 0 < (1 + j) * residual c := by positivity
  have h1 : stepBound (1 - c * u) ≤ stepBound ((1 + j) * residual c) :=
    stepBound_antitone hpos hle hρ1
  have h2 : (1 + j) * residual c * stepBound ((1 + j) * residual c) ≤
      residual c * stepBound (residual c) := mul_stepBound_antitone hr0 (by nlinarith)
  have h3 : (1 + j) * stepBound ((1 + j) * residual c) ≤ stepBound (residual c) := by
    refine le_of_mul_le_mul_left ?_ hr0
    linarith
  have h0 : 0 ≤ stepBound (1 - c * u) := stepBound_nonneg (by linarith) hρ1
  calc φ * stepBound (1 - c * u) ≤ (numOther n c + j) * stepBound (1 - c * u) :=
        mul_le_mul_of_nonneg_right hφ' h0
    _ ≤ numOther n c * (1 + j) * stepBound (1 - c * u) := by
        refine mul_le_mul_of_nonneg_right ?_ h0
        nlinarith
    _ ≤ numOther n c * (1 + j) * stepBound ((1 + j) * residual c) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ numOther n c * stepBound (residual c) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h3 (by linarith)

/-- `Θ = f G(r)` if `f ≥ 2` or `r ≤ 1/4`, for `n ≥ 3` and `1 / (n - 1) ≤ c < 1`. -/
theorem theta_eq_stepBound (hn : 3 ≤ n) (hc₁ : 1 / ((n : ℝ) - 1) ≤ c) (hc₂ : c < 1)
    (h : 2 ≤ numOther n c ∨ residual c ≤ 1 / 4) :
    Theta n c = numOther n c * stepBound (residual c) := by
  obtain ⟨-, -, ha, hb, -⟩ := theta_cases n hn c hc₁ hc₂
  rcases le_or_gt (residual c) (1 / 4) with h1 | h1
  · rw [ha (Or.inl h1), stepBound, ite_eq_left h1]
  · have h2 := h.resolve_right (not_le.2 h1)
    rw [hb ⟨h2, h1⟩, stepBound, ite_eq_right (not_le.2 h1)]
    ring

/-- **Step 3.** Let `n ≥ 3`, `1 / (n - 1) ≤ c < 1`, `c u < 1`, `u + φ ≤ n - 1` and `ρ = 1 - c u`.
Then `φ G(ρ) ≤ Θ`, except possibly when `f = 1`, `r > 1/4` and `u = m`. -/
theorem step_three (hn : 3 ≤ n) (hc₁ : 1 / ((n : ℝ) - 1) ≤ c) (hc₂ : c < 1) {u φ : ℕ}
    (hu : c * u < 1) (hφ : u + φ ≤ n - 1)
    (hex : 2 ≤ numOther n c ∨ residual c ≤ 1 / 4 ∨ (u : ℤ) ≠ numCapped c) :
    φ * stepBound (1 - c * u) ≤ Theta n c := by
  by_cases hgen : 2 ≤ numOther n c ∨ residual c ≤ 1 / 4
  · rw [theta_eq_stepBound hn hc₁ hc₂ hgen]
    exact step_three_general hn hc₁ hc₂ hu hφ
  push Not at hgen
  obtain ⟨hf2, hr4⟩ := hgen
  obtain ⟨hm, hr0, hrc, hr2, hf⟩ := parameter_ranges n hn c hc₁ hc₂
  have hc := limit_pos hn hc₁
  have hf1 : numOther n c = 1 := (numOther_eq_one_or hf).resolve_right (not_le.2 hf2)
  have hum : (u : ℤ) < numCapped c :=
    lt_of_le_of_ne (capped_le hc hu) ((hex.resolve_left (not_le.2 hf2)).resolve_left
      (not_le.2 hr4))
  have hrn := residual_le_of_numOther hn hrc hf1
  have hn5 : (n : ℝ) < 5 := by nlinarith
  have hn5' : n < 5 := by exact_mod_cast hn5
  have hmn : numCapped c = (n : ℤ) - 2 := by
    have : (numCapped c : ℝ) = (n : ℝ) - 2 := by
      unfold numOther at hf1
      linarith
    exact_mod_cast this
  have hG1 : stepBound 1 = 1 / 4 := by
    have := mul_stepBound_of_ge (x := 1) (by norm_num)
    linarith
  obtain ⟨-, -, ha, -, hcc⟩ := theta_cases n hn c hc₁ hc₂
  have h3 : n = 3 ∨ n = 4 := by omega
  rcases h3 with rfl | rfl
  · -- `n = 3`, so `u = 0` and `ρ = 1`
    have hu0 : u = 0 := by omega
    subst hu0
    have hφ2 : (φ : ℝ) ≤ 2 := by exact_mod_cast (by omega : φ ≤ 2)
    have hΘ : 1 / 2 ≤ Theta 3 c := by
      rcases le_or_gt (residual c) (1 / 3) with h | h
      · rw [ha (Or.inr ⟨hf1, h⟩), hf1, one_mul]
        have : 6 ≤ 2 / residual c := by
          rw [le_div_iff₀ hr0]
          linarith
        linarith
      · rw [(hcc ⟨hf1, h⟩).1, div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith
    simp only [Nat.cast_zero, mul_zero, sub_zero, hG1]
    linarith
  · -- `n = 4`, so `u ≤ 1`
    have hr3 : residual c ≤ 1 / 3 := by
      push_cast at hrn
      linarith
    have hΘ : 2 ≤ Theta 4 c := by
      rw [ha (Or.inr ⟨hf1, hr3⟩), hf1, one_mul]
      have : 6 ≤ 2 / residual c := by
        rw [le_div_iff₀ hr0]
        linarith
      linarith
    have hm2 : (numCapped c : ℝ) = 2 := by
      rw [hmn]
      norm_num
    have hrc2 : residual c = 1 - 2 * c := by rw [residual, hm2]
    have hu1 : u = 0 ∨ u = 1 := by
      push_cast at hmn
      omega
    rcases hu1 with rfl | rfl
    · have hφ2 : (φ : ℝ) ≤ 3 := by exact_mod_cast (by omega : φ ≤ 3)
      simp only [Nat.cast_zero, mul_zero, sub_zero, hG1]
      linarith
    · have hφ2 : (φ : ℝ) ≤ 2 := by exact_mod_cast (by omega : φ ≤ 2)
      have hρ : 5 / 8 ≤ 1 - c * (1 : ℕ) := by
        push_cast
        linarith
      have hρ1 : 1 - c * (1 : ℕ) ≤ 1 := by
        push_cast
        linarith
      have h1 : stepBound (1 - c * (1 : ℕ)) ≤ stepBound (5 / 8) :=
        stepBound_antitone (by norm_num) hρ hρ1
      have h2 : stepBound (5 / 8) = 16 / 25 := by
        rw [stepBound]
        norm_num
      have h0 := stepBound_nonneg (by linarith) hρ1
      have h3 := mul_le_mul hφ2 (h1.trans h2.le) h0 (by norm_num)
      exact h3.trans (le_trans (by norm_num) hΘ)

/-! ## Proposition 3 -/

/-- The data of a piece: `U` and `F` are disjoint, `F` is nonempty, `w₀` is `c` on `U`, zero off
`U ∪ F` and has total weight `1`, and `(S w₀) j = q` on `F`, where `S = δ I + (1 - δ) R`. -/
structure IsPiece (c δ : ℝ) (R : Matrix (Fin n) (Fin n) ℝ) (U F : Finset (Fin n))
    (w₀ : Fin n → ℝ) (q : ℝ) : Prop where
  disjoint : Disjoint U F
  nonempty : F.Nonempty
  capped : ∀ a ∈ U, w₀ a = c
  zero : ∀ a, a ∉ U → a ∉ F → w₀ a = 0
  total : ∑ a, w₀ a = 1
  free : ∀ j ∈ F, (Shrunk δ R *ᵥ w₀) j = q

namespace IsPiece

variable {U F : Finset (Fin n)} {w₀ : Fin n → ℝ} {q : ℝ}

/-- Sums weighted by `w₀` split into the capped and the free assets. -/
theorem sum_mul (h : IsPiece c δ R U F w₀ q) (x : Fin n → ℝ) :
    ∑ a, w₀ a * x a = c * ∑ a ∈ U, x a + ∑ a ∈ F, w₀ a * x a := by
  rw [← Finset.sum_subset (Finset.subset_univ (U ∪ F)), Finset.sum_union h.disjoint,
    Finset.mul_sum]
  · congr 1
    exact Finset.sum_congr rfl fun a ha => by rw [h.capped a ha]
  · intro a _ ha
    rw [Finset.mem_union, not_or] at ha
    rw [h.zero a ha.1 ha.2, zero_mul]

theorem sum_free (h : IsPiece c δ R U F w₀ q) : ∑ a ∈ F, w₀ a = 1 - c * U.card := by
  have := h.sum_mul fun _ => 1
  simp only [mul_one, h.total, Finset.sum_const, nsmul_eq_mul] at this
  linarith

/-- Averaging `(S w₀) j = q` over `F`. -/
theorem average (h : IsPiece c δ R U F w₀ q) :
    F.card * q = δ * (1 - c * U.card) + (1 - δ) * ∑ j ∈ F, (R *ᵥ w₀) j := by
  have : ∑ j ∈ F, (Shrunk δ R *ᵥ w₀) j = F.card * q := by
    rw [Finset.sum_congr rfl h.free, Finset.sum_const, nsmul_eq_mul]
  rw [← this, ← h.sum_free, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => shrunk_mulVec δ R w₀ j

/-- Chebyshev's inequality on `F`, where `w₀` does not increase as `R w₀` increases, for
`0 < δ ≤ 1`. -/
theorem chebyshev (h : IsPiece c δ R U F w₀ q) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    F.card * ∑ j ∈ F, w₀ j * (R *ᵥ w₀) j ≤
      (1 - c * U.card) * ∑ j ∈ F, (R *ᵥ w₀) j := by
  set p := R *ᵥ w₀ with hp
  have hw : ∀ j ∈ F, δ * w₀ j = q - (1 - δ) * p j := by
    intro j hj
    have := h.free j hj
    rw [shrunk_mulVec] at this
    linarith
  have h1 : δ * ∑ j ∈ F, w₀ j * p j = q * ∑ j ∈ F, p j - (1 - δ) * ∑ j ∈ F, p j ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← mul_assoc, hw j hj]
    ring
  have h2 := h.average
  have h3 : (∑ j ∈ F, p j) ^ 2 ≤ F.card * ∑ j ∈ F, p j ^ 2 := sq_sum_le_card_mul_sum_sq
  have h4 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 hδ₁)
  refine le_of_mul_le_mul_left ?_ hδ₀
  calc δ * (F.card * ∑ j ∈ F, w₀ j * p j) = F.card * (δ * ∑ j ∈ F, w₀ j * p j) := by ring
    _ = (F.card * q) * ∑ j ∈ F, p j - (1 - δ) * (F.card * ∑ j ∈ F, p j ^ 2) := by
        rw [h1]
        ring
    _ ≤ (F.card * q) * ∑ j ∈ F, p j - (1 - δ) * (∑ j ∈ F, p j) ^ 2 := by linarith
    _ = δ * ((1 - c * U.card) * ∑ j ∈ F, p j) := by
        rw [h2]
        ring

/-- The bound `φ (y - p̄) ≤ ρ Θ`, which combines Steps 1, 2 and 3. Here `n ≥ 3`,
`1 / (n - 1) ≤ c < 1`, `0 < δ ≤ 1`, `R` is a correlation matrix, `c |U| < 1` and
`|U| + |F| ≤ n - 1`. -/
theorem bound (h : IsPiece c δ R U F w₀ q) (hn : 3 ≤ n) (hc₁ : 1 / ((n : ℝ) - 1) ≤ c)
    (hc₂ : c < 1) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hR : IsCorr R) (hU : c * U.card < 1)
    (hcard : U.card + F.card ≤ n - 1) {y : ℝ} (hy : 0 ≤ y) (hyw : y ^ 2 = w₀ ⬝ᵥ R *ᵥ w₀) :
    F.card * y - ∑ j ∈ F, (R *ᵥ w₀) j ≤ (1 - c * U.card) * Theta n c := by
  have hc := limit_pos hn hc₁
  have hφ : (0 : ℝ) < F.card := by exact_mod_cast h.nonempty.card_pos
  have hρ : 0 < 1 - c * U.card := by linarith
  have habs : ∀ a, |(R *ᵥ w₀) a| ≤ y := fun a => corr_abs_le hR w₀ a hy hyw
  by_cases hex : 2 ≤ numOther n c ∨ residual c ≤ 1 / 4 ∨ (U.card : ℤ) ≠ numCapped c
  · -- Step 1
    set P := ∑ j ∈ F, (R *ᵥ w₀) j with hP
    have hpbar : |P / F.card| ≤ y := by
      rw [abs_div, abs_of_pos hφ, div_le_iff₀ hφ]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun j _ => habs j).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hquad : y ^ 2 ≤ (1 - (1 - c * U.card)) * y + (1 - c * U.card) * (P / F.card) := by
      have h1 : w₀ ⬝ᵥ R *ᵥ w₀ = c * ∑ a ∈ U, (R *ᵥ w₀) a + ∑ a ∈ F, w₀ a * (R *ᵥ w₀) a :=
        h.sum_mul _
      have h2 : ∑ a ∈ U, (R *ᵥ w₀) a ≤ U.card * y := by
        refine (Finset.sum_le_sum fun a _ => (le_abs_self _).trans (habs a)).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
      have h3 : ∑ a ∈ F, w₀ a * (R *ᵥ w₀) a ≤ (1 - c * U.card) * (P / F.card) := by
        rw [← mul_div_assoc, le_div_iff₀ hφ, mul_comm]
        exact h.chebyshev hδ₀ hδ₁
      have h4 := mul_le_mul_of_nonneg_left h2 hc.le
      rw [hyw, h1]
      linarith
    have h5 := step_one hρ hpbar hquad
    have h6 := step_three hn hc₁ hc₂ hU hcard hex
    have h7 : F.card * (y - P / F.card) = F.card * y - P := by field_simp
    calc F.card * y - P = F.card * (y - P / F.card) := h7.symm
      _ ≤ F.card * ((1 - c * U.card) * stepBound (1 - c * U.card)) :=
          mul_le_mul_of_nonneg_left h5 hφ.le
      _ = (1 - c * U.card) * (F.card * stepBound (1 - c * U.card)) := by ring
      _ ≤ (1 - c * U.card) * Theta n c := mul_le_mul_of_nonneg_left h6 hρ.le
  · -- Step 2: one free asset
    push Not at hex
    obtain ⟨hf2, hr4, hum⟩ := hex
    obtain ⟨hm, hr0, hrc, hr2, hf⟩ := parameter_ranges n hn c hc₁ hc₂
    have hf1 : numOther n c = 1 := (numOther_eq_one_or hf).resolve_right (not_le.2 hf2)
    have hum' : (U.card : ℝ) = numCapped c := by exact_mod_cast hum
    have hρr : 1 - c * U.card = residual c := by
      rw [hum', residual]
      ring
    have hφ1 : F.card = 1 := by
      have h1 : ((U.card + F.card : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hcard
      rw [Nat.cast_sub (by omega)] at h1
      push_cast at h1
      unfold numOther at hf1
      have h2 : (F.card : ℝ) ≤ 1 := by linarith
      have h3 : F.card ≤ 1 := by exact_mod_cast h2
      have h4 := h.nonempty.card_pos
      omega
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 hφ1
    have hwj : w₀ j = residual c := by
      have := h.sum_free
      rwa [Finset.sum_singleton, hρr] at this
    have hjU : j ∉ U := fun hj =>
      Finset.disjoint_left.1 h.disjoint hj (Finset.mem_singleton_self j)
    -- the capped part `C = Z - r z_j` has length at most `mc = 1 - r`
    set C := w₀ - Pi.single j (residual c) with hC
    set z := Real.sqrt (C ⬝ᵥ R *ᵥ C) with hz
    have hz0 : 0 ≤ z := Real.sqrt_nonneg _
    have hzC : z ^ 2 = C ⬝ᵥ R *ᵥ C := Real.sq_sqrt (corr_nonneg hR C)
    have hCsum : C ⬝ᵥ R *ᵥ C = c * ∑ a ∈ U, (R *ᵥ C) a := by
      have : ∀ a, C a * (R *ᵥ C) a = if a ∈ U then c * (R *ᵥ C) a else 0 := by
        intro a
        split_ifs with ha
        · have : a ≠ j := fun e => hjU (e ▸ ha)
          simp [hC, this, h.capped a ha]
        · by_cases haj : a = j
          · simp [hC, haj, hwj]
          · simp [hC, haj, h.zero a ha (by simpa using haj)]
      rw [dotProduct, Finset.sum_congr rfl fun a _ => this a, ← Finset.sum_filter, Finset.mul_sum]
      congr 1
      ext a
      simp
    have hzle : z ≤ 1 - residual c := by
      have h1 : ∑ a ∈ U, (R *ᵥ C) a ≤ U.card * z := by
        refine (Finset.sum_le_sum fun a _ =>
          (le_abs_self _).trans (corr_abs_le hR C a hz0 hzC)).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
      have h2 : z * z ≤ (1 - residual c) * z := by
        have h3 := mul_le_mul_of_nonneg_left h1 hc.le
        rw [← hCsum, ← hzC] at h3
        rw [← hρr]
        linarith
      rcases hz0.eq_or_lt with h3 | h3
      · rw [← h3]
        linarith
      · exact le_of_mul_le_mul_right h2 h3
    have hquad : y ^ 2 - 2 * residual c * (R *ᵥ w₀) j + residual c ^ 2 ≤ (1 - residual c) ^ 2 := by
      rw [hyw, ← corr_expand hR, ← hC, ← hzC]
      exact pow_le_pow_left₀ hz0 hzle 2
    obtain ⟨hs1, hs2⟩ := step_two hr0 (habs j) hquad
    obtain ⟨-, -, ha, -, hcc⟩ := theta_cases n hn c hc₁ hc₂
    rw [hφ1, Finset.sum_singleton, hρr, Nat.cast_one, one_mul]
    rcases le_or_gt (residual c) (1 / 3) with h3 | h3
    · rw [ha (Or.inr ⟨hf1, h3⟩), hf1, one_mul]
      exact hs1 h3
    · rw [(hcc ⟨hf1, h3⟩).1]
      exact hs2

/-- **Proposition 3.** Let `n ≥ 3`, `1 / (n - 1) ≤ c < 1`, `0 < δ ≤ 1`, `(1 - δ) Θ ≤ δ`, let `R` be
a correlation matrix and let `c |U| < 1`. For every asset `i` outside `U ∪ F`, the slope
`q - (S w₀) i` is nonnegative. -/
theorem slope_nonneg (h : IsPiece c δ R U F w₀ q) (hn : 3 ≤ n) (hc₁ : 1 / ((n : ℝ) - 1) ≤ c)
    (hc₂ : c < 1) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hΘ : (1 - δ) * Theta n c ≤ δ) (hR : IsCorr R)
    (hU : c * U.card < 1) {i : Fin n} (hiU : i ∉ U) (hiF : i ∉ F) :
    0 ≤ q - (Shrunk δ R *ᵥ w₀) i := by
  have hcard : U.card + F.card ≤ n - 1 := by
    rw [← Finset.card_union_of_disjoint h.disjoint]
    have : U ∪ F ⊆ Finset.univ.erase i := by
      intro a ha
      refine Finset.mem_erase.2 ⟨fun e => ?_, Finset.mem_univ a⟩
      rw [e, Finset.mem_union] at ha
      exact ha.elim hiU hiF
    simpa using Finset.card_le_card this
  have hφ : (0 : ℝ) < F.card := by exact_mod_cast h.nonempty.card_pos
  set y := Real.sqrt (w₀ ⬝ᵥ R *ᵥ w₀) with hy
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hyw : y ^ 2 = w₀ ⬝ᵥ R *ᵥ w₀ := Real.sq_sqrt (corr_nonneg hR w₀)
  have hb := h.bound hn hc₁ hc₂ hδ₀ hδ₁ hR hU hcard hy0 hyw
  have hi : (Shrunk δ R *ᵥ w₀) i ≤ (1 - δ) * y := by
    rw [shrunk_mulVec, h.zero i hiU hiF, mul_zero, zero_add]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (corr_abs_le hR w₀ i hy0 hyw))
      (sub_nonneg.2 hδ₁)
  have ha := h.average
  have hρ : 0 < 1 - c * U.card := by linarith
  have h1 := mul_le_mul_of_nonneg_left hb (sub_nonneg.2 hδ₁)
  have h2 := mul_le_mul_of_nonneg_left hΘ hρ.le
  have h3 : 0 ≤ F.card * (q - (1 - δ) * y) := by
    rw [mul_sub, ha]
    linarith
  have h4 := nonneg_of_mul_nonneg_right h3 hφ
  linarith

end IsPiece

end ShrinkageThresholdReentryUnderPositionL
