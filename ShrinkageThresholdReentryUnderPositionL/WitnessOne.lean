/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import ShrinkageThresholdReentryUnderPositionL.Rescaling
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The witness W1

For `n ≥ 3` and `1 / (n - 1) ≤ c < 1` outside case (c), and `0 < δ < Θ / (1 + Θ)`, an explicit
correlation matrix and explicit returns make the weight of the first asset vanish at one time only.

All vectors take one value at the first asset, one on `U` and one on `F`. Here `U` is the set of
indices `1, ..., m` and `F` is the set of indices above `m`, with `m = numCapped c`.
-/

@[expose] public section

namespace ShrinkageThresholdReentryUnderPositionL

open Matrix

variable {n : ℕ} {c δ θ t : ℝ}

/-! ## Block vectors -/

/-- The vector with value `p` at the first asset, `x` on `U` and `y` on `F`. -/
noncomputable def blk (n : ℕ) (c p x y : ℝ) : Fin n → ℝ := fun j =>
  if (j : ℕ) = 0 then p else if ((j : ℕ) : ℤ) ≤ numCapped c then x else y

theorem blk_cases (p x y : ℝ) (j : Fin n) :
    ((j : ℕ) = 0 ∧ blk n c p x y j = p) ∨
      ((j : ℕ) ≠ 0 ∧ ((j : ℕ) : ℤ) ≤ numCapped c ∧ blk n c p x y j = x) ∨
      ((j : ℕ) ≠ 0 ∧ ¬ ((j : ℕ) : ℤ) ≤ numCapped c ∧ blk n c p x y j = y) := by
  unfold blk
  by_cases h : (j : ℕ) = 0
  · exact Or.inl ⟨h, by simp [h]⟩
  · by_cases h' : ((j : ℕ) : ℤ) ≤ numCapped c
    · exact Or.inr (Or.inl ⟨h, h', by simp [h, h']⟩)
    · exact Or.inr (Or.inr ⟨h, h', by simp [h, h']⟩)

/-- `U` has `m` elements and `F` has `f` elements. -/
theorem sum_blk (hm : 0 ≤ numCapped c) (hmn : numCapped c < n) (p x y : ℝ) :
    ∑ j, blk n c p x y j = p + numCapped c * x + numOther n c * y := by
  obtain ⟨M, hM⟩ := Int.eq_ofNat_of_zero_le hm
  obtain ⟨K, hK⟩ : ∃ K, n = M + 1 + K := ⟨n - (M + 1), by omega⟩
  subst hK
  have e : ∑ j, blk (M + 1 + K) c p x y j = ∑ j ∈ Finset.range (M + 1 + K),
      (if j = 0 then p else if j ≤ M then x else y) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => if j = 0 then p else if j ≤ M then x else y)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [blk, hM]
  have hmR : (numCapped c : ℝ) = M := by rw [hM]; simp
  rw [e, Finset.sum_range_add, Finset.sum_range_succ']
  have h1 : ∑ j ∈ Finset.range M, (if j + 1 = 0 then p else if j + 1 ≤ M then x else y) =
      M * x := by
    rw [Finset.sum_congr rfl (g := fun _ => x), Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    intro j hj
    have := Finset.mem_range.1 hj
    simp [Nat.succ_le_of_lt this]
  have h2 : ∑ j ∈ Finset.range K,
      (if M + 1 + j = 0 then p else if M + 1 + j ≤ M then x else y) = K * y := by
    rw [Finset.sum_congr rfl (g := fun _ => y), Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    intro j _
    have h3 : ¬ M + 1 + j = 0 := by omega
    have h4 : ¬ M + 1 + j ≤ M := by omega
    simp only [h3, h4, ite_false]
  rw [h1, h2, numOther, hmR]
  push_cast
  ring

theorem sum_blk_mul (hm : 0 ≤ numCapped c) (hmn : numCapped c < n) (p x y p' x' y' : ℝ) :
    ∑ j, blk n c p x y j * blk n c p' x' y' j =
      p * p' + numCapped c * (x * x') + numOther n c * (y * y') := by
  rw [← sum_blk hm hmn]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold blk
  split_ifs <;> rfl

/-! ## The correlation matrix -/

/-- The coefficient `(1 - k²) / (f - 1)`. It is `0` when `f = 1`. -/
noncomputable def oneSpread (n : ℕ) (c : ℝ) : ℝ :=
  (1 - oneCos n c ^ 2) / (numOther n c - 1)

theorem oneCos_mem (hr : 0 < residual c) (hr2 : residual c ≤ 1 / 2) :
    -1 ≤ oneCos n c ∧ oneCos n c ≤ 0 := by
  unfold oneCos
  split_ifs
  · constructor <;> norm_num
  · refine ⟨le_max_left _ _, max_le (by norm_num) ?_⟩
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

theorem oneSpread_mul (n : ℕ) (c : ℝ) :
    oneSpread n c * (numOther n c - 1) = 1 - oneCos n c ^ 2 := by
  unfold oneSpread
  by_cases h : numOther n c = 1
  · simp [oneCos, h]
  · have : numOther n c - 1 ≠ 0 := sub_ne_zero.2 h
    field_simp

theorem oneSpread_nonneg (hr : 0 < residual c) (hr2 : residual c ≤ 1 / 2)
    (hf : 1 ≤ numOther n c) : 0 ≤ oneSpread n c := by
  obtain ⟨h1, h2⟩ := oneCos_mem (n := n) hr hr2
  exact div_nonneg (by nlinarith) (by linarith)

/-- The matrix of W1 as a sum of a rank-one matrix and a centred matrix on `F`. It is the Gram
matrix of `z_a = e` on `{1} ∪ U` and `z_j = k e + √(1 - k²) x_j` on `F`, with `x_j` the vertices of
a regular simplex. -/
theorem oneCorr_apply (hm : 0 ≤ numCapped c) (i j : Fin n) :
    oneCorr n c i j = blk n c 1 1 (oneCos n c) i * blk n c 1 1 (oneCos n c) j +
      oneSpread n c * ((if i = j then numOther n c else 0) * blk n c 0 0 1 i -
        blk n c 0 0 1 i * blk n c 0 0 1 j) := by
  have hs := oneSpread_mul n c
  have hhead : ∀ a : Fin n, ((a : ℕ) : ℤ) ≤ numCapped c →
      blk n c 1 1 (oneCos n c) a = 1 ∧ blk n c 0 0 1 a = 0 := fun a ha => by
    unfold blk
    constructor <;> split_ifs <;> rfl
  have htail : ∀ a : Fin n, ¬ ((a : ℕ) : ℤ) ≤ numCapped c →
      blk n c 1 1 (oneCos n c) a = oneCos n c ∧ blk n c 0 0 1 a = 1 := fun a ha => by
    have h0 : (a : ℕ) ≠ 0 := fun h => ha (by rw [h]; exact_mod_cast hm)
    simp [blk, h0, ha]
  by_cases hij : i = j
  · subst hij
    have e : oneCorr n c i i = 1 := by simp [oneCorr]
    rw [e]
    by_cases hi : ((i : ℕ) : ℤ) ≤ numCapped c
    · rw [(hhead i hi).1, (hhead i hi).2]
      ring
    · rw [(htail i hi).1, (htail i hi).2, ite_eq_left rfl]
      linarith
  · by_cases hi : ((i : ℕ) : ℤ) ≤ numCapped c <;> by_cases hj : ((j : ℕ) : ℤ) ≤ numCapped c
    · rw [(hhead i hi).1, (hhead i hi).2, (hhead j hj).1, (hhead j hj).2]
      simp [oneCorr, hij, hi, hj]
    · rw [(hhead i hi).1, (hhead i hi).2, (htail j hj).1, (htail j hj).2]
      simp [oneCorr, hij, hi, hj]
    · rw [(htail i hi).1, (htail i hi).2, (hhead j hj).1, (hhead j hj).2]
      simp [oneCorr, hij, hi, hj]
    · rw [(htail i hi).1, (htail i hi).2, (htail j hj).1, (htail j hj).2]
      simp only [oneCorr, Matrix.of_apply, hij, hi, hj, ite_false, and_false, or_false, oneSpread]
      ring

theorem oneCorr_mulVec (hm : 0 ≤ numCapped c) (w : Fin n → ℝ)
    (i : Fin n) :
    (oneCorr n c *ᵥ w) i =
      blk n c 1 1 (oneCos n c) i * ∑ j, blk n c 1 1 (oneCos n c) j * w j +
        oneSpread n c * blk n c 0 0 1 i * (numOther n c * w i - ∑ j, blk n c 0 0 1 j * w j) := by
  have h : ∀ j, oneCorr n c i j * w j =
      blk n c 1 1 (oneCos n c) i * (blk n c 1 1 (oneCos n c) j * w j) +
        (oneSpread n c * blk n c 0 0 1 i * (if i = j then numOther n c * w j else 0) -
          oneSpread n c * blk n c 0 0 1 i * (blk n c 0 0 1 j * w j)) := by
    intro j
    rw [oneCorr_apply hm]
    split_ifs <;> ring
  rw [Matrix.mulVec, dotProduct, Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i)]
  ring

/-- The matrix of W1 is a correlation matrix if `0 ≤ m < n`, `0 < r ≤ 1/2` and `f ≥ 1`. -/
theorem oneCorr_isCorr (hm : 0 ≤ numCapped c) (hmn : numCapped c < n) (hr : 0 < residual c)
    (hr2 : residual c ≤ 1 / 2) (hf : 1 ≤ numOther n c) : IsCorr (oneCorr n c) := by
  refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w => ?_, fun j => by simp [oneCorr]⟩
  · ext i j
    rw [Matrix.conjTranspose_apply, star_trivial, oneCorr_apply hm, oneCorr_apply hm]
    by_cases h : i = j
    · subst h
      rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
      ring
  · set s := ∑ j, blk n c 1 1 (oneCos n c) j * w j with hs
    set s' := ∑ j, blk n c 0 0 1 j * w j with hs'
    have h1 : star w ⬝ᵥ oneCorr n c *ᵥ w = s ^ 2 +
        oneSpread n c * (numOther n c * ∑ j, blk n c 0 0 1 j * w j ^ 2 - s' ^ 2) := by
      have h : ∀ i, w i * (oneCorr n c *ᵥ w) i = s * (blk n c 1 1 (oneCos n c) i * w i) +
          (oneSpread n c * numOther n c * (blk n c 0 0 1 i * w i ^ 2) -
            oneSpread n c * s' * (blk n c 0 0 1 i * w i)) := by
        intro i
        rw [oneCorr_mulVec hm]
        ring
      rw [star_trivial, dotProduct, Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← hs, ← hs']
      ring
    have h2 : s' ^ 2 ≤ numOther n c * ∑ j, blk n c 0 0 1 j * w j ^ 2 := by
      have hsq : ∀ j, blk n c 0 0 1 j ^ 2 = blk n c 0 0 1 j := fun j => by
        unfold blk
        split_ifs <;> norm_num
      have h3 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (blk n c 0 0 1)
        (fun j => blk n c 0 0 1 j * w j)
      have h4 : ∑ j, blk n c 0 0 1 j ^ 2 = numOther n c := by
        rw [Finset.sum_congr rfl fun j _ => hsq j, sum_blk hm hmn]
        ring
      rw [h4] at h3
      have h5 : ∑ j, blk n c 0 0 1 j * (blk n c 0 0 1 j * w j) = s' := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, ← sq, hsq]
      have h6 : ∑ j, (blk n c 0 0 1 j * w j) ^ 2 = ∑ j, blk n c 0 0 1 j * w j ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_pow, hsq]
      rwa [h5, h6] at h3
    rw [h1]
    have h7 := mul_nonneg (oneSpread_nonneg (n := n) hr hr2 hf) (sub_nonneg.2 h2)
    positivity

/-! ## The reduced problem -/

/-- `ζ(x) = m x + k (1 - m x)`. -/
noncomputable def oneZeta (n : ℕ) (c x : ℝ) : ℝ :=
  numCapped c * x + oneCos n c * (1 - numCapped c * x)

/-- `(R v) a = ζ(x)` on `{1} ∪ U` and `k ζ(x)` on `F`, for `v = x` on `U` and `v = y` on `F`. -/
theorem oneCorr_mulVec_blk (hm : 0 ≤ numCapped c) (hmn : numCapped c < n)
    {x y : ℝ} (hxy : numCapped c * x + numOther n c * y = 1) (j : Fin n) :
    (oneCorr n c *ᵥ blk n c 0 x y) j =
      blk n c (oneZeta n c x) (oneZeta n c x) (oneCos n c * oneZeta n c x) j := by
  rw [oneCorr_mulVec hm, sum_blk_mul hm hmn, sum_blk_mul hm hmn]
  have hz : 1 * 0 + numCapped c * (1 * x) + numOther n c * (oneCos n c * y) = oneZeta n c x := by
    have : numOther n c * y = 1 - numCapped c * x := by linarith
    unfold oneZeta
    rw [← this]
    ring
  rw [hz]
  unfold blk
  split_ifs <;> ring

/-- The gradients of the three kinds of assets. -/
theorem grad_one (hm : 0 ≤ numCapped c) (hmn : numCapped c < n)
    {x y : ℝ} (hxy : numCapped c * x + numOther n c * y = 1) (μ₀ : ℝ) (j : Fin n) :
    grad (rescaled θ (oneCorr n c)) (blk n c μ₀ 1 0) t (blk n c 0 x y) j =
      blk n c (t * μ₀ - oneZeta n c x) (t - (θ * x + oneZeta n c x))
        (-(θ * y + oneCos n c * oneZeta n c x)) j := by
  rw [grad, rescaled_mulVec, oneCorr_mulVec_blk hm hmn hxy]
  unfold blk
  split_ifs <;> ring

/-- Optimality in the reduced problem, with the budget multiplier `ν`. -/
theorem isOptB_one (hm : 0 ≤ numCapped c) (hmn : numCapped c < n)
    (hθ : 0 < θ) (hR : IsCorr (oneCorr n c)) (h0 : 0 < n) {x y : ℝ}
    (hxy : numCapped c * x + numOther n c * y = 1) (hx : 0 ≤ x ∧ x ≤ c) (hy : 0 ≤ y ∧ y ≤ c)
    (μ₀ ν : ℝ) (h1 : 0 < x → ν ≤ t - (θ * x + oneZeta n c x))
    (h2 : x < c → t - (θ * x + oneZeta n c x) ≤ ν)
    (h3 : 0 < y → ν ≤ -(θ * y + oneCos n c * oneZeta n c x))
    (h4 : y < c → -(θ * y + oneCos n c * oneZeta n c x) ≤ ν) :
    IsOptB (redCap c (⟨0, h0⟩ : Fin n)) (rescaled θ (oneCorr n c)) (blk n c μ₀ 1 0) t
      (blk n c 0 x y) := by
  have hzero : ∀ j : Fin n, j = ⟨0, h0⟩ ↔ (j : ℕ) = 0 := fun j => Fin.ext_iff
  refine isOptB_of_multiplier (rescaled_posDef hθ hR).posSemidef ⟨?_, fun j => ?_⟩ ν
    (fun j => ?_) fun j => ?_
  · rw [sum_blk hm hmn]
    linarith
  · simp only [redCap, hzero, blk]
    split_ifs
    · exact ⟨le_rfl, le_rfl⟩
    · exact hx
    · exact hy
  · rw [grad_one hm hmn hxy]
    unfold blk
    split_ifs
    · exact fun h => absurd h (lt_irrefl _)
    · exact h1
    · exact h3
  · rw [grad_one hm hmn hxy]
    simp only [redCap, hzero, blk]
    split_ifs
    · exact fun h => absurd h (lt_irrefl _)
    · exact h2
    · exact h4

/-! ## The gain `η` -/

/-- For `n ≥ 3` and `1 / (n - 1) ≤ c < 1` outside case (c), `η = (r / f)(Θ - θ)`. -/
theorem oneGain_eq (hn : 3 ≤ n) (hc₁ : 1 / ((n : ℝ) - 1) ≤ c) (hc₂ : c < 1)
    (hcase : ¬ (numOther n c = 1 ∧ 1 / 3 < residual c)) (θ : ℝ) :
    oneGain n c θ = residual c / numOther n c * (Theta n c - θ) := by
  obtain ⟨-, hr0, -, hr2, hf⟩ := parameter_ranges n hn c hc₁ hc₂
  obtain ⟨-, hex, ha, hb, -⟩ := theta_cases n hn c hc₁ hc₂
  have hf0 : numOther n c ≠ 0 := by linarith
  have hr0' := hr0.ne'
  rcases hex with h | h | h
  · have hk : oneCos n c = -1 := by
      unfold oneCos
      split_ifs with h1
      · rfl
      · have h2 : residual c ≤ 1 / 4 := by
          rcases h with h | h
          · exact h
          · exact absurd h.1 h1
        refine max_eq_left ?_
        rw [div_le_iff₀ (by linarith)]
        linarith
    rw [oneGain, hk, ha h]
    field_simp
    ring
  · have hk : oneCos n c = (2 * residual c - 1) / (2 * residual c) := by
      have h1 : numOther n c ≠ 1 := by linarith [h.1]
      rw [oneCos, ite_eq_right h1]
      refine max_eq_right ?_
      rw [le_div_iff₀ (by linarith)]
      linarith [h.2]
    rw [oneGain, hk, hb h]
    field_simp
    ring
  · exact absurd h hcase

/-! ## The theorem -/

/-- **Witness W1.** Let `n ≥ 3`, `1 / (n - 1) ≤ c < 1`, not case (c) (`f = 1` and `r > 1/3`), and
`0 < δ < Θ / (1 + Θ)`. Then `oneCorr n c` is a correlation matrix, and with the returns
`oneReturns n c θ`, `θ = δ / (1 - δ)`, the weight of the first asset is zero at `t* > 0` and
positive at every other `t > 0`. The pair `(3, 1/2)` is in case (c). -/
theorem witness_one (n : ℕ) (hn : 3 ≤ n) (c : ℝ) (hc₁ : 1 / ((n : ℝ) - 1) ≤ c) (hc₂ : c < 1)
    (hcase : ¬ (numOther n c = 1 ∧ 1 / 3 < residual c)) (δ : ℝ) (hδ₀ : 0 < δ)
    (hδ : δ < Theta n c / (1 + Theta n c)) :
    IsCorr (oneCorr n c) ∧
      VanishesOnlyAt c (Shrunk δ (oneCorr n c)) (oneReturns n c (odds δ))
        ⟨0, Nat.lt_of_lt_of_le (Nat.succ_pos 2) hn⟩ (oneTime n c (odds δ)) := by
  obtain ⟨hm1, hr0, hrc, hr2, hf⟩ := parameter_ranges n hn c hc₁ hc₂
  have hc0 := limit_pos hn hc₁
  have hΘ := (theta_cases n hn c hc₁ hc₂).1
  obtain ⟨hδ₁, hθΘ⟩ := lt_threshold hΘ hδ
  have hθ := odds_pos hδ₀ hδ₁
  have hm : 0 ≤ numCapped c := by omega
  have hmR : (1 : ℝ) ≤ numCapped c := by exact_mod_cast hm1
  have hmn2 : (numCapped c : ℝ) ≤ n - 2 := by
    unfold numOther at hf
    linarith
  have hmn2' : numCapped c ≤ (n : ℤ) - 2 := by exact_mod_cast hmn2
  have hmn : numCapped c < n := by omega
  have h0 : 0 < n := Nat.lt_of_lt_of_le (Nat.succ_pos 2) hn
  have hR := oneCorr_isCorr hm hmn hr0 hr2 hf
  refine ⟨hR, ?_⟩
  set θ := odds δ with hθdef
  set M : ℝ := (numCapped c : ℝ) with hM
  set f := numOther n c with hfdef
  set r := residual c with hr
  set k := oneCos n c with hk
  have hf0 : 0 < f := by linarith
  have hrM : r = 1 - M * c := rfl
  obtain ⟨hk1, hk0⟩ := oneCos_mem (n := n) hr0 hr2
  rw [← hk] at hk1 hk0
  set η := oneGain n c θ with hη
  have hηpos : 0 < η := by
    rw [hη, oneGain_eq hn hc₁ hc₂ hcase]
    exact mul_pos (div_pos hr0 hf0) (by linarith)
  have hηeq : η = (1 - r + r * k) * (1 - k) - θ * r / f := rfl
  set T := η + θ * c with hT
  have hTpos : 0 < T := by positivity
  set μ₀ := η / T with hμ₀
  have hμT : T * μ₀ = η := mul_div_cancel₀ _ hTpos.ne'
  have hμpos : 0 < μ₀ := div_pos hηpos hTpos
  have hret : oneReturns n c θ = blk n c μ₀ 1 0 := rfl
  have htime : oneTime n c θ = T / (1 + θ) := rfl
  rw [hret, htime]
  -- the capped portfolio: `c` on `U` and `r / f` on `F`
  have hcapsum : M * c + f * (r / f) = 1 := by
    rw [mul_div_cancel₀ _ hf0.ne', hrM]
    ring
  have hy : 0 < r / f := div_pos hr0 hf0
  have hyc : r / f ≤ c := by
    rw [div_le_iff₀ hf0]
    nlinarith
  have hζc : oneZeta n c c = 1 - r + r * k := by
    unfold oneZeta
    rw [← hM, ← hk, hrM]
    ring
  have hθr : θ * (r / f) = θ * r / f := by ring
  have hcapped : ∀ s, T ≤ s → IsOptB (redCap c (⟨0, h0⟩ : Fin n)) (rescaled θ (oneCorr n c))
      (blk n c μ₀ 1 0) s (blk n c 0 c (r / f)) := by
    intro s hs
    refine isOptB_one hm hmn hθ hR h0 hcapsum ⟨hc0.le, le_rfl⟩ ⟨hy.le, hyc⟩ μ₀
      (-(θ * (r / f) + k * oneZeta n c c)) (fun _ => ?_) (fun h => absurd h (lt_irrefl _))
      (fun _ => le_rfl) (fun _ => le_rfl)
    rw [hζc, hθr]
    linarith
  -- one asset of `U` and one of `F`
  have hU1 : ((1 : ℕ) : ℤ) ≤ numCapped c := by exact_mod_cast hm1
  have hF1 : ¬ ((n - 1 : ℕ) : ℤ) ≤ numCapped c := by omega
  have hF0 : ¬ n - 1 = 0 := by omega
  refine vanishesOnlyAt_of_reduced hn hc₁ hδ₀ hδ₁ hR hTpos ⟨_, hcapped T le_rfl, ?_⟩ ?_
  · -- at `T` the gradient of the first asset equals that of every other asset
    intro l hl
    rw [grad_one hm hmn hcapsum, grad_one hm hmn hcapsum]
    have e0 : blk n c (T * μ₀ - oneZeta n c c) (T - (θ * c + oneZeta n c c))
        (-(θ * (r / f) + k * oneZeta n c c)) ⟨0, h0⟩ = T * μ₀ - oneZeta n c c := by simp [blk]
    rw [e0]
    rcases blk_cases (c := c) (T * μ₀ - oneZeta n c c) (T - (θ * c + oneZeta n c c))
      (-(θ * (r / f) + k * oneZeta n c c)) l with ⟨h, -⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩
    · simp [blk, h] at hl
    · refine le_of_le_of_eq ?_ h.symm
      rw [hμT]
      linarith
    · refine le_of_le_of_eq ?_ h.symm
      rw [hμT, hζc, hθr]
      linarith
  · intro s hs hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- before `T` the assets of `U` are held and have a smaller gradient
      set A := θ * (1 + M / f) + M * (1 - k) ^ 2 with hA
      set K := θ / f - (1 - k) * k with hK
      have hApos : 0 < A := by positivity
      have hKpos : 0 < K := by
        have h1 : 0 < θ / f := div_pos hθ hf0
        have h2 : (1 - k) * k ≤ 0 := mul_nonpos_iff.2 (Or.inl ⟨by linarith, hk0⟩)
        linarith
      have hTA : T = A * c - K := by
        rw [hT, hηeq, hA, hK, hrM]
        field_simp
        ring
      set X := (s + K) / A with hX
      have hXpos : 0 < X := by positivity
      have hAX : A * X = s + K := mul_div_cancel₀ _ hApos.ne'
      have hXc : X < c := by
        rw [hX, div_lt_iff₀ hApos]
        linarith
      have hM0 : 0 < M := by linarith
      set L := (1 - f * c) / M with hL
      have hML : M * L = 1 - f * c := mul_div_cancel₀ _ hM0.ne'
      have hLc : L ≤ c := by
        rw [hL, div_le_iff₀ hM0]
        have h1 : 1 ≤ c * ((n : ℝ) - 1) := by
          have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
          exact (div_le_iff₀ (by linarith)).1 hc₁
        have h2 : f = n - 1 - M := rfl
        rw [h2]
        linarith
      set x := max X L with hx
      have hxX : X ≤ x := le_max_left _ _
      have hxL : L ≤ x := le_max_right _ _
      have hxpos : 0 < x := hXpos.trans_le hxX
      have hxc : x ≤ c := max_le hXc.le hLc
      set y := (1 - M * x) / f with hydef
      have hfy : f * y = 1 - M * x := mul_div_cancel₀ _ hf0.ne'
      have hsum : M * x + f * y = 1 := by linarith
      have hy0 : 0 < y := by
        refine div_pos ?_ hf0
        have := mul_le_mul_of_nonneg_left hxc hM0.le
        linarith
      have hyc' : y ≤ c := by
        rw [hydef, div_le_iff₀ hf0]
        have := mul_le_mul_of_nonneg_left hxL hM0.le
        linarith
      -- the difference of the gradients on `U` and on `F`
      have hD : (s - (θ * x + oneZeta n c x)) - (-(θ * y + k * oneZeta n c x)) =
          s + K - A * x := by
        unfold oneZeta
        rw [← hM, ← hk, hydef, hA, hK]
        field_simp
        ring
      have hopt : IsOptB (redCap c (⟨0, h0⟩ : Fin n)) (rescaled θ (oneCorr n c))
          (blk n c μ₀ 1 0) s (blk n c 0 x y) := by
        rcases le_total L X with hcmp | hcmp
        · have e : x = X := max_eq_left hcmp
          have hD0 : s + K - A * x = 0 := by rw [e, hAX]; ring
          refine isOptB_one hm hmn hθ hR h0 hsum ⟨hxpos.le, hxc⟩ ⟨hy0.le, hyc'⟩ μ₀
            (-(θ * y + k * oneZeta n c x)) (fun _ => ?_) (fun _ => ?_) (fun _ => le_rfl)
            (fun _ => le_rfl) <;> linarith
        · have e : x = L := max_eq_right hcmp
          have ey : y = c := by
            rw [hydef, e, hML]
            field_simp
            ring
          have hD0 : s + K - A * x ≤ 0 := by
            have := mul_le_mul_of_nonneg_left hxX hApos.le
            linarith
          refine isOptB_one hm hmn hθ hR h0 hsum ⟨hxpos.le, hxc⟩ ⟨hy0.le, hyc'⟩ μ₀
            (s - (θ * x + oneZeta n c x)) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => ?_)
            (fun h => absurd h (by rw [ey]; exact lt_irrefl _))
          linarith
      refine ⟨_, ⟨1, by omega⟩, hopt, ?_, ?_⟩
      · simpa [blk, hm1] using hxpos
      · rw [grad_one hm hmn hsum, grad_one hm hmn hsum]
        have e1 : blk n c (s * μ₀ - oneZeta n c x) (s - (θ * x + oneZeta n c x))
            (-(θ * y + oneCos n c * oneZeta n c x)) (⟨1, by omega⟩ : Fin n) =
              s - (θ * x + oneZeta n c x) := by simp [blk, hm1]
        have e0 : blk n c (s * μ₀ - oneZeta n c x) (s - (θ * x + oneZeta n c x))
            (-(θ * y + oneCos n c * oneZeta n c x)) (⟨0, h0⟩ : Fin n) =
              s * μ₀ - oneZeta n c x := by simp [blk]
        rw [e1, e0]
        -- it remains to see `s (1 - μ₀) < θ x`
        have h1 : c * s < T * X := by
          rw [hX, ← mul_div_assoc, lt_div_iff₀ hApos]
          have h2 : c * s * A = (T + K) * s := by rw [hTA]; ring
          have h3 := mul_lt_mul_of_pos_left hlt hKpos
          rw [h2]
          linarith
        have h4 : T * (s * (1 - μ₀)) = θ * (c * s) := by
          have : T * (s * (1 - μ₀)) = s * (T - T * μ₀) := by ring
          rw [this, hμT, hT]
          ring
        have h5 : T * (s * (1 - μ₀)) < T * (θ * x) := by
          rw [h4]
          have h6 := mul_lt_mul_of_pos_left h1 hθ
          have h7 := mul_le_mul_of_nonneg_left hxX (mul_pos hθ hTpos).le
          linarith
        have h8 := lt_of_mul_lt_mul_left h5 hTpos.le
        linarith
    · -- after `T` the assets of `F` are held and have a smaller gradient
      refine ⟨_, ⟨n - 1, by omega⟩, hcapped s hgt.le, ?_, ?_⟩
      · simpa [blk, hF0, hF1] using hy
      · rw [grad_one hm hmn hcapsum, grad_one hm hmn hcapsum]
        have e1 : blk n c (s * μ₀ - oneZeta n c c) (s - (θ * c + oneZeta n c c))
            (-(θ * (r / f) + oneCos n c * oneZeta n c c)) (⟨n - 1, by omega⟩ : Fin n) =
              -(θ * (r / f) + k * oneZeta n c c) := by simp only [blk, hF0, hF1, ite_false, hk]
        have e0 : blk n c (s * μ₀ - oneZeta n c c) (s - (θ * c + oneZeta n c c))
            (-(θ * (r / f) + oneCos n c * oneZeta n c c)) (⟨0, h0⟩ : Fin n) =
              s * μ₀ - oneZeta n c c := by simp [blk]
        rw [e1, e0, hζc, hθr]
        have h1 := mul_lt_mul_of_pos_right hgt hμpos
        rw [hμT] at h1
        linarith

end ShrinkageThresholdReentryUnderPositionL
