/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import ShrinkageThresholdReentryUnderPositionL.Rescaling
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The witness W2

Here `n = 3`, `1/2 < c < 2/3`, `r = 1 - c` and `a = c / (2r)`, and `0 < δ < Θ / (1 + Θ)`.
-/

@[expose] public section

namespace ShrinkageThresholdReentryUnderPositionL

open Matrix

variable {c δ θ t : ℝ}

/-- `1/2 < a < 1` and `2 a r = c`, for `1/2 < c < 2/3`. -/
theorem twoCos_spec (hc₁ : 1 / 2 < c) (hc₂ : c < 2 / 3) :
    1 / 2 < twoCos c ∧ twoCos c < 1 ∧ 2 * twoCos c * (1 - c) = c := by
  have h : 0 < 2 * (1 - c) := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [twoCos, lt_div_iff₀ h]
    linarith
  · rw [twoCos, div_lt_one h]
    linarith
  · have : 1 - c ≠ 0 := by linarith
    unfold twoCos
    field_simp

/-- `Θ = 2a²` for `n = 3` and `1/2 < c < 2/3`. -/
theorem theta_two (hc₁ : 1 / 2 < c) (hc₂ : c < 2 / 3) : Theta 3 c = 2 * twoCos c ^ 2 := by
  have h1 : 1 / (((3 : ℕ) : ℝ) - 1) ≤ c := by
    norm_num
    linarith
  have hc : c < 1 := by linarith
  have hm : (numCapped c : ℝ) = 1 := by
    obtain ⟨hm1, -, -, -, hf⟩ := parameter_ranges 3 le_rfl c h1 hc
    unfold numOther at hf
    push_cast at hf
    have : (1 : ℝ) ≤ numCapped c := by exact_mod_cast hm1
    linarith
  have hf : numOther 3 c = 1 := by
    rw [numOther, hm]
    norm_num
  have hr : residual c = 1 - c := by rw [residual, hm, one_mul]
  have hne : 1 - c ≠ 0 := by linarith
  rw [((theta_cases 3 le_rfl c h1 hc).2.2.2.2 ⟨hf, by rw [hr]; linarith⟩).1, hr, twoCos]
  field_simp
  ring

/-- For `0 ≤ a ≤ 1` the matrix of W2 is a correlation matrix. It is the Gram matrix of three unit
vectors in the plane. -/
theorem twoCorr_isCorr (h0 : 0 ≤ twoCos c) (h1 : twoCos c ≤ 1) : IsCorr (twoCorr c) := by
  refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_, fun j => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [twoCorr]
  · have e : star x ⬝ᵥ twoCorr c *ᵥ x =
        (x 0 + twoCos c * x 1 + (1 - 2 * twoCos c ^ 2) * x 2) ^ 2 +
          (1 - twoCos c ^ 2) * (x 1 - 2 * twoCos c * x 2) ^ 2 := by
      simp only [twoCorr, dotProduct, Matrix.mulVec, Fin.sum_univ_three, star_trivial,
        Matrix.of_apply, Matrix.cons_val]
      ring
    rw [e]
    have h2 : 0 ≤ 1 - twoCos c ^ 2 := by nlinarith
    positivity
  · fin_cases j <;> simp [twoCorr]

/-- The gradients at the portfolio `(0, x, 1 - x)`. -/
theorem grad_two (μ₀ x : ℝ) :
    grad (rescaled θ (twoCorr c)) ![μ₀, 1, 0] t ![0, x, 1 - x] =
      ![t * μ₀ - (twoCos c * x + (1 - 2 * twoCos c ^ 2) * (1 - x)),
        t - (θ * x + (x - twoCos c * (1 - x))),
        -(θ * (1 - x) + (-twoCos c * x + (1 - x)))] := by
  ext j
  rw [grad, rescaled_mulVec]
  fin_cases j <;> simp [twoCorr, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- Optimality in the reduced problem, with the budget multiplier `ν`. -/
theorem isOptB_two (hθ : 0 < θ) (hR : IsCorr (twoCorr c)) {x : ℝ} (hx : 1 - c ≤ x ∧ x ≤ c)
    (hx0 : 0 ≤ x ∧ x ≤ 1) (μ₀ ν : ℝ)
    (h1 : ν ≤ t - (θ * x + (x - twoCos c * (1 - x))))
    (h2 : x < c → t - (θ * x + (x - twoCos c * (1 - x))) ≤ ν)
    (h3 : ν = -(θ * (1 - x) + (-twoCos c * x + (1 - x)))) :
    IsOptB (redCap c (0 : Fin 3)) (rescaled θ (twoCorr c)) ![μ₀, 1, 0] t ![0, x, 1 - x] := by
  refine isOptB_of_multiplier (rescaled_posDef hθ hR).posSemidef
    ⟨by simp [Fin.sum_univ_three], fun j => ?_⟩ ν (fun j => ?_) fun j => ?_
  · fin_cases j
    · simp [redCap]
    · simpa [redCap] using ⟨hx0.1, hx.2⟩
    · simp only [redCap, Fin.reduceFinMk, Matrix.cons_val, Fin.reduceEq, ite_false]
      constructor <;> linarith
  · rw [grad_two]
    fin_cases j
    · exact fun h => absurd h (lt_irrefl _)
    · exact fun _ => h1
    · exact fun _ => h3.le
  · rw [grad_two]
    fin_cases j
    · intro h
      simp [redCap] at h
    · intro h
      exact h2 (by simpa [redCap] using h)
    · exact fun _ => h3.ge

/-- The main range of W2: `1/2 < c < 2/3`, `0 < δ < 1` and `2a(1 - a) < θ < 2a²`. -/
theorem vanishes_two (hc₁ : 1 / 2 < c) (hc₂ : c < 2 / 3) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (h1 : 2 * twoCos c * (1 - twoCos c) < odds δ) (h2 : odds δ < 2 * twoCos c ^ 2) :
    VanishesOnlyAt c (Shrunk δ (twoCorr c)) (twoReturns c (odds δ)) 0 (twoTime c (odds δ)) := by
  obtain ⟨ha1, ha2, hac⟩ := twoCos_spec hc₁ hc₂
  have hR := twoCorr_isCorr (c := c) (by linarith) ha2.le
  have hθ := odds_pos hδ₀ hδ₁
  set θ := odds δ with hθdef
  set a := twoCos c with ha
  set η := twoGain c θ with hη
  have hηeq : η = (1 - c) * (2 * a ^ 2 - θ) := rfl
  have hηpos : 0 < η := mul_pos (by linarith) (by linarith)
  set T := twoScale c θ with hT
  have hTeq : T = (2 * c - 1) * (1 + a + θ) := rfl
  have hQ : 0 < 1 + a + θ := by linarith
  have hTpos : 0 < T := mul_pos (by linarith) hQ
  set μ₀ := η / T with hμ₀
  have hμT : T * μ₀ = η := mul_div_cancel₀ _ hTpos.ne'
  have hμpos : 0 < μ₀ := div_pos hηpos hTpos
  have hret : twoReturns c θ = ![μ₀, 1, 0] := rfl
  have htime : twoTime c θ = T / (1 + θ) := rfl
  rw [hret, htime]
  -- two identities at the capped portfolio `(0, c, 1 - c)`
  have hgap : (a * c + (1 - 2 * a ^ 2) * (1 - c)) - (θ * (1 - c) + (-a * c + (1 - c))) = η := by
    have : a * c = 2 * a ^ 2 * (1 - c) := by
      calc a * c = a * (2 * a * (1 - c)) := by rw [hac]
        _ = 2 * a ^ 2 * (1 - c) := by ring
    rw [hηeq]
    linarith
  have hdiff : ∀ s x : ℝ, (s - (θ * x + (x - a * (1 - x)))) -
      (-(θ * (1 - x) + (-a * x + (1 - x)))) = s - (2 * x - 1) * (1 + a + θ) := by
    intro s x
    ring
  have hcapped : ∀ s, T ≤ s → IsOptB (redCap c (0 : Fin 3)) (rescaled θ (twoCorr c))
      ![μ₀, 1, 0] s ![0, c, 1 - c] := by
    intro s hs
    refine isOptB_two hθ hR ⟨by linarith, le_rfl⟩ ⟨by linarith, by linarith⟩ μ₀ _ ?_
      (fun h => absurd h (lt_irrefl _)) rfl
    have := hdiff s c
    rw [← hTeq] at this
    linarith
  have hc₁' : 1 / (((3 : ℕ) : ℝ) - 1) ≤ c := by
    norm_num
    linarith
  refine vanishesOnlyAt_of_reduced le_rfl hc₁' hδ₀ hδ₁ hR hTpos ⟨_, hcapped T le_rfl, ?_⟩ ?_
  · intro l hl
    have h3 := hdiff T c
    rw [← hTeq] at h3
    rw [grad_two]
    fin_cases l
    · exact le_rfl
    · change T * μ₀ - (a * c + (1 - 2 * a ^ 2) * (1 - c)) ≤ T - (θ * c + (c - a * (1 - c)))
      rw [hμT]
      linarith
    · change T * μ₀ - (a * c + (1 - 2 * a ^ 2) * (1 - c)) ≤ -(θ * (1 - c) + (-a * c + (1 - c)))
      rw [hμT]
      linarith
  · intro s hs hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- before `T` both assets are free
      set x := 1 / 2 + s / (2 * (1 + a + θ)) with hx
      have hx2 : (2 * x - 1) * (1 + a + θ) = s := by
        rw [hx]
        field_simp
        ring
      have hx1 : 1 / 2 < x := by
        have : 0 < s / (2 * (1 + a + θ)) := by positivity
        linarith
      have hxc : x < c := by
        have h3 : (2 * x - 1) * (1 + a + θ) < (2 * c - 1) * (1 + a + θ) := by
          rw [hx2, ← hTeq]
          exact hlt
        have := lt_of_mul_lt_mul_right h3 hQ.le
        linarith
      have h4 := hdiff s x
      rw [hx2, sub_self] at h4
      refine ⟨_, 1, isOptB_two hθ hR ⟨by linarith, hxc.le⟩ ⟨by linarith, by linarith⟩ μ₀ _
        (by linarith) (fun _ => by linarith) rfl, ?_, ?_⟩
      · change 0 < x
        linarith
      · rw [grad_two]
        change s - (θ * x + (x - a * (1 - x))) <
          s * μ₀ - (a * x + (1 - 2 * a ^ 2) * (1 - x))
        -- the gap is affine in `s`, zero at `T` and positive at `0`
        have h5 : T * ((s * μ₀ - (a * x + (1 - 2 * a ^ 2) * (1 - x))) -
            (s - (θ * x + (x - a * (1 - x))))) = (T - s) * (θ / 2 - a * (1 - a)) := by
          have h6 : T * (s * μ₀) = s * η := by rw [← hμT]; ring
          have h7 : T * x = T / 2 + (2 * c - 1) * s / 2 := by
            rw [hTeq, ← hx2]
            ring
          have h8 : s * T = s * ((2 * c - 1) * (1 + a + θ)) := by rw [hTeq]
          have e : T * ((s * μ₀ - (a * x + (1 - 2 * a ^ 2) * (1 - x))) -
              (s - (θ * x + (x - a * (1 - x))))) =
              T * (s * μ₀) - s * T + (T * x) * (θ + 2 - 2 * a ^ 2) -
                T * (1 + a - 2 * a ^ 2) := by ring
          rw [e, h6, h7, h8, hηeq]
          linear_combination (2 * a * s) * hac
        have h6 : 0 < (T - s) * (θ / 2 - a * (1 - a)) :=
          mul_pos (by linarith) (by linarith)
        rw [← h5] at h6
        have := pos_of_mul_pos_right h6 hTpos.le
        linarith
    · -- after `T` the third asset is free and has a smaller gradient
      refine ⟨_, 2, hcapped s hgt.le, ?_, ?_⟩
      · change 0 < 1 - c
        linarith
      · rw [grad_two]
        change -(θ * (1 - c) + (-a * c + (1 - c))) <
          s * μ₀ - (a * c + (1 - 2 * a ^ 2) * (1 - c))
        have h3 := mul_lt_mul_of_pos_right hgt hμpos
        rw [hμT] at h3
        linarith

/-- Shrinking twice, by `b` and then by `δ`, is shrinking once by `δ + (1 - δ) b`. -/
theorem shrunk_shrunk {n : ℕ} (δ b : ℝ) (R : Matrix (Fin n) (Fin n) ℝ) :
    Shrunk δ (Shrunk b R) = Shrunk (δ + (1 - δ) * b) R := by
  ext i j
  simp only [Shrunk, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem shrunk_isCorr {n : ℕ} {b : ℝ} (h0 : 0 ≤ b) (h1 : b ≤ 1)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsCorr R) : IsCorr (Shrunk b R) :=
  ⟨shrunk_posSemidef h0 h1 hR, fun j => by simp [Shrunk, hR.2 j]⟩

/-- **Witness W2.** Let `n = 3`, `1/2 < c < 2/3`, `a = c / (2(1 - c))`, `0 < δ < Θ / (1 + Θ)` and
`θ = δ / (1 - δ)`. Then `1/2 < a < 1`, `Θ = 2a²` and `2a(1 - a) < 2a²`. If `θ > 2a(1 - a)`, then
`twoCorr c` is a correlation matrix, and with the returns `twoReturns c θ` the weight of the first
asset is zero at `t* > 0` and positive at every other `t > 0`. If `θ ≤ 2a(1 - a)`, take any `θ'`
with `2a(1 - a) < θ' < 2a²` and `b = (θ' - θ) / (1 + θ')`. The same holds for the correlation
matrix `b I + (1 - b) twoCorr c`, with the returns and `t*` computed from `θ'`. -/
theorem witness_two (c : ℝ) (hc₁ : 1 / 2 < c) (hc₂ : c < 2 / 3) (δ : ℝ) (hδ₀ : 0 < δ)
    (hδ : δ < Theta 3 c / (1 + Theta 3 c)) :
    (1 / 2 < twoCos c ∧ twoCos c < 1 ∧ Theta 3 c = 2 * twoCos c ^ 2 ∧
      2 * twoCos c * (1 - twoCos c) < 2 * twoCos c ^ 2) ∧
    (2 * twoCos c * (1 - twoCos c) < odds δ →
      IsCorr (twoCorr c) ∧
        VanishesOnlyAt c (Shrunk δ (twoCorr c)) (twoReturns c (odds δ)) 0 (twoTime c (odds δ))) ∧
    (odds δ ≤ 2 * twoCos c * (1 - twoCos c) →
      ∀ θ' : ℝ, 2 * twoCos c * (1 - twoCos c) < θ' → θ' < 2 * twoCos c ^ 2 →
        IsCorr (Shrunk ((θ' - odds δ) / (1 + θ')) (twoCorr c)) ∧
          VanishesOnlyAt c (Shrunk δ (Shrunk ((θ' - odds δ) / (1 + θ')) (twoCorr c)))
            (twoReturns c θ') 0 (twoTime c θ')) := by
  obtain ⟨ha1, ha2, -⟩ := twoCos_spec hc₁ hc₂
  have hΘ := theta_two hc₁ hc₂
  have hΘ0 : 0 < Theta 3 c := by
    rw [hΘ]
    positivity
  obtain ⟨hδ₁, hθΘ⟩ := lt_threshold hΘ0 hδ
  rw [hΘ] at hθΘ
  have hR := twoCorr_isCorr (c := c) (by linarith) ha2.le
  refine ⟨⟨ha1, ha2, hΘ, by nlinarith⟩, fun h => ⟨hR, vanishes_two hc₁ hc₂ hδ₀ hδ₁ h hθΘ⟩, ?_⟩
  intro h θ' h1 h2
  have hθ := odds_pos hδ₀ hδ₁
  have hθ' : 0 < 1 + θ' := by linarith
  have hb0 : 0 < (θ' - odds δ) / (1 + θ') := div_pos (by linarith) hθ'
  have hb1 : (θ' - odds δ) / (1 + θ') < 1 := by
    rw [div_lt_one hθ']
    linarith
  refine ⟨shrunk_isCorr hb0.le hb1.le hR, ?_⟩
  -- the matrix is the shrinkage of `twoCorr c` by `δ' = θ' / (1 + θ')`
  have hδ' : δ + (1 - δ) * ((θ' - odds δ) / (1 + θ')) = θ' / (1 + θ') := by
    have h3 : 1 - δ ≠ 0 := (sub_pos.2 hδ₁).ne'
    rw [odds]
    field_simp
    ring
  have hd1 : θ' / (1 + θ') < 1 := by
    rw [div_lt_one hθ']
    linarith
  have hodds : odds (θ' / (1 + θ')) = θ' := by
    have h3 : 1 - θ' / (1 + θ') = 1 / (1 + θ') := by
      field_simp
      ring
    rw [odds, h3]
    field_simp
  rw [shrunk_shrunk, hδ']
  have := vanishes_two (δ := θ' / (1 + θ')) hc₁ hc₂ (div_pos (by linarith) hθ') hd1
    (by rwa [hodds]) (by rwa [hodds])
  rwa [hodds] at this

end ShrinkageThresholdReentryUnderPositionL
