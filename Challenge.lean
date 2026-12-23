/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The sharp shrinkage that prevents re-entry under a common position limit: statements

An investor with risk tolerance `t > 0` holds the portfolio `w(t)` that maximizes
`t μᵀw - (1/2) wᵀSw` subject to `∑ j, w j = 1` and `0 ≤ w j ≤ c` for every asset `j`. There are
`n ≥ 3` assets of equal volatility, the position limit satisfies `1 / (n - 1) ≤ c < 1`, and
`S = δ I + (1 - δ) R` for a correlation matrix `R` and a shrinkage `0 < δ ≤ 1`. An asset re-enters
if its weight is positive, then zero, then positive again at some `0 < t₁ < t₂ < t₃`. The shrinkage
`δ` is safe if no asset re-enters, whatever the correlation matrix `R` and the expected returns `μ`.

For `(n, c) ≠ (3, 1/2)`, `δ` is safe if and only if `δ ≥ Θ / (1 + Θ)`, with `Θ = Theta n c`. For
`(n, c) = (3, 1/2)` every `0 < δ ≤ 1` is safe. This file states that theorem, its form for
`3/4 ≤ c < 1`, the behaviour of single assets, the explicit witnesses below the threshold and two
numerical instances.
-/

@[expose] public section

namespace ShrinkageThresholdReentryUnderPositionL

open Matrix Filter Topology

/-! ## Portfolios -/

/-- A correlation matrix: real symmetric positive semidefinite with unit diagonal. Over `ℝ`,
`Matrix.PosSemidef` includes symmetry. -/
def IsCorr {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  R.PosSemidef ∧ ∀ j, R j j = 1

/-- The shrunk matrix `S = δ I + (1 - δ) R`. -/
def Shrunk {n : ℕ} (δ : ℝ) (R : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  δ • (1 : Matrix (Fin n) (Fin n) ℝ) + (1 - δ) • R

/-- Feasible portfolios: the weights sum to `1` and each lies between `0` and the position limit
`c`, both ends included. -/
def Feas {n : ℕ} (c : ℝ) (w : Fin n → ℝ) : Prop :=
  (∑ j, w j) = 1 ∧ ∀ j, 0 ≤ w j ∧ w j ≤ c

/-- The mean-variance objective `t μᵀw - (1/2) wᵀSw` at risk tolerance `t`. -/
noncomputable def obj {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ) (t : ℝ)
    (w : Fin n → ℝ) : ℝ :=
  t * (μ ⬝ᵥ w) - (1 / 2) * (w ⬝ᵥ (S *ᵥ w))

/-- `w` maximizes the objective over the feasible portfolios. By `existsUnique_isOpt` there is
exactly one such `w` at each `t` when `n ≥ 3`, `1 / (n - 1) ≤ c`, `S = Shrunk δ R`, `R` is a
correlation matrix and `0 < δ ≤ 1`. It is the portfolio `w(t)`. -/
def IsOpt {n : ℕ} (c : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ) (t : ℝ)
    (w : Fin n → ℝ) : Prop :=
  Feas c w ∧ ∀ v, Feas c v → obj S μ t v ≤ obj S μ t w

/-- `δ` is safe for `(n, c)`: for every correlation matrix `R`, all expected returns `μ` and every
asset `i`, there are no `0 < t₁ < t₂ < t₃` at which the optimal weight of asset `i` is positive,
then zero, then positive again. -/
def Safe (n : ℕ) (c δ : ℝ) : Prop :=
  ∀ R : Matrix (Fin n) (Fin n) ℝ, IsCorr R →
  ∀ (μ : Fin n → ℝ) (i : Fin n) (t₁ t₂ t₃ : ℝ) (w₁ w₂ w₃ : Fin n → ℝ),
    0 < t₁ → t₁ < t₂ → t₂ < t₃ →
    IsOpt c (Shrunk δ R) μ t₁ w₁ → IsOpt c (Shrunk δ R) μ t₂ w₂ →
    IsOpt c (Shrunk δ R) μ t₃ w₃ →
    ¬ (0 < w₁ i ∧ w₂ i = 0 ∧ 0 < w₃ i)

/-- The set `{t > 0 : w_i(t) > 0}` of risk tolerances at which asset `i` is held. -/
def heldTimes {n : ℕ} (c : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ) (i : Fin n) :
    Set ℝ :=
  {t | 0 < t ∧ ∃ w, IsOpt c S μ t w ∧ 0 < w i}

/-- The weight of asset `i` is zero at the risk tolerance `s > 0` and positive at every other
risk tolerance `t > 0`. -/
def VanishesOnlyAt {n : ℕ} (c : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ) (i : Fin n)
    (s : ℝ) : Prop :=
  0 < s ∧ (∃ w, IsOpt c S μ s w ∧ w i = 0) ∧
    ∀ t, 0 < t → t ≠ s → ∃ w, IsOpt c S μ t w ∧ 0 < w i

/-! ## The threshold -/

/-- `m = ⌈1/c⌉ - 1`. -/
noncomputable def numCapped (c : ℝ) : ℤ :=
  ⌈1 / c⌉ - 1

/-- `r = 1 - m c`. -/
noncomputable def residual (c : ℝ) : ℝ :=
  1 - (numCapped c : ℝ) * c

/-- `f = n - 1 - m`, as a real number. -/
noncomputable def numOther (n : ℕ) (c : ℝ) : ℝ :=
  (n : ℝ) - 1 - (numCapped c : ℝ)

/-- `Θ(n, c)`. With `r = residual c` and `f = numOther n c` it is
(a) `f (2/r - 4)` if `r ≤ 1/4`, or if `f = 1` and `r ≤ 1/3`;
(b) `f / (4 r²)` if `f ≥ 2` and `r > 1/4`;
(c) `(1 - r)² / (2 r²)` if `f = 1` and `r > 1/3`.
For `n ≥ 3` and `1 / (n - 1) ≤ c < 1` these cases are exhaustive (`theta_cases`). -/
noncomputable def Theta (n : ℕ) (c : ℝ) : ℝ :=
  if residual c ≤ 1 / 4 ∨ (numOther n c = 1 ∧ residual c ≤ 1 / 3) then
    numOther n c * (2 / residual c - 4)
  else if 2 ≤ numOther n c then numOther n c / (4 * residual c ^ 2)
  else (1 - residual c) ^ 2 / (2 * residual c ^ 2)

/-- `θ = δ / (1 - δ)`, used for `δ < 1`. -/
noncomputable def odds (δ : ℝ) : ℝ :=
  δ / (1 - δ)

/-! ## The witness W1

Assets are indexed from `0`, so asset `1` of the text is index `0`. The set `{1} ∪ U` is the set of
indices `j ≤ m` and `F` is the set of indices `j > m`, where `m = numCapped c`. -/

/-- `k = -1` if `f = 1`, and `k = max (-1) ((2r - 1) / (2r))` otherwise. -/
noncomputable def oneCos (n : ℕ) (c : ℝ) : ℝ :=
  if numOther n c = 1 then -1 else max (-1) ((2 * residual c - 1) / (2 * residual c))

/-- The correlation matrix of W1. The diagonal is `1`, two assets of `{1} ∪ U` have correlation
`1`, an asset of `{1} ∪ U` and one of `F` have correlation `k`, and two distinct assets of `F` have
correlation `k² - (1 - k²) / (f - 1)`. -/
noncomputable def oneCorr (n : ℕ) (c : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if i = j then 1
    else if ((i : ℕ) : ℤ) ≤ numCapped c ∧ ((j : ℕ) : ℤ) ≤ numCapped c then 1
    else if ((i : ℕ) : ℤ) ≤ numCapped c ∨ ((j : ℕ) : ℤ) ≤ numCapped c then oneCos n c
    else oneCos n c ^ 2 - (1 - oneCos n c ^ 2) / (numOther n c - 1)

/-- `η = (1 - r + r k)(1 - k) - θ r / f`. -/
noncomputable def oneGain (n : ℕ) (c θ : ℝ) : ℝ :=
  (1 - residual c + residual c * oneCos n c) * (1 - oneCos n c) - θ * residual c / numOther n c

/-- The expected returns of W1: `η / (η + θ c)` for asset `1`, then `1` on `U` and `0` on `F`. -/
noncomputable def oneReturns (n : ℕ) (c θ : ℝ) : Fin n → ℝ := fun j =>
  if (j : ℕ) = 0 then oneGain n c θ / (oneGain n c θ + θ * c)
  else if ((j : ℕ) : ℤ) ≤ numCapped c then 1
  else 0

/-- `t* = (η + θ c) / (1 + θ)` for W1. -/
noncomputable def oneTime (n : ℕ) (c θ : ℝ) : ℝ :=
  (oneGain n c θ + θ * c) / (1 + θ)

/-! ## The witness W2

Here `n = 3`, `1/2 < c < 2/3` and `r = 1 - c`. -/

/-- `a = c / (2r)` with `r = 1 - c`. -/
noncomputable def twoCos (c : ℝ) : ℝ :=
  c / (2 * (1 - c))

/-- The matrix of W2, with `R₁₂ = a`, `R₁₃ = 1 - 2a²` and `R₂₃ = -a`. -/
noncomputable def twoCorr (c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, twoCos c, 1 - 2 * twoCos c ^ 2;
    twoCos c, 1, -twoCos c;
    1 - 2 * twoCos c ^ 2, -twoCos c, 1]

/-- `η = r (2a² - θ)` with `r = 1 - c`. -/
noncomputable def twoGain (c θ : ℝ) : ℝ :=
  (1 - c) * (2 * twoCos c ^ 2 - θ)

/-- `T = (2c - 1)(1 + a + θ)`. -/
noncomputable def twoScale (c θ : ℝ) : ℝ :=
  (2 * c - 1) * (1 + twoCos c + θ)

/-- The expected returns `(η / T, 1, 0)` of W2. -/
noncomputable def twoReturns (c θ : ℝ) : Fin 3 → ℝ :=
  ![twoGain c θ / twoScale c θ, 1, 0]

/-- `t* = T / (1 + θ)` for W2. -/
noncomputable def twoTime (c θ : ℝ) : ℝ :=
  twoScale c θ / (1 + θ)

/-! ## The setting is well defined -/

/-- Let `n ≥ 3`, `1 / (n - 1) ≤ c`, `0 < δ ≤ 1` and let `R` be a correlation matrix. Then
`S = δ I + (1 - δ) R` is positive definite, and for all `μ` and every real `t` there is exactly one
optimal portfolio. -/
theorem existsUnique_isOpt (n : ℕ) (hn : 3 ≤ n) (c : ℝ) (hc : 1 / ((n : ℝ) - 1) ≤ c) (δ : ℝ)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (R : Matrix (Fin n) (Fin n) ℝ) (hR : IsCorr R) (μ : Fin n → ℝ)
    (t : ℝ) :
    (Shrunk δ R).PosDef ∧ ∃! w, IsOpt c (Shrunk δ R) μ t w := by
  sorry

/-- For `n ≥ 3` and `1 / (n - 1) ≤ c < 1`: `m ≥ 1`, `0 < r ≤ c`, `r ≤ 1/2` and `f ≥ 1`, where
`m = numCapped c`, `r = residual c` and `f = numOther n c`. -/
theorem parameter_ranges (n : ℕ) (hn : 3 ≤ n) (c : ℝ) (hc₁ : 1 / ((n : ℝ) - 1) ≤ c)
    (hc₂ : c < 1) :
    1 ≤ numCapped c ∧ 0 < residual c ∧ residual c ≤ c ∧ residual c ≤ 1 / 2 ∧
      1 ≤ numOther n c := by
  sorry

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
  sorry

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
  sorry

/-- **Large limits.** Let `n ≥ 3` and `3/4 ≤ c < 1`. Then `Θ = (n - 2)(4c - 2) / (1 - c)`, `δ = 1`
is safe, and for `0 < δ < 1`, `δ` is safe if and only if
`δ / (1 - δ) ≥ (n - 2)(4c - 2) / (1 - c)`. -/
theorem large_limits (n : ℕ) (hn : 3 ≤ n) (c : ℝ) (hc₁ : 3 / 4 ≤ c) (hc₂ : c < 1) :
    Theta n c = ((n : ℝ) - 2) * (4 * c - 2) / (1 - c) ∧ Safe n c 1 ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 →
        (Safe n c δ ↔ ((n : ℝ) - 2) * (4 * c - 2) / (1 - c) ≤ δ / (1 - δ)) := by
  sorry

/-- **The least safe shrinkage.** Let `n ≥ 3`. For `1 / (n - 1) ≤ c < 1` with
`(n, c) ≠ (3, 1/2)`, the least safe `δ` in `(0, 1]` is `Θ / (1 + Θ)`. For fixed `n` it tends to `1`
as `c` tends to `1` from below. -/
theorem least_safe_shrinkage (n : ℕ) (hn : 3 ≤ n) :
    (∀ c : ℝ, 1 / ((n : ℝ) - 1) ≤ c → c < 1 → ¬ (n = 3 ∧ c = 1 / 2) →
      IsLeast {δ : ℝ | 0 < δ ∧ δ ≤ 1 ∧ Safe n c δ} (Theta n c / (1 + Theta n c))) ∧
    Tendsto (fun c : ℝ => sInf {δ : ℝ | 0 < δ ∧ δ ≤ 1 ∧ Safe n c δ}) (𝓝[<] 1) (𝓝 1) := by
  sorry

/-! ## Single assets -/

/-- **One-way exit.** Let `n ≥ 3`, `1 / (n - 1) ≤ c < 1`, `(n, c) ≠ (3, 1/2)` and
`Θ / (1 + Θ) ≤ δ ≤ 1`. For every correlation matrix `R`, all `μ` and every asset `i`, if the
optimal weight of asset `i` is zero at some `t₀ > 0`, it is zero at every `t ≥ t₀`. -/
theorem one_way_exit (n : ℕ) (hn : 3 ≤ n) (c : ℝ) (hc₁ : 1 / ((n : ℝ) - 1) ≤ c) (hc₂ : c < 1)
    (hne : ¬ (n = 3 ∧ c = 1 / 2)) (δ : ℝ) (hδ : Theta n c / (1 + Theta n c) ≤ δ) (hδ₁ : δ ≤ 1)
    (R : Matrix (Fin n) (Fin n) ℝ) (hR : IsCorr R) (μ : Fin n → ℝ) (i : Fin n) (t₀ t : ℝ)
    (ht₀ : 0 < t₀) (ht : t₀ ≤ t) (w₀ w : Fin n → ℝ) (hw₀ : IsOpt c (Shrunk δ R) μ t₀ w₀)
    (hw : IsOpt c (Shrunk δ R) μ t w) (hi : w₀ i = 0) : w i = 0 := by
  sorry

/-- **The exception.** Let `(n, c) = (3, 1/2)` and `0 < δ ≤ 1`. For every correlation matrix `R`,
all `μ` and every asset `i`, the set of `t > 0` at which asset `i` is held is empty, or `(0, b)` for
some `b > 0`, or `(a, ∞)` for some `a ≥ 0`. -/
theorem exceptional_heldTimes (δ : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : IsCorr R) (μ : Fin 3 → ℝ) (i : Fin 3) :
    heldTimes (1 / 2) (Shrunk δ R) μ i = ∅ ∨
      (∃ b : ℝ, 0 < b ∧ heldTimes (1 / 2) (Shrunk δ R) μ i = Set.Ioo 0 b) ∨
      ∃ a : ℝ, 0 ≤ a ∧ heldTimes (1 / 2) (Shrunk δ R) μ i = Set.Ioi a := by
  sorry

/-! ## Explicit witnesses below the threshold -/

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
  sorry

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
  sorry

/-! ## Two numerical instances -/

/-- **Four assets, limit `1/2`.** Here `m = 1`, `r = 1/2`, `f = 2`, `Θ = 2` and the threshold is
`2/3`. For `δ = 1/2`, the displayed correlation matrix and `μ = (1/3, 1, 0, 0)`, the optimal
portfolios at `t = 1/4`, `3/8` and `1/2` are as displayed, so `δ = 1/2` is not safe. -/
theorem four_asset_instance :
    (numCapped (1 / 2) = 1 ∧ residual (1 / 2) = 1 / 2 ∧ numOther 4 (1 / 2) = 2 ∧
      Theta 4 (1 / 2) = 2 ∧ Theta 4 (1 / 2) / (1 + Theta 4 (1 / 2)) = 2 / 3) ∧
    IsCorr !![1, 1, 0, 0; 1, 1, 0, 0; 0, 0, 1, -1; 0, 0, -1, 1] ∧
    IsOpt (1 / 2) (Shrunk (1 / 2) !![1, 1, 0, 0; 1, 1, 0, 0; 0, 0, 1, -1; 0, 0, -1, 1])
      ![1 / 3, 1, 0, 0] (1 / 4) ![1 / 24, 3 / 8, 7 / 24, 7 / 24] ∧
    IsOpt (1 / 2) (Shrunk (1 / 2) !![1, 1, 0, 0; 1, 1, 0, 0; 0, 0, 1, -1; 0, 0, -1, 1])
      ![1 / 3, 1, 0, 0] (3 / 8) ![0, 1 / 2, 1 / 4, 1 / 4] ∧
    IsOpt (1 / 2) (Shrunk (1 / 2) !![1, 1, 0, 0; 1, 1, 0, 0; 0, 0, 1, -1; 0, 0, -1, 1])
      ![1 / 3, 1, 0, 0] (1 / 2) ![1 / 30, 1 / 2, 7 / 30, 7 / 30] ∧
    ¬ Safe 4 (1 / 2) (1 / 2) := by
  sorry

/-- **Three assets, limit `3/4`.** The threshold is `4/5`. For `δ = 3/4` and the correlation matrix
with `R₁₂ = 1` and `R₁₃ = R₂₃ = -1`, the matrix `S` has unit diagonal, `S₁₂ = 1/4` and
`S₁₃ = S₂₃ = -1/4`. With `μ = (0, 12, -1)` the optimal portfolios at `t = 1/40`, `1/20` and `3/40`
are as displayed, so `δ = 3/4` is not safe. -/
theorem three_asset_instance :
    Theta 3 (3 / 4) / (1 + Theta 3 (3 / 4)) = 4 / 5 ∧
    IsCorr !![1, 1, -1; 1, 1, -1; -1, -1, 1] ∧
    Shrunk (3 / 4) !![1, 1, -1; 1, 1, -1; -1, -1, 1] =
      !![1, 1 / 4, -1 / 4; 1 / 4, 1, -1 / 4; -1 / 4, -1 / 4, 1] ∧
    IsOpt (3 / 4) !![1, 1 / 4, -1 / 4; 1 / 4, 1, -1 / 4; -1 / 4, -1 / 4, 1]
      ![0, 12, -1] (1 / 40) ![23 / 170, 91 / 170, 28 / 85] ∧
    IsOpt (3 / 4) !![1, 1 / 4, -1 / 4; 1 / 4, 1, -1 / 4; -1 / 4, -1 / 4, 1]
      ![0, 12, -1] (1 / 20) ![0, 3 / 4, 1 / 4] ∧
    IsOpt (3 / 4) !![1, 1 / 4, -1 / 4; 1 / 4, 1, -1 / 4; -1 / 4, -1 / 4, 1]
      ![0, 12, -1] (3 / 40) ![1 / 200, 3 / 4, 49 / 200] ∧
    ¬ Safe 3 (3 / 4) (3 / 4) := by
  sorry

end ShrinkageThresholdReentryUnderPositionL
