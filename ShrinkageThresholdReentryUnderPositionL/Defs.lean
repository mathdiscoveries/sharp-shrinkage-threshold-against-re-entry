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
# Shrinkage and re-entry under a common position limit: definitions

There are `n` assets with equal volatilities, indexed by `Fin n`, with correlation matrix `R` and
expected returns `μ`. Every weight lies between `0` and the position limit `c`. The covariance is
the shrunk matrix `S = δ I + (1 - δ) R` and `t` is the risk tolerance.
-/

@[expose] public section

namespace ShrinkageThresholdReentryUnderPositionL

open Matrix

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

end ShrinkageThresholdReentryUnderPositionL
