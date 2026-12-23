# Sharp shrinkage threshold for re-entry under a position limit

## The conjecture examined (self-posed; quoted from the source brief)

> Prove or refute: for every (n,c) in the stated range other than (3,1/2), delta is safe if and only if delta >= delta*(n,c) := Theta/(1+Theta); and for (n,c) = (3,1/2) every delta in (0,1] is safe. In particular, for 3/4 <= c < 1 this says that delta is safe if and only if delta/(1-delta) >= (n-2)(4c-2)/(1-c) (with delta = 1 always safe), so the shrinkage required tends to 100% as the limit c rises to 1.

**Finding: the conjecture is true as stated.** No counterexample exists. The exact statement follows.

## Definitions

- Let n >= 3 be an integer and c a real number with 1/(n-1) <= c < 1.
- A *correlation matrix* is a real symmetric positive semidefinite n x n matrix with unit diagonal.
- For a correlation matrix R and 0 < delta <= 1 let S = delta I + (1-delta) R, which is positive definite.
- For mu in R^n and t > 0 let w(t) be the unique maximizer of t mu^T w - (1/2) w^T S w over all w with w_1 + ... + w_n = 1 and 0 <= w_j <= c for every j.
- Asset i *re-enters* if there are 0 < t1 < t2 < t3 with w_i(t1) > 0, w_i(t2) = 0, w_i(t3) > 0.
- delta is *safe* for (n,c) if no asset re-enters for any correlation matrix R and any mu in R^n.
- m = ceil(1/c) - 1, r = 1 - mc, f = n-1-m. (Then m >= 1, 0 < r <= c, r <= 1/2, f >= 1.)
- Theta = Theta(n,c) is
  - (a) f(2/r - 4), if r <= 1/4, or if f = 1 and r <= 1/3;
  - (b) f/(4r^2), if f >= 2 and r > 1/4;
  - (c) (1-r)^2/(2r^2), if f = 1 and r > 1/3 (this forces n = 3 and 1/2 <= c < 2/3).

## Theorem

1. **(Threshold.)** Let (n,c) be in the range above with (n,c) != (3,1/2). Then Theta > 0, and delta in (0,1] is safe for (n,c) if and only if delta >= Theta/(1+Theta).
2. **(Exception.)** For (n,c) = (3,1/2) every delta in (0,1] is safe.
3. **(Large limits.)** For 3/4 <= c < 1 and 0 < delta < 1, delta is safe if and only if delta/(1-delta) >= (n-2)(4c-2)/(1-c); delta = 1 is safe. In particular, for fixed n the least safe delta tends to 1 as c -> 1.
4. **(One-way exit.)** If (n,c) != (3,1/2) and delta >= Theta/(1+Theta), then for all R, mu and i: w_i(t0) = 0 for some t0 > 0 implies w_i(t) = 0 for all t >= t0. If (n,c) = (3,1/2), then for every delta, R, mu and i the set {t > 0 : w_i(t) > 0} is empty, an interval with left end 0, or an interval unbounded to the right.
5. **(Explicit witnesses.)** Let (n,c) != (3,1/2), 0 < delta < Theta/(1+Theta) and theta = delta/(1-delta). In each case below R is a correlation matrix, t* > 0, w_1(t*) = 0, and w_1(t) > 0 for every t > 0 with t != t*.

   **W1: all (n,c) not in case (c).** Put k = -1 if f = 1, and k = max(-1, (2r-1)/(2r)) if f >= 2. Let U = {2,...,m+1} and F = {m+2,...,n}. Define R by
   - R_ab = 1 for a, b in {1} ∪ U;
   - R_aj = R_ja = k for a in {1} ∪ U and j in F;
   - R_jj = 1, and R_jl = k^2 - (1-k^2)/(f-1) for distinct j, l in F.

   Put eta = (1 - r + rk)(1-k) - theta r/f, mu_1 = eta/(eta + theta c), mu_a = 1 for a in U, mu_j = 0 for j in F, and t* = (eta + theta c)/(1+theta).

   **W2: case (c) with c > 1/2 (n = 3, 1/2 < c < 2/3, r = 1-c).** Put a = c/(2r), so that 1/2 < a < 1 and Theta = 2a^2. Suppose first that theta > 2a(1-a). Take R_12 = a, R_13 = 1 - 2a^2, R_23 = -a, eta = r(2a^2 - theta), T = (2c-1)(1 + a + theta), mu = (eta/T, 1, 0) and t* = T/(1+theta). If theta <= 2a(1-a), choose any theta' in (2a(1-a), 2a^2), put b = (theta'-theta)/(1+theta'), replace the matrix R just defined by bI + (1-b)R, and use the mu and t* computed from theta'.

## Two numerical instances that can be checked by hand

- **n = 4, c = 1/2.** Here m = 1, r = 1/2, f = 2, Theta = 2, and the threshold is 2/3. Take delta = 1/2, R_12 = 1, R_34 = -1, all other off-diagonal entries 0, and mu = (1/3, 1, 0, 0). Then
  - w(1/4) = (1/24, 3/8, 7/24, 7/24),
  - w(3/8) = (0, 1/2, 1/4, 1/4),
  - w(1/2) = (1/30, 1/2, 7/30, 7/30).
- **n = 3, c = 3/4.** The threshold is 4/5. Take delta = 3/4, S with unit diagonal, S_12 = 1/4, S_13 = S_23 = -1/4, and mu = (0, 12, -1). Then
  - w(1/40) = (23/170, 91/170, 28/85),
  - w(1/20) = (0, 3/4, 1/4),
  - w(3/40) = (1/200, 3/4, 49/200).
