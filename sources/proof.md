# Proof

Notation is as in `target.md`. For delta < 1 put theta = delta/(1-delta) in (0,∞). Then S = (1-delta)(theta I + R), so replacing t by t/(1-delta) = (1+theta)t turns the problem into the same problem with S replaced by theta I + R. Re-entry is unaffected. **From here on S = theta I + R and t is the rescaled time**; the case delta = 1 is treated separately. Write R_ab = z_a·z_b with unit vectors z_a. The condition delta >= Theta/(1+Theta) is theta >= Theta.

**Elementary facts.** Since 1/c > m >= 1/c - 1, we have 0 < r <= c. From 1/c <= n-1 we get m <= n-2, so f >= 1, and c < 1 gives m >= 1. Also r <= c <= mc = 1-r, so r <= 1/2. If f = 1 then m = n-2 and r = 1-(n-2)c <= c, so c >= 1/(n-1) and r <= 1/(n-1). Hence f = 1 and r > 1/3 force n = 3 and r = 1-c, i.e. 1/2 <= c < 2/3. Clearly Theta > 0 in every case: in (a), r <= 1/3 gives 2/r - 4 >= 2.

## 1. The entry gap

Fix an asset i. Since c(n-1) >= 1, the *reduced problem* (the same problem with w_i = 0 imposed) is feasible. Let v(t) be its unique maximizer and g_j(t) = t mu_j - (S v(t))_j. Put s = 1/t, P(t) = {j : v_j(t) > 0}, and

  Γ(s) = s [ g_i(t) - min_{j in P(t)} g_j(t) ].

**Lemma 1.** w_i(t) = 0 if and only if Γ(1/t) <= 0.

*Proof.* The objective is concave, so a feasible w is optimal iff g_a <= g_l whenever w_a < c and w_l > 0 (gradients at w); this is the KKT condition for one linear equality and box constraints. If w_i(t) = 0 then w(t) = v(t), and the condition with a = i gives Γ <= 0. Conversely, let Γ <= 0. The condition holds for v(t) when a, l != i by optimality in the reduced problem, and for a = i because Γ <= 0. The choice l = i does not occur, as v_i = 0. So v(t) is optimal in the full problem. ∎

**Pieces.** For t > 0 let F(t) = {j != i : 0 < v_j(t) < c} and U(t) = {j != i : v_j(t) = c}. For a fixed pair (U,F), v is determined on {t : (U(t),F(t)) = (U,F)} by a linear system that is nonsingular because S is positive definite, and is affine in t. The set itself is cut out by linear inequalities (KKT), so it is an interval. There are finitely many pairs, so (0,∞) splits into finitely many intervals (some may be points), on each of which U, F are constant and v is affine. Also v is continuous, being the unique maximizer over a fixed compact set of a jointly continuous function.

**Lemma 2.** Γ is continuous on (0,∞).

*Proof.* On the interior of a piece this is clear. Let t0 be an endpoint of an open piece with constant sets U, F, and P = U ∪ F. By continuity of v, P0 := P(t0) ⊆ P, so lim min_P g <= min_{P0} g(t0), the limit being taken inside the piece. If F is empty, v is constant on the piece and P0 = P, so equality holds. If F is nonempty, all g_j with j in F equal min_P g on the piece (KKT, using 0 < v_j < c). The total sum_F v_j = 1 - c|U| is constant and positive, so some l in F has v_l(t0) > 0, i.e. l in P0. Then min_{P0} g(t0) <= g_l(t0) = lim min_P g. So equality holds here too, and Γ has the same limit from each side as its value at t0. ∎

**Slopes.** Consider an open piece with sets U, F; let u = |U| and rho = 1 - cu.

*F nonempty.* Write v = w0 + t w1 on the piece. Then w0 = c on U, w0 = 0 off U ∪ F, and sum_F w0_j = rho > 0. The entries of w0 on F may be negative. For j in F, g_j(t) = λ(t) = min_P g, so t mu_j - (S w0)_j - t (S w1)_j is the same affine function for all j in F. Hence (S w0)_j has a common value q on F, and Γ(s) = const + s (q - (S w0)_i). So

  **slope of Γ in s = q - (S w0)_i.** (1)

*F empty.* Then uc = 1, so 1/c is an integer, u = m+1 and r = c. Here v is constant and

  Γ(s) = max_{j in U} [ (mu_i - mu_j) + s((S v)_j - (S v)_i) ]. (2)

So on such a piece Γ is piecewise affine, and each slope has the form (S v)_j - (S v)_i with j in U. This has the form (1) with w0 = v, with j regarded as the only member of "F", and with the remaining m assets of U as "U"; indeed v_j = c = r = 1 - mc. We call this a piece with |F| = 1, u = m.

## 2. Safety for theta >= Theta

**Proposition 3.** If theta >= Theta(n,c), all slopes in (1) and (2) are >= 0, for every R.

Let phi = |F| >= 1 (with the convention just made), Z = sum_a w0_a z_a, y = |Z|, p_j = z_j·Z and pbar = (1/phi) sum_F p_j. As rho > 0 (rho = r in the convention) and c(m+1) >= 1, we have u <= m. Moreover u + phi <= n-1. For j in F, q = theta w0_j + p_j. Averaging over F gives q = theta rho/phi + pbar. Since i is not in U ∪ F, (S w0)_i = z_i·Z <= y. Hence

  slope >= theta rho/phi - (y - pbar). (3)

**Step 1 (general bound).** Define, for 0 < x <= 1, G(x) = 2/x - 4 if x <= 1/4 and G(x) = 1/(4x^2) if x >= 1/4. The two agree at 1/4. *Claim: y - pbar <= rho G(rho).*

If y = 0 then pbar = 0 and the claim holds, as G >= 0. Let y > 0 and k = pbar/y in [-1,1]. On F, theta w0_j = q - p_j, so w0_j is a decreasing function of p_j. Chebyshev's sum inequality gives sum_F w0_j p_j <= (1/phi)(sum_F w0_j)(sum_F p_j) = rho pbar = rho k y. (For phi = 1 this is an equality.) Therefore

  y^2 = Z·sum_a w0_a z_a = c sum_{a in U} z_a·Z + sum_F w0_j p_j <= uc y + rho k y,

so y <= 1 - rho + rho k. With x = 1-k in [0,2],

  y - pbar = y(1-k) <= x(1 - rho x).

The right side is at most 1/(4 rho) for all x. If rho <= 1/4 it is increasing on [0,2], so it is at most 2(1-2rho). In both cases the bound is rho G(rho). This proves the claim. By (3), the slope is >= 0 as soon as theta >= phi G(rho).

**Step 2 (refined bound for phi = 1, u = m).** Let F = {j}, so w0_j = r. Put C = Z - r z_j = c sum_U z_a, so |C| <= mc = 1-r. Then (1-r)^2 >= |C|^2 = y^2 - 2 r p_j + r^2, hence

  y - p_j <= h(y) := [ (1-r)^2 - (y-r)^2 ]/(2r), and also y - p_j <= 2y.

- Always h(y) <= (1-r)^2/(2r).
- If r <= 1/3 then r <= 1-2r. For y <= 1-2r we get y - p_j <= 2(1-2r). For y >= 1-2r >= r, h is decreasing, so y - p_j <= h(1-2r) = [(1-r)^2 - (1-3r)^2]/(2r) = 2(1-2r).

By (3) with phi = 1 and rho = r, the slope is >= 0 as soon as theta >= B, where B = 2/r - 4 if r <= 1/3 and B = (1-r)^2/(2r^2) if r > 1/3.

**Step 3 (comparison).** xG(x) is nonincreasing on (0,1], as it equals 2-4x on (0,1/4] and 1/(4x) on [1/4,1]. So G(λx) <= G(x)/λ for λ >= 1, λx <= 1. Let u = m - j with j >= 0. Then phi <= n-1-u = f + j and rho = r + jc >= (1+j) r. As G is nonincreasing,

  phi G(rho) <= (f+j) G((1+j) r) <= (f+j)/(1+j) · G(r) <= f G(r). (4)

*Case f >= 2.* Here Theta = f G(r) (case (a) for r <= 1/4, case (b) otherwise). By (4) and Step 1 all slopes are >= 0 when theta >= Theta.

*Case f = 1, r <= 1/4.* Theta = 2/r - 4 = G(r), and (4) with Step 1 suffices again.

*Case f = 1, r > 1/4.* If u = m then phi = 1 and Step 2 applies with B = Theta. So let u = m-j with j >= 1, phi <= 1+j. Since 1/4 < r <= 1/(n-1), n is 3 or 4.
 - n = 3: m = 1, j = 1, rho = 1, phi G(rho) <= 2·(1/4) = 1/2. If r <= 1/3, Theta >= 2. If r > 1/3, Theta = (1-r)^2/(2r^2) >= 1/2 because r <= 1/2.
 - n = 4: m = 2, r <= 1/3, c = (1-r)/2, Theta = 2/r - 4 >= 2. For j = 1, rho = (1+r)/2 > 5/8 and phi G(rho) <= 2/(4·25/64) = 32/25 < 2. For j = 2, rho = 1 and phi G(rho) <= 3/4 < 2.

So Step 1 gives slopes >= 0. ∎

**Conclusion.** Let theta >= Theta. By Lemma 2 and Proposition 3, Γ is continuous and nondecreasing in s. If w_i(t0) = 0 then Γ(1/t0) <= 0, so Γ(1/t) <= 0 for all t >= t0, and w_i(t) = 0 for all t >= t0 by Lemma 1. So no asset re-enters. For delta = 1 we have S = I. Section 1 applies verbatim, and on every piece (S w0)_i = w0_i = 0 while q = rho/phi > 0, so the same conclusion holds. This proves the "if" part of part 1 and the first half of part 4.

*(Proposition 3 also covers (3,1/2) for theta >= 1/2; the next section treats all theta.)*

## 3. The exception (n,c) = (3,1/2)

The two assets a, b other than i must satisfy v_a + v_b = 1 and v_a, v_b <= 1/2, so v = (1/2,1/2) for all t. Then (S v)_a = (S_aa + S_ab)/2 = (S_bb + S_ab)/2 = (S v)_b, since S_aa = S_bb. By (2), Γ(s) = max(mu_i - mu_a, mu_i - mu_b) + s((S v)_a - (S v)_i) is affine in s. So {t : w_i(t) > 0} = {t : Γ(1/t) > 0} is empty, an interval with left end 0, or an interval unbounded to the right. Re-entry is impossible, for every delta in (0,1]. This proves part 2 and the second half of part 4.

## 4. Re-entry for every theta < Theta

Let (n,c) != (3,1/2) and 0 < theta < Theta. We take i = 1. In the rescaled time the claim is that w_1 vanishes exactly at t = T, where T = (1+theta) t*.

### 4.1 Witness W1 (all cases except (c))

**Set-up.** k, U, F, R are as in `target.md`. *R is a correlation matrix:* let e be a unit vector and z_a = e for a in {1} ∪ U. If f = 1 let the single z_j = -e. If f >= 2 let z_j = k e + sqrt(1-k^2) x_j, with x_j the vertices of a regular simplex centred at 0 in the unit sphere of an (f-1)-dimensional space orthogonal to e, so x_j·x_l = -1/(f-1). The Gram matrix is R. In all cases **sum_F z_j = f k e**. Also -1 <= k <= 0, because r <= 1/2.

Put ζ = 1 - r + rk = mc + rk and eta = ζ(1-k) - theta r/f.
 - If k = -1 (that is, f = 1, or f >= 2 and r <= 1/4): eta = 2(1-2r) - theta r/f = (r/f)(f(2/r-4) - theta) = (r/f)(Theta - theta).
 - Otherwise f >= 2, r > 1/4, k = (2r-1)/(2r): ζ = 1/2, 1-k = 1/(2r), eta = 1/(4r) - theta r/f = (r/f)(Theta - theta).

So **eta > 0**. Let T = eta + theta c, mu_1 = eta/T, mu = 1 on U, mu = 0 on F.

**The reduced problem.** S and mu are invariant under permutations of U and of F, so the unique maximizer v(t) equals some x = x(t) on U and y = (1-mx)/f on F. The feasible x form the interval [x_lo, c], x_lo = max(0, (1-fc)/m). Here x_lo <= c because (m+f)c = (n-1)c >= 1, with x_lo = c only if (n-1)c = 1. We have Z = ζ(x) e with ζ(x) = mx + k(1-mx). For a in U and j in F,

  D(x,t) := g_a - g_j = t - theta(x-y) - (1-k) ζ(x).

D is affine in x with derivative -theta(1+m/f) - m(1-k)^2 < 0, and it is strictly increasing in t. The derivative of the objective along the feasible segment is m D. Let X(t) = ξ0 + t ξ1 be the zero of D(·,t). Then ξ1 > 0. Also D(0,0) = theta/f - (1-k)k > 0 since k <= 0, so ξ0 > 0. At x = c we have y = r/f and ζ(c) = ζ, so

  D(c,t) = t - [theta(c - r/f) + (1-k)ζ] = t - (eta + theta c) = t - T.

So X(T) = c, and x(t) = c for t >= T.

**Case (n-1)c > 1.** For t < T we have X(t) < c, so x(t) = max(x_lo, X(t)), which lies in (0,c). An asset a in U is then free (0 < v_a < c), so g_a = min_P g. As z_1 = z_a = e and v_1 = 0, (S v)_a - (S v)_1 = theta x. Thus for s = 1/t > 1/T,

  Γ(s) = mu_1 - 1 + theta s x(t) = mu_1 - 1 + theta max(s x_lo, s ξ0 + ξ1).

If x_lo = 0 the maximum is s ξ0 + ξ1. In all cases the maximum is strictly increasing in s, because ξ0 > 0. By continuity its value at s = 1/T gives Γ(1/T) = mu_1 - 1 + theta c/T = 0, so Γ(s) > 0 for all s > 1/T. For t >= T, v is c on U and r/f > 0 on F, and D(c,t) >= 0, so min_P g is attained on F. Hence

  Γ(s) = mu_1 - s ζ + s(theta r/f + kζ) = mu_1 - s eta,

which is 0 at s = 1/T and positive for 0 < s < 1/T.

**Case (n-1)c = 1.** Then m = n-2, f = 1, r = c and v = c on all of U ∪ F for all t. Taking the maximum over j in U and j in F in (2),

  Γ(s) = max( mu_1 - 1 + theta s c , mu_1 - s eta ),

where U is nonempty since m >= 1. The two terms are strictly increasing and strictly decreasing in s, and both are 0 at s = 1/T. So Γ(1/T) = 0 and Γ > 0 elsewhere.

In both cases Lemma 1 gives w_1(T) = 0 and w_1(t) > 0 for all t != T. Asset 1 re-enters.

### 4.2 Witness W2 (n = 3, 1/2 < c < 2/3)

Here m = 1, r = 1-c in (1/3,1/2), a = c/(2r) in (1/2,1) and Theta = (1-r)^2/(2r^2) = 2a^2.

**Main range 2a(1-a) < theta < 2a^2** (nonempty as a > 1/2). Let α in (0,π/3) with cos α = a. Take planar unit vectors z_1, z_2, z_3 at angles 0, α, -(π-2α). Then z_1·z_2 = a, z_1·z_3 = -cos 2α = 1-2a^2 and z_2·z_3 = cos(π-α) = -a, so R is a correlation matrix. Let eta = r(2a^2-theta) > 0, T = (2c-1)(1+a+theta) > 0 and mu = (eta/T, 1, 0).

The reduced problem has v = (0, x, 1-x) with 1-c <= x <= c, and

  g_2 - g_3 = t - theta(2x-1) - (z_2-z_3)·(x z_2 + (1-x) z_3) = t - (2x-1)(theta+1+a).

So x(t) = 1/2 + t/(2(1+a+theta)) for t <= T, with x(T) = c, and x(t) = c for t >= T.

*For t < T* both assets are free, so min_P g = g_2, and with (S v)_2 - (S v)_1 = theta x + x(1-a) - (1-x)(1+a-2a^2), where 1+a-2a^2 = (1-a)(1+2a),

  Γ(s) = mu_1 - 1 + s[ x(theta + 2(1-a)(1+a)) - (1-a)(1+2a) ].

Since s x = s/2 + const, the slope in s is theta/2 + (1-a)(1+a) - (1-a)(1+2a) = theta/2 - a(1-a) > 0.

*For t >= T*, g_2 >= g_3, so min_P g = g_3, and with c = 2ar,

  (S v)_1 - (S v)_3 = [ca + r(1-2a^2)] - [theta r + r - ca] = r - (theta r + r - 2a^2 r) = eta,

so Γ(s) = mu_1 - s eta, which is 0 at s = 1/T and positive for 0 < s < 1/T.

By continuity (Lemma 2) Γ(1/T) = 0, and Γ > 0 for s > 1/T by the positive slope. So w_1 vanishes exactly at t = T.

**Remaining range 0 < theta <= 2a(1-a).** Choose theta' in (2a(1-a), 2a^2), let R0 be the matrix above, b = (theta'-theta)/(1+theta') in (0,1) and R = bI + (1-b)R0. This is a correlation matrix. As theta + b = theta'(1-b), we have theta I + R = (1-b)(theta' I + R0), and dividing by 1+theta = (1-b)(1+theta') gives

  delta I + (1-delta)R = delta' I + (1-delta')R0, delta' = theta'/(1+theta').

The original (unscaled) problem is literally the same for (delta,R) and (delta',R0), so w_1 vanishes exactly at t* = T(theta')/(1+theta'). Asset 1 re-enters.

This proves the "only if" part of part 1, and part 5.

## 5. The range 3/4 <= c < 1

Here m = 1, r = 1-c <= 1/4 and f = n-2, so case (a) gives Theta = (n-2)(2/(1-c) - 4) = (n-2)(4c-2)/(1-c). It tends to ∞ as c -> 1, so Theta/(1+Theta) -> 1. This is part 3. ∎
