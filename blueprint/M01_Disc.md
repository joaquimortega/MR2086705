# M01 Disc — pseudohyperbolic distance, Möbius maps, Green function
Depends: M00; Tau Ceti `Conformal/Poincare/Ball` (and through it `PseudoHyperbolic`, `SchwarzPick/Isometry`, `Hyperbolic/Triangle`), `Harmonic/Basic`.

## The distance
```lean
theorem rho_comm (z w : ℂ) : rho z w = rho w z

theorem rho_nonneg (z w : ℂ) : 0 ≤ rho z w

@[simp]
theorem rho_self (z : ℂ) : rho z z = 0

@[simp]
theorem rho_zero_left (w : ℂ) : rho 0 w = ‖w‖

@[simp]
theorem rho_zero_right (z : ℂ) : rho z 0 = ‖z‖

theorem rho_lt_one (hz : z ∈ 𝔻) (hw : w ∈ 𝔻) : rho z w < 1

theorem rho_eq_one_of_mem_sphere (ha : a ∈ 𝔻) (hz : z ∈ sphere (0 : ℂ) 1) : rho a z = 1

theorem rho_le_one (ha : a ∈ 𝔻) (hz : z ∈ closedBall (0 : ℂ) 1) : rho a z ≤ 1

theorem rho_eq_zero_iff (ha : a ∈ 𝔻) (hz : z ∈ closedBall (0 : ℂ) 1) :
    rho a z = 0 ↔ a = z

theorem rho_pos (ha : a ∈ 𝔻) (hz : z ∈ closedBall (0 : ℂ) 1) (h : a ≠ z) : 0 < rho a z

theorem one_sub_rho_sq (hz : z ∈ 𝔻) (hw : w ∈ 𝔻) :
    1 - rho z w ^ 2 = (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖1 - w * conj z‖ ^ 2

theorem continuousOn_rho (ha : a ∈ 𝔻) : ContinuousOn (rho a) (closedBall (0 : ℂ) 1)
```
First prove `rho z w = pseudoHyperbolicExpr z w` (`|1 - w z̄| = |1 - w̄ z|`, conjugate) and import the facts from Tau Ceti. On the circle, `|1 - z ā| = |z||z̄ - ā| = |z - a|`.
`one_sub_rho_sq`: `|1 - w z̄|² - |z - w|² = (1-|z|²)(1-|w|²)`. Denominators do not vanish for `|a| < 1`, `|z| ≤ 1`.
## Möbius maps
```lean
def mob (a z : ℂ) : ℂ :=
  (a - z) / (1 - conj a * z)

@[simp]
theorem mob_self (a : ℂ) : mob a a = 0

@[simp]
theorem mob_zero (a : ℂ) : mob a 0 = a

theorem norm_mob (a z : ℂ) : ‖mob a z‖ = rho a z

theorem mob_mem (ha : a ∈ 𝔻) (hz : z ∈ 𝔻) : mob a z ∈ 𝔻

theorem mob_mob (ha : a ∈ 𝔻) (hz : z ∈ closedBall (0 : ℂ) 1) : mob a (mob a z) = z

theorem rho_mob_mob (ha : a ∈ 𝔻) (hz : z ∈ 𝔻) (hw : w ∈ 𝔻) :
    rho (mob a z) (mob a w) = rho z w

theorem analyticAt_mob (ha : a ∈ 𝔻) (hz : z ∈ closedBall (0 : ℂ) 1) :
    AnalyticAt ℂ (mob a) z

theorem rho_triangle (hz : z ∈ 𝔻) (hw : w ∈ 𝔻) (ha : a ∈ 𝔻) :
    rho z w ≤ (rho z a + rho a w) / (1 + rho z a * rho a w)

theorem rho_le_add (hz : z ∈ 𝔻) (hw : w ∈ 𝔻) (ha : a ∈ 𝔻) :
    rho z w ≤ rho z a + rho a w

theorem one_sub_norm_ge (hz : z ∈ 𝔻) (hw : w ∈ 𝔻) :
    (1 - ‖z‖) * ((1 - rho z w) / (1 + rho z w)) ≤ 1 - ‖w‖

theorem one_third_le_rho (hz : z ∈ 𝔻) (hw : w ∈ 𝔻) (h : 2 * (1 - ‖z‖) ≤ 1 - ‖w‖) :
    1 / 3 ≤ rho z w
```
* `mob_mob`: `1 - ā·mob a z = (1-|a|²)/(1-ā z)` and `a - mob a z = z(1-|a|²)/(1-ā z)`. Tau Ceti's map is `(z-a)/(1-ā z) = -mob a z`.
* `rho_mob_mob`: `mob a z - mob a w = (1-|a|²)(w - z)/((1-ā z)(1-ā w))`, `1 - mob a w · conj(mob a z) = (1-|a|²)(1 - w z̄)/((1-ā w)(1 - a z̄))`; take moduli.
* `rho_triangle`: by `rho_mob_mob` with `mob a` it is `ρ(z',w') ≤ (|z'|+|w'|)/(1+|z'||w'|)`: from `one_sub_rho_sq` and `|1 - w' z̄'| ≤ 1+|z'||w'|`,
  `1-ρ² ≥ (1-|z'|²)(1-|w'|²)/(1+|z'||w'|)² = 1 - ((|z'|+|w'|)/(1+|z'||w'|))²`.
* `one_sub_norm_ge`: `rho_triangle` with `z ↦ w`, `w ↦ 0`, `a ↦ z` (`ρ = ρ(z,w)`): `|w| ≤ (ρ+|z|)/(1+ρ|z|)`, so `1-|w| ≥ (1-ρ)(1-|z|)/(1+ρ|z|)` and `1+ρ|z| ≤ 1+ρ`.
* `one_third_le_rho`: `one_sub_norm_ge` with `z`, `w` exchanged: `(1-|w|)(1-ρ)/(1+ρ) ≤ 1-|z| ≤ (1-|w|)/2`, so `2(1-ρ) ≤ 1+ρ`.
## Euclidean disks
```lean
theorem pdisk_eq_closedBall (ha : a ∈ 𝔻) (hr : 0 ≤ r) (hr1 : r < 1) :
    pdisk a r = closedBall (((1 - r ^ 2) / (1 - r ^ 2 * ‖a‖ ^ 2) : ℝ) * a)
      (r * (1 - ‖a‖ ^ 2) / (1 - r ^ 2 * ‖a‖ ^ 2))

theorem isClosed_pdisk (ha : a ∈ 𝔻) (hr1 : r < 1) : IsClosed (pdisk a r)
```
`|z-a|² ≤ r²|1-ā z|²` expands to `(1-r²|a|²)|z|² - 2(1-r²)Re(ā z) + |a|² - r² ≤ 0`; complete the square. The disk lies in `𝔻` since `|centre| + radius < 1`:
`((1-r²)|a| + r(1-|a|²))/(1-r²|a|²) = (|a|+r)/(1+r|a|) < 1`. `isClosed_pdisk`: empty if `r < 0`.
## Green function
```lean
def green (a z : ℂ) : ℝ :=
  -Real.log (rho a z)

theorem green_comm (a z : ℂ) : green a z = green z a

theorem green_nonneg (ha : a ∈ 𝔻) (hz : z ∈ closedBall (0 : ℂ) 1) : 0 ≤ green a z

theorem green_eq_zero_of_mem_sphere (ha : a ∈ 𝔻) (hz : z ∈ sphere (0 : ℂ) 1) :
    green a z = 0

theorem green_mob_mob (ha : a ∈ 𝔻) (hz : z ∈ 𝔻) (hw : w ∈ 𝔻) :
    green (mob a z) (mob a w) = green z w

theorem harmonicOnNhd_green (ha : a ∈ 𝔻) : HarmonicOnNhd (green a) (𝔻 \ {a})

theorem continuousOn_green (ha : a ∈ 𝔻) :
    ContinuousOn (green a) (closedBall (0 : ℂ) 1 \ {a})

theorem one_sub_rho_le_green (ha : a ∈ 𝔻) (hz : z ∈ 𝔻) (h : a ≠ z) :
    1 - rho a z ≤ green a z

theorem green_le (ha : a ∈ 𝔻) (hz : z ∈ 𝔻) :
    green a z ≤ (1 - rho a z) + (1 - rho a z) ^ 2 / rho a z

theorem green_le_of_le_rho (ha : a ∈ 𝔻) (hz : z ∈ 𝔻) (hs : 0 < s) (h : s ≤ rho a z) :
    green a z ≤ (1 - rho a z ^ 2) / s
```
* harmonic: `green a z = log|1 - ā z| - log|z - a|`; the first is `log|f|` of a nonvanishing holomorphic function (`AnalyticAt.harmonicAt_log_norm`), the second
  is `harmonicOnNhd_log_norm_sub_of_finrank_eq_two` (or the same lemma).
* `1-x ≤ -log x` (`Real.log_le_sub_one_of_pos`). `green_le`: `log(1/x) ≤ 1/x - 1 = (1-x) + (1-x)²/x`. `green_le_of_le_rho`: `1/x - 1 = (1-x)/x ≤ (1-x²)/s`, `0 < s ≤ x ≤ 1`.
## Separated sequences
```lean
theorem IsSeparatedSeq.finite_inter_closedBall {Λ : Set ℂ} (hΛ : IsSeparatedSeq Λ) (hs : s < 1) :
    (Λ ∩ closedBall 0 s).Finite

theorem IsSeparatedSeq.countable {Λ : Set ℂ} (hΛ : IsSeparatedSeq Λ) : Λ.Countable

theorem IsSeparatedSeq.finite_setOf_rho_lt {Λ : Set ℂ} (hΛ : IsSeparatedSeq Λ) (hz : z ∈ 𝔻)
    (hr : r < 1) : {a | a ∈ Λ ∧ rho a z < r}.Finite
```
* In `closedBall 0 s`, `|a-b| ≥ ρ(a,b)|1-ā b| ≥ δ(1-s²)`: a uniformly discrete subset of a compact set is finite (e.g. an infinite subset has an accumulation point,
  or `Metric.finite_of_...`/`TotallyBounded`).
* countable: union over `s = 1-1/(n+1)`. `finite_setOf_rho_lt`: by `one_sub_norm_ge` the points satisfy `1-|a| ≥ (1-|z|)(1-r)/2`.

## Implementation notes
All statements are proved. Differences from the text above:
* `ρ(z, w)` is Tau Ceti's `pseudoHyperbolicExpr w z` (`rho_eq_expr`). `rho_mob_mob`, `rho_triangle`, `rho_le_add`, `mob_mob` and `pdisk_eq_closedBall` are read off from the
  corresponding statements of Tau Ceti; the computations written above are not repeated in Lean.
* `finite_inter_closedBall` uses total boundedness (`TotallyBounded`), not an accumulation point.
* Harmonicity of `green a` uses the first of the two alternatives, `AnalyticAt.harmonicAt_log_norm`, for both logarithms.
* Added, because several modules need them: `one_sub_conj_mul_ne_zero` and `one_sub_norm_le_norm_one_sub_mul_conj` (the denominators), `rho_sq_lt_one`, `norm_mob'`, `mob_injOn`, `rho_mob_left`,
  `rho_mob_self`, the two forms `one_sub_norm_mul_le` and `one_sub_norm_mul_half_le` of `one_sub_norm_ge` for a bound `ρ(z, w) ≤ t`, and `harmonicOnNhd_sum_green`, `continuousOn_sum_green`
  for finite sums of Green functions on a set without poles.
