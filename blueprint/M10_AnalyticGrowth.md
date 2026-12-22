# M10 AnalyticGrowth — Lemmas 4.1 and 4.2 from Theorem A
Depends: M05 (`exists_upperSum`, `exists_lowerSum`), M01. The paper smooths with a sharp cut-off `ρ < r`, whose Laplacian jumps; Theorem A is stated here for `C²` functions, so a softer cut-off is used.

```lean
def smoothProfile (Y t : ℝ) : ℝ :=
  if t < 1 - Real.exp (-Y) then
    (∫ s in t..(1 - Real.exp (-Y)), (1 - Real.log (1 / (1 - s)) / Y) ^ 2 / s) / 2
  else 0
```
`T = 1-e^{-Y} ∈ (0,1)`, `y(s) = log 1/(1-s)`, `y(T) = Y`. `q = q_Y`.
Facts for `0 < t < 1`: `q ≥ 0`; `q = 0` on `[T,1)`; `q'(t) = -(1-y(t)/Y)₊²/(2t)`, `q ∈ C²(0,1)` (the square vanishes to second order at `T`); `q(t) ≤ ½log(T/t)`.
`k(t) = ½log t + q(t)` satisfies `t k'(t) = ½(1-(1-y/Y)₊²)`, `(1-t)²(t k')' = (1-t)(1-y/Y)₊/Y`. Near `0`, `k' = (2y/Y - y²/Y²)/(2t)` extends to a smooth function at `t = 0` (`y(t)/t` is analytic),
so `k` extends to a `C²` function on `[0,1)`, i.e. on `(-1,1)`.
```lean
theorem exists_smoothing (hΛ : IsSeparatedSeq Λ) {f : ℂ → ℂ} (hf : HasZeroSet f Λ) (hY : 0 < Y) :
    ∃ v : ℂ → ℝ, ContDiffOn ℝ 2 v 𝔻 ∧
      (∃ C : ℝ, ∀ z ∈ 𝔻, rhoSet z Λ * Real.exp (v z - C) ≤ ‖f z‖ ∧
        ‖f z‖ ≤ rhoSet z Λ * Real.exp (v z + C)) ∧
      ∀ z ∈ 𝔻, ∀ F : Finset ℂ,
        (∀ a, a ∈ F ↔ a ∈ Λ ∧ rho a z ^ 2 < 1 - Real.exp (-Y)) →
        (1 - ‖z‖ ^ 2) ^ 2 / 4 * Laplacian.laplacian v z =
          ∑ a ∈ F, (1 - rho a z ^ 2) * (1 - Real.log (1 / (1 - rho a z ^ 2)) / Y) / Y
```
`v(z) = log|f(z)| + ∑_{a∈Λ} q(ρ(a,z)²)` for `z ∉ Λ`, and for `a ∈ Λ` `v(a) = log(|f'(a)|(1-|a|²)) + k(0) + ∑_{b≠a} q(ρ(b,a)²)`.
The sum is locally finite. Here `k(t) = ½log T - ½∫_t^T (2y/Y - y²/Y²) ds/s`, with the integrand redefined at `s = 0` as `2/Y` (not the junk value `0`). `x ↦ (max x 0)²` is `C¹`: separate lemma.
* Near `z₀ ∉ Λ`: `log|f|` is harmonic, the terms are `C²`. Near `z₀ = a ∈ Λ`: `f(z) = mob a z · f₁(z)`, `f₁(a) ≠ 0` (simple zero; `dslope`), so
  `v = log|f₁| + k(ρ(a,z)²) + ∑_{b≠a} q(ρ(b,z)²)`, which is `C²` (with the extension of `k`) and defines `v(a)`.
* Laplacian. For `F` of class `C²` and `F̃(w) = F(|w|²)`: `ΔF̃ = 4(tF')'` at `t = |w|²`. By the chain rule for the holomorphic map `mob a`: `Δ(F̃∘mob a)(z) = |mob a '(z)|²(ΔF̃)(mob a z)` and
  `|mob a'(z)| = (1-ρ(a,z)²)/(1-|z|²)`. For `F = q`, off `0`: `4(tq')' = 4(tk')'`. So `(1-|z|²)²/4 · Δ(q(ρ(a,·)²)) = (1-t)²(tk')' = (1-t)(1-y(t)/Y)₊/Y`, `t = ρ(a,z)²`; the same for `k` near `a`.
* Bounds. `|f| = e^{v}·e^{-∑q}` off `Λ`. For fixed `z` at most `N` points have `ρ(a,z)² < T` (`exists_sum_sq_le`: each gives `(1-ρ²)² ≥ e^{-2Y}`), at most one has `ρ < δ/2`; for the others
  `q(ρ²) ≤ ½log(4/δ²)`. If `a` is the nearest point, `ρ(a,z) = rhoSet`, and `-log ρ ≥ q(ρ²) ≥ -log ρ - C`: from `½log(T/t) - q(t) = ½∫_t^T(1-(1-y/Y)²)ds/s ≤ ½∫_0^T (2y/Y) ds/s < ∞`.
  So `|∑q + log rhoSet| ≤ C`. If no point has `ρ² < T`, then `∑q = 0` and `√T ≤ rhoSet ≤ 1`. At `z ∈ Λ` both sides are `0`.
```lean
theorem lemma4_1 (hA : TheoremA) (hΛ : IsSeparatedSeq Λ)
    (h : ENNReal.ofReal α < lowerDensity Λ) {f : ℂ → ℂ} (hf : HasZeroSet f Λ) :
    ∃ (g : ℂ → ℂ) (S : Set ℂ), HasZeroSet g S ∧ IsUniformlyDense S ∧
      ∃ c C : ℝ, 0 < c ∧ ∀ z ∈ 𝔻,
        c * (‖g z‖ * rhoSet z Λ * (1 - ‖z‖ ^ 2) ^ (-α)) ≤ ‖f z‖ * rhoSet z S ∧
        ‖f z‖ * rhoSet z S ≤ C * (‖g z‖ * rhoSet z Λ * (1 - ‖z‖ ^ 2) ^ (-α))
```
`p(z) = log 1/(1-|z|²)`, `(1-|z|²)²/4·Δp = 1`. Let `m_Y(z) = ∑_a (1-ρ²)(1-y_a/Y)₊/Y`, `y_a = log 1/(1-ρ(a,z)²)`. With `N(y) = ∑_{y_a<y}(1-ρ(a,z)²)`: `(1-y_a/Y)₊ = Y⁻¹∫_0^Y 1_{y_a<y}dy`, so
`m_Y = Y⁻²∫_0^Y N(y)dy`. Choose `α' > max(α, 0)`, `ofReal α' < D⁻`, `LowerSum Λ α' C`. `y_a < y` iff `ρ² < 1-e^{-y}`; with `R² = 1-e^{-y}`, `log 1/(1-R) ≥ y`: `1-R ≤ 1-R² = e^{-y}`; and
`1-ρ² = 2(1-ρ) - (1-ρ)²`, `∑(1-ρ)² ≤ C`. So `N(y) ≥ 2α'y - C'` and `m_Y ≥ α' - C'/Y`. (Lower bound by finite sums: no measure theory beyond the integral of a finite sum of indicators.)
Fix `Y` with `m_Y ≥ (α+α')/2`. Upper bound `m_Y ≤ N(Y)/Y ≤ C(Y)`. `Ψ = v - αp` is `C²` and `(1-|z|²)²/4·ΔΨ = m_Y - α ∈ [(α'-α)/2, C+|α|]`. Theorem A gives `g`, `S = Z(g)`, `|g| ≍ ρ(z,S)e^{v}(1-|z|²)^{α}`,
and `|f| ≍ ρ(z,Λ)e^{v}`. Multiply.
```lean
theorem lemma4_2 (hA : TheoremA) (hΛ : IsSeparatedSeq Λ)
    (h : upperDensity Λ < ENNReal.ofReal α) {f : ℂ → ℂ} (hf : HasZeroSet f Λ) :
    ∃ (g : ℂ → ℂ) (S : Set ℂ), HasZeroSet g S ∧ IsUniformlyDense S ∧
      ∃ c C : ℝ, 0 < c ∧ ∀ z ∈ 𝔻,
        c * (rhoSet z Λ * rhoSet z S * (1 - ‖z‖ ^ 2) ^ (-α)) ≤ ‖f z * g z‖ ∧
        ‖f z * g z‖ ≤ C * (rhoSet z Λ * rhoSet z S * (1 - ‖z‖ ^ 2) ^ (-α))
```
`D⁺ < α' < α`, `UpperSum Λ α' C`: with `1-R ≥ (1-R²)/2`, `log 1/(1-R) ≤ y + log 2`, `N(y) ≤ 2α'y + C'`, `m_Y ≤ α' + C'/Y`. `Ψ = αp - v`, `(1-|z|²)²/4·ΔΨ = α - m_Y ∈ [(α-α')/2, α]`.
`|g| ≍ ρ(z,S)(1-|z|²)^{-α}e^{-v}`; multiply by `|f| ≍ ρ(z,Λ)e^{v}`.

## Implementation notes
* `k` is built as `½ log T + ½ ∫_T^t dslope h 0`, `h = 1 - (1 - y/Y)₊²`; analyticity of `h` at `0` gives the `C²` extension. `k` is increasing and `≤ 0` on `[0,1)`, so
  `-log ρ + k(0) ≤ q(ρ²) ≤ -log ρ`; no separate integral estimate is needed.
* `v(a)` for `a ∈ Λ` is defined as the limit of `log|f| + ∑ q` at `a`; the explicit value of the blueprint is not needed.
* The upper bound `m_Y ≤ C(Y)` of Lemma 4.1 is `card / Y`; no `UpperSum` is used there.
