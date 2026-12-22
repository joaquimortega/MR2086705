# M06 RadialBubbles — Theorem 2.1
Depends: M03, M04. Notation `L(t) = log 1/φ(t)`: nondecreasing on `(0,1)`, `L ≥ log 1/c > 0`. `s_j = 1 - K^{-j}`.

`IsRadiusFunction` (the hypotheses on `φ`) is in `Defs.lean`.
```lean
theorem integrableOn_iff_summable (hφ : IsRadiusFunction φ) {K : ℝ} (hK : 1 < K) :
    IntegrableOn (fun t ↦ 1 / ((1 - t) * Real.log (1 / φ t))) (Ioo 0 1) ↔
      Summable fun j : ℕ ↦ 1 / Real.log (1 / φ (1 - (K ^ (j + 1))⁻¹))
```
On `[s_j, s_{j+1})`, `j ≥ 1`: `L(s_j) ≤ L ≤ L(s_{j+1})` and `∫ dt/(1-t) = log K`. So `log K / L(s_{j+1}) ≤ ∫_{s_j}^{s_{j+1}} dt/((1-t)L) ≤ log K / L(s_j)`. On `(0, s_1)` the integrand is `≤ K/log(1/c)`:
integrable. The integrand is `≥ 0` and measurable (`φ` monotone on `(0,1)`: `aemeasurable_restrict_of_antitoneOn`). `(0,1) = (0,s_1) ∪ ⋃_j [s_j, s_{j+1})`: `lintegral` over a disjoint union
(`lintegral_iUnion`), finite iff `∑ ofReal(1/L(s_j)) < ∞`.
```lean
theorem summable_green_zero (hΛ : IsSeparatedSeq Λ) (h0 : (0 : ℂ) ∉ Λ) (hφ : IsRadiusFunction φ)
    (hI : IntegrableOn (fun t ↦ 1 / ((1 - t) * Real.log (1 / φ t))) (Ioo 0 1)) :
    Summable fun a : Λ ↦ green a 0 / Real.log (1 / φ ‖(a : ℂ)‖)
```
`s_j = 1-2^{-j}`. Let `m = inf_{a∈Λ}|a| > 0` (finitely many points in `|a| ≤ 1/2`, `0 ∉ Λ`). `G_a(0) = log 1/|a| ≤ (1-|a|²)/m ≤ 2(1-|a|)/m`. The number of `a` with `s_j ≤ |a| < s_{j+1}` is `≤ C 2^{j+1}`
(`exists_card_le`), each term is `≤ (2·2^{-j}/m)/L(s_j)` for `j ≥ 1`; so the block `j ≥ 1` contributes `≤ C'/L(s_j)`, summable by the previous theorem with `K = 2`. The block `j = 0` is finite.
Write it as a bound of finite sums (`summable_of_sum_le`): for a finset of `Λ`, group by `j` (`Finset.sum_fiberwise_of_maps_to`).
```lean
theorem exists_harmonicMeasure_pos (hΛ : IsSeparatedSeq Λ) (h0 : (0 : ℂ) ∉ Λ)
    (hφ : IsRadiusFunction φ)
    (hI : IntegrableOn (fun t ↦ 1 / ((1 - t) * Real.log (1 / φ t))) (Ioo 0 1)) :
    ∃ z ∈ radialChampagne Λ φ,
      0 < (harmonicMeasure (radialChampagne Λ φ) z).real (sphere (0 : ℂ) 1)
```
Let `S(z) = ∑' ofReal(G_a(z)/L_a)`, `L_a = L(|a|)`. By `one_sub_harmonicMeasure_champagne_le`, `1-ω(z) ≤ S(z)`; it is enough to find `z ∈ Ω` with `S(z) < 1`.
* A finite `F ⊆ Λ` has `∑_{a∉F} G_a(0)/L_a < 1/4`.
* The finite sum `S_F(z) = ∑_F G_a(z)/L_a` is continuous near the circle and `0` on it, so `S_F < 1/2` for `|z| = s`, `s` close to 1 and `s > |a|` for `a ∈ F` (uniformly on the circle: compactness).
* Circle average: for `0 < s < 1`, `(2π)⁻¹∫ G_a(se^{iθ})dθ ≤ G_a(0)` (superharmonic; `G_a = log|1-āz| - log|z-a|`, the first has average `log 1 = 0`, the second `max(log s, log|a|)`
  by `circleAverage_log_norm_sub_const_eq_log_radius_add_posLog`). By Tonelli the average of the tail is `≤ 1/4`, so at some `z` with `|z| = s` the tail is `≤ 1/4`
  (`exists_le_lintegral`/`measure_pos`), and `S(z) < 3/4 + …< 1`.
* `z ∈ Ω`: if `z ∈ D(a, φ(|a|))` then `G_a(z)/L_a ≥ 1`, contradiction (`z ≠ a` since then … note `green a a = 0` by the junk value `log 0 = 0`! So choose `s ∉ {|a|}`, a countable set of radii).
```lean
theorem harmonicMeasure_eq_zero_of_not_integrableOn (hΛ : IsUniformlyDense Λ)
    (hφ : IsRadiusFunction φ)
    (h0 : (0 : ℂ) ∈ Λ → φ 0 < 1 ∧ ∀ t ∈ Ioo (0 : ℝ) 1, φ t ≤ φ 0)
    (hI : ¬ IntegrableOn (fun t ↦ 1 / ((1 - t) * Real.log (1 / φ t))) (Ioo 0 1)) :
    ∀ z ∈ radialChampagne Λ φ,
      (harmonicMeasure (radialChampagne Λ φ) z).real (sphere (0 : ℂ) 1) = 0
```
Only `0 < φ(|a|) ≤ max c (φ 0) < 1` and `L(|a|) ≤ L(s_j)` for `|a| < s_j` are used; both hold for `a = 0` by `h0`.
Let `r₀ < 1` be the covering radius, `r₀ ≥ 1/2` w.l.o.g., `c₁ = log 1/r₀ > 0`. Choose `K ≥ 4/(1-r₀)` also so large that (†) below holds.
Fix `N` and `S_N = Λ ∩ {|a| ≤ s_N}` (finite), `Ω_N = champagne S_N φ(|·|) ⊇ Ω`, `u` its outer solution. By `harmonicMeasure_champagne_mono`, `ω(z) ≤ u(z)` on `Ω`.
*Claim*: for `1 ≤ j ≤ N`, if `u ≤ M` on `Ω_N ∩ {|z| ≤ s_j}`, `0 ≤ M`, then `u ≤ M(1 - c₁/(2L(s_j)))` on `Ω_N ∩ {|z| ≤ s_{j-1}}`.
Proof. Let `|z₀| ≤ s_{j-1}`, `z₀ ∈ Ω_N`, `a ∈ Λ` with `ρ(a,z₀) ≤ r₀`. Then `1-|a| ≥ (1-|z₀|)(1-r₀)/2 ≥ ((1-r₀)/2)K·K^{-j} ≥ 2K^{-j}`, so `|a| < s_j ≤ s_N`: `a ∈ S_N`; `L(|a|) ≤ L(s_j)`.
(†) for `|ζ| = s_j`: `1-ρ(a,ζ)² ≤ (1-|a|²)(1-|ζ|²)/(1-|a|)² ≤ 4K^{-j}/(1-|a|) ≤ 8/((1-r₀)K)`, so `G_a(ζ) ≤ c₁/2` for `K` large (depending on `r₀` only).
Compare `u` and `w = M(1 - (G_a - c₁/2)/L(s_j))` in `Ω_N ∩ ball 0 s_j`: harmonic, continuous on the closure (`a` is interior to its bubble). On `|ζ| = s_j`: `w ≥ M ≥ u`. At other boundary points `u = 0`
and `w ≥ 0`, since `G_a ≤ L(|a|) ≤ L(s_j)` on the closure of `Ω_N`. At `z₀`: `G_a(z₀) ≥ c₁`. ∎
Starting with `M = 1` at `j = N`: for fixed `z ∈ Ω`, `|z| ≤ s_{j₀}`: `u(z) ≤ ∏_{j₀<j≤N}(1 - c₁/(2L(s_j))) ≤ exp(-(c₁/2)∑_{j₀<j≤N} 1/L(s_j)) → 0` as `N → ∞`, because the series diverges
(`integrableOn_iff_summable`). (`u ≥ 0` and the factor could be negative only if `Ω_N ∩ {…}` is empty or `M = 0`; use `1-x ≤ e^{-x}` with `M ≥ 0`.)
```lean
theorem theorem2_1 (hΛ : IsUniformlyDense Λ) (h0 : (0 : ℂ) ∉ Λ) (hφ : IsRadiusFunction φ)
    (hd : Λ.PairwiseDisjoint fun a ↦ pdisk a (φ ‖a‖)) {z : ℂ} (hz : z ∈ radialChampagne Λ φ) :
    0 < (harmonicMeasure (radialChampagne Λ φ) z).real (sphere (0 : ℂ) 1) ↔
      IntegrableOn (fun t ↦ 1 / ((1 - t) * Real.log (1 / φ t))) (Ioo 0 1)
```
`harmonicMeasure_eq_zero_or_pos` with `isOpen_champagne`, `isPreconnected_champagne` (radii `≤ c`), `isDirichletDomain_champagne`; the two previous theorems. `a ≠ 0` for `a ∈ Λ`, so `|a| ∈ (0,1)`.
```lean
theorem akeroyd_question (hΛ : IsUniformlyDense Λ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c ∈ Ioo 0 c₀, ∀ φ : ℝ → ℝ, (∀ t, φ t = c * (1 - t) ^ γ) →
      (Λ.PairwiseDisjoint fun a ↦ pdisk a (φ ‖a‖)) ∧
      ((0 : ℂ) ∉ Λ → 0 ∈ radialChampagne Λ φ) ∧
      (Summable fun a : Λ ↦ 2 * Real.pi *
        (φ ‖(a : ℂ)‖ * (1 - ‖(a : ℂ)‖ ^ 2) / (1 - φ ‖(a : ℂ)‖ ^ 2 * ‖(a : ℂ)‖ ^ 2))) ∧
      ∀ z ∈ radialChampagne Λ φ,
        (harmonicMeasure (radialChampagne Λ φ) z).real (sphere (0 : ℂ) 1) = 0
```
`c₀ ≤ min(δ/2, m, 1/2)`, `m = inf {|a| : a ∈ Λ, a ≠ 0} > 0`; the necessity lemma applies also if `0 ∈ Λ` (`φ 0 = c`). Disjoint: `ρ(a,b) ≤ 2c < δ` otherwise (`rho_le_add`). `0 ∈ Ω`: `ρ(a,0) = |a| ≥ m > c ≥ φ(|a|)`. Lengths: the term is `≤ C(1-|a|)^{1+γ}`; the block
`2^{-j-1} < 1-|a| ≤ 2^{-j}` has `≤ C2^{j+1}` points, total `≤ C2^{-jγ}`. Harmonic measure zero: `L(t) = log 1/c + γ log 1/(1-t)`, `L(1-2^{-j}) = log 1/c + γ j log 2`, harmonic series diverges.

## Implementation notes
* All statements proved as planned; `theorem2_1`, `akeroyd_question` use M04 as black boxes.
* The annulus summation is a single private lemma (`summable_of_dyadic_le`), used with weights `1/L(s_j)` (Green function) and `2^{-γj}` (lengths).
* Sufficiency: no compactness for the finite part; `1-ρ(a,z)² ≤ 4(1-|z|)/(1-|a|)` gives an explicit smallness of `G_a` near the circle. The same estimate gives (†)
  in the necessity part, with `K = max (16/(1-r₀)) (32/((1-r₀)c₁))`.
* Sufficiency: the tail is taken `< 1/8` (not `1/4`), so that the existence of a good point follows from a non-strict integral inequality.
