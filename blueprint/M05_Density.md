# M05 Density — densities, Green sums over annuli, good centres
Depends: M04 (and M01). Notation `ℓ(R) = log 1/(1-R)`.

```lean
def UpperSum (Λ : Set ℂ) (β C : ℝ) : Prop :=
  ∀ z ∈ 𝔻, ∀ R ∈ Ico (0 : ℝ) 1, ∀ F : Finset ℂ, (∀ a ∈ F, a ∈ Λ ∧ rho a z < R) →
    ∑ a ∈ F, (1 - rho a z) ≤ β * Real.log (1 / (1 - R)) + C

def LowerSum (Λ : Set ℂ) (α C : ℝ) : Prop :=
  ∀ z ∈ 𝔻, ∀ R ∈ Ico (0 : ℝ) 1, ∃ F : Finset ℂ, (∀ a ∈ F, a ∈ Λ ∧ rho a z < R) ∧
    α * Real.log (1 / (1 - R)) - C ≤ ∑ a ∈ F, (1 - rho a z)

theorem SepBy.image_mob (h : SepBy δ Λ) {b : ℂ} (hb : b ∈ 𝔻) : SepBy δ (mob b '' Λ)

theorem UpperSum.image_mob (h : UpperSum Λ β C₀) (hΛ : Λ ⊆ 𝔻) {b : ℂ} (hb : b ∈ 𝔻) :
    UpperSum (mob b '' Λ) β C₀

theorem LowerSum.image_mob (h : LowerSum Λ α C₀) (hΛ : Λ ⊆ 𝔻) {b : ℂ} (hb : b ∈ 𝔻) :
    LowerSum (mob b '' Λ) α C₀
```
Invariance: `ρ(mob b a, z) = ρ(a, mob b z)` (`rho_mob_mob`, `mob_mob`); transport the finsets by the injective map `mob b`.
```lean
theorem exists_upperSum_of_sepBy (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Λ : Set ℂ, SepBy δ Λ → UpperSum Λ C C
```
`exists_sum_one_sub_norm_le` for `F.image (mob z)`, `s = R` (`rho_mob_mob`, `norm_mob`, `Finset.sum_image`).
```lean
theorem exists_upperSum (h : upperDensity Λ < ENNReal.ofReal β) :
    ∃ C : ℝ, 0 ≤ C ∧ UpperSum Λ β C

theorem exists_lowerSum (h : ENNReal.ofReal α < lowerDensity Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ LowerSum Λ α C
```
`densityQuotient Λ z r ≤ q` ; a finite sum is `≤` the `tsum` (`ENNReal.sum_le_tsum`), and the `tsum` is the supremum of the finite sums (`ENNReal.tsum_eq_iSup_sum`), so no finiteness is needed.
* Upper: `limsup < ofReal β` gives `R₀ < 1` with `sup_z quotient < ofReal β` on `(R₀, 1)` (`Filter.eventually_lt_of_limsup_lt`), so `∑_{ρ<R}(1-ρ) ≤ βℓ(R)`. For `R ≤ R₀` the sum is at most the
  sum for `R₁ = (1+R₀)/2`, `≤ βℓ(R₁) =: C`. (`β > 0` by hypothesis.) Every `F` as in `UpperSum` is contained in the full set, terms `≥ 0`.
* Lower: the same with `liminf` (strict inequality, then a finite subset); for `R ≤ R₀` use `C = |α|ℓ(R₀)`. If `α ≤ 0` take `F = ∅`.
```lean
theorem lowerDensity_le_upperDensity (Λ : Set ℂ) : lowerDensity Λ ≤ upperDensity Λ
```
`⨅_{z∈𝔻} ≤ value at 0 ≤ ⨆`, then `liminf ≤ liminf ≤ limsup` (`Filter.liminf_le_limsup`, `𝓝[<] 1` is `NeBot`).
```lean
theorem upperDensity_lt_top (hΛ : IsSeparatedSeq Λ) : upperDensity Λ < ∞
```
`exists_upperSum_of_sepBy`: quotient `≤ C(1+ℓ(r))/ℓ(r) ≤ 2C` for `r` close to 1.
```lean
theorem lowerDensity_pos_iff (hΛ : IsSeparatedSeq Λ) :
    0 < lowerDensity Λ ↔ IsUniformlyDense Λ
```
(⇐) `Λ` uniformly dense, `𝔻 = ⋃ D(a, r₀)`; fix `z`; by invariance `z = 0` (the covering is invariant). Let `R < 1`, `h = 1-R`, `F = {|a| < R}`. A point `|w| < 1 - 3h/(1-r₀)` lies in some `D(a,r₀)`,
`1-|a| ≥ (1-|w|)(1-r₀)/2 > h`, so `a ∈ F`. Hence `∫_{|w|<1-3h/(1-r₀)} dm/(1-|w|²) ≤ ∑_{a∈F} ∫_{D(a,r₀)} dm/(1-|w|²) ≤ C(r₀)∑_F (1-|a|)`: on `D(a,r₀)`, `1-|w| ≥ (1-|a|)(1-r₀)/2`, and `D(a,r₀)` is a
Euclidean disk of radius `≤ (1-|a|²)/(1-r₀²)` (`pdisk_eq_closedBall`), of area `≤ C(1-|a|)²`. The left side is `≥ π∫_0^{..} x dx/(1-x)·…≥ c ℓ(R) - C`. So the quotient is `≥ c' > 0`
for `R ≥ R₁`, uniformly in `z`. (An upper bound of the measure of `D(a,r₀)` is all that is needed.)
(⇒) If `Λ` is not uniformly dense, for every `r < 1` there is `z ∈ 𝔻` with `ρ(a,z) > r` for all `a ∈ Λ`; the quotient is `0` at `(z,r)`; so the infimum is `0` for all `r` and `D⁻ = 0`.
```lean
theorem exists_sum_green_le {δ₀ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hδ₀ : 0 < δ₀)
    (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Λ : Set ℂ, SepBy δ Λ → UpperSum Λ β C₀ → ∀ s ∈ Ico (0 : ℝ) 1, ∀ z ∈ 𝔻,
      ∀ F : Finset ℂ, (∀ a ∈ F, a ∈ Λ ∧ ‖a‖ ≤ s ∧ δ₀ ≤ rho a z) →
      ∑ a ∈ F, green a z ≤ β * max 0 (Real.log ((1 - ‖z‖) / (1 - s))) + C
```
Let `s, z, F` be given, `t = 1-|z|`, `h = 1-s`, `1-R = min(1, h/t)`. Split `F` by `ρ(a,z) < R`.
* `ρ ≥ R`: `G ≤ (1-ρ²)/δ₀` (`green_le_of_le_rho`) and `exists_sum_tail_le`.
* `ρ < R`: `G ≤ (1-ρ) + (1-ρ)²/δ₀` (`green_le`), `∑(1-ρ) ≤ βℓ(R) + C₀`, `ℓ(R) = log⁺(t/h)`, and `∑(1-ρ)² ≤ ∑(1-ρ²)² ≤ C` (`exists_sum_sq_le`).
```lean
theorem exists_sum_green_annulus_le {δ₀ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hδ₀ : 0 < δ₀)
    (hβ : 0 ≤ β) (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Λ : Set ℂ, SepBy δ Λ → UpperSum Λ β C₀ → ∀ s' s : ℝ, 0 ≤ s' → s' ≤ s →
      s < 1 → ∀ z ∈ 𝔻, ∀ F : Finset ℂ,
      (∀ a ∈ F, a ∈ Λ ∧ s' < ‖a‖ ∧ ‖a‖ ≤ s ∧ δ₀ ≤ rho a z) →
      ∑ a ∈ F, green a z ≤ β * Real.log ((1 - s') / (1 - s)) + C
```
We may assume `δ₀ ≤ 1/3` (use `min δ₀ (1/3)`: the hypothesis on `F` becomes weaker).
Case `|z| ≥ 2s'-1`, i.e. `1-|z| ≤ 2(1-s')`: previous lemma, `log⁺((1-|z|)/(1-s)) ≤ log 2 + log((1-s')/(1-s))`.
Case `|z| < σ := 2s'-1` (so `σ > 0`): `W = ∑_F G_a` is harmonic near `closedBall 0 σ` (poles have `|a| > s' > σ`). On `|ζ| = σ`, `1-|ζ| = 2(1-s') ≥ 2(1-|a|)`, so `ρ(a,ζ) ≥ 1/3 ≥ δ₀`
(`one_third_le_rho`), and the previous lemma bounds `W(ζ)` by `β(log 2 + log((1-s')/(1-s))) + C`. Maximum principle on `ball 0 σ` (compare with a constant;
Tau Ceti `SubharmonicOn.le_of_le_sphere`).
```lean
theorem exists_le_sum_green_annulus (hδ : 0 < δ) (hδ1 : δ < 1) (hα : 0 ≤ α) (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Λ : Set ℂ, SepBy δ Λ → LowerSum Λ α C₀ → ∀ s' s : ℝ, 0 ≤ s' → s' ≤ s →
      s < 1 → ∀ F : Finset ℂ, (∀ a, a ∈ F ↔ a ∈ Λ ∧ s' < ‖a‖ ∧ ‖a‖ ≤ s) → ∀ z : ℂ, ‖z‖ ≤ s' →
      α * Real.log ((1 - s') / (1 - s)) - C ≤ ∑ a ∈ F, green a z
```
Let `|ζ| = s'` first. Put `1-R = min(1, 2(1-s)/(1-s'))`. Let `F₀` be the finset of `LowerSum` for `(ζ, R)`: `ρ(a,ζ) < R` gives `1-|a| ≥ (1-s')(1-R)/2`; if `R > 0` this is `1-s`, so `|a| ≤ s`.
(If `R = 0` then `log((1-s')/(1-s)) ≤ log 2` and the claim holds with `C ≥ α log 2` because `G ≥ 0`.) The points of `F₀` with `|a| ≤ s'` contribute
`∑(1-ρ) ≤ ∑(1-ρ²) ≤ C` (tail estimate with `R = 0`, `s = s'`, `(1-s')/(1-|ζ|) = 1`). The others are in `F`, and `G ≥ 1-ρ`. So
`∑_F G_a(ζ) ≥ αℓ(R) - C₀ - C ≥ α log((1-s')/(1-s)) - α log 2 - C₀ - C`.
For `|z| < s'`: `W = ∑_F G_a` is harmonic near `closedBall 0 s'` (`|a| > s'`), minimum principle.
```lean
theorem exists_center_le (hΛ : IsSeparatedSeq Λ)
    (h : lowerDensity Λ < ENNReal.ofReal α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ᶠ r in 𝓝[<] (1 : ℝ), ∃ z ∈ 𝔻, ∀ F : Finset ℂ,
      (∀ a ∈ F, a ∈ Λ ∧ 1 / 2 < rho a z ∧ rho a z < r) →
      ∑ a ∈ F, green a z ≤ α * Real.log (1 / (1 - r)) + C
```
`liminf < ofReal α` gives frequently in `r` a centre `z` with quotient `< ofReal α` (`Filter.frequently_lt_of_liminf_lt`, `iInf_lt_iff`), so `∑_{ρ<r}(1-ρ) ≤ αℓ(r)`. For `ρ > 1/2`:
`G ≤ (1-ρ) + 2(1-ρ)²`, and `∑(1-ρ²)² ≤ C`.
```lean
theorem exists_le_center (hΛ : IsSeparatedSeq Λ)
    (h : ENNReal.ofReal β < upperDensity Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ᶠ r in 𝓝[<] (1 : ℝ), ∃ b ∈ Λ, ∃ F : Finset ℂ,
      (∀ a ∈ F, a ∈ Λ ∧ 1 / 2 < rho a b ∧ rho a b < r) ∧
      β * Real.log (1 / (1 - r)) - C ≤ ∑ a ∈ F, green a b
```
We may assume `β ≥ 0`. Choose `β < β'`, `ofReal β' < D⁺`, and `κ ∈ (0,1)` with `(1-κ)β' ≥ β`. Frequently in `r` there is `z` with `T := ∑_{ρ(a,z)<r}(1-ρ) ≥ β'ℓ(r)`. Let `L = {a ∈ Λ | ρ(a,z) < r}` (finite,
and nonempty when `T > 0`; if `β' ℓ(r) ≤ 1` … only `r` close to 1 matters, so we may assume `T ≥ 2`). Move `z` to `0` by `mob z`: `L' ⊆ {|a| < r}`, `δ`-separated; the final sum is transported back.
Let `V = ∑_{L'} G_a`, `δ₁ ≤ δ/4` small with `(δ/2-δ₁)/(δ/2+δ₁) ≥ 1-κ`.
1. *There are `c ∈ L'` and `z*` with `ρ(c,z*) ≤ δ₁` and `∑_{a∈L', a≠c} G_a(z*) ≥ T - 1 - log(1/δ₁)`.* If `0 ∈ D(c,δ₁)` for some `c`, take `z* = 0`: the sum over `a ≠ c` is `≥ T-1`. Otherwise
   `0 ∈ Ω₁ = champagne L' δ₁`, `V` is harmonic there and continuous on the closure, so `V(0) ≤ max_{∂Ω₁} V`; `V = 0` on the circle and `V(0) ≥ T > 0`, so there is `z* ∈ ∂Ω₁` with
   `ρ(c,z*) = δ₁`, `V(z*) ≥ T`, and `G_c(z*) = log 1/δ₁`. (To avoid importing M03, use the open set `ball 0 1 \ ⋃ closed disks` directly; only finitely many closed sets are removed.)
2. *Harnack.* `V' = ∑_{a≠c} G_a ≥ 0` is harmonic on `{ρ(c,·) < δ}`. `V'∘mob c` is harmonic on `ball 0 (δ/2)`, and `HarmonicOnNhd.harnack_inequality_center` gives
   `V'(z*) ≤ ((δ/2+δ₁)/(δ/2-δ₁)) V'(c)`. So `V'(c) ≥ (1-κ)(T-C)`.
3. *Cut to `1/2 < ρ(a,c) < r`.* Points `a ∈ L'`, `a ≠ c`, `ρ(a,c) ≥ r`: `|a| ≤ r`, tail estimate with `s = R = r` (`1-r ≤ (1-r)/(1-|c|)`), so `∑ G ≤ C/δ`. Points with `ρ ≤ 1/2`: `G ≤ log 1/δ ≤ C(1-ρ²)²`,
   sum `≤ C`. The rest is the sum we want: `≥ (1-κ)β'ℓ(r) - C ≥ βℓ(r) - C`.

## Implementation notes
All declarations of `Density.lean` are proved. Deviations from the text above (statements unchanged):
* `lowerDensity_pos_iff` (⇐): no integral against `dm/(1-|w|²)`. The covering gives, by comparing Euclidean areas, that the points with `1-|a|` comparable to `h` contribute at
  least a fixed `c₀ > 0` to `∑(1-|a|)` (`exists_sum_annulus_of_cover`); summing over `h = (κ²/4)^k/3` gives a lower sum (`exists_sum_of_cover`).
* `exists_lowerSum`: for `R` below the threshold take `F = ∅` and the constant `α ℓ(R₁)`.
* `exists_le_sum_green_annulus`: the case `R = 0` needs no separate treatment (then `F₀` is empty).
* `exists_le_center`: the argument is run on the finite set of points that realizes the lower bound `β'ℓ(r)`, not on the whole level set (`exists_near_point`,
  `exists_center_sum`, `exists_sum_cut`); `δ₁ = δ(1-θ)/4` with `θ = (β⁺ + β')/(2β')`. In the third step the points with `ρ ≤ 1/2` are bounded with `exists_sum_sq_le`.
