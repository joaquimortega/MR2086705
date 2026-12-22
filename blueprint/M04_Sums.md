# M04 Sums — sums over separated points and integrals
Depends: M01. Invariant measure: `dν = dm/(1-|w|²)²`.

```lean
structure SepBy (δ : ℝ) (Λ : Set ℂ) : Prop where
  /-- The points lie in the disk. -/
  subset : Λ ⊆ 𝔻
  /-- The points are `δ`-separated. -/
  separated : ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ ≤ rho a b

theorem SepBy.isSeparatedSeq {δ : ℝ} {Λ : Set ℂ} (hδ : 0 < δ) (h : SepBy δ Λ) :
    IsSeparatedSeq Λ

theorem SepBy.mono {δ : ℝ} {Λ Λ' : Set ℂ} (h : SepBy δ Λ) (h' : Λ' ⊆ Λ) : SepBy δ Λ'

theorem IsSeparatedSeq.exists_sepBy {Λ : Set ℂ} (h : IsSeparatedSeq Λ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ SepBy δ Λ
```
```lean
theorem exists_sum_le_lintegral {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : Finset ℂ, SepBy δ (F : Set ℂ) → ∀ s ∈ Ico (0 : ℝ) 1,
      (∀ a ∈ F, ‖a‖ ≤ s) → ∀ f : ℂ → ℝ≥0∞, Measurable f → ∀ A : ℝ≥0∞,
      (∀ a ∈ F, ∀ w ∈ 𝔻, rho a w < δ / 2 → f a ≤ A * f w) →
      ∑ a ∈ F, f a ≤ ENNReal.ofReal C * A *
        ∫⁻ w in ball (0 : ℂ) (1 - (1 - s) / 4), f w * ENNReal.ofReal (1 / (1 - ‖w‖ ^ 2) ^ 2)
```
For `a ∈ F` let `D_a = {w ∈ 𝔻 | ρ(a,w) < δ/2}`. They are pairwise disjoint (`rho_le_add`) and contained in `ball 0 (1-(1-s)/4)`: `1-|w| ≥ (1-|a|)(1-δ/2)/(1+δ/2) ≥ (1-s)/3`.
`ν(D_a) ≥ c_δ > 0`: `D_a` contains the Euclidean disk of centre `a` and radius `(δ/4)(1-|a|)` (`|w-a| < (δ/4)(1-|a|)` gives `|1-ā w| ≥ 1-|a|`, so `ρ < δ/4`), where
`1-|w|² ≤ 2(1-|w|) ≤ 4(1-|a|)`; so `ν(D_a) ≥ π(δ/4)²/16`. Then `f(a) c_δ ≤ ∫_{D_a} A f dν`; sum over `a` (`lintegral_biUnion_finset`).
```lean
theorem exists_integral_rpow_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Ico (0 : ℝ) 1,
      ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (‖1 - (x : ℂ) * exp (θ * I)‖ ^ (-(3 / 2) : ℝ)) ≤
      ENNReal.ofReal (C * (1 - x) ^ (-(1 / 2) : ℝ))
```
For `x ≤ 1/2` the integrand is `≤ 2^{3/2}`. For `x ≥ 1/2`: `|1-xe^{iθ}|² = (1-x)² + 4x sin²(θ/2) ≥ (1-x)² + 2θ²/π²` on `|θ| ≤ π` (`Real.mul_le_sin`), hence
`|1-xe^{iθ}| ≥ (1-x+|θ|)/4`, and `∫_{-π}^{π} ((u+|θ|)/4)^{-3/2} dθ ≤ 2·8·2u^{-1/2}`. Uniformly in `x`: `|1-xe^{iθ}| ≥ (u+|θ|)/8`, `u = 1-x` (for `x ≤ 1/2`, `|1-xe^{iθ}| ≥ u ≥ 1/2` and `(u+π)/8 ≤ u`).
```lean
theorem exists_sum_rpow_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : Finset ℂ, SepBy δ (F : Set ℂ) → ∀ s ∈ Ico (0 : ℝ) 1,
      (∀ a ∈ F, ‖a‖ ≤ s) → ∀ z ∈ 𝔻,
      ∑ a ∈ F, (1 - rho a z ^ 2) ^ (3 / 4 : ℝ) ≤ C * ((1 - ‖z‖) / (1 - s)) ^ (1 / 4 : ℝ)
```
Apply the comparison with `f(w) = (1-ρ(w,z)²)^{3/4}` on `𝔻` (0 outside). Condition `f(a) ≤ A f(w)` for `ρ(a,w) < δ/2 < 1/2`:
`1-ρ(a,z)² ≤ C(1-ρ(w,z)²)` follows from `one_sub_rho_sq` and `1-|a|² ≍ 1-|w|²` (`one_sub_norm_ge`), `|1-z̄w| ≤ |1-z̄a| + |a-w|`, `|a-w| ≤ (1/2)|1-āw| ≤ C(1-|a|) ≤ C|1-z̄a|`.
Then in polar coordinates, with `t = 1-|z|`, `h = (1-s)/4`:
`∫_{|w|<1-h} (1-|z|²)^{3/4}(1-|w|²)^{3/4-2} |1-z̄w|^{-3/2} dm(w) ≤ C t^{3/4} ∫_0^{1-h} (1-x)^{-5/4} (1-x|z|)^{-1/2} dx`,
by the angular lemma with `x|z|` (rotate `θ`; `Complex.lintegral_comp_polarCoord_symm` or the version for `ball`). As `1-x|z| ≥ t`, this is `≤ C t^{1/4} ∫_0^{1-h}(1-x)^{-5/4}dx ≤ 4C t^{1/4}h^{-1/4}`.
```lean
theorem exists_sum_sq_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : Finset ℂ, SepBy δ (F : Set ℂ) → ∀ z ∈ 𝔻,
      ∑ a ∈ F, (1 - rho a z ^ 2) ^ 2 ≤ C
```
Let `F' = mob z '' F` (separated by `rho_mob_mob`), so it is enough to bound `∑_{b∈F'} (1-|b|²)²`. Comparison with `f(w) = (1-|w|²)²`, `s = max |b|` (`F ≠ ∅`): `∫_𝔻 1 dm = π`.
```lean
theorem exists_sum_one_sub_norm_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : Finset ℂ, SepBy δ (F : Set ℂ) → ∀ s ∈ Ico (0 : ℝ) 1,
      (∀ a ∈ F, ‖a‖ ≤ s) → ∑ a ∈ F, (1 - ‖a‖) ≤ C * (1 + Real.log (1 / (1 - s)))

theorem exists_card_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : Finset ℂ, SepBy δ (F : Set ℂ) → ∀ s ∈ Ico (0 : ℝ) 1,
      (∀ a ∈ F, ‖a‖ ≤ s) → (F.card : ℝ) ≤ C / (1 - s)
```
`f(w) = 1-|w|²`: `∫_{|w|<1-h} dm/(1-|w|²) ≤ 2π∫_0^{1-h} dx/(1-x) = 2π log(1/h)`, `h = (1-s)/4`. `f = 1`: `∫_{|w|<1-h} dm/(1-|w|²)² ≤ 2π∫_0^{1-h}dx/(1-x)² ≤ 2π/h`.
```lean
theorem exists_sum_tail_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : Finset ℂ, SepBy δ (F : Set ℂ) → ∀ s ∈ Ico (0 : ℝ) 1,
      (∀ a ∈ F, ‖a‖ ≤ s) → ∀ z ∈ 𝔻, ∀ R ∈ Icc (0 : ℝ) 1, 1 - R ≤ (1 - s) / (1 - ‖z‖) →
      (∀ a ∈ F, R ≤ rho a z) → ∑ a ∈ F, (1 - rho a z ^ 2) ≤ C
```
`1-ρ² = (1-ρ²)^{1/4}(1-ρ²)^{3/4} ≤ (2(1-R))^{1/4}(1-ρ²)^{3/4}`, and `exists_sum_rpow_le`: the sum is `≤ 2^{1/4}C ((1-R)(1-|z|)/(1-s))^{1/4} ≤ 2C`.
```lean
theorem lemma5_1 {Λ : Set ℂ} (hΛ : IsSeparatedSeq Λ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → r < 1 → ∀ z ∈ 𝔻, r < ‖z‖ → (∀ a ∈ Λ, ε < rho z a) →
      C ≤ ‖∏ᶠ a ∈ {a | a ∈ Λ ∧ ‖a‖ < r}, (z - a) / (1 - conj a * z)‖
```
Let `δ ≤ 1/2` be a separation constant, `F` the finite set of the product (`finprod_mem_eq_finite_toFinset_prod`). Each factor has modulus `ρ(z,a)`. `-log ∏ = ∑ G_a(z) ≤ (1/ε)∑(1-ρ²)`
(`green_le_of_le_rho`), and the tail estimate with `R = 0`, `s = r`: `(1-s)/(1-|z|) ≥ 1`. So `C = e^{-C₁/ε}`. (If `ε ≥ 1` and `Λ ≠ ∅` there is no such `z`.)

## Implementation notes
All statements are proved. Differences from the text above:
* `exists_sum_le_lintegral` uses, instead of `D_a`, the Euclidean disks of centre `a` and radius `(δ/4)(1-|a|)` contained in them, whose measure is explicit.
* `exists_sum_rpow_le`: the rotation that puts `z` on the positive axis is made in the disk, before passing to polar coordinates; so no periodicity of the angular integral is needed.
* Also in this module, since they are used here or in several later modules: `SepBy.image_mob` (planned in M05), and the elementary facts on `log(1/x)`: `log_one_div_one_sub_pos`,
  `log_one_div_one_sub_nonneg`, `le_log_one_div_iff`, `log_one_div_le_iff`.
