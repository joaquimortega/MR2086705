# M02 HarmonicMeasure — harmonic measure of a bounded Dirichlet domain
Depends: M00; Tau Ceti `Perron/Basic` (`SubharmonicOn.le_of_le_frontier`), `Harnack/Convergence`, `Laplacian/StrongMaximumPrinciple`; Mathlib `RealRMK`.

```lean
theorem le_of_le_frontier (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hu : HarmonicOnNhd u Ω)
    (huc : ContinuousOn u (closure Ω)) (hv : HarmonicOnNhd v Ω) (hvc : ContinuousOn v (closure Ω))
    (h : ∀ w ∈ frontier Ω, u w ≤ v w) : ∀ w ∈ closure Ω, u w ≤ v w
```
`HarmonicOnNhd.subharmonicOn` + `SubharmonicOn.le_of_le_frontier`.
```lean
theorem existsUnique_isHarmonicMeasure (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hD : IsDirichletDomain Ω) (hz : z ∈ Ω) : ∃! μ, IsHarmonicMeasure Ω z μ
```
Let `X = frontier Ω` (compact, as a subtype). For `f ∈ C(X)` extend `f` by `0` to `g : ℂ → ℝ` (`ContinuousOn g X`), let `u_f` be the solution (choice) and `L f = u_f(z)`.
* Uniqueness of solutions (two applications of `le_of_le_frontier`) gives `L` linear; `f ≥ 0 ⇒ L f ≥ 0`; `L 1 = 1` (the constant `1`).
* `RealRMK.rieszMeasure` on the compact Hausdorff space `X` (functionals on `C_c(X, ℝ)`, and all continuous functions have compact support) gives a regular `ν` with `∫ f dν = L f`,
  `RealRMK.integral_rieszMeasure`. Then `ν(X) = ∫ 1 = 1`. Put `μ = ν.map Subtype.val`: `μ(Xᶜ) = 0`.
* For `u` harmonic in `Ω` and continuous on `closure Ω`: `∫ u dμ = ∫_X u|_X dν = L(u|_X) = u(z)` by uniqueness (`MeasurableEmbedding.integral_map`).
* Uniqueness of `μ`: if `μ₁, μ₂` are two, their comaps to `X` are finite Borel measures with the same integrals of all `f ∈ C(X)`
  (`f = u_f` on `X`), hence equal (`ext_of_forall_integral_eq_of_IsFiniteMeasure`, X metrizable), and `μ_i` is the map of its comap since `μ_i(Xᶜ) = 0`.
  Or directly in `ℂ`: for bounded continuous `f : ℂ → ℝ`, `∫ f dμ_i = u_f(z)`; then the same `ext` lemma on `ℂ`. This avoids the subtype and is simpler.
```lean
theorem isHarmonicMeasure_harmonicMeasure (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hD : IsDirichletDomain Ω) (hz : z ∈ Ω) :
    IsHarmonicMeasure Ω z (harmonicMeasure Ω z)
```
`dif_pos` and `Exists.choose_spec`.
```lean
theorem harmonicMeasure_le (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hD : IsDirichletDomain Ω) (hz : z ∈ Ω) (hA : MeasurableSet A) (hu : HarmonicOnNhd u Ω)
    (huc : ContinuousOn u (closure Ω)) (h0 : ∀ w ∈ frontier Ω, 0 ≤ u w)
    (h1 : ∀ w ∈ frontier Ω, w ∈ A → 1 ≤ u w) : (harmonicMeasure Ω z).real A ≤ u z

theorem le_harmonicMeasure (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hD : IsDirichletDomain Ω) (hz : z ∈ Ω) (hA : MeasurableSet A) (hu : HarmonicOnNhd u Ω)
    (huc : ContinuousOn u (closure Ω)) (h1 : ∀ w ∈ frontier Ω, u w ≤ 1)
    (h0 : ∀ w ∈ frontier Ω, w ∉ A → u w ≤ 0) : u z ≤ (harmonicMeasure Ω z).real A
```
`∫ 1_A dμ ≤ ∫ u dμ = u(z)`: the inequality `1_A ≤ u` holds on `frontier Ω`, so μ-a.e. `u` is integrable: `u` is continuous on the compact set `frontier Ω` and `μ` is carried by it
(`ContinuousOn.integrableOn_compact`, `Measure.restrict_eq_self_of_ae_mem`). Second statement: `u ≤ 1_A` on `frontier Ω`.
```lean
theorem harmonicOnNhd_harmonicMeasure (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hD : IsDirichletDomain Ω) (hA : MeasurableSet A) :
    HarmonicOnNhd (fun z ↦ (harmonicMeasure Ω z).real A) Ω
```
Write `ω_z` for the measure and `H(A)` for the claim. π-λ theorem (`MeasurableSpace.induction_on_inter`, `borel_eq_generateFrom_isClosed`, `isPiSystem_isClosed`).
* `A` closed. If `A` is empty, trivial. Let `f_k(w) = max(0, 1 - k·infDist w A)`, continuous and decreasing in `k` to `1_A`, and `u_k` the solutions with data `f_k`. Then
  `u_k(z) = ∫ f_k dω_z → ω_z(A)` (dominated convergence) and `u_k(z)` is decreasing in `k`, for each `z ∈ Ω`. On a ball `B ⊆ Ω` apply
  `harmonicOnNhd_iSup_of_monotone` to `-u_k` (bounded by `0`): `⨆ -u_k = -ω(A)` is harmonic on `B`.
* complement: `ω_z(Aᶜ) = 1 - ω_z(A)` for `z ∈ Ω`. Disjoint countable union: the partial sums increase, are harmonic in `Ω`, and are `≤ 1`; same theorem.
Harmonicity at a point depends only on the values near it (`HarmonicAt` congruence), and `Ω` is open, so the values for `z ∉ Ω` do not matter.
```lean
theorem harmonicMeasure_eq_zero_or_pos (hΩ : IsOpen Ω) (hc : IsPreconnected Ω)
    (hb : Bornology.IsBounded Ω) (hD : IsDirichletDomain Ω) (hA : MeasurableSet A) :
    (∀ z ∈ Ω, (harmonicMeasure Ω z).real A = 0) ∨
      ∀ z ∈ Ω, 0 < (harmonicMeasure Ω z).real A
```
`eq_zero_on_or_pos_on_of_harmonicOnNhd_of_nonneg`.

## Implementation notes
All statements are proved, as planned.
* Uniqueness of `μ` is proved directly in `ℂ` (the last alternative above): a bounded continuous `f` agrees `μ`-a.e. with the solution with data `f`.
* Existence uses `RealRMK.rieszMeasure` on the compact space `∂Ω` and the image of the measure in `ℂ`.
* For closed `A` the functions are `max 0 (1 - k · dist(·, A))`. The monotone limits of harmonic functions, here and in the π-λ argument, are one private lemma,
  `harmonicOnNhd_of_monotone_of_tendsto`, from Harnack's convergence theorem on balls.
