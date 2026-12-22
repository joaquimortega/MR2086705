# M03 Champagne — champagne subdomains
Depends: M01, M02; Tau Ceti `Perron/ExteriorCone`.

```lean
theorem mem_champagne :
    z ∈ champagne Λ r ↔ z ∈ 𝔻 ∧ ∀ a ∈ Λ, r a < rho a z

theorem isBounded_champagne (Λ : Set ℂ) (r : ℂ → ℝ) :
    Bornology.IsBounded (champagne Λ r)

theorem closure_champagne_subset (Λ : Set ℂ) (r : ℂ → ℝ) :
    closure (champagne Λ r) ⊆ closedBall 0 1

theorem isSeparatedSeq_of_finite (hS : S.Finite) (hSD : S ⊆ 𝔻) : IsSeparatedSeq S
```
Unfold. A finite set has a positive minimal distance (`rho_pos`); the empty/one-point cases with `δ = 1`.
```lean
theorem isOpen_champagne (hΛ : IsSeparatedSeq Λ) (hc : c < 1) (hr : ∀ a ∈ Λ, r a ≤ c) :
    IsOpen (champagne Λ r)
```
`z ∈ Ω`; let `s = (1+|z|)/2`. A disk `D(a, r_a)`, `r_a ≤ c`, that meets `closedBall 0 s` has `1-|a| ≥ (1-s)(1-c)/2` (`one_sub_norm_ge`), so there are finitely many such `a`
(`finite_inter_closedBall`). `Ω ∩ ball 0 s = ball 0 s \ (finite union of closed sets)` is open. (If `c < 0` all disks are empty.) Useful private lemma:
`{a ∈ Λ | (pdisk a (r a) ∩ closedBall 0 s).Nonempty}` is finite.
```lean
theorem le_rho_of_mem_closure (hΛ : Λ ⊆ 𝔻) (ha : a ∈ Λ)
    (hz : z ∈ closure (champagne Λ r)) : r a ≤ rho a z
```
`{w ∈ closedBall 0 1 | r a ≤ ρ(a,w)}` is closed (`continuousOn_rho`) and contains `Ω`.
```lean
theorem mem_frontier_champagne (hΛ : IsSeparatedSeq Λ) (hc : c < 1) (hr : ∀ a ∈ Λ, r a ≤ c)
    (hz : z ∈ frontier (champagne Λ r)) :
    z ∈ sphere (0 : ℂ) 1 ∨ z ∈ 𝔻 ∧ ∃ a ∈ Λ, rho a z = r a
```
`z ∈ closure Ω \ Ω`, `|z| ≤ 1`. If `|z| < 1`, then `z` lies in some `D(a, r_a)`, `ρ(a,z) ≤ r_a`, and `≥` by the previous lemma.
```lean
theorem isDirichletDomain_champagne (hΛ : IsSeparatedSeq Λ) (hc : c < 1)
    (hr0 : ∀ a ∈ Λ, 0 < r a) (hr : ∀ a ∈ Λ, r a ≤ c) :
    IsDirichletDomain (champagne Λ r)
```
`exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier_of_exterior_cone`. Let `ξ ∈ ∂Ω`.
* `|ξ| = 1`: `e = ξ`, `c = 0`: for `x ∈ 𝔻`, `⟪ξ, x-ξ⟫ = Re(ξ̄x) - 1 < 0`.
* `ξ ∈ D(a, r_a) = closedBall p R`, `R > 0`, disjoint from `Ω`. If `ξ ≠ p`, `e = (p-ξ)/|p-ξ|`; if `ξ = p`, `e = 1` (cannot happen, but harmless). Let `x = ξ + v`, `|v| < ϱ`, with
  `⟪e, v⟫ ≥ |v|/2`. With `d = |p-ξ| ≤ R`: `|x-p|² = d² - 2d⟪e,v⟫ + |v|² ≤ d² - |v|(d-|v|) ≤ d²` if `|v| ≤ d`; so `x ∈ D(a, r_a)`, `x ∉ Ω`. Take `ϱ = d` (`= R` as `ξ` is on the
  boundary; if `d = 0`, `ϱ = R`). `c = 1/2`.
```lean
theorem isPreconnected_champagne (hΛ : IsSeparatedSeq Λ) (hc : c < 1)
    (hr0 : ∀ a ∈ Λ, 0 < r a) (hr : ∀ a ∈ Λ, r a ≤ c)
    (hd : Λ.PairwiseDisjoint fun a ↦ pdisk a (r a)) :
    IsPreconnected (champagne Λ r)
```
Suppose `Ω ⊆ V ∪ W`, `V, W` open, `Ω ∩ V`, `Ω ∩ W` nonempty and `Ω ∩ V ∩ W = ∅` (`isPreconnected_iff_subset_of_disjoint` or the definition). Put `V₀ = Ω∩V`, `W₀ = Ω∩W`.
* For each `a ∈ Λ` there is `r'_a ∈ (r_a, 1)` such that `A_a = {w ∈ 𝔻 | r_a < ρ(a,w) < r'_a} ⊆ Ω`: the compact set `D(a, r_a)` is disjoint from the closed (in `𝔻`)
  set `⋃_{b≠a} D(b, r_b)` (locally finite; `Λ \ {a}` gives an open champagne domain which contains `D(a, r_a)`), so some neighbourhood `{ρ(a,·) < r'}` is contained in it
  (compactness: `inf` of `ρ(a,·)` on the complement in a slightly larger closed disk).
* `A_a` is connected: it is the image under the continuous map `mob a` of `{r_a < |w| < r'_a}`, which is path connected (image of the convex set `(r_a, r'_a) × ℝ` under `(x,θ) ↦ x e^{iθ}`).
* So `A_a ⊆ V₀` or `A_a ⊆ W₀`. Let `V₁ = V₀ ∪ ⋃_{A_a ⊆ V₀} {ρ(a,·) < r'_a}`, `W₁` similarly with `W₀`. They are open, cover `𝔻`, are nonempty, and are disjoint: a point of
  `{ρ(a,·)<r'_a} = D(a,r_a) ∪ A_a` in `V₁ ∩ W₁` either lies in `Ω` (then in `V₀ ∩ W₀ = ∅`), or in `D(a,r_a)` for exactly one `a` (disjointness), and `A_a ≠ ∅` cannot be in both.
  Contradiction with the connectedness of `𝔻` (convex).
```lean
theorem exists_outer_solution (hS : S.Finite) (hSD : S ⊆ 𝔻) (hr0 : ∀ a ∈ S, 0 < r a)
    (hr1 : ∀ a ∈ S, r a < 1) :
    ∃ u : ℂ → ℝ, HarmonicOnNhd u (champagne S r) ∧ ContinuousOn u (closure (champagne S r)) ∧
      (∀ z ∈ closure (champagne S r), 0 ≤ u z ∧ u z ≤ 1) ∧
      (∀ z ∈ closure (champagne S r), z ∈ sphere (0 : ℂ) 1 → u z = 1) ∧
      (∀ z ∈ closure (champagne S r), ∀ a ∈ S, rho a z = r a → u z = 0) ∧
      ∀ z ∈ champagne S r, (harmonicMeasure (champagne S r) z).real (sphere (0 : ℂ) 1) = u z
```
Let `Ω = champagne S r`, `c = max r_a < 1` (`c = 0` if `S = ∅`). On `∂Ω` the function `g = 1` on the circle, `0` elsewhere, is continuous: the circle and the set `{z | |z| ≤ s}` that contains all bubbles
are closed and disjoint (`mem_frontier_champagne`). Let `u` be the solution. `0 ≤ u ≤ 1` by `le_of_le_frontier`. A point of `closure Ω` on the circle, or with `ρ(a,z) = r_a`,
is not in `Ω`, so it is in `∂Ω`. The last claim: `harmonicMeasure_le` and `le_harmonicMeasure` with `A = sphere 0 1`.
```lean
theorem harmonicMeasure_champagne_mono (hΛ : IsSeparatedSeq Λ) (hc : c < 1)
    (hr0 : ∀ a ∈ Λ, 0 < r a) (hr : ∀ a ∈ Λ, r a ≤ c) (hS : S.Finite) (hSΛ : S ⊆ Λ)
    (hz : z ∈ champagne Λ r) :
    (harmonicMeasure (champagne Λ r) z).real (sphere (0 : ℂ) 1) ≤
      (harmonicMeasure (champagne S r) z).real (sphere (0 : ℂ) 1)
```
Let `u` be the function of `exists_outer_solution` for `S`. `Ω(Λ) ⊆ Ω(S)`, closures too. `u ≥ 0` and `u = 1` on the circle: `harmonicMeasure_le` in `Ω(Λ)`.
```lean
theorem one_sub_harmonicMeasure_champagne_le (hΛ : IsSeparatedSeq Λ) (hc : c < 1)
    (hr0 : ∀ a ∈ Λ, 0 < r a) (hr : ∀ a ∈ Λ, r a ≤ c) (hz : z ∈ champagne Λ r) :
    ENNReal.ofReal (1 - (harmonicMeasure (champagne Λ r) z).real (sphere (0 : ℂ) 1)) ≤
      ∑' a : Λ, ENNReal.ofReal (green a z / Real.log (1 / r a))
```
`1 - ω(z, ∂𝔻) = ω(z, (∂𝔻)ᶜ) = ω(z, ⋃_{a∈Λ} A_a)`, `A_a = {w ∈ 𝔻 | ρ(a,w) = r_a}` (by `measure_compl_frontier` and `mem_frontier_champagne`), `≤ ∑' ω(z, A_a)`
(`measure_iUnion_le`, `Λ` countable). For each `a`, `w = G_a / log(1/r_a)` is harmonic in `Ω`, continuous on `closure Ω` (which avoids `a`, as `r_a > 0`), `≥ 0`, and `= 1` on
`A_a`: `harmonicMeasure_le`. (Only a countable union bound: no exhaustion is needed.)
```lean
theorem harmonicMeasure_localChampagne_mob (hΛ : IsSeparatedSeq Λ) (hz : z ∈ 𝔻) {t : ℝ}
    (ht1 : t < 1) :
    (harmonicMeasure (localChampagne Λ z t) z).real (sphere (0 : ℂ) 1) =
      (harmonicMeasure (localChampagne (mob z '' Λ) 0 t) 0).real (sphere (0 : ℂ) 1)
```
`Ω = localChampagne Λ z t`, `Ω' = localChampagne (mob z '' Λ) 0 t`; both have finitely many bubbles, of radius `1-t`, with centres at distance in `(1/2, t)` (so `1-t < 1/2` if there is any), so `z ∈ Ω`, `0 ∈ Ω'`.
`mob z` maps `Ω'` onto `Ω`, `closure Ω'` into `closure Ω` and the circle to itself (`rho_mob_mob`). If `u` is the outer solution for `Ω`, `u ∘ mob z` is harmonic in `Ω'`
(composition with a holomorphic map: locally `u = Re F`, `HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq`), continuous on the closure, `1` on the circle and `0` on the bubbles.
Hence `ω' (0) = u(mob z 0) = u(z)`, by `harmonicMeasure_le`/`le_harmonicMeasure` in `Ω'`.
```lean
theorem harmonicMeasure_single_bubble (ha : a ∈ 𝔻) {s : ℝ} (hs : 0 < s) (hsa : s < ‖a‖) :
    (harmonicMeasure (𝔻 \ pdisk a s) 0).real (frontier (pdisk a s)) =
      Real.log ‖a‖ / Real.log s
```
`𝔻 \ D(a,s) = champagne {a} (fun _ ↦ s)`. `w = G_a / log(1/s)` is harmonic, `0` on the circle, `1` on `∂D(a,s)`; `w(0) = log(1/|a|)/log(1/s)`. Both comparison lemmas.

## Implementation notes
All statements are proved. Differences from the text above:
* Connectedness: the outer radius `r'_a` of the annulus around `D(a, r_a)` is the minimum of `ρ(a,·)` on the compact set `closedBall 0 1 \ champagne (Λ \ {a}) r` (`exists_annulus_subset`).
  No neighbourhood argument is needed.
* `harmonicMeasure_localChampagne_mob`: the radius `1 - r` is replaced by `min (1 - r) (1/2)`. This is the same domain, and the radius is admissible also if there is no bubble and `r ≤ 0`.
* Added: `champagne_subset_sdiff` and `closure_champagne_subset_sdiff` (the centres are not in the closure of the domain), used in M03, M06, M07 and M08.
* The normalized Green function `G_a / log(1/r_a)` of the union bound and of (2.3) is one private lemma, `exists_bubble_solution`.
