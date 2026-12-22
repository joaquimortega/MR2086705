# M09 HarmonicDensity — Theorem 3.1
Depends: M07, M08, M05, M03. Write `ω(Λ,z,r)` for the harmonic measure in the definition; `ω(Λ,z,r) = ω(mob z '' Λ, 0, r)` (`harmonicMeasure_localChampagne_mob`). `SepBy`, `UpperSum`, `LowerSum`
pass to `mob z '' Λ` with the same constants. The centre condition is transported by `‖mob z a‖ = ρ(a,z)`, `green (mob z a) 0 = green a z`. When two constants `C` occur take the maximum
(`LowerSum`, `UpperSum` are monotone in `C`). `D⁺ < ∞` (`upperDensity_lt_top`), `D⁻ ≤ D⁺`.

```lean
theorem logInvHarmonicMeasure_eq {z : ℂ} {r : ℝ}
    (h : 0 < (harmonicMeasure (localChampagne Λ z r) z).real (sphere (0 : ℂ) 1)) :
    logInvHarmonicMeasure Λ z r = ENNReal.ofReal
      (Real.log (1 / (harmonicMeasure (localChampagne Λ z r) z).real (sphere (0 : ℂ) 1)))
```
`ENNReal.log` of `ofReal`, `EReal.toENNReal_coe`-type lemmas; the measure of the circle is finite (`harmonicMeasure` is `0` or a probability measure).
```lean
theorem eventually_harmonicMeasure_localChampagne_pos (hΛ : IsSeparatedSeq Λ) :
    ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ z ∈ 𝔻,
      0 < (harmonicMeasure (localChampagne Λ z r) z).real (sphere (0 : ℂ) 1)
```
`β = (D⁺).toReal + 1`, `exists_upperSum`, `exists_harmonicMeasure_ge` with `ε = 1`. `Ioo r₀ 1 ∈ 𝓝[<] 1`.
```lean
theorem lowerDensity_le_lowerHarmonicDensity (hΛ : IsSeparatedSeq Λ) :
    lowerDensity Λ ≤ lowerHarmonicDensity Λ
```
For real `α ≥ 0` with `ofReal α < D⁻` and `ε > 0`: `exists_lowerSum`, `exists_harmonicMeasure_le`: for `r ∈ (r₀,1)` and all `z`, `ω ≤ e^{-(α-ε)}`. Also `ω > 0` eventually. So
`log(1/ω) ≥ α - ε`, `ofReal(α-ε) ≤ ⨅_z …`, `≤ liminf` (`le_liminf_of_le`). Let `ε → 0`, `α → D⁻` (`le_of_forall_lt`, `ENNReal.lt_iff_exists_real_btwn`).
```lean
theorem upperHarmonicDensity_le_upperDensity (hΛ : IsSeparatedSeq Λ) :
    upperHarmonicDensity Λ ≤ upperDensity Λ
```
For real `β > D⁺`: `exists_harmonicMeasure_ge` gives `log(1/ω) ≤ β + ε` for all `z ∈ 𝔻`, in particular `z ∈ Λ`; `limsup ≤ ofReal(β+ε)`.
```lean
theorem lowerHarmonicDensity_le_lowerDensity (hΛ : IsSeparatedSeq Λ) :
    lowerHarmonicDensity Λ ≤ lowerDensity Λ
```
Let `D = (D⁻).toReal`, `ε > 0`, `ε'` from `exists_harmonicMeasure_ge_of_center` (`B = D+1`). Choose `α ∈ [0, D]`, with `ofReal α < D⁻` or `α = 0`, and `α' > D` with `α' ≤ α + ε'`. `LowerSum Λ α C`
(`exists_lowerSum`; if `α = 0`, `F = ∅`), and `exists_center_le` for `α'`: frequently in `r`, a centre `z` with `∑ ≤ α'ℓ(r) + C`. So frequently `⨅_z log(1/ω) ≤ α + ε ≤ D + ε`:
`liminf ≤ ofReal(D+ε)` (`liminf_le_of_frequently_le'`).
```lean
theorem upperDensity_le_upperHarmonicDensity (hΛ : IsSeparatedSeq Λ) :
    upperDensity Λ ≤ upperHarmonicDensity Λ
```
Let `D = (D⁺).toReal`; if `D = 0` trivial. `ε' ` from `exists_harmonicMeasure_le_of_center` (`B = D+1`), `β ∈ (D, D+1]`, `β' ≥ 0`, `ofReal β' < D⁺`, `β' ≥ β - ε'`. `UpperSum Λ β C`; `exists_le_center` for `β'`
gives frequently in `r` a centre `b ∈ Λ`. So frequently `⨆_{b∈Λ} log(1/ω) ≥ β - ε ≥ D - ε` (with `ω > 0`): `limsup ≥ ofReal(D-ε)`.
```lean
theorem theorem3_1 (hΛ : IsSeparatedSeq Λ) :
    lowerDensity Λ = lowerHarmonicDensity Λ ∧ upperDensity Λ = upperHarmonicDensity Λ
```
`le_antisymm`.

## Implementation notes
* The proof follows the plan. `α = 0` in the second part uses the trivial `LowerSum Λ 0 0`.
* `UpperSum` and `LowerSum` are monotone in the constant (private helpers), so the two constants are replaced by their maximum.
