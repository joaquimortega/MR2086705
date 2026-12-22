/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicMeasureDensities.Recursion
public import HarmonicMeasureDensities.WeightedSums

/-!
# Theorem 3.1

The uniform densities coincide with the densities defined by harmonic measure.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory Metric InnerProductSpace
open scoped ENNReal Topology ComplexConjugate

namespace HMD

variable {Λ : Set ℂ}

/-- If the harmonic measure is positive, `logInvHarmonicMeasure` is the real number
`log (1 / ω(z, ∂𝔻, Ω(Λ; z, r)))`. -/
theorem logInvHarmonicMeasure_eq {z : ℂ} {r : ℝ}
    (h : 0 < (harmonicMeasure (localChampagne Λ z r) z).real (sphere (0 : ℂ) 1)) :
    logInvHarmonicMeasure Λ z r = ENNReal.ofReal
      (Real.log (1 / (harmonicMeasure (localChampagne Λ z r) z).real (sphere (0 : ℂ) 1))) := sorry

/-- The harmonic measure in the definition of `D_h^±` is positive for `r` close to `1`, uniformly
in the centre. -/
theorem eventually_harmonicMeasure_localChampagne_pos (hΛ : IsSeparatedSeq Λ) :
    ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ z ∈ 𝔻,
      0 < (harmonicMeasure (localChampagne Λ z r) z).real (sphere (0 : ℂ) 1) := sorry

theorem lowerDensity_le_lowerHarmonicDensity (hΛ : IsSeparatedSeq Λ) :
    lowerDensity Λ ≤ lowerHarmonicDensity Λ := sorry

theorem lowerHarmonicDensity_le_lowerDensity (hΛ : IsSeparatedSeq Λ) :
    lowerHarmonicDensity Λ ≤ lowerDensity Λ := sorry

theorem upperHarmonicDensity_le_upperDensity (hΛ : IsSeparatedSeq Λ) :
    upperHarmonicDensity Λ ≤ upperDensity Λ := sorry

theorem upperDensity_le_upperHarmonicDensity (hΛ : IsSeparatedSeq Λ) :
    upperDensity Λ ≤ upperHarmonicDensity Λ := sorry

/-- **Theorem 3.1** (p. 912). For a separated sequence `Λ` in `𝔻`,
`D⁻(Λ) = D_h⁻(Λ)` and `D⁺(Λ) = D_h⁺(Λ)`. -/
theorem theorem3_1 (hΛ : IsSeparatedSeq Λ) :
    lowerDensity Λ = lowerHarmonicDensity Λ ∧ upperDensity Λ = upperHarmonicDensity Λ := sorry

end HMD
