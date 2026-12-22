/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicMeasureDensities.Champagne
public import HarmonicMeasureDensities.Density

/-!
# Estimates at good centres (second and fourth parts of the proof of Theorem 3.1)

One harmonic function `U = ∑ w_j U_j`, with explicit weights, is compared with the harmonic measure
of the bubbles.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory Metric InnerProductSpace
open scoped ENNReal Topology ComplexConjugate

namespace HMD

variable {A δ ε : ℝ}

/-- The weights of p. 918: if `q = 1 - b/a`, then `q^m + (b/a) ∑_{l < m} q^l = 1`. -/
theorem weights_identity (q : ℝ) (m : ℕ) : q ^ m + (1 - q) * ∑ l ∈ Finset.range m, q ^ l = 1 :=
  sorry

/-- Second part (`D_h⁻ ≤ D⁻`): at a centre where the total sum is as small as possible,
`ω(0, ∂𝔻, Ω(Λ; 0, r)) ≥ e^{-(α + ε)}`. The tolerance `ε'` does not depend on `α ∈ [0, A]`. -/
theorem exists_harmonicMeasure_ge_of_center (hδ : 0 < δ) (hδ1 : δ < 1) (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ ε' : ℝ, 0 < ε' ∧ ∀ α ∈ Icc 0 A, ∀ C₀ : ℝ, 0 ≤ C₀ →
      ∃ r₀ ∈ Ioo (1 / 2 : ℝ) 1, ∀ r ∈ Ioo r₀ 1, ∀ Λ : Set ℂ, SepBy δ Λ → LowerSum Λ α C₀ →
      (∀ F : Finset ℂ, (∀ a ∈ F, a ∈ Λ ∧ 1 / 2 < ‖a‖ ∧ ‖a‖ < r) →
        ∑ a ∈ F, green a 0 ≤ (α + ε') * Real.log (1 / (1 - r)) + C₀) →
      Real.exp (-(α + ε)) ≤
        (harmonicMeasure (localChampagne Λ 0 r) 0).real (sphere (0 : ℂ) 1) := sorry

/-- Fourth part (`D⁺ ≤ D_h⁺`): at a centre where the total sum is as large as possible,
`ω(0, ∂𝔻, Ω(Λ; 0, r)) ≤ e^{-(β - ε)}`. The tolerance `ε'` does not depend on `β ∈ [0, A]`. -/
theorem exists_harmonicMeasure_le_of_center (hδ : 0 < δ) (hδ1 : δ < 1) (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ ε' : ℝ, 0 < ε' ∧ ∀ β ∈ Icc 0 A, ∀ C₀ : ℝ, 0 ≤ C₀ →
      ∃ r₀ ∈ Ioo (1 / 2 : ℝ) 1, ∀ r ∈ Ioo r₀ 1, ∀ Λ : Set ℂ, SepBy δ Λ → UpperSum Λ β C₀ →
      (∃ F : Finset ℂ, (∀ a ∈ F, a ∈ Λ ∧ 1 / 2 < ‖a‖ ∧ ‖a‖ < r) ∧
        (β - ε') * Real.log (1 / (1 - r)) - C₀ ≤ ∑ a ∈ F, green a 0) →
      (harmonicMeasure (localChampagne Λ 0 r) 0).real (sphere (0 : ℂ) 1) ≤
        Real.exp (-(β - ε)) := sorry

end HMD
