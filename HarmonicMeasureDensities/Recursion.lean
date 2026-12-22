/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicMeasureDensities.Champagne
public import HarmonicMeasureDensities.Density

/-!
# Estimates that hold for every centre (first and third parts of the proof of Theorem 3.1)

The disk `|z| ≤ r` is cut into `n` annuli by the circles `|z| = 1 - (1 - r)^{j/n}`, with `n`
**fixed** while `r → 1`. The harmonic measure of the exterior boundary is estimated from each circle
to the next one by means of finite sums of Green functions.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory Metric InnerProductSpace
open scoped ENNReal Topology ComplexConjugate

namespace HMD

variable {α β δ C₀ ε : ℝ}

/-- First part (`D⁻ ≤ D_h⁻`): `ω(0, ∂𝔻, Ω(Λ; 0, r)) ≤ e^{-(α - ε)}`, uniformly in `Λ`. -/
theorem exists_harmonicMeasure_le (hδ : 0 < δ) (hδ1 : δ < 1) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hC₀ : 0 ≤ C₀) (hε : 0 < ε) :
    ∃ r₀ ∈ Ioo (1 / 2 : ℝ) 1, ∀ r ∈ Ioo r₀ 1, ∀ Λ : Set ℂ, SepBy δ Λ → LowerSum Λ α C₀ →
      UpperSum Λ β C₀ →
      (harmonicMeasure (localChampagne Λ 0 r) 0).real (sphere (0 : ℂ) 1) ≤
        Real.exp (-(α - ε)) := sorry

/-- Third part (`D_h⁺ ≤ D⁺`): `ω(0, ∂𝔻, Ω(Λ; 0, r)) ≥ e^{-(β + ε)}`, uniformly in `Λ`. -/
theorem exists_harmonicMeasure_ge (hδ : 0 < δ) (hδ1 : δ < 1) (hβ : 0 ≤ β) (hC₀ : 0 ≤ C₀)
    (hε : 0 < ε) :
    ∃ r₀ ∈ Ioo (1 / 2 : ℝ) 1, ∀ r ∈ Ioo r₀ 1, ∀ Λ : Set ℂ, SepBy δ Λ → UpperSum Λ β C₀ →
      Real.exp (-(β + ε)) ≤
        (harmonicMeasure (localChampagne Λ 0 r) 0).real (sphere (0 : ℂ) 1) := sorry

end HMD
