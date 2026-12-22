/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicMeasureDensities.Density
public import TauCeti.Analysis.InnerProductSpace.Harmonic.LogNorm

/-!
# Growth of analytic functions vanishing on `Λ` (Section 4)

Lemmas 4.1 and 4.2, deduced from Theorem A (`HMD.TheoremA`), which the paper quotes. They are not
used in the proof of Theorem 3.1 given here.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory Metric InnerProductSpace
open scoped ENNReal Topology ComplexConjugate

namespace HMD

variable {Λ : Set ℂ} {α Y : ℝ}

/-- The profile of the smoothing: `q_Y(t) = ½ ∫_t^T (1 - log (1 / (1 - s)) / Y)² ds / s` for `t < T`
and `0` for `t ≥ T`, where `T = 1 - e^{-Y}`. -/
def smoothProfile (Y t : ℝ) : ℝ :=
  if t < 1 - Real.exp (-Y) then
    (∫ s in t..(1 - Real.exp (-Y)), (1 - Real.log (1 / (1 - s)) / Y) ^ 2 / s) / 2
  else 0

/-- The smoothed function `u_r` of p. 913 (with a smooth cut-off): there is `v` of class `C²` in
`𝔻`, at bounded distance from `log (|f| / ρ(·, Λ))`, whose invariant Laplacian is a weighted sum
over `Λ`. -/
theorem exists_smoothing (hΛ : IsSeparatedSeq Λ) {f : ℂ → ℂ} (hf : HasZeroSet f Λ) (hY : 0 < Y) :
    ∃ v : ℂ → ℝ, ContDiffOn ℝ 2 v 𝔻 ∧
      (∃ C : ℝ, ∀ z ∈ 𝔻, rhoSet z Λ * Real.exp (v z - C) ≤ ‖f z‖ ∧
        ‖f z‖ ≤ rhoSet z Λ * Real.exp (v z + C)) ∧
      ∀ z ∈ 𝔻, ∀ F : Finset ℂ,
        (∀ a, a ∈ F ↔ a ∈ Λ ∧ rho a z ^ 2 < 1 - Real.exp (-Y)) →
        (1 - ‖z‖ ^ 2) ^ 2 / 4 * Laplacian.laplacian v z =
          ∑ a ∈ F, (1 - rho a z ^ 2) * (1 - Real.log (1 / (1 - rho a z ^ 2)) / Y) / Y := sorry

/-- **Lemma 4.1** (p. 913), from Theorem A. The quotient estimate
`|f| / |g| ≃ (ρ(z, Λ) / ρ(z, Σ)) (1 - |z|²)^{-α}` is written without denominators. The paper
assumes `α > 0`, which is not needed, and `Λ` uniformly dense, which follows from `D⁻(Λ) > α`. -/
theorem lemma4_1 (hA : TheoremA) (hΛ : IsSeparatedSeq Λ)
    (h : ENNReal.ofReal α < lowerDensity Λ) {f : ℂ → ℂ} (hf : HasZeroSet f Λ) :
    ∃ (g : ℂ → ℂ) (S : Set ℂ), HasZeroSet g S ∧ IsUniformlyDense S ∧
      ∃ c C : ℝ, 0 < c ∧ ∀ z ∈ 𝔻,
        c * (‖g z‖ * rhoSet z Λ * (1 - ‖z‖ ^ 2) ^ (-α)) ≤ ‖f z‖ * rhoSet z S ∧
        ‖f z‖ * rhoSet z S ≤ C * (‖g z‖ * rhoSet z Λ * (1 - ‖z‖ ^ 2) ^ (-α)) := sorry

/-- **Lemma 4.2** (p. 914), from Theorem A. -/
theorem lemma4_2 (hA : TheoremA) (hΛ : IsSeparatedSeq Λ)
    (h : upperDensity Λ < ENNReal.ofReal α) {f : ℂ → ℂ} (hf : HasZeroSet f Λ) :
    ∃ (g : ℂ → ℂ) (S : Set ℂ), HasZeroSet g S ∧ IsUniformlyDense S ∧
      ∃ c C : ℝ, 0 < c ∧ ∀ z ∈ 𝔻,
        c * (rhoSet z Λ * rhoSet z S * (1 - ‖z‖ ^ 2) ^ (-α)) ≤ ‖f z * g z‖ ∧
        ‖f z * g z‖ ≤ C * (rhoSet z Λ * rhoSet z S * (1 - ‖z‖ ^ 2) ^ (-α)) := sorry

end HMD
