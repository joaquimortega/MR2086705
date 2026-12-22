/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicMeasureDensities.Champagne
public import HarmonicMeasureDensities.Sums

/-!
# Positive harmonic measure of the exterior boundary (Section 2)

Theorem 2.1, the series form (2.2) of the condition, and the application to the question of Akeroyd
mentioned in the introduction.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory Metric InnerProductSpace
open scoped ENNReal Topology ComplexConjugate

namespace HMD

variable {Λ : Set ℂ} {φ : ℝ → ℝ} {c : ℝ}

/-- The hypotheses on `φ` in Section 2: nonincreasing on `(0, 1)`, positive, and bounded by a
constant less than `1`. (The bound is required in the introduction, p. 906; without it the integral
(2.1) may diverge at `0`, which has nothing to do with the exterior boundary.) -/
structure IsRadiusFunction (φ : ℝ → ℝ) : Prop where
  /-- `φ` is nonincreasing. -/
  antitoneOn : AntitoneOn φ (Ioo 0 1)
  /-- `φ` is positive. -/
  pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < φ t
  /-- `φ` is bounded by a constant less than `1`. -/
  bound : ∃ c : ℝ, c < 1 ∧ ∀ t ∈ Ioo (0 : ℝ) 1, φ t ≤ c

/-- **Equivalence of (2.1) and (2.2)** (p. 908), for every `K > 1`. -/
theorem integrableOn_iff_summable (hφ : IsRadiusFunction φ) {K : ℝ} (hK : 1 < K) :
    IntegrableOn (fun t ↦ 1 / ((1 - t) * Real.log (1 / φ t))) (Ioo 0 1) ↔
      Summable fun j : ℕ ↦ 1 / Real.log (1 / φ (1 - (K ^ (j + 1))⁻¹)) := sorry

/-- Sufficiency: the series of the union bound converges at `0`. -/
theorem summable_green_zero (hΛ : IsSeparatedSeq Λ) (h0 : (0 : ℂ) ∉ Λ) (hφ : IsRadiusFunction φ)
    (hI : IntegrableOn (fun t ↦ 1 / ((1 - t) * Real.log (1 / φ t))) (Ioo 0 1)) :
    Summable fun a : Λ ↦ green a 0 / Real.log (1 / φ ‖(a : ℂ)‖) := sorry

/-- Sufficiency: if the integral converges, `ω(z, ∂𝔻, Ω) > 0` for some `z`. -/
theorem exists_harmonicMeasure_pos (hΛ : IsSeparatedSeq Λ) (h0 : (0 : ℂ) ∉ Λ)
    (hφ : IsRadiusFunction φ)
    (hI : IntegrableOn (fun t ↦ 1 / ((1 - t) * Real.log (1 / φ t))) (Ioo 0 1)) :
    ∃ z ∈ radialChampagne Λ φ,
      0 < (harmonicMeasure (radialChampagne Λ φ) z).real (sphere (0 : ℂ) 1) := sorry

/-- Necessity: if the integral diverges, `ω(z, ∂𝔻, Ω) = 0` for all `z`. The hypothesis
`h0` is empty if `0 ∉ Λ`. -/
theorem harmonicMeasure_eq_zero_of_not_integrableOn (hΛ : IsUniformlyDense Λ)
    (hφ : IsRadiusFunction φ)
    (h0 : (0 : ℂ) ∈ Λ → φ 0 < 1 ∧ ∀ t ∈ Ioo (0 : ℝ) 1, φ t ≤ φ 0)
    (hI : ¬ IntegrableOn (fun t ↦ 1 / ((1 - t) * Real.log (1 / φ t))) (Ioo 0 1)) :
    ∀ z ∈ radialChampagne Λ φ,
      (harmonicMeasure (radialChampagne Λ φ) z).real (sphere (0 : ℂ) 1) = 0 := sorry

/-- **Theorem 2.1** (p. 908). Let `Λ` be uniformly dense and let the disks `D(a, φ(|a|))` be
pairwise disjoint. The exterior boundary of `Ω(Λ, φ)` has positive harmonic measure if and only if
`∫₀¹ dt / ((1 - t) log (1 / φ(t))) < ∞`. The paper states it for `z = 0 ∈ Ω(Λ, φ)`. -/
theorem theorem2_1 (hΛ : IsUniformlyDense Λ) (h0 : (0 : ℂ) ∉ Λ) (hφ : IsRadiusFunction φ)
    (hd : Λ.PairwiseDisjoint fun a ↦ pdisk a (φ ‖a‖)) {z : ℂ} (hz : z ∈ radialChampagne Λ φ) :
    0 < (harmonicMeasure (radialChampagne Λ φ) z).real (sphere (0 : ℂ) 1) ↔
      IntegrableOn (fun t ↦ 1 / ((1 - t) * Real.log (1 / φ t))) (Ioo 0 1) := sorry

/-- **The question of Akeroyd** (p. 906). For every uniformly dense `Λ` and every `γ > 0`, the
radii `r_a = c (1 - |a|)^γ` with `c` small give disjoint bubbles whose boundaries have finite total
length, while the exterior boundary has harmonic measure zero. The number
`r (1 - |a|²) / (1 - r² |a|²)` is the Euclidean radius of `D(a, r)` (`HMD.pdisk_eq_closedBall`). -/
theorem akeroyd_question (hΛ : IsUniformlyDense Λ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c ∈ Ioo 0 c₀, ∀ φ : ℝ → ℝ, (∀ t, φ t = c * (1 - t) ^ γ) →
      (Λ.PairwiseDisjoint fun a ↦ pdisk a (φ ‖a‖)) ∧
      ((0 : ℂ) ∉ Λ → 0 ∈ radialChampagne Λ φ) ∧
      (Summable fun a : Λ ↦ 2 * Real.pi *
        (φ ‖(a : ℂ)‖ * (1 - ‖(a : ℂ)‖ ^ 2) / (1 - φ ‖(a : ℂ)‖ ^ 2 * ‖(a : ℂ)‖ ^ 2))) ∧
      ∀ z ∈ radialChampagne Λ φ,
        (harmonicMeasure (radialChampagne Λ φ) z).real (sphere (0 : ℂ) 1) = 0 := sorry

end HMD
