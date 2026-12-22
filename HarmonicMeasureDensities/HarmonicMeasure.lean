/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicMeasureDensities.Defs
public import TauCeti.Analysis.PDE.Perron.Basic
public import TauCeti.Analysis.PDE.Harnack.Convergence
public import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple

/-!
# Harmonic measure of a bounded Dirichlet domain (p. 907)

Existence and uniqueness (Riesz representation), comparison with harmonic functions, and
harmonicity of `z ↦ ω(z, A, Ω)`.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory Metric InnerProductSpace
open scoped ENNReal Topology ComplexConjugate

namespace HMD

variable {Ω A : Set ℂ} {z : ℂ} {u v : ℂ → ℝ}

/-- The maximum principle for harmonic functions, in comparison form. -/
theorem le_of_le_frontier (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hu : HarmonicOnNhd u Ω)
    (huc : ContinuousOn u (closure Ω)) (hv : HarmonicOnNhd v Ω) (hvc : ContinuousOn v (closure Ω))
    (h : ∀ w ∈ frontier Ω, u w ≤ v w) : ∀ w ∈ closure Ω, u w ≤ v w := sorry

/-- **Harmonic measure exists and is unique** on a bounded Dirichlet domain (p. 907). -/
theorem existsUnique_isHarmonicMeasure (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hD : IsDirichletDomain Ω) (hz : z ∈ Ω) : ∃! μ, IsHarmonicMeasure Ω z μ := sorry

theorem isHarmonicMeasure_harmonicMeasure (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hD : IsDirichletDomain Ω) (hz : z ∈ Ω) :
    IsHarmonicMeasure Ω z (harmonicMeasure Ω z) := sorry

/-- A harmonic function that is nonnegative on `∂Ω` and at least `1` on `A` is a majorant of the
harmonic measure of `A`. -/
theorem harmonicMeasure_le (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hD : IsDirichletDomain Ω) (hz : z ∈ Ω) (hA : MeasurableSet A) (hu : HarmonicOnNhd u Ω)
    (huc : ContinuousOn u (closure Ω)) (h0 : ∀ w ∈ frontier Ω, 0 ≤ u w)
    (h1 : ∀ w ∈ frontier Ω, w ∈ A → 1 ≤ u w) : (harmonicMeasure Ω z).real A ≤ u z := sorry

/-- A harmonic function that is at most `1` on `∂Ω` and nonpositive on `∂Ω \ A` is a minorant of
the harmonic measure of `A`. -/
theorem le_harmonicMeasure (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hD : IsDirichletDomain Ω) (hz : z ∈ Ω) (hA : MeasurableSet A) (hu : HarmonicOnNhd u Ω)
    (huc : ContinuousOn u (closure Ω)) (h1 : ∀ w ∈ frontier Ω, u w ≤ 1)
    (h0 : ∀ w ∈ frontier Ω, w ∉ A → u w ≤ 0) : u z ≤ (harmonicMeasure Ω z).real A := sorry

/-- `z ↦ ω(z, A, Ω)` is harmonic in `Ω` for every Borel set `A` (p. 907). -/
theorem harmonicOnNhd_harmonicMeasure (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hD : IsDirichletDomain Ω) (hA : MeasurableSet A) :
    HarmonicOnNhd (fun z ↦ (harmonicMeasure Ω z).real A) Ω := sorry

/-- `z ↦ ω(z, A, Ω)` is either identically `0` or strictly positive on a connected `Ω`
(p. 907). -/
theorem harmonicMeasure_eq_zero_or_pos (hΩ : IsOpen Ω) (hc : IsPreconnected Ω)
    (hb : Bornology.IsBounded Ω) (hD : IsDirichletDomain Ω) (hA : MeasurableSet A) :
    (∀ z ∈ Ω, (harmonicMeasure Ω z).real A = 0) ∨
      ∀ z ∈ Ω, 0 < (harmonicMeasure Ω z).real A := sorry

end HMD
