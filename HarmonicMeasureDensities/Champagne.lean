/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicMeasureDensities.Disc
public import HarmonicMeasureDensities.HarmonicMeasure
public import TauCeti.Analysis.PDE.Perron.ExteriorCone

/-!
# Champagne subdomains are Dirichlet domains

Topology of `𝔻 \\ ⋃ D(a, r_a)`, the Dirichlet problem, and the harmonic measure of the exterior
boundary for finitely many bubbles.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory Metric InnerProductSpace
open scoped ENNReal Topology ComplexConjugate

namespace HMD

variable {Λ S : Set ℂ} {r : ℂ → ℝ} {a z : ℂ} {c ε : ℝ}

theorem mem_champagne (hΛ : Λ ⊆ 𝔻) :
    z ∈ champagne Λ r ↔ z ∈ 𝔻 ∧ ∀ a ∈ Λ, r a < rho a z := sorry

theorem isBounded_champagne (Λ : Set ℂ) (r : ℂ → ℝ) :
    Bornology.IsBounded (champagne Λ r) := sorry

theorem closure_champagne_subset (Λ : Set ℂ) (r : ℂ → ℝ) :
    closure (champagne Λ r) ⊆ closedBall 0 1 := sorry

theorem isOpen_champagne (hΛ : IsSeparatedSeq Λ) (hc : c < 1) (hr : ∀ a ∈ Λ, r a ≤ c) :
    IsOpen (champagne Λ r) := sorry

/-- In the closure of a champagne domain the distance to a centre is at least the radius. -/
theorem le_rho_of_mem_closure (hΛ : Λ ⊆ 𝔻) (hr : ∀ a ∈ Λ, r a < 1) (ha : a ∈ Λ)
    (hz : z ∈ closure (champagne Λ r)) : r a ≤ rho a z := sorry

/-- A boundary point is on the unit circle or on the boundary of a bubble. -/
theorem mem_frontier_champagne (hΛ : IsSeparatedSeq Λ) (hc : c < 1) (hr : ∀ a ∈ Λ, r a ≤ c)
    (hz : z ∈ frontier (champagne Λ r)) :
    z ∈ sphere (0 : ℂ) 1 ∨ z ∈ 𝔻 ∧ ∃ a ∈ Λ, rho a z = r a := sorry

/-- **Champagne domains are Dirichlet domains** (p. 907): they satisfy the exterior cone
condition. -/
theorem isDirichletDomain_champagne (hΛ : IsSeparatedSeq Λ) (hc : c < 1)
    (hr0 : ∀ a ∈ Λ, 0 < r a) (hr : ∀ a ∈ Λ, r a ≤ c) :
    IsDirichletDomain (champagne Λ r) := sorry

/-- If the bubbles are pairwise disjoint, the champagne domain is connected. -/
theorem isPreconnected_champagne (hΛ : IsSeparatedSeq Λ) (hc : c < 1)
    (hr0 : ∀ a ∈ Λ, 0 < r a) (hr : ∀ a ∈ Λ, r a ≤ c)
    (hd : Λ.PairwiseDisjoint fun a ↦ pdisk a (r a)) :
    IsPreconnected (champagne Λ r) := sorry

theorem isSeparatedSeq_of_finite (hS : S.Finite) (hSD : S ⊆ 𝔻) : IsSeparatedSeq S := sorry

/-- For finitely many bubbles the harmonic measure of the exterior boundary is a classical
solution of the Dirichlet problem. -/
theorem exists_outer_solution (hS : S.Finite) (hSD : S ⊆ 𝔻) (hr0 : ∀ a ∈ S, 0 < r a)
    (hr1 : ∀ a ∈ S, r a < 1) :
    ∃ u : ℂ → ℝ, HarmonicOnNhd u (champagne S r) ∧ ContinuousOn u (closure (champagne S r)) ∧
      (∀ z ∈ closure (champagne S r), 0 ≤ u z ∧ u z ≤ 1) ∧
      (∀ z ∈ closure (champagne S r), z ∈ sphere (0 : ℂ) 1 → u z = 1) ∧
      (∀ z ∈ closure (champagne S r), ∀ a ∈ S, rho a z = r a → u z = 0) ∧
      ∀ z ∈ champagne S r, (harmonicMeasure (champagne S r) z).real (sphere (0 : ℂ) 1) = u z :=
  sorry

/-- Removing bubbles increases the harmonic measure of the exterior boundary. -/
theorem harmonicMeasure_champagne_mono (hΛ : IsSeparatedSeq Λ) (hc : c < 1)
    (hr0 : ∀ a ∈ Λ, 0 < r a) (hr : ∀ a ∈ Λ, r a ≤ c) (hS : S.Finite) (hSΛ : S ⊆ Λ)
    (hz : z ∈ champagne Λ r) :
    (harmonicMeasure (champagne Λ r) z).real (sphere (0 : ℂ) 1) ≤
      (harmonicMeasure (champagne S r) z).real (sphere (0 : ℂ) 1) := sorry

/-- The union bound `1 - ω(z, ∂𝔻, Ω) ≤ ∑ log (1 / ρ(a, z)) / log (1 / r_a)` of p. 908. -/
theorem one_sub_harmonicMeasure_champagne_le (hΛ : IsSeparatedSeq Λ) (hc : c < 1)
    (hr0 : ∀ a ∈ Λ, 0 < r a) (hr : ∀ a ∈ Λ, r a ≤ c) (hz : z ∈ champagne Λ r) :
    ENNReal.ofReal (1 - (harmonicMeasure (champagne Λ r) z).real (sphere (0 : ℂ) 1)) ≤
      ∑' a : Λ, ENNReal.ofReal (green a z / Real.log (1 / r a)) := sorry

/-- **Conformal invariance** (used on p. 916 and later): the centre of `Ω(Λ; z, r)` can be moved
to `0`. -/
theorem harmonicMeasure_localChampagne_mob (hΛ : IsSeparatedSeq Λ) (hz : z ∈ 𝔻) {t : ℝ}
    (ht : 1 / 2 ≤ t) (ht1 : t < 1) :
    (harmonicMeasure (localChampagne Λ z t) z).real (sphere (0 : ℂ) 1) =
      (harmonicMeasure (localChampagne (mob z '' Λ) 0 t) 0).real (sphere (0 : ℂ) 1) := sorry

/-- **Formula (2.3)** (p. 908): `ω(0, ∂D(a, s), 𝔻 \ D(a, s)) = log |a| / log s`. -/
theorem harmonicMeasure_single_bubble (ha : a ∈ 𝔻) {s : ℝ} (hs : 0 < s) (hsa : s < ‖a‖) :
    (harmonicMeasure (𝔻 \ pdisk a s) 0).real (frontier (pdisk a s)) =
      Real.log ‖a‖ / Real.log s := sorry

end HMD
