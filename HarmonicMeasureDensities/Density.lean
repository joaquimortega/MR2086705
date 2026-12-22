/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicMeasureDensities.Sums

/-!
# Uniform densities and sums of Green functions

The densities are used through two inequalities that are invariant under Möbius maps
(`HMD.UpperSum`, `HMD.LowerSum`). They give two-sided estimates of `∑ log (1 / ρ(a, z))` over the
points of an annulus, with constants that depend only on the parameters.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory Metric InnerProductSpace
open scoped ENNReal Topology ComplexConjugate

namespace HMD

variable {Λ : Set ℂ} {α β δ C₀ : ℝ}

/-- `∑_{ρ(a, z) < R} (1 - ρ(a, z)) ≤ β log (1 / (1 - R)) + C` for all `z ∈ 𝔻` and `R < 1`. -/
def UpperSum (Λ : Set ℂ) (β C : ℝ) : Prop :=
  ∀ z ∈ 𝔻, ∀ R ∈ Ico (0 : ℝ) 1, ∀ F : Finset ℂ, (∀ a ∈ F, a ∈ Λ ∧ rho a z < R) →
    ∑ a ∈ F, (1 - rho a z) ≤ β * Real.log (1 / (1 - R)) + C

/-- `∑_{ρ(a, z) < R} (1 - ρ(a, z)) ≥ α log (1 / (1 - R)) - C` for all `z ∈ 𝔻` and `R < 1`. -/
def LowerSum (Λ : Set ℂ) (α C : ℝ) : Prop :=
  ∀ z ∈ 𝔻, ∀ R ∈ Ico (0 : ℝ) 1, ∃ F : Finset ℂ, (∀ a ∈ F, a ∈ Λ ∧ rho a z < R) ∧
    α * Real.log (1 / (1 - R)) - C ≤ ∑ a ∈ F, (1 - rho a z)

/-- `Λ ⊆ 𝔻` with mutual pseudohyperbolic distances at least `δ`. -/
structure SepBy (δ : ℝ) (Λ : Set ℂ) : Prop where
  /-- The points lie in the disk. -/
  subset : Λ ⊆ 𝔻
  /-- The points are `δ`-separated. -/
  separated : ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ ≤ rho a b

theorem SepBy.isSeparatedSeq (hδ : 0 < δ) (h : SepBy δ Λ) : IsSeparatedSeq Λ := sorry

theorem IsSeparatedSeq.exists_sepBy (h : IsSeparatedSeq Λ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ SepBy δ Λ := sorry

/-! ## Invariance under Möbius maps -/

theorem SepBy.mob (h : SepBy δ Λ) {b : ℂ} (hb : b ∈ 𝔻) : SepBy δ (mob b '' Λ) := sorry

theorem UpperSum.mob (h : UpperSum Λ β C₀) (hΛ : Λ ⊆ 𝔻) {b : ℂ} (hb : b ∈ 𝔻) :
    UpperSum (mob b '' Λ) β C₀ := sorry

theorem LowerSum.mob (h : LowerSum Λ α C₀) (hΛ : Λ ⊆ 𝔻) {b : ℂ} (hb : b ∈ 𝔻) :
    LowerSum (mob b '' Λ) α C₀ := sorry

/-! ## From the densities to the sums -/

theorem exists_upperSum (hΛ : IsSeparatedSeq Λ)
    (h : upperDensity Λ < ENNReal.ofReal β) : ∃ C : ℝ, 0 ≤ C ∧ UpperSum Λ β C := sorry

theorem exists_lowerSum (hΛ : IsSeparatedSeq Λ)
    (h : ENNReal.ofReal α < lowerDensity Λ) : ∃ C : ℝ, 0 ≤ C ∧ LowerSum Λ α C := sorry

/-- `D⁻(Λ) ≤ D⁺(Λ)` (p. 910). -/
theorem lowerDensity_le_upperDensity (Λ : Set ℂ) : lowerDensity Λ ≤ upperDensity Λ := sorry

/-- `D⁺(Λ) < ∞` for separated `Λ` (p. 910). -/
theorem upperDensity_lt_top (hΛ : IsSeparatedSeq Λ) : upperDensity Λ < ∞ := sorry

/-- `D⁻(Λ) > 0` if and only if the separated sequence `Λ` is uniformly dense (p. 910). -/
theorem lowerDensity_pos_iff (hΛ : IsSeparatedSeq Λ) :
    0 < lowerDensity Λ ↔ IsUniformlyDense Λ := sorry

/-! ## Sums of Green functions over annuli -/

/-- Upper estimate: for all `z ∈ 𝔻` the points `|a| ≤ s` with `ρ(a, z) ≥ δ₀` satisfy
`∑ G_a(z) ≤ β log⁺ ((1 - |z|) / (1 - s)) + C`. -/
theorem exists_sum_green_le {δ₀ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hδ₀ : 0 < δ₀) (hβ : 0 ≤ β)
    (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Λ : Set ℂ, SepBy δ Λ → UpperSum Λ β C₀ → ∀ s ∈ Ico (0 : ℝ) 1, ∀ z ∈ 𝔻,
      ∀ F : Finset ℂ, (∀ a ∈ F, a ∈ Λ ∧ ‖a‖ ≤ s ∧ δ₀ ≤ rho a z) →
      ∑ a ∈ F, green a z ≤ β * max 0 (Real.log ((1 - ‖z‖) / (1 - s))) + C := sorry

/-- Upper estimate for an annulus: `∑_{s' < |a| ≤ s} G_a(z) ≤ β log ((1 - s') / (1 - s)) + C` for
all `z ∈ 𝔻`, if the points with `ρ(a, z) < δ₀` are left out. -/
theorem exists_sum_green_annulus_le {δ₀ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hδ₀ : 0 < δ₀)
    (hδ₀' : δ₀ ≤ 1 / 3) (hβ : 0 ≤ β) (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Λ : Set ℂ, SepBy δ Λ → UpperSum Λ β C₀ → ∀ s' s : ℝ, 0 ≤ s' → s' ≤ s →
      s < 1 → ∀ z ∈ 𝔻, ∀ F : Finset ℂ,
      (∀ a ∈ F, a ∈ Λ ∧ s' < ‖a‖ ∧ ‖a‖ ≤ s ∧ δ₀ ≤ rho a z) →
      ∑ a ∈ F, green a z ≤ β * Real.log ((1 - s') / (1 - s)) + C := sorry

/-- Lower estimate for an annulus: `∑_{s' < |a| ≤ s} G_a(z) ≥ α log ((1 - s') / (1 - s)) - C` for
`|z| ≤ s'`. -/
theorem exists_le_sum_green_annulus (hδ : 0 < δ) (hδ1 : δ < 1) (hα : 0 ≤ α) (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Λ : Set ℂ, SepBy δ Λ → LowerSum Λ α C₀ → ∀ s' s : ℝ, 0 ≤ s' → s' ≤ s →
      s < 1 → ∀ F : Finset ℂ, (∀ a, a ∈ F ↔ a ∈ Λ ∧ s' < ‖a‖ ∧ ‖a‖ ≤ s) → ∀ z : ℂ, ‖z‖ ≤ s' →
      α * Real.log ((1 - s') / (1 - s)) - C ≤ ∑ a ∈ F, green a z := sorry

/-! ## Good centres -/

/-- If `D⁻(Λ) < α`, there are `r → 1` and centres `z` with
`∑_{1/2 < ρ(a, z) < r} G_a(z) ≤ α log (1 / (1 - r)) + C`. -/
theorem exists_center_le (hΛ : IsSeparatedSeq Λ)
    (h : lowerDensity Λ < ENNReal.ofReal α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ᶠ r in 𝓝[<] (1 : ℝ), ∃ z ∈ 𝔻, ∀ F : Finset ℂ,
      (∀ a ∈ F, a ∈ Λ ∧ 1 / 2 < rho a z ∧ rho a z < r) →
      ∑ a ∈ F, green a z ≤ α * Real.log (1 / (1 - r)) + C := sorry

/-- If `D⁺(Λ) > β`, there are `r → 1` and centres `b` **in `Λ`** with
`∑_{1/2 < ρ(a, b) < r} G_a(b) ≥ β log (1 / (1 - r)) - C`. (The paper uses this on p. 921 without
comment.) -/
theorem exists_le_center (hΛ : IsSeparatedSeq Λ)
    (h : ENNReal.ofReal β < upperDensity Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ᶠ r in 𝓝[<] (1 : ℝ), ∃ b ∈ Λ, ∃ F : Finset ℂ,
      (∀ a ∈ F, a ∈ Λ ∧ 1 / 2 < rho a b ∧ rho a b < r) ∧
      β * Real.log (1 / (1 - r)) - C ≤ ∑ a ∈ F, green a b := sorry

end HMD
