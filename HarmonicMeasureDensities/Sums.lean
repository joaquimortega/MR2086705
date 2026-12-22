/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicMeasureDensities.Disc

/-!
# Sums over separated sequences

Sums over `δ`-separated finite sets are compared with integrals with respect to the invariant
measure `dm(w) / (1 - |w|²)²`. All constants depend only on `δ`.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory Metric InnerProductSpace
open scoped ENNReal Topology ComplexConjugate

namespace HMD

/-- A finite subset of the disk with mutual pseudohyperbolic distances at least `δ`. -/
structure SepFinset (δ : ℝ) (F : Finset ℂ) : Prop where
  /-- The points lie in the disk. -/
  subset : ∀ a ∈ F, a ∈ 𝔻
  /-- The points are `δ`-separated. -/
  separated : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → δ ≤ rho a b

theorem SepFinset.mono {δ : ℝ} {F F' : Finset ℂ} (h : SepFinset δ F) (hF : F' ⊆ F) :
    SepFinset δ F' := sorry

/-- `Λ ⊆ 𝔻` with mutual pseudohyperbolic distances at least `δ`. -/
structure SepBy (δ : ℝ) (Λ : Set ℂ) : Prop where
  /-- The points lie in the disk. -/
  subset : Λ ⊆ 𝔻
  /-- The points are `δ`-separated. -/
  separated : ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ ≤ rho a b

theorem SepBy.isSeparatedSeq {δ : ℝ} {Λ : Set ℂ} (hδ : 0 < δ) (h : SepBy δ Λ) :
    IsSeparatedSeq Λ := sorry

theorem IsSeparatedSeq.exists_sepBy {Λ : Set ℂ} (h : IsSeparatedSeq Λ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ SepBy δ Λ := sorry

/-- Comparison of a sum over separated points with an integral. -/
theorem exists_sum_le_lintegral {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : Finset ℂ, SepFinset δ F → ∀ s ∈ Ico (0 : ℝ) 1,
      (∀ a ∈ F, ‖a‖ ≤ s) → ∀ f : ℂ → ℝ≥0∞, Measurable f → ∀ A : ℝ≥0∞,
      (∀ a ∈ F, ∀ w ∈ 𝔻, rho a w < δ / 2 → f a ≤ A * f w) →
      ∑ a ∈ F, f a ≤ ENNReal.ofReal C * A *
        ∫⁻ w in ball (0 : ℂ) (1 - (1 - s) / 4), f w * ENNReal.ofReal (1 / (1 - ‖w‖ ^ 2) ^ 2) :=
  sorry

/-- The angular integral: `∫ |1 - x e^{iθ}|^{-3/2} dθ ≲ (1 - x)^{-1/2}`. -/
theorem exists_integral_rpow_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Ico (0 : ℝ) 1,
      ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (‖1 - (x : ℂ) * exp (θ * I)‖ ^ (-(3 / 2) : ℝ)) ≤
      ENNReal.ofReal (C * (1 - x) ^ (-(1 / 2) : ℝ)) := sorry

/-- The main estimate: for `|a| ≤ s`,
`∑ (1 - ρ(a, z)²)^{3/4} ≲ ((1 - |z|) / (1 - s))^{1/4}`, for every `z ∈ 𝔻`. -/
theorem exists_sum_rpow_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : Finset ℂ, SepFinset δ F → ∀ s ∈ Ico (0 : ℝ) 1,
      (∀ a ∈ F, ‖a‖ ≤ s) → ∀ z ∈ 𝔻,
      ∑ a ∈ F, (1 - rho a z ^ 2) ^ (3 / 4 : ℝ) ≤ C * ((1 - ‖z‖) / (1 - s)) ^ (1 / 4 : ℝ) := sorry

/-- `∑ (1 - ρ(a, z)²)² ≲ 1`, for every `z ∈ 𝔻`. -/
theorem exists_sum_sq_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : Finset ℂ, SepFinset δ F → ∀ z ∈ 𝔻,
      ∑ a ∈ F, (1 - rho a z ^ 2) ^ 2 ≤ C := sorry

/-- `∑_{|a| ≤ s} (1 - |a|) ≲ 1 + log (1 / (1 - s))`. -/
theorem exists_sum_one_sub_norm_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : Finset ℂ, SepFinset δ F → ∀ s ∈ Ico (0 : ℝ) 1,
      (∀ a ∈ F, ‖a‖ ≤ s) → ∑ a ∈ F, (1 - ‖a‖) ≤ C * (1 + Real.log (1 / (1 - s))) := sorry

/-- A `δ`-separated set has at most `C / (1 - s)` points in the disk `|a| ≤ s`. -/
theorem exists_card_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : Finset ℂ, SepFinset δ F → ∀ s ∈ Ico (0 : ℝ) 1,
      (∀ a ∈ F, ‖a‖ ≤ s) → (F.card : ℝ) ≤ C / (1 - s) := sorry

/-- The tail estimate: the points `a` with `|a| ≤ s` and `ρ(a, z) ≥ R` contribute a bounded amount
to `∑ (1 - ρ(a, z)²)` as soon as `1 - R ≤ (1 - s) / (1 - |z|)`. -/
theorem exists_sum_tail_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : Finset ℂ, SepFinset δ F → ∀ s ∈ Ico (0 : ℝ) 1,
      (∀ a ∈ F, ‖a‖ ≤ s) → ∀ z ∈ 𝔻, ∀ R ∈ Icc (0 : ℝ) 1, 1 - R ≤ (1 - s) / (1 - ‖z‖) →
      (∀ a ∈ F, R ≤ rho a z) → ∑ a ∈ F, (1 - rho a z ^ 2) ≤ C := sorry

/-- **Lemma 5.1** (p. 915). Let `B` be the finite Blaschke product with zeros `a ∈ Λ`, `|a| < r`.
Then `|B(z)| ≥ C` if `|z| > r` and `ρ(z, Λ) > ε`, with `C > 0` depending only on `Λ` and `ε`. -/
theorem lemma5_1 {Λ : Set ℂ} (hΛ : IsSeparatedSeq Λ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → r < 1 → ∀ z ∈ 𝔻, r < ‖z‖ → (∀ a ∈ Λ, ε < rho z a) →
      C ≤ ‖∏ᶠ a ∈ {a | a ∈ Λ ∧ ‖a‖ < r}, (z - a) / (1 - conj a * z)‖ := sorry

end HMD
