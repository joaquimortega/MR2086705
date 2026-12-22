/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicMeasureDensities.Defs
public import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.LogNorm

/-!
# The pseudohyperbolic distance, Möbius maps and the Green function of the disk

`HMD.mob a` is the involutive automorphism of the disk that exchanges `a` and `0`, and
`HMD.green a z = log (1 / ρ(a, z))` is the Green function of the disk with pole `a`.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory Metric InnerProductSpace
open scoped ENNReal Topology ComplexConjugate

namespace HMD

variable {a b z w : ℂ} {r s t : ℝ}

/-! ## The pseudohyperbolic distance -/

theorem rho_comm (z w : ℂ) : rho z w = rho w z := sorry

theorem rho_nonneg (z w : ℂ) : 0 ≤ rho z w := sorry

@[simp]
theorem rho_self (z : ℂ) : rho z z = 0 := sorry

@[simp]
theorem rho_zero_left (w : ℂ) : rho 0 w = ‖w‖ := sorry

@[simp]
theorem rho_zero_right (z : ℂ) : rho z 0 = ‖z‖ := sorry

theorem rho_lt_one (hz : z ∈ 𝔻) (hw : w ∈ 𝔻) : rho z w < 1 := sorry

/-- `ρ(a, z) = 1` for `z` on the unit circle. -/
theorem rho_eq_one_of_mem_sphere (ha : a ∈ 𝔻) (hz : z ∈ sphere (0 : ℂ) 1) : rho a z = 1 := sorry

theorem rho_le_one (ha : a ∈ 𝔻) (hz : z ∈ closedBall (0 : ℂ) 1) : rho a z ≤ 1 := sorry

theorem rho_eq_zero_iff (ha : a ∈ 𝔻) (hz : z ∈ closedBall (0 : ℂ) 1) :
    rho a z = 0 ↔ a = z := sorry

theorem rho_pos (ha : a ∈ 𝔻) (hz : z ∈ closedBall (0 : ℂ) 1) (h : a ≠ z) : 0 < rho a z := sorry

theorem one_sub_rho_sq (hz : z ∈ 𝔻) (hw : w ∈ 𝔻) :
    1 - rho z w ^ 2 = (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖1 - w * conj z‖ ^ 2 := sorry

theorem continuousOn_rho (ha : a ∈ 𝔻) : ContinuousOn (rho a) (closedBall (0 : ℂ) 1) := sorry

/-! ## Möbius maps -/

/-- The automorphism `z ↦ (a - z) / (1 - ā z)` of the disk. It is an involution and exchanges `a`
and `0`. -/
def mob (a z : ℂ) : ℂ :=
  (a - z) / (1 - conj a * z)

@[simp]
theorem mob_self (a : ℂ) : mob a a = 0 := sorry

@[simp]
theorem mob_zero (a : ℂ) : mob a 0 = a := sorry

theorem norm_mob (a z : ℂ) : ‖mob a z‖ = rho a z := sorry

theorem mob_mem (ha : a ∈ 𝔻) (hz : z ∈ 𝔻) : mob a z ∈ 𝔻 := sorry

theorem mob_mob (ha : a ∈ 𝔻) (hz : z ∈ closedBall (0 : ℂ) 1) : mob a (mob a z) = z := sorry

theorem rho_mob_mob (ha : a ∈ 𝔻) (hz : z ∈ 𝔻) (hw : w ∈ 𝔻) :
    rho (mob a z) (mob a w) = rho z w := sorry

theorem analyticAt_mob (ha : a ∈ 𝔻) (hz : z ∈ closedBall (0 : ℂ) 1) :
    AnalyticAt ℂ (mob a) z := sorry

/-- The strong triangle inequality for the pseudohyperbolic distance. -/
theorem rho_triangle (hz : z ∈ 𝔻) (hw : w ∈ 𝔻) (ha : a ∈ 𝔻) :
    rho z w ≤ (rho z a + rho a w) / (1 + rho z a * rho a w) := sorry

theorem rho_le_add (hz : z ∈ 𝔻) (hw : w ∈ 𝔻) (ha : a ∈ 𝔻) :
    rho z w ≤ rho z a + rho a w := sorry

/-- Points at pseudohyperbolic distance `ρ` have comparable distances to the circle. -/
theorem one_sub_norm_ge (hz : z ∈ 𝔻) (hw : w ∈ 𝔻) :
    (1 - ‖z‖) * ((1 - rho z w) / (1 + rho z w)) ≤ 1 - ‖w‖ := sorry

/-- If the distances of `z` and `w` to the circle differ by a factor `2`, then `ρ(z, w) ≥ 1/3`. -/
theorem one_third_le_rho (hz : z ∈ 𝔻) (hw : w ∈ 𝔻) (h : 2 * (1 - ‖z‖) ≤ 1 - ‖w‖) :
    1 / 3 ≤ rho z w := sorry

/-! ## Pseudohyperbolic disks are Euclidean disks -/

theorem pdisk_eq_closedBall (ha : a ∈ 𝔻) (hr : 0 ≤ r) (hr1 : r < 1) :
    pdisk a r = closedBall (((1 - r ^ 2) / (1 - r ^ 2 * ‖a‖ ^ 2) : ℝ) * a)
      (r * (1 - ‖a‖ ^ 2) / (1 - r ^ 2 * ‖a‖ ^ 2)) := sorry

theorem isClosed_pdisk (ha : a ∈ 𝔻) (hr1 : r < 1) : IsClosed (pdisk a r) := sorry

/-! ## The Green function -/

/-- The Green function `G_a(z) = log (1 / ρ(a, z))` of the disk. -/
def green (a z : ℂ) : ℝ :=
  -Real.log (rho a z)

theorem green_comm (a z : ℂ) : green a z = green z a := sorry

theorem green_nonneg (ha : a ∈ 𝔻) (hz : z ∈ closedBall (0 : ℂ) 1) : 0 ≤ green a z := sorry

theorem green_eq_zero_of_mem_sphere (ha : a ∈ 𝔻) (hz : z ∈ sphere (0 : ℂ) 1) :
    green a z = 0 := sorry

theorem green_mob_mob (ha : a ∈ 𝔻) (hz : z ∈ 𝔻) (hw : w ∈ 𝔻) :
    green (mob a z) (mob a w) = green z w := sorry

theorem harmonicOnNhd_green (ha : a ∈ 𝔻) : HarmonicOnNhd (green a) (𝔻 \ {a}) := sorry

theorem continuousOn_green (ha : a ∈ 𝔻) :
    ContinuousOn (green a) (closedBall (0 : ℂ) 1 \ {a}) := sorry

theorem one_sub_rho_le_green (ha : a ∈ 𝔻) (hz : z ∈ 𝔻) (h : a ≠ z) :
    1 - rho a z ≤ green a z := sorry

/-- `log (1/ρ) ≤ (1 - ρ) + (1 - ρ)² / ρ`. -/
theorem green_le (ha : a ∈ 𝔻) (hz : z ∈ 𝔻) (h : a ≠ z) :
    green a z ≤ (1 - rho a z) + (1 - rho a z) ^ 2 / rho a z := sorry

/-- `log (1/ρ) ≤ (1 - ρ²) / δ` if `ρ ≥ δ`. -/
theorem green_le_of_le_rho (ha : a ∈ 𝔻) (hz : z ∈ 𝔻) (hs : 0 < s) (h : s ≤ rho a z) :
    green a z ≤ (1 - rho a z ^ 2) / s := sorry

/-! ## Separated sequences -/

theorem IsSeparatedSeq.finite_inter_closedBall {Λ : Set ℂ} (hΛ : IsSeparatedSeq Λ) (hs : s < 1) :
    (Λ ∩ closedBall 0 s).Finite := sorry

theorem IsSeparatedSeq.countable {Λ : Set ℂ} (hΛ : IsSeparatedSeq Λ) : Λ.Countable := sorry

theorem IsSeparatedSeq.finite_setOf_rho_lt {Λ : Set ℂ} (hΛ : IsSeparatedSeq Λ) (hz : z ∈ 𝔻)
    (hr : r < 1) : {a | a ∈ Λ ∧ rho a z < r}.Finite := sorry

end HMD
