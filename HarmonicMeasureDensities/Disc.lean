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

## Implementation notes

* `ρ z w` is `TauCeti.pseudoHyperbolicExpr w z`; basic facts are taken from Tau Ceti.
* `rho_triangle` is reduced, by Möbius invariance, to the case where the middle point is `0`.
* Finiteness of separated sets in compact subdisks uses total boundedness.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory Metric InnerProductSpace
open scoped ENNReal Topology ComplexConjugate

namespace HMD

variable {a b z w : ℂ} {r s t : ℝ}

/-! ## The pseudohyperbolic distance -/

/-- `ρ` is the pseudohyperbolic expression of Tau Ceti. -/
private theorem rho_eq_expr (z w : ℂ) : rho z w = TauCeti.pseudoHyperbolicExpr w z := by
  rw [rho, TauCeti.pseudoHyperbolicExpr_def, norm_div, norm_div, norm_sub_rev,
    mul_comm (conj z)]

private theorem den_ne_zero (ha : a ∈ 𝔻) (hz : z ∈ closedBall (0 : ℂ) 1) :
    1 - conj a * z ≠ 0 :=
  TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
    (mem_closedBall_zero_iff.1 hz) (mem_ball_zero_iff.1 ha)

theorem rho_comm (z w : ℂ) : rho z w = rho w z := by
  rw [rho_eq_expr, rho_eq_expr, TauCeti.pseudoHyperbolicExpr_comm]

theorem rho_nonneg (z w : ℂ) : 0 ≤ rho z w := by
  exact norm_nonneg _

@[simp]
theorem rho_self (z : ℂ) : rho z z = 0 := by
  simp [rho]

@[simp]
theorem rho_zero_left (w : ℂ) : rho 0 w = ‖w‖ := by
  simp [rho]

@[simp]
theorem rho_zero_right (z : ℂ) : rho z 0 = ‖z‖ := by
  simp [rho]

theorem rho_lt_one (hz : z ∈ 𝔻) (hw : w ∈ 𝔻) : rho z w < 1 := by
  rw [rho_eq_expr]
  exact TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hw hz

/-- `ρ(a, z) = 1` for `z` on the unit circle. -/
theorem rho_eq_one_of_mem_sphere (ha : a ∈ 𝔻) (hz : z ∈ sphere (0 : ℂ) 1) : rho a z = 1 := by
  have h1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
  have hzz : z * conj z = 1 := by rw [Complex.mul_conj', h1]; norm_num
  have hden : 1 - z * conj a = z * conj (z - a) := by rw [map_sub, mul_sub, hzz]
  have h0 : ‖a - z‖ ≠ 0 := by
    rw [norm_ne_zero_iff, sub_ne_zero]
    rintro rfl
    exact (mem_ball_zero_iff.1 ha).ne h1
  rw [rho, norm_div, hden, norm_mul, h1, one_mul, norm_conj, norm_sub_rev z, div_self h0]

theorem rho_le_one (ha : a ∈ 𝔻) (hz : z ∈ closedBall (0 : ℂ) 1) : rho a z ≤ 1 := by
  rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
  · exact (rho_lt_one ha (mem_ball_zero_iff.2 h)).le
  · exact (rho_eq_one_of_mem_sphere ha (mem_sphere_zero_iff_norm.2 h)).le

theorem rho_eq_zero_iff (ha : a ∈ 𝔻) (hz : z ∈ closedBall (0 : ℂ) 1) :
    rho a z = 0 ↔ a = z := by
  rw [rho_eq_expr, TauCeti.pseudoHyperbolicExpr_eq_zero_iff_of_norm_le_one_of_norm_lt_one
    (mem_closedBall_zero_iff.1 hz) (mem_ball_zero_iff.1 ha), eq_comm]

theorem rho_pos (ha : a ∈ 𝔻) (hz : z ∈ closedBall (0 : ℂ) 1) (h : a ≠ z) : 0 < rho a z := by
  exact (rho_nonneg a z).lt_of_ne' (mt (rho_eq_zero_iff ha hz).1 h)

theorem one_sub_rho_sq (hz : z ∈ 𝔻) (hw : w ∈ 𝔻) :
    1 - rho z w ^ 2 = (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖1 - w * conj z‖ ^ 2 := by
  have hd : 1 - conj z * w ≠ 0 := den_ne_zero hz (ball_subset_closedBall hw)
  rw [rho_eq_expr, TauCeti.one_sub_pseudoHyperbolicExpr_sq_of_den_ne_zero hd,
    mul_comm (conj z), mul_comm (1 - ‖w‖ ^ 2)]

theorem continuousOn_rho (ha : a ∈ 𝔻) : ContinuousOn (rho a) (closedBall (0 : ℂ) 1) := by
  unfold rho
  refine (ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz ↦ ?_).norm
  rw [mul_comm]
  exact den_ne_zero ha hz

/-! ## Möbius maps -/

/-- The automorphism `z ↦ (a - z) / (1 - ā z)` of the disk. It is an involution and exchanges `a`
and `0`. -/
def mob (a z : ℂ) : ℂ :=
  (a - z) / (1 - conj a * z)

@[simp]
theorem mob_self (a : ℂ) : mob a a = 0 := by
  simp [mob]

@[simp]
theorem mob_zero (a : ℂ) : mob a 0 = a := by
  simp [mob]

theorem norm_mob (a z : ℂ) : ‖mob a z‖ = rho a z := by
  rw [mob, rho, mul_comm]

theorem mob_mem (ha : a ∈ 𝔻) (hz : z ∈ 𝔻) : mob a z ∈ 𝔻 := by
  rw [mem_ball_zero_iff, norm_mob]
  exact rho_lt_one ha hz

theorem mob_mob (ha : a ∈ 𝔻) (hz : z ∈ closedBall (0 : ℂ) 1) : mob a (mob a z) = z := by
  have h1 := den_ne_zero ha hz
  have h2 : 1 - conj a * a ≠ 0 := den_ne_zero ha (ball_subset_closedBall ha)
  have e1 : 1 - conj a * mob a z = (1 - conj a * a) / (1 - conj a * z) := by
    rw [mob, eq_div_iff h1, sub_mul, mul_assoc, div_mul_cancel₀ _ h1]
    ring
  have e2 : a - mob a z = z * (1 - conj a * a) / (1 - conj a * z) := by
    rw [mob, eq_div_iff h1, sub_mul, div_mul_cancel₀ _ h1]
    ring
  change (a - mob a z) / (1 - conj a * mob a z) = z
  rw [e1, e2, div_div_div_cancel_right₀ h1, mul_div_cancel_right₀ _ h2]

theorem rho_mob_mob (ha : a ∈ 𝔻) (hz : z ∈ 𝔻) (hw : w ∈ 𝔻) :
    rho (mob a z) (mob a w) = rho z w := by
  have h1 := den_ne_zero ha (ball_subset_closedBall hz)
  have h2 := den_ne_zero ha (ball_subset_closedBall hw)
  have h3 : 1 - a * conj z ≠ 0 := by
    simpa using (map_ne_zero (starRingEnd ℂ)).2 h1
  have hk : 1 - conj a * a ≠ 0 := den_ne_zero ha (ball_subset_closedBall ha)
  have e1 : mob a z - mob a w
      = (1 - conj a * a) * (w - z) / ((1 - conj a * z) * (1 - conj a * w)) := by
    rw [mob, mob, div_sub_div _ _ h1 h2]
    ring
  have e2 : 1 - mob a w * conj (mob a z)
      = (1 - conj a * a) * (1 - w * conj z) / ((1 - conj a * w) * (1 - a * conj z)) := by
    have hc : conj (mob a z) = (conj a - conj z) / (1 - a * conj z) := by simp [mob]
    rw [hc, mob, div_mul_div_comm, one_sub_div (mul_ne_zero h2 h3)]
    ring
  have hn : ‖1 - a * conj z‖ = ‖1 - conj a * z‖ := by
    rw [← norm_conj]
    simp
  rw [rho, rho, e1, e2]
  simp only [norm_div, norm_mul, hn, norm_sub_rev w z]
  have n1 := norm_ne_zero_iff.2 h1
  have n2 := norm_ne_zero_iff.2 h2
  have nk := norm_ne_zero_iff.2 hk
  field_simp

theorem analyticAt_mob (ha : a ∈ 𝔻) (hz : z ∈ closedBall (0 : ℂ) 1) :
    AnalyticAt ℂ (mob a) z := by
  exact (analyticAt_const.sub analyticAt_id).div
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) (den_ne_zero ha hz)

/-- The strong triangle inequality with the middle point at the origin. -/
private theorem rho_le_norm_add (hz : z ∈ 𝔻) (hw : w ∈ 𝔻) :
    rho z w ≤ (‖z‖ + ‖w‖) / (1 + ‖z‖ * ‖w‖) := by
  have hz1 := mem_ball_zero_iff.1 hz
  have hw1 := mem_ball_zero_iff.1 hw
  have hden : 0 < ‖1 - w * conj z‖ := by
    rw [mul_comm]
    exact norm_pos_iff.2 (den_ne_zero hz (ball_subset_closedBall hw))
  have hle : ‖1 - w * conj z‖ ≤ 1 + ‖z‖ * ‖w‖ := by
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_one, norm_mul, norm_conj, mul_comm]
  have hP : 0 ≤ (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) :=
    mul_nonneg (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz1).le
      (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hw1).le
  have h := one_sub_rho_sq hz hw
  have h' : (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) / (1 + ‖z‖ * ‖w‖) ^ 2 ≤ 1 - rho z w ^ 2 := by
    rw [h]
    exact div_le_div_of_nonneg_left hP (pow_pos hden 2) (pow_le_pow_left₀ hden.le hle 2)
  have hD : 0 < 1 + ‖z‖ * ‖w‖ := by positivity
  have e : (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) / (1 + ‖z‖ * ‖w‖) ^ 2
      = 1 - ((‖z‖ + ‖w‖) / (1 + ‖z‖ * ‖w‖)) ^ 2 := by
    field_simp
    ring
  rw [e] at h'
  exact (sq_le_sq₀ (rho_nonneg z w) (by positivity)).1 (by linarith)

/-- The strong triangle inequality for the pseudohyperbolic distance. -/
theorem rho_triangle (hz : z ∈ 𝔻) (hw : w ∈ 𝔻) (ha : a ∈ 𝔻) :
    rho z w ≤ (rho z a + rho a w) / (1 + rho z a * rho a w) := by
  have h := rho_le_norm_add (mob_mem ha hz) (mob_mem ha hw)
  rwa [rho_mob_mob ha hz hw, norm_mob, norm_mob, rho_comm a z] at h

theorem rho_le_add (hz : z ∈ 𝔻) (hw : w ∈ 𝔻) (ha : a ∈ 𝔻) :
    rho z w ≤ rho z a + rho a w := by
  refine (rho_triangle hz hw ha).trans (div_le_self ?_ ?_)
  · exact add_nonneg (rho_nonneg _ _) (rho_nonneg _ _)
  · exact le_add_of_nonneg_right (mul_nonneg (rho_nonneg _ _) (rho_nonneg _ _))

/-- Points at pseudohyperbolic distance `ρ` have comparable distances to the circle. -/
theorem one_sub_norm_ge (hz : z ∈ 𝔻) (hw : w ∈ 𝔻) :
    (1 - ‖z‖) * ((1 - rho z w) / (1 + rho z w)) ≤ 1 - ‖w‖ := by
  have h := rho_triangle hw (mem_ball_self one_pos) hz
  rw [rho_zero_right, rho_zero_right, rho_comm w z] at h
  have hz1 := mem_ball_zero_iff.1 hz
  have h0 := rho_nonneg z w
  have h1 := rho_lt_one hz hw
  have hD : 0 < 1 + rho z w * ‖z‖ := by positivity
  rw [le_div_iff₀ hD] at h
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  have h2 : (1 - ‖z‖) * (1 - rho z w) ≤ (1 - ‖w‖) * (1 + rho z w * ‖z‖) := by
    linear_combination h
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · exact add_le_add_right (mul_le_of_le_one_right h0 hz1.le) 1
  · exact sub_nonneg.2 (mem_ball_zero_iff.1 hw).le

/-- If the distances of `z` and `w` to the circle differ by a factor `2`, then `ρ(z, w) ≥ 1/3`. -/
theorem one_third_le_rho (hz : z ∈ 𝔻) (hw : w ∈ 𝔻) (h : 2 * (1 - ‖z‖) ≤ 1 - ‖w‖) :
    1 / 3 ≤ rho z w := by
  have h1 := one_sub_norm_ge hw hz
  rw [rho_comm w z, mul_div_assoc', div_le_iff₀ (by linarith [rho_nonneg z w])] at h1
  have hw1 : 0 < 1 - ‖w‖ := sub_pos.2 (mem_ball_zero_iff.1 hw)
  have h2 : (1 - ‖w‖) * (2 * (1 - rho z w)) ≤ (1 - ‖w‖) * (1 + rho z w) := by
    nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ 1 + rho z w by
      linarith [rho_nonneg z w])]
  linarith [le_of_mul_le_mul_left h2 hw1]

/-! ## Pseudohyperbolic disks are Euclidean disks -/

theorem pdisk_eq_closedBall (ha : a ∈ 𝔻) (hr : 0 ≤ r) (hr1 : r < 1) :
    pdisk a r = closedBall (((1 - r ^ 2) / (1 - r ^ 2 * ‖a‖ ^ 2) : ℝ) * a)
      (r * (1 - ‖a‖ ^ 2) / (1 - r ^ 2 * ‖a‖ ^ 2)) := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.1 ha
  have ha0 := norm_nonneg a
  have hra : r * ‖a‖ < 1 := (mul_le_of_le_one_left ha0 hr1.le).trans_lt ha1
  have hra0 : 0 ≤ r * ‖a‖ := mul_nonneg hr ha0
  set k := 1 - r ^ 2 * ‖a‖ ^ 2 with hk
  have hk0 : 0 < k := by
    have : (r * ‖a‖) ^ 2 < 1 := pow_lt_one₀ hra0 hra two_ne_zero
    rw [hk, ← mul_pow]
    linarith
  have hr2 : 0 ≤ 1 - r ^ 2 := sub_nonneg.2 (pow_le_one₀ hr hr1.le)
  have ha2 : 0 ≤ 1 - ‖a‖ ^ 2 := (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha1).le
  set c : ℂ := (((1 - r ^ 2) / k : ℝ) : ℂ) * a with hc
  set R : ℝ := r * (1 - ‖a‖ ^ 2) / k with hR
  have hR0 : 0 ≤ R := div_nonneg (mul_nonneg hr ha2) hk0.le
  have hcR : ‖c‖ + R < 1 := by
    have e : ‖c‖ + R = (‖a‖ + r) / (1 + r * ‖a‖) := by
      have e1 : k = (1 - r * ‖a‖) * (1 + r * ‖a‖) := by rw [hk]; ring
      have h1 : 1 - r * ‖a‖ ≠ 0 := (sub_pos.2 hra).ne'
      have h2 : 1 + r * ‖a‖ ≠ 0 := by positivity
      rw [hc, hR, norm_mul, Complex.norm_of_nonneg (div_nonneg hr2 hk0.le), e1]
      field_simp
      ring
    rw [e, div_lt_one (by positivity)]
    nlinarith [mul_pos (sub_pos.2 ha1) (sub_pos.2 hr1)]
  have key : ∀ w : ℂ, ‖w - c‖ ≤ R ↔ ‖a - w‖ ≤ r * ‖1 - w * conj a‖ := by
    intro w
    have id1 : ‖(k : ℂ) * w - ((1 - r ^ 2 : ℝ) : ℂ) * a‖ ^ 2 - (r * (1 - ‖a‖ ^ 2)) ^ 2
        = k * (‖a - w‖ ^ 2 - (r * ‖1 - w * conj a‖) ^ 2) := by
      simp only [hk, mul_pow, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have e1 : (k : ℂ) * w - ((1 - r ^ 2 : ℝ) : ℂ) * a = (k : ℂ) * (w - c) := by
      have : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk0.ne'
      rw [hc, Complex.ofReal_div]
      field_simp
    have e2 : r * (1 - ‖a‖ ^ 2) = k * R := by
      rw [hR, mul_div_cancel₀ _ hk0.ne']
    rw [e1, e2, norm_mul, Complex.norm_of_nonneg hk0.le] at id1
    have id2 : k * (‖w - c‖ ^ 2 - R ^ 2) = ‖a - w‖ ^ 2 - (r * ‖1 - w * conj a‖) ^ 2 :=
      mul_left_cancel₀ hk0.ne' (by linear_combination id1)
    rw [← sq_le_sq₀ (norm_nonneg _) hR0,
      ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _)),
      ← sub_nonpos, ← sub_nonpos (b := (r * ‖1 - w * conj a‖) ^ 2), ← id2]
    exact ⟨fun h ↦ mul_nonpos_of_nonneg_of_nonpos hk0.le h,
      fun h ↦ nonpos_of_mul_nonpos_right h hk0⟩
  have iff : ∀ w ∈ 𝔻, rho a w ≤ r ↔ ‖w - c‖ ≤ R := by
    intro w hw
    have hd : 0 < ‖1 - w * conj a‖ := by
      rw [mul_comm]
      exact norm_pos_iff.2 (den_ne_zero ha (ball_subset_closedBall hw))
    rw [key, rho, norm_div, div_le_iff₀ hd]
  ext w
  rw [mem_closedBall, dist_eq_norm]
  refine ⟨fun h ↦ (iff w h.1).1 h.2, fun h ↦ ?_⟩
  have hw : w ∈ 𝔻 := by
    rw [mem_ball_zero_iff]
    linarith [norm_le_norm_add_norm_sub' w c]
  exact ⟨hw, (iff w hw).2 h⟩

theorem isClosed_pdisk (ha : a ∈ 𝔻) (hr1 : r < 1) : IsClosed (pdisk a r) := by
  rcases lt_or_ge r 0 with hr | hr
  · have : pdisk a r = ∅ :=
      eq_empty_of_forall_notMem fun w hw ↦ absurd (hw.2.trans_lt hr) (rho_nonneg a w).not_gt
    rw [this]
    exact isClosed_empty
  · rw [pdisk_eq_closedBall ha hr hr1]
    exact isClosed_closedBall

/-! ## The Green function -/

/-- The Green function `G_a(z) = log (1 / ρ(a, z))` of the disk. -/
def green (a z : ℂ) : ℝ :=
  -Real.log (rho a z)

theorem green_comm (a z : ℂ) : green a z = green z a := by
  rw [green, green, rho_comm]

theorem green_nonneg (ha : a ∈ 𝔻) (hz : z ∈ closedBall (0 : ℂ) 1) : 0 ≤ green a z := by
  exact neg_nonneg.2 (Real.log_nonpos (rho_nonneg a z) (rho_le_one ha hz))

theorem green_eq_zero_of_mem_sphere (ha : a ∈ 𝔻) (hz : z ∈ sphere (0 : ℂ) 1) :
    green a z = 0 := by
  rw [green, rho_eq_one_of_mem_sphere ha hz, Real.log_one, neg_zero]

theorem green_mob_mob (ha : a ∈ 𝔻) (hz : z ∈ 𝔻) (hw : w ∈ 𝔻) :
    green (mob a z) (mob a w) = green z w := by
  rw [green, green, rho_mob_mob ha hz hw]

theorem harmonicOnNhd_green (ha : a ∈ 𝔻) : HarmonicOnNhd (green a) (𝔻 \ {a}) := by
  intro z hz
  set f : ℂ → ℂ := fun w ↦ 1 - conj a * w
  set g : ℂ → ℂ := fun w ↦ w - a
  have hfa : AnalyticAt ℂ f z := analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
  have hga : AnalyticAt ℂ g z := analyticAt_id.sub analyticAt_const
  have hfz : f z ≠ 0 := den_ne_zero ha (ball_subset_closedBall hz.1)
  have hgz : g z ≠ 0 := sub_ne_zero.2 hz.2
  have h := (hfa.harmonicAt_log_norm hfz).sub (hga.harmonicAt_log_norm hgz)
  refine (harmonicAt_congr_nhds ?_).1 h
  filter_upwards [hfa.continuousAt.eventually_ne hfz, hga.continuousAt.eventually_ne hgz]
    with w h1 h2
  rw [Pi.sub_apply, green, rho, norm_div, mul_comm w, norm_sub_rev a,
    Real.log_div (norm_ne_zero_iff.2 h2) (norm_ne_zero_iff.2 h1), neg_sub]

theorem continuousOn_green (ha : a ∈ 𝔻) :
    ContinuousOn (green a) (closedBall (0 : ℂ) 1 \ {a}) := by
  refine (((continuousOn_rho ha).mono sdiff_subset).log fun z hz ↦ ?_).neg
  exact (rho_pos ha hz.1 (Ne.symm hz.2)).ne'

theorem one_sub_rho_le_green (ha : a ∈ 𝔻) (hz : z ∈ 𝔻) (h : a ≠ z) :
    1 - rho a z ≤ green a z := by
  have := Real.log_le_sub_one_of_pos (rho_pos ha (ball_subset_closedBall hz) h)
  rw [green]
  linarith

/-- `log (1/ρ) ≤ (1 - ρ) + (1 - ρ)² / ρ`. -/
theorem green_le (ha : a ∈ 𝔻) (hz : z ∈ 𝔻) :
    green a z ≤ (1 - rho a z) + (1 - rho a z) ^ 2 / rho a z := by
  rcases eq_or_ne a z with rfl | h
  · simp [green]
  have h0 := rho_pos ha (ball_subset_closedBall hz) h
  have := Real.log_le_sub_one_of_pos (inv_pos.2 h0)
  rw [Real.log_inv] at this
  refine this.trans_eq ?_
  field_simp
  ring

/-- `log (1/ρ) ≤ (1 - ρ²) / δ` if `ρ ≥ δ`. -/
theorem green_le_of_le_rho (ha : a ∈ 𝔻) (hz : z ∈ 𝔻) (hs : 0 < s) (h : s ≤ rho a z) :
    green a z ≤ (1 - rho a z ^ 2) / s := by
  have h0 : 0 < rho a z := hs.trans_le h
  have h1 := rho_le_one ha (ball_subset_closedBall hz)
  have := Real.log_le_sub_one_of_pos (inv_pos.2 h0)
  rw [Real.log_inv] at this
  calc green a z ≤ (rho a z)⁻¹ - 1 := this
    _ = (1 - rho a z) / rho a z := by field_simp
    _ ≤ (1 - rho a z ^ 2) / s := by
      refine div_le_div₀ ?_ ?_ hs h
      · exact sub_nonneg.2 (pow_le_one₀ h0.le h1)
      · exact sub_le_sub_left (pow_le_of_le_one h0.le h1 two_ne_zero) 1

/-! ## Separated sequences -/

theorem IsSeparatedSeq.finite_inter_closedBall {Λ : Set ℂ} (hΛ : IsSeparatedSeq Λ) (hs : s < 1) :
    (Λ ∩ closedBall 0 s).Finite := by
  obtain ⟨δ, hδ, hsep⟩ := hΛ.separated
  set t := max s 0 with ht
  have ht0 : 0 ≤ t := le_max_right _ _
  have ht1 : t < 1 := max_lt hs one_pos
  refine Finite.subset ?_ (inter_subset_inter_right Λ (closedBall_subset_closedBall
    (le_max_left s 0)))
  rw [← ht]
  set ε := δ * (1 - t ^ 2)
  have hε0 : 0 < ε := mul_pos hδ (sub_pos.2 (pow_lt_one₀ ht0 ht1 two_ne_zero))
  have htb : TotallyBounded (Λ ∩ closedBall (0 : ℂ) t) :=
    (isCompact_closedBall (0 : ℂ) t).totallyBounded.subset inter_subset_right
  obtain ⟨F, hF, hcov⟩ := Metric.totallyBounded_iff.1 htb (ε / 2) (half_pos hε0)
  have hsub : ∀ c : ℂ, (Λ ∩ closedBall 0 t ∩ ball c (ε / 2)).Subsingleton := by
    rintro c x ⟨⟨hx, hxt⟩, hxc⟩ y ⟨⟨hy, hyt⟩, hyc⟩
    by_contra hxy
    have hxy' : dist x y < ε := by
      have := dist_triangle_right x y c
      rw [mem_ball] at hxc hyc
      linarith
    have hd : 0 < ‖1 - y * conj x‖ := by
      rw [mul_comm]
      exact norm_pos_iff.2 (den_ne_zero (hΛ.subset hx) (ball_subset_closedBall (hΛ.subset hy)))
    have hlow : 1 - t ^ 2 ≤ ‖1 - y * conj x‖ := by
      refine le_trans ?_ (norm_sub_norm_le _ _)
      rw [norm_one, norm_mul, norm_conj, sq]
      exact sub_le_sub_left (mul_le_mul (mem_closedBall_zero_iff.1 hyt)
        (mem_closedBall_zero_iff.1 hxt) (norm_nonneg _) ht0) 1
    have h := hsep x hx y hy hxy
    rw [rho, norm_div, le_div_iff₀ hd] at h
    rw [dist_eq_norm] at hxy'
    exact hxy'.not_ge ((mul_le_mul_of_nonneg_left hlow hδ.le).trans h)
  refine (hF.biUnion fun c _ ↦ (hsub c).finite).subset fun x hx ↦ ?_
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (hcov hx)
  exact mem_iUnion₂.2 ⟨c, hc, hx, hxc⟩

theorem IsSeparatedSeq.countable {Λ : Set ℂ} (hΛ : IsSeparatedSeq Λ) : Λ.Countable := by
  have h : ∀ n : ℕ, (Λ ∩ closedBall 0 (1 - 1 / (n + 1))).Countable := fun n ↦
    (hΛ.finite_inter_closedBall (sub_lt_self _ Nat.one_div_pos_of_nat)).countable
  refine (countable_iUnion h).mono fun a ha ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (mem_ball_zero_iff.1 (hΛ.subset ha)))
  refine mem_iUnion.2 ⟨n, ha, mem_closedBall_zero_iff.2 ?_⟩
  linarith

theorem IsSeparatedSeq.finite_setOf_rho_lt {Λ : Set ℂ} (hΛ : IsSeparatedSeq Λ) (hz : z ∈ 𝔻)
    (hr : r < 1) : {a | a ∈ Λ ∧ rho a z < r}.Finite := by
  set m := (1 - ‖z‖) * ((1 - r) / 2) with hm
  have hz1 : 0 < 1 - ‖z‖ := sub_pos.2 (mem_ball_zero_iff.1 hz)
  have hm0 : 0 < m := mul_pos hz1 (half_pos (sub_pos.2 hr))
  refine (hΛ.finite_inter_closedBall (sub_lt_self 1 hm0)).subset fun a ha ↦
    ⟨ha.1, mem_closedBall_zero_iff.2 ?_⟩
  have haD := hΛ.subset ha.1
  have h := one_sub_norm_ge hz haD
  have h0 := rho_nonneg z a
  have h1 := rho_lt_one hz haD
  have hr' : rho z a < r := rho_comm a z ▸ ha.2
  have hq : (1 - r) / 2 ≤ (1 - rho z a) / (1 + rho z a) :=
    div_le_div₀ (sub_nonneg.2 h1.le) (by linarith) (by linarith) (by linarith)
  have := (mul_le_mul_of_nonneg_left hq hz1.le).trans h
  linarith

end HMD
