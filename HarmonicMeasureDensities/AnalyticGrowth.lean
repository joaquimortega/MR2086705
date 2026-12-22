/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicMeasureDensities.Density
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.Complex.Conformal.Laplacian

/-!
# Growth of analytic functions vanishing on `Λ` (Section 4)

Lemmas 4.1 and 4.2, deduced from Theorem A (`HMD.TheoremA`), which the paper quotes. They are not
used in the proof of Theorem 3.1 given here.

## Implementation notes

* The cut-off is soft, `(1 - y / Y)₊`, so that the smoothed function is `C²` (the paper's sharp
  cut-off gives a discontinuous Laplacian, and Theorem A is stated here for `C²` weights).
* `k(t) = ½ log t + q_Y(t)` is defined as a primitive of `dslope` of `1 - (1 - y / Y)₊²` at `0`;
  this gives the `C²` extension to `t = 0` without computing the integrand there.
* The smoothed function is defined at the points of `Λ` as a limit, and compared near each point
  with the local representative `log ‖f₁‖ + ∑ k(ρ²) - ∑ log ρ`.
* `HMD.TheoremA` is an explicit hypothesis of Lemmas 4.1 and 4.2.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory Metric InnerProductSpace
open scoped ENNReal Topology ComplexConjugate

namespace HMD

variable {Λ : Set ℂ} {α Y t s : ℝ}

/-- The profile of the smoothing: `q_Y(t) = ½ ∫_t^T (1 - log (1 / (1 - s)) / Y)² ds / s` for `t < T`
and `0` for `t ≥ T`, where `T = 1 - e^{-Y}`. -/
def smoothProfile (Y t : ℝ) : ℝ :=
  if t < 1 - Real.exp (-Y) then
    (∫ s in t..(1 - Real.exp (-Y)), (1 - Real.log (1 / (1 - s)) / Y) ^ 2 / s) / 2
  else 0

/-! ## The one-variable profile -/

/-- `1 - (1 - log (1 / (1 - s)) / Y)₊²`, which is `2 t k'(t)`. -/
private def defect (Y s : ℝ) : ℝ :=
  1 - max (1 - Real.log (1 / (1 - s)) / Y) 0 ^ 2

/-- `defect Y s / s`, extended at `0`. -/
private def gfun (Y : ℝ) : ℝ → ℝ :=
  dslope (defect Y) 0

/-- `k(t) = ½ log t + q_Y(t)`, extended to a `C²` function on `(-∞, 1)`. -/
private def kfun (Y t : ℝ) : ℝ :=
  Real.log (1 - Real.exp (-Y)) / 2 + (∫ s in (1 - Real.exp (-Y))..t, gfun Y s) / 2

/-- `T = 1 - e^{-Y} > 0`. -/
private theorem cut_pos (hY : 0 < Y) : 0 < 1 - Real.exp (-Y) :=
  sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hY))

/-- `T = 1 - e^{-Y} < 1`. -/
private theorem cut_lt_one : 1 - Real.exp (-Y) < 1 :=
  sub_lt_self _ (Real.exp_pos _)

/-- The number `√(1 - e^{-t})` lies in `[0, 1)`. -/
private theorem sqrt_cut_mem (t : ℝ) : √(1 - Real.exp (-t)) ∈ Ico (0 : ℝ) 1 := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  rw [Real.sqrt_lt' one_pos, one_pow]
  exact cut_lt_one

/-- `log (1 / (1 - t)) ≤ Y` for `t ≤ T`. -/
private theorem log_le_of_le_cut (h : t ≤ 1 - Real.exp (-Y)) :
    Real.log (1 / (1 - t)) ≤ Y :=
  (log_one_div_le_iff (sub_pos.2 (h.trans_lt cut_lt_one))).2 (le_sub_comm.1 h)

/-- `log (1 / (1 - t)) ≥ Y` for `T ≤ t < 1`. -/
private theorem le_log_of_cut_le (h : 1 - Real.exp (-Y) ≤ t) (ht : t < 1) :
    Y ≤ Real.log (1 / (1 - t)) :=
  (le_log_one_div_iff (sub_pos.2 ht)).2 (sub_le_comm.1 h)

/-- The cut-off vanishes for `t ≥ T`. -/
private theorem max_eq_zero_of_cut_le (hY : 0 < Y) (h : 1 - Real.exp (-Y) ≤ t) (ht : t < 1) :
    max (1 - Real.log (1 / (1 - t)) / Y) 0 = 0 := by
  refine max_eq_right (sub_nonpos.2 ?_)
  rw [le_div_iff₀ hY, one_mul]
  exact le_log_of_cut_le h ht

/-- The positive part in the cut-off is superfluous for `t ≤ T`. -/
private theorem max_eq_of_le_cut (hY : 0 < Y) (h : t ≤ 1 - Real.exp (-Y)) :
    max (1 - Real.log (1 / (1 - t)) / Y) 0 = 1 - Real.log (1 / (1 - t)) / Y := by
  refine max_eq_left (sub_nonneg.2 ?_)
  rw [div_le_one hY]
  exact log_le_of_le_cut h

/-- `(x₊²)' = 2 x₊`. -/
private theorem hasDerivAt_sq_max (x : ℝ) :
    HasDerivAt (fun x : ℝ ↦ max x 0 ^ 2) (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [max_eq_right h.le, mul_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy
    rw [max_eq_right (le_of_lt hy), zero_pow two_ne_zero]
  · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    have h2 : (fun h : ℝ ↦ h ^ 2) =o[𝓝 0] fun h ↦ h := by
      simpa using Asymptotics.isLittleO_pow_id (𝕜 := ℝ) one_lt_two
    refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound 1
      (Eventually.of_forall fun y ↦ ?_)) h2
    have e : max (0 + y) 0 ^ 2 - max (0 : ℝ) 0 ^ 2 - y • (0 : ℝ) = max y 0 ^ 2 := by simp
    rw [e, one_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    rcases le_total y 0 with hy | hy
    · rw [max_eq_right hy, zero_pow two_ne_zero]
      exact sq_nonneg y
    · rw [max_eq_left hy]
  · rw [max_eq_left h.le]
    have := hasDerivAt_pow 2 x
    norm_num at this
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy
    rw [max_eq_left (le_of_lt hy)]

/-- The derivative of `log (1 / (1 - s))`. -/
private theorem hasDerivAt_log_one_div (hs : s < 1) :
    HasDerivAt (fun s ↦ Real.log (1 / (1 - s))) (1 / (1 - s)) s := by
  have h := (((hasDerivAt_id s).const_sub 1).log (sub_pos.2 hs).ne').neg
  have e : (fun s : ℝ ↦ Real.log (1 / (1 - s))) = -fun x ↦ Real.log (1 - id x) := by
    funext x
    simp [Real.log_inv]
  rw [e]
  refine h.congr_deriv ?_
  simp [neg_div]

/-- The derivative of `defect Y`. -/
private theorem hasDerivAt_defect (hs : s < 1) :
    HasDerivAt (defect Y)
      (2 * max (1 - Real.log (1 / (1 - s)) / Y) 0 / ((1 - s) * Y)) s := by
  have h := ((hasDerivAt_sq_max _).comp s
    (((hasDerivAt_log_one_div hs).div_const Y).const_sub 1)).const_sub 1
  refine h.congr_deriv ?_
  rw [div_mul_eq_div_div]
  ring

/-- `defect Y` is `C¹` on `(-∞, 1)`. -/
private theorem contDiffOn_defect : ContDiffOn ℝ 1 (defect Y) (Iio 1) := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Iio]
  refine ⟨fun s hs ↦ (hasDerivAt_defect hs).differentiableAt.differentiableWithinAt, by simp,
    contDiffOn_zero.2 ?_⟩
  have h : ContinuousOn (fun s : ℝ ↦ Real.log (1 / (1 - s))) (Iio 1) := fun s hs ↦
    (hasDerivAt_log_one_div hs).continuousAt.continuousWithinAt
  refine ContinuousOn.congr ?_ fun s hs ↦
    (hasDerivAt_defect hs).deriv.trans (div_mul_eq_div_div _ _ _)
  exact ((continuousOn_const.mul ((continuousOn_const.sub (h.div_const Y)).sup
    continuousOn_const)).div (by fun_prop) fun s hs ↦ (sub_pos.2 hs).ne').div_const Y

/-- `defect Y` is analytic at `0`, because the cut-off is positive there. -/
private theorem analyticAt_defect : AnalyticAt ℝ (defect Y) 0 := by
  have hl : AnalyticAt ℝ (fun s : ℝ ↦ Real.log (1 / (1 - s))) 0 := by
    refine AnalyticAt.log ?_ (by norm_num)
    exact analyticAt_const.div (analyticAt_const.sub analyticAt_id) (by norm_num)
  have h : AnalyticAt ℝ (fun s : ℝ ↦ 1 - (1 - Real.log (1 / (1 - s)) / Y) ^ 2) 0 := by
    simp only [div_eq_mul_inv _ Y]
    exact analyticAt_const.sub ((analyticAt_const.sub (hl.mul analyticAt_const)).pow 2)
  refine h.congr ?_
  have hc : ContinuousAt (fun s : ℝ ↦ 1 - Real.log (1 / (1 - s)) / Y) 0 :=
    continuousAt_const.sub (hl.continuousAt.div_const Y)
  have h0 : (0 : ℝ) < 1 - Real.log (1 / (1 - 0)) / Y := by simp
  filter_upwards [hc.eventually (lt_mem_nhds h0)] with s hs
  rw [defect, max_eq_left hs.le]

/-- `gfun Y` is `C¹` on `(-∞, 1)`, also at `0`. -/
private theorem contDiffOn_gfun : ContDiffOn ℝ 1 (gfun Y) (Iio 1) := by
  intro s hs
  refine ContDiffAt.contDiffWithinAt ?_
  rcases eq_or_ne s 0 with rfl | h0
  · obtain ⟨p, hp⟩ := analyticAt_defect (Y := Y)
    exact AnalyticAt.contDiffAt ⟨_, hp.dslope_fslope⟩
  · have h1 : ContDiffAt ℝ 1 (fun x ↦ (x - 0)⁻¹ * (defect Y x - defect Y 0)) s :=
      ((contDiffAt_id.sub contDiffAt_const).inv (by simpa using h0)).mul
        ((contDiffOn_defect.contDiffAt (Iio_mem_nhds hs)).sub contDiffAt_const)
    refine h1.congr_of_eventuallyEq ?_
    exact (dslope_eventuallyEq_slope_of_ne _ h0).trans
      (Eventually.of_forall fun x ↦ by rw [slope_def_module, smul_eq_mul])

/-- `defect Y` vanishes at `0`. -/
private theorem defect_zero : defect Y 0 = 0 := by
  simp [defect]

/-- `gfun Y s = defect Y s / s`, without denominators. -/
private theorem mul_gfun (s : ℝ) : s * gfun Y s = defect Y s := by
  have := sub_smul_dslope (defect Y) 0 s
  simpa [gfun, defect_zero] using this

/-- `gfun Y ≥ 0` on `[0, 1)`. -/
private theorem gfun_nonneg (hY : 0 < Y) (hs0 : 0 ≤ s) (hs : s < 1) : 0 ≤ gfun Y s := by
  rcases hs0.eq_or_lt with rfl | h
  · have hd := (hasDerivAt_defect (Y := Y) (s := 0) one_pos).deriv
    rw [gfun, dslope_same, hd]
    refine div_nonneg (mul_nonneg zero_le_two (le_max_right _ _)) ?_
    linarith
  · refine nonneg_of_mul_nonneg_right ?_ h
    rw [mul_gfun, defect, sub_nonneg]
    refine pow_le_one₀ (le_max_right _ _) (max_le ?_ zero_le_one)
    exact sub_le_self _ (div_nonneg (log_one_div_one_sub_nonneg ⟨hs0, hs⟩) hY.le)

/-- `gfun Y` is integrable on the compact intervals of `(-∞, 1)`. -/
private theorem intervalIntegrable_gfun {a b : ℝ} (ha : a < 1) (hb : b < 1) :
    IntervalIntegrable (gfun Y) volume a b :=
  (contDiffOn_gfun.continuousOn.mono fun x (hx : x ∈ uIcc a b) ↦
    show x < 1 from (show x ≤ max a b from hx.2).trans_lt (max_lt ha hb)).intervalIntegrable

/-- `k' = gfun / 2`. -/
private theorem hasDerivAt_kfun (ht : t < 1) : HasDerivAt (kfun Y) (gfun Y t / 2) t := by
  have hc : ContinuousOn (gfun Y) (Iio 1) := contDiffOn_gfun.continuousOn
  exact ((intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_gfun cut_lt_one ht)
    (hc.stronglyMeasurableAtFilter isOpen_Iio t ht)
    (hc.continuousAt (Iio_mem_nhds ht))).div_const 2).const_add _

/-- `k` is `C²` on `(-∞, 1)`. -/
private theorem contDiffOn_kfun : ContDiffOn ℝ 2 (kfun Y) (Iio 1) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Iio]
  refine ⟨fun t ht ↦ (hasDerivAt_kfun ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  exact (contDiffOn_gfun.div_const 2).congr fun t ht ↦ (hasDerivAt_kfun ht).deriv

/-- The combination `t k'' + k' = (t k')'` that appears in the Laplacian of `k (‖w‖²)`. -/
private theorem deriv_kfun_comb (ht : t < 1) :
    t * deriv (deriv (kfun Y)) t + deriv (kfun Y) t =
      max (1 - Real.log (1 / (1 - t)) / Y) 0 / ((1 - t) * Y) := by
  have hg : HasDerivAt (gfun Y) (deriv (gfun Y) t) t :=
    ((contDiffOn_gfun.contDiffAt (Iio_mem_nhds ht)).differentiableAt one_ne_zero).hasDerivAt
  have he : deriv (kfun Y) =ᶠ[𝓝 t] fun s ↦ gfun Y s / 2 := by
    filter_upwards [Iio_mem_nhds ht] with s hs using (hasDerivAt_kfun hs).deriv
  have h1 : HasDerivAt (fun s ↦ s * gfun Y s) (1 * gfun Y t + t * deriv (gfun Y) t) t :=
    (hasDerivAt_id t).mul hg
  rw [show (fun s ↦ s * gfun Y s) = defect Y from funext mul_gfun] at h1
  have h2 := h1.unique (hasDerivAt_defect ht)
  have h3 : 2 * max (1 - Real.log (1 / (1 - t)) / Y) 0 / ((1 - t) * Y) =
      2 * (max (1 - Real.log (1 / (1 - t)) / Y) 0 / ((1 - t) * Y)) := mul_div_assoc _ _ _
  rw [he.deriv_eq, he.self_of_nhds, (hg.div_const 2).deriv]
  linarith

/-- `k(t) = ½ log t` for `t ≥ T`. -/
private theorem kfun_of_cut_le (hY : 0 < Y) (h : 1 - Real.exp (-Y) ≤ t) (ht : t < 1) :
    kfun Y t = Real.log t / 2 := by
  have hT := cut_pos hY
  have e : ∫ s in (1 - Real.exp (-Y))..t, gfun Y s =
      ∫ s in (1 - Real.exp (-Y))..t, s⁻¹ := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le h] at hs
    have hs0 : s ≠ 0 := (hT.trans_le hs.1).ne'
    refine mul_left_cancel₀ hs0 ?_
    rw [mul_gfun, mul_inv_cancel₀ hs0, defect,
      max_eq_zero_of_cut_le hY hs.1 (hs.2.trans_lt ht), zero_pow two_ne_zero, sub_zero]
  have ht0 := hT.trans_le h
  rw [kfun, e, integral_inv_of_pos hT ht0, Real.log_div ht0.ne' hT.ne']
  ring

/-- `q_Y(t) = k(t) - ½ log t` on `(0, 1)`. -/
private theorem smoothProfile_eq (hY : 0 < Y) (ht0 : 0 < t) (ht : t < 1) :
    smoothProfile Y t = kfun Y t - Real.log t / 2 := by
  have hT := cut_pos hY
  rcases lt_or_ge t (1 - Real.exp (-Y)) with h | h
  swap
  · rw [smoothProfile, ite_eq_right h.not_gt, kfun_of_cut_le hY h ht, sub_self]
  have e : ∫ s in t..(1 - Real.exp (-Y)), (1 - Real.log (1 / (1 - s)) / Y) ^ 2 / s =
      ∫ s in t..(1 - Real.exp (-Y)), (s⁻¹ - gfun Y s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le h.le] at hs
    have hs0 : s ≠ 0 := (ht0.trans_le hs.1).ne'
    have hg : gfun Y s = defect Y s / s := by
      rw [eq_div_iff hs0, mul_comm, mul_gfun]
    simp only [hg, defect, max_eq_of_le_cut hY hs.2]
    ring
  have hi : IntervalIntegrable (fun s : ℝ ↦ s⁻¹) volume t (1 - Real.exp (-Y)) :=
    intervalIntegral.intervalIntegrable_inv (fun s hs ↦ by
      rw [uIcc_of_le h.le] at hs
      exact (ht0.trans_le hs.1).ne') continuousOn_id
  rw [smoothProfile, ite_eq_left h, e,
    intervalIntegral.integral_sub hi (intervalIntegrable_gfun ht cut_lt_one),
    integral_inv_of_pos ht0 hT, Real.log_div hT.ne' ht0.ne', kfun,
    intervalIntegral.integral_symm t]
  ring

/-- `q_Y ≥ 0`. -/
private theorem smoothProfile_nonneg (ht0 : 0 ≤ t) : 0 ≤ smoothProfile Y t := by
  unfold smoothProfile
  split_ifs with h
  · refine div_nonneg (intervalIntegral.integral_nonneg h.le fun s hs ↦ ?_) zero_le_two
    exact div_nonneg (sq_nonneg _) (ht0.trans hs.1)
  · exact le_rfl

/-- `k` is nondecreasing on `[0, 1)`. -/
private theorem kfun_monotoneOn (hY : 0 < Y) : MonotoneOn (kfun Y) (Ico 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ico _ _)
    (contDiffOn_kfun.continuousOn.mono fun _ h ↦ h.2)
    (fun t ht ↦ ?_) fun t ht ↦ ?_
  all_goals rw [interior_Ico] at ht
  · exact (hasDerivAt_kfun ht.2).differentiableAt.differentiableWithinAt
  · rw [(hasDerivAt_kfun ht.2).deriv]
    exact div_nonneg (gfun_nonneg hY ht.1.le ht.2) zero_le_two

/-- `k ≤ 0` on `[0, 1)`. -/
private theorem kfun_nonpos (hY : 0 < Y) (ht0 : 0 ≤ t) (ht : t < 1) : kfun Y t ≤ 0 := by
  have hm : max t (1 - Real.exp (-Y)) < 1 := max_lt ht cut_lt_one
  have hm0 : 0 ≤ max t (1 - Real.exp (-Y)) := ht0.trans (le_max_left _ _)
  refine (kfun_monotoneOn hY ⟨ht0, ht⟩ ⟨hm0, hm⟩ (le_max_left _ _)).trans ?_
  rw [kfun_of_cut_le hY (le_max_right _ _) hm]
  exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hm0 hm.le) zero_le_two

/-- `-log ρ + k(0) ≤ q(ρ²) ≤ -log ρ`. -/
private theorem smoothProfile_sq_bounds (hY : 0 < Y) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    -Real.log r + kfun Y 0 ≤ smoothProfile Y (r ^ 2) ∧
      smoothProfile Y (r ^ 2) ≤ -Real.log r := by
  have h2 : r ^ 2 < 1 := pow_lt_one₀ h0.le h1 two_ne_zero
  have e : Real.log (r ^ 2) / 2 = Real.log r := by
    rw [Real.log_pow]
    push_cast
    ring
  have hm := kfun_monotoneOn hY ⟨le_rfl, one_pos⟩ ⟨sq_nonneg r, h2⟩ (sq_nonneg r)
  have hn := kfun_nonpos hY (sq_nonneg r) h2
  rw [smoothProfile_eq hY (pow_pos h0 2) h2, e]
  exact ⟨by linarith, by linarith⟩

/-! ## Laplacians of radial functions -/

/-- `Δ (F (‖w‖²)) = 4 (t F'' + F')` at `t = ‖w‖²`. -/
private theorem laplacian_radial {F : ℝ → ℝ} {w : ℂ} (hF : ContDiffAt ℝ 2 F (‖w‖ ^ 2)) :
    Laplacian.laplacian (fun w : ℂ ↦ F (‖w‖ ^ 2)) w =
      4 * (‖w‖ ^ 2 * deriv (deriv F) (‖w‖ ^ 2) + deriv F (‖w‖ ^ 2)) := by
  have hg : ‖gradient (fun w : ℂ ↦ ‖w‖ ^ 2) w‖ = 2 * ‖w‖ := by
    rw [gradient, LinearIsometryEquiv.norm_map, (hasStrictFDerivAt_norm_sq w).hasFDerivAt.fderiv,
      two_nsmul, ← two_smul ℝ, norm_smul, innerSL_apply_norm, Real.norm_two]
  have h := hF.laplacian_comp (q := fun w : ℂ ↦ ‖w‖ ^ 2) (contDiff_norm_sq ℝ).contDiffAt
  rw [hg, TauCeti.laplacian_norm_sq, Complex.finrank_real_complex] at h
  rw [show (fun w : ℂ ↦ F (‖w‖ ^ 2)) = F ∘ fun w : ℂ ↦ ‖w‖ ^ 2 from rfl, h]
  push_cast
  ring

/-- `|φ_a'(z)| = (1 - ρ(a, z)²) / (1 - |z|²)`. -/
private theorem norm_deriv_mob {a z : ℂ} (ha : a ∈ 𝔻) (hz : z ∈ 𝔻) :
    ‖deriv (mob a) z‖ = (1 - rho a z ^ 2) / (1 - ‖z‖ ^ 2) := by
  have hd : 1 - conj a * z ≠ 0 := one_sub_conj_mul_ne_zero ha (ball_subset_closedBall hz)
  have h : HasDerivAt (mob a)
      ((-1 * (1 - conj a * z) - (a - z) * -(conj a * 1)) / (1 - conj a * z) ^ 2) z :=
    ((hasDerivAt_id z).const_sub a).div (((hasDerivAt_id z).const_mul (conj a)).const_sub 1) hd
  have e : -1 * (1 - conj a * z) - (a - z) * -(conj a * 1) = -((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [← Complex.mul_conj']
    ring
  have ha2 : 0 ≤ 1 - ‖a‖ ^ 2 :=
    (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.1 ha)).le
  have hz2 : 1 - ‖z‖ ^ 2 ≠ 0 :=
    (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.1 hz)).ne'
  have hn : ‖1 - z * conj a‖ = ‖1 - conj a * z‖ := by rw [mul_comm]
  rw [h.deriv, e, norm_div, norm_neg, Complex.norm_of_nonneg ha2, norm_pow, one_sub_rho_sq ha hz,
    hn]
  field_simp

/-- `F (ρ(a, ·)²)` is `C²`, and its Laplacian is given by the chain rule. -/
private theorem contDiffAt_radial_mob {F : ℝ → ℝ} {a z : ℂ} (ha : a ∈ 𝔻) (hz : z ∈ 𝔻)
    (hF : ContDiffAt ℝ 2 F (‖mob a z‖ ^ 2)) :
    ContDiffAt ℝ 2 (fun w ↦ F (‖mob a w‖ ^ 2)) z ∧
      Laplacian.laplacian (fun w ↦ F (‖mob a w‖ ^ 2)) z =
        ((1 - rho a z ^ 2) / (1 - ‖z‖ ^ 2)) ^ 2 *
          (4 * (rho a z ^ 2 * deriv (deriv F) (rho a z ^ 2) + deriv F (rho a z ^ 2))) := by
  have hm : ContDiffAt ℂ 2 (mob a) z :=
    (analyticAt_mob ha (ball_subset_closedBall hz)).contDiffAt
  have hG : ContDiffAt ℝ 2 (fun w : ℂ ↦ F (‖w‖ ^ 2)) (mob a z) :=
    hF.comp (mob a z) (contDiff_norm_sq ℝ).contDiffAt
  refine ⟨hG.comp z (hm.restrict_scalars ℝ), ?_⟩
  have h := TauCeti.laplacian_comp_eq_norm_deriv_sq_smul hG hm
  rw [smul_eq_mul, norm_deriv_mob ha hz, laplacian_radial hF, norm_mob] at h
  exact h

/-! ## The smoothing -/

/-- `log ‖f‖ + ∑_{a ∈ Λ} q(ρ(a, ·)²)`. -/
private def raw (Y : ℝ) (f : ℂ → ℂ) (Λ : Set ℂ) (z : ℂ) : ℝ :=
  Real.log ‖f z‖ + ∑ᶠ a ∈ Λ, smoothProfile Y (rho a z ^ 2)

open Classical in
/-- `raw`, extended by continuity to the points of `Λ`. -/
private def smoothed (Y : ℝ) (f : ℂ → ℂ) (Λ : Set ℂ) (z : ℂ) : ℝ :=
  if z ∈ Λ then limUnder (𝓝[≠] z) (raw Y f Λ) else raw Y f Λ z

/-- Near `z₀` only finitely many points of `Λ` contribute. -/
private theorem exists_local_finset (hΛ : IsSeparatedSeq Λ) (hY : 0 < Y) {z₀ : ℂ}
    (hz₀ : z₀ ∈ 𝔻) :
    ∃ S : Finset ℂ, (S : Set ℂ) ⊆ Λ ∧ (z₀ ∈ Λ → z₀ ∈ S) ∧ ∀ᶠ z in 𝓝 z₀, z ∈ 𝔻 ∧
      (∀ a ∈ Λ, a ∉ S → 1 - Real.exp (-Y) ≤ rho a z ^ 2) ∧ (z ∈ Λ → z = z₀) := by
  set c := √(1 - Real.exp (-Y))
  have hc2 : c ^ 2 = 1 - Real.exp (-Y) := Real.sq_sqrt (cut_pos hY).le
  have hc1 : c < 1 := (sqrt_cut_mem Y).2
  have hfin := hΛ.finite_setOf_rho_lt (z := z₀) (r := (1 + c) / 2) hz₀ (by linarith)
  refine ⟨hfin.toFinset, fun a ha ↦ (hfin.mem_toFinset.1 ha).1, fun h ↦ ?_, ?_⟩
  · refine hfin.mem_toFinset.2 ⟨h, ?_⟩
    rw [rho_self]
    linarith [Real.sqrt_nonneg (1 - Real.exp (-Y))]
  have hρ : ContinuousAt (rho z₀) z₀ :=
    (continuousOn_rho hz₀).continuousAt
      (mem_of_superset (isOpen_ball.mem_nhds hz₀) ball_subset_closedBall)
  have h1 : ∀ᶠ z in 𝓝 z₀, rho z₀ z < (1 - c) / 2 :=
    hρ.eventually (gt_mem_nhds (by rw [rho_self]; linarith))
  have h2 : ∀ᶠ z in 𝓝 z₀, z ∉ hfin.toFinset.erase z₀ :=
    (hfin.toFinset.erase z₀).finite_toSet.isClosed.isOpen_compl.mem_nhds
      (Finset.notMem_erase z₀ _)
  filter_upwards [isOpen_ball.mem_nhds hz₀, h1, h2] with z hz h1 h2
  rw [rho_comm] at h1
  refine ⟨hz, fun a ha haS ↦ ?_, fun hzΛ ↦ ?_⟩
  · have h3 : (1 + c) / 2 ≤ rho a z₀ :=
      not_lt.1 fun h ↦ haS (hfin.mem_toFinset.2 ⟨ha, h⟩)
    have h4 := rho_le_add (hΛ.subset ha) hz₀ hz
    rw [← hc2]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
  · by_contra hne
    exact h2 (Finset.mem_erase.2
      ⟨hne, hfin.mem_toFinset.2 ⟨hzΛ, h1.trans_le
        (by linarith [Real.sqrt_nonneg (1 - Real.exp (-Y))])⟩⟩)

open Classical in
/-- Near `z₀`, `f` is a nonvanishing analytic function, times `mob z₀` if `z₀ ∈ Λ`. -/
private theorem exists_factor {f : ℂ → ℂ} (hf : HasZeroSet f Λ) {z₀ : ℂ} (hz₀ : z₀ ∈ 𝔻) :
    ∃ f₁ : ℂ → ℂ, AnalyticAt ℂ f₁ z₀ ∧ f₁ z₀ ≠ 0 ∧
      ∀ᶠ z in 𝓝 z₀, f z = f₁ z * if z₀ ∈ Λ then mob z₀ z else 1 := by
  have hfa : AnalyticAt ℂ f z₀ := hf.differentiableOn.analyticAt (isOpen_ball.mem_nhds hz₀)
  split_ifs with h
  swap
  · exact ⟨f, hfa, fun h0 ↦ h ((hf.eq_zero_iff z₀ hz₀).1 h0),
      Eventually.of_forall fun z ↦ (mul_one _).symm⟩
  have h0 : f z₀ = 0 := (hf.eq_zero_iff z₀ hz₀).2 h
  have hd : 1 - conj z₀ * z₀ ≠ 0 := one_sub_conj_mul_ne_zero hz₀ (ball_subset_closedBall hz₀)
  have hds : AnalyticAt ℂ (dslope f z₀) z₀ := by
    obtain ⟨p, hp⟩ := hfa
    exact ⟨_, hp.dslope_fslope⟩
  have hlin : AnalyticAt ℂ (fun z ↦ 1 - conj z₀ * z) z₀ :=
    analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
  refine ⟨fun z ↦ -((1 - conj z₀ * z) * dslope f z₀ z), (hlin.mul hds).neg, ?_, ?_⟩
  · beta_reduce
    rw [dslope_same]
    exact neg_ne_zero.2 (mul_ne_zero hd (hf.deriv_ne_zero z₀ hz₀ h0))
  filter_upwards [hlin.continuousAt.eventually_ne hd] with z hz
  have e : f z = (z - z₀) * dslope f z₀ z := by
    have := sub_smul_dslope f z₀ z
    rw [smul_eq_mul, h0, sub_zero] at this
    exact this.symm
  have e' : (1 - conj z₀ * z) * mob z₀ z = z₀ - z := mul_div_cancel₀ _ hz
  rw [e]
  linear_combination dslope f z₀ z * e'

/-- The local representative of `smoothed` is `C²`, and its Laplacian. -/
private theorem laplacian_local {f₁ : ℂ → ℂ} {S : Finset ℂ} (hY : 0 < Y) {z₀ : ℂ}
    (hz₀ : z₀ ∈ 𝔻) (hS : ∀ a ∈ S, a ∈ 𝔻) (hf₁ : AnalyticAt ℂ f₁ z₀) (h0 : f₁ z₀ ≠ 0) :
    let w : ℂ → ℝ := fun z ↦ Real.log ‖f₁ z‖ + (∑ a ∈ S, kfun Y (‖mob a z‖ ^ 2)) -
      ∑ a ∈ S.erase z₀, Real.log ‖mob a z‖
    ContDiffAt ℝ 2 w z₀ ∧ (1 - ‖z₀‖ ^ 2) ^ 2 / 4 * Laplacian.laplacian w z₀ =
      ∑ a ∈ S, (1 - rho a z₀ ^ 2) * max (1 - Real.log (1 / (1 - rho a z₀ ^ 2)) / Y) 0 / Y := by
  intro w
  have hρ : ∀ a ∈ S, rho a z₀ ^ 2 < 1 := fun a ha ↦
    rho_sq_lt_one (hS a ha) hz₀
  have hk : ∀ a ∈ S, ContDiffAt ℝ 2 (kfun Y) (‖mob a z₀‖ ^ 2) := fun a ha ↦ by
    rw [norm_mob]
    exact contDiffOn_kfun.contDiffAt (Iio_mem_nhds (hρ a ha))
  have hK := fun a (ha : a ∈ S) ↦ contDiffAt_radial_mob (hS a ha) hz₀ (hk a ha)
  have hL : ∀ a ∈ S.erase z₀, HarmonicAt (fun z ↦ Real.log ‖mob a z‖) z₀ := by
    intro a ha
    obtain ⟨hne, haS⟩ := Finset.mem_erase.1 ha
    refine (analyticAt_mob (hS a haS) (ball_subset_closedBall hz₀)).harmonicAt_log_norm ?_
    rw [← norm_ne_zero_iff, norm_mob]
    exact (rho_pos (hS a haS) (ball_subset_closedBall hz₀) hne).ne'
  have h1 := hf₁.harmonicAt_log_norm h0
  have hsk : ContDiffAt ℝ 2 (fun z ↦ ∑ a ∈ S, kfun Y (‖mob a z‖ ^ 2)) z₀ :=
    ContDiffAt.sum fun a ha ↦ (hK a ha).1
  have hsl : ContDiffAt ℝ 2 (fun z ↦ ∑ a ∈ S.erase z₀, Real.log ‖mob a z‖) z₀ :=
    ContDiffAt.sum fun a ha ↦ (hL a ha).1
  refine ⟨(h1.1.add hsk).sub hsl, ?_⟩
  have e : Laplacian.laplacian w z₀ =
      ∑ a ∈ S, Laplacian.laplacian (fun z ↦ kfun Y (‖mob a z‖ ^ 2)) z₀ := by
    have e1 := (h1.1.add hsk).laplacian_sub hsl
    have e2 : Laplacian.laplacian
        (fun z ↦ Real.log ‖f₁ z‖ + ∑ a ∈ S, kfun Y (‖mob a z‖ ^ 2)) z₀ =
        Laplacian.laplacian (fun z ↦ Real.log ‖f₁ z‖) z₀ +
          Laplacian.laplacian (fun z ↦ ∑ a ∈ S, kfun Y (‖mob a z‖ ^ 2)) z₀ :=
      h1.1.laplacian_add hsk
    have e3 := TauCeti.laplacian_fun_sum (s := S)
      (f := fun a z ↦ kfun Y (‖mob a z‖ ^ 2)) (x := z₀) fun a ha ↦ (hK a ha).1
    have e4 := TauCeti.laplacian_fun_sum (s := S.erase z₀)
      (f := fun a z ↦ Real.log ‖mob a z‖) (x := z₀) fun a ha ↦ (hL a ha).1
    have e5 : ∑ a ∈ S.erase z₀, Laplacian.laplacian (fun z ↦ Real.log ‖mob a z‖) z₀ = 0 :=
      Finset.sum_eq_zero fun a ha ↦ (hL a ha).2.self_of_nhds
    refine e1.trans ?_
    rw [e2, e3, e4, e5, h1.2.self_of_nhds, Pi.zero_apply, zero_add, sub_zero]
  rw [e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hz2 : 1 - ‖z₀‖ ^ 2 ≠ 0 :=
    (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.1 hz₀)).ne'
  have hr : 1 - rho a z₀ ^ 2 ≠ 0 := (sub_pos.2 (hρ a ha)).ne'
  have hY0 := hY.ne'
  rw [(hK a ha).2, deriv_kfun_comb (hρ a ha)]
  field_simp

open Classical in
/-- `smoothed` is `C²` near every point of `𝔻`, and its Laplacian. -/
private theorem smoothed_spec (hΛ : IsSeparatedSeq Λ) {f : ℂ → ℂ} (hf : HasZeroSet f Λ)
    (hY : 0 < Y) {z₀ : ℂ} (hz₀ : z₀ ∈ 𝔻) :
    ContDiffAt ℝ 2 (smoothed Y f Λ) z₀ ∧ ∃ S : Finset ℂ, (S : Set ℂ) ⊆ Λ ∧
      (∀ a ∈ Λ, rho a z₀ ^ 2 < 1 - Real.exp (-Y) → a ∈ S) ∧
      (1 - ‖z₀‖ ^ 2) ^ 2 / 4 * Laplacian.laplacian (smoothed Y f Λ) z₀ =
        ∑ a ∈ S, (1 - rho a z₀ ^ 2) * max (1 - Real.log (1 / (1 - rho a z₀ ^ 2)) / Y) 0 / Y := by
  obtain ⟨S, hSΛ, hz₀S, hloc⟩ := exists_local_finset hΛ hY hz₀
  obtain ⟨f₁, hf₁, h0, hfac⟩ := exists_factor hf hz₀
  have hS : ∀ a ∈ S, a ∈ 𝔻 := fun a ha ↦ hΛ.subset (hSΛ ha)
  obtain ⟨hw, hΔ⟩ := laplacian_local hY hz₀ hS hf₁ h0
  set w : ℂ → ℝ := fun z ↦ Real.log ‖f₁ z‖ + (∑ a ∈ S, kfun Y (‖mob a z‖ ^ 2)) -
    ∑ a ∈ S.erase z₀, Real.log ‖mob a z‖
  have hraw : ∀ᶠ z in 𝓝 z₀, z ∉ Λ → raw Y f Λ z = w z := by
    filter_upwards [hloc, hfac, hf₁.continuousAt.eventually_ne h0] with z hz hfz hf1z hzΛ
    have hρ : ∀ a ∈ S, 0 < rho a z ∧ rho a z < 1 := fun a ha ↦
      ⟨rho_pos (hS a ha) (ball_subset_closedBall hz.1) fun h ↦ hzΛ (h ▸ hSΛ ha),
        rho_lt_one (hS a ha) hz.1⟩
    have hsum : ∑ᶠ a ∈ Λ, smoothProfile Y (rho a z ^ 2) =
        ∑ a ∈ S, (kfun Y (‖mob a z‖ ^ 2) - Real.log ‖mob a z‖) := by
      rw [finsum_mem_eq_sum_of_subset (t := S) _ (fun a ha ↦ ?_) hSΛ]
      · refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [norm_mob, smoothProfile_eq hY (pow_pos (hρ a ha).1 2)
          (pow_lt_one₀ (hρ a ha).1.le (hρ a ha).2 two_ne_zero), Real.log_pow]
        push_cast
        ring
      · by_contra haS
        exact ha.2 (ite_eq_right (hz.2.1 a ha.1 haS).not_gt)
    have hlog : Real.log ‖f z‖ =
        Real.log ‖f₁ z‖ + if z₀ ∈ Λ then Real.log ‖mob z₀ z‖ else 0 := by
      rw [hfz]
      split_ifs with h
      · have hm : ‖mob z₀ z‖ ≠ 0 := by
          rw [norm_mob]
          exact (hρ z₀ (hz₀S h)).1.ne'
        rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 hf1z) hm]
      · rw [mul_one, add_zero]
    have herase : (∑ a ∈ S.erase z₀, Real.log ‖mob a z‖) +
        (if z₀ ∈ Λ then Real.log ‖mob z₀ z‖ else 0) = ∑ a ∈ S, Real.log ‖mob a z‖ := by
      split_ifs with h
      · exact Finset.sum_erase_add _ _ (hz₀S h)
      · rw [add_zero, Finset.erase_eq_of_notMem fun h' ↦ h (hSΛ h')]
    simp only [raw, w, hsum, hlog, Finset.sum_sub_distrib]
    linarith
  have hne : ∀ᶠ z in 𝓝[≠] z₀, raw Y f Λ z = w z ∧ z ∉ Λ := by
    filter_upwards [nhdsWithin_le_nhds (hraw.and hloc), self_mem_nhdsWithin] with z hz hzne
    have hzΛ : z ∉ Λ := fun h ↦ hzne (hz.2.2.2 h)
    exact ⟨hz.1 hzΛ, hzΛ⟩
  have heq : smoothed Y f Λ =ᶠ[𝓝 z₀] w := by
    have h1 : smoothed Y f Λ z₀ = w z₀ := by
      unfold smoothed
      split_ifs with h
      · refine Tendsto.limUnder_eq ?_
        exact (hw.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
          (hne.mono fun z hz ↦ hz.1.symm)
      · exact hraw.self_of_nhds h
    filter_upwards [eventually_nhdsWithin_iff.1 hne] with z hz
    rcases eq_or_ne z z₀ with rfl | h
    · exact h1
    · rw [smoothed, ite_eq_right (hz h).2, (hz h).1]
  refine ⟨hw.congr_of_eventuallyEq heq, S, hSΛ, fun a ha h ↦ ?_, ?_⟩
  · by_contra haS
    exact (hloc.self_of_nhds.2.1 a ha haS).not_gt h
  · rw [(InnerProductSpace.laplacian_congr_nhds heq).self_of_nhds]
    exact hΔ

/-! ## Comparison of `smoothed` with `log (‖f‖ / ρ(·, Λ))` -/

/-- The points with `ρ(a, z)² < 1 - e^{-Y}`, as a finite set. -/
private theorem exists_finset_near (Y : ℝ) (hΛ : IsSeparatedSeq Λ) {z : ℂ} (hz : z ∈ 𝔻) :
    ∃ F : Finset ℂ, ∀ a, a ∈ F ↔ a ∈ Λ ∧ rho a z ^ 2 < 1 - Real.exp (-Y) := by
  have hfin : {a | a ∈ Λ ∧ rho a z ^ 2 < 1 - Real.exp (-Y)}.Finite :=
    (hΛ.finite_setOf_rho_lt (r := √(1 - Real.exp (-Y))) hz
      (sqrt_cut_mem Y).2).subset fun a ha ↦ ⟨ha.1, Real.lt_sqrt_of_sq_lt ha.2⟩
  exact ⟨hfin.toFinset, fun a ↦ hfin.mem_toFinset⟩

/-- The points of `Λ` with `ρ(a, z)² < 1 - e^{-Y}` are boundedly many. -/
private theorem exists_card_near (hΛ : IsSeparatedSeq Λ) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ z ∈ 𝔻, ∀ F : Finset ℂ,
      (∀ a ∈ F, a ∈ Λ ∧ rho a z ^ 2 < 1 - Real.exp (-Y)) → (F.card : ℝ) ≤ N := by
  obtain ⟨δ, hδ, hδ1, hsep⟩ := hΛ.exists_sepBy
  obtain ⟨C, hC, H⟩ := exists_sum_sq_le hδ hδ1
  refine ⟨C / Real.exp (-Y) ^ 2, div_nonneg hC.le (sq_nonneg _), fun z hz F hF ↦ ?_⟩
  rw [le_div_iff₀ (pow_pos (Real.exp_pos _) 2), ← nsmul_eq_mul]
  refine le_trans (Finset.card_nsmul_le_sum F (fun a ↦ (1 - rho a z ^ 2) ^ 2) _ fun a ha ↦ ?_)
    (H F (hsep.mono fun a ha ↦ (hF a ha).1) z hz)
  exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [(hF a ha).2]) 2

/-- `ρ(z, Λ) ≥ 0`. -/
private theorem rhoSet_nonneg (z : ℂ) (Λ : Set ℂ) : 0 ≤ rhoSet z Λ := by
  refine le_csInf (insert_nonempty _ _) fun x hx ↦ ?_
  rcases hx with rfl | ⟨a, -, rfl⟩
  exacts [zero_le_one, rho_nonneg _ _]

/-- `ρ(z, Λ)` is at most `1` and at most `ρ(z, a)` for `a ∈ Λ`. -/
private theorem rhoSet_le {z : ℂ} {x : ℝ} (hx : x ∈ insert 1 (rho z '' Λ)) :
    rhoSet z Λ ≤ x :=
  csInf_le ⟨0, fun y hy ↦ by
    rcases hy with rfl | ⟨a, -, rfl⟩
    exacts [zero_le_one, rho_nonneg _ _]⟩ hx

/-- `ρ(z, Λ) = 0` for `z ∈ Λ`. -/
private theorem rhoSet_of_mem {z : ℂ} (hz : z ∈ Λ) : rhoSet z Λ = 0 :=
  le_antisymm (rhoSet_le (mem_insert_of_mem _ ⟨z, hz, rho_self z⟩))
    (rhoSet_nonneg _ _)

/-- `∑ q(ρ²) = -log ρ(z, Λ) + O(1)`. -/
private theorem exists_sum_profile_bound (hΛ : IsSeparatedSeq Λ) (hY : 0 < Y) :
    ∃ C : ℝ, ∀ z ∈ 𝔻, z ∉ Λ → 0 < rhoSet z Λ ∧
      |(∑ᶠ a ∈ Λ, smoothProfile Y (rho a z ^ 2)) + Real.log (rhoSet z Λ)| ≤ C := by
  obtain ⟨δ, hδ, hδ1, hsep⟩ := hΛ.exists_sepBy
  obtain ⟨N, hN, hcard⟩ := exists_card_near (Y := Y) hΛ
  have hT := cut_pos hY
  have hl : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hk0 := kfun_nonpos hY le_rfl one_pos
  have hlT : Real.log (1 - Real.exp (-Y)) ≤ 0 := Real.log_nonpos hT.le cut_lt_one.le
  refine ⟨-kfun Y 0 + N * Real.log (2 / δ) - Real.log (1 - Real.exp (-Y)), fun z hz hzΛ ↦ ?_⟩
  obtain ⟨F, hmem⟩ := exists_finset_near Y hΛ hz
  have hsum : ∑ᶠ a ∈ Λ, smoothProfile Y (rho a z ^ 2) =
      ∑ a ∈ F, smoothProfile Y (rho a z ^ 2) := by
    refine finsum_mem_eq_sum_of_subset (t := F) _ (fun a ha ↦ ?_)
      fun a ha ↦ ((hmem a).1 ha).1
    refine (hmem a).2 ⟨ha.1, ?_⟩
    by_contra h
    exact ha.2 (ite_eq_right h)
  rw [hsum]
  have hρ : ∀ a ∈ Λ, 0 < rho a z ∧ rho a z < 1 := fun a ha ↦
    ⟨rho_pos (hΛ.subset ha) (ball_subset_closedBall hz) fun h ↦ hzΛ (h ▸ ha),
      rho_lt_one (hΛ.subset ha) hz⟩
  have hNl : 0 ≤ N * Real.log (2 / δ) := mul_nonneg hN hl
  rcases F.eq_empty_or_nonempty with hFe | hFne
  · have hlow : √(1 - Real.exp (-Y)) ≤ rhoSet z Λ := by
      refine le_csInf (insert_nonempty _ _) fun x hx ↦ ?_
      rcases hx with rfl | ⟨a, ha, rfl⟩
      · rw [Real.sqrt_le_one]
        exact cut_lt_one.le
      · rw [rho_comm, Real.sqrt_le_left (rho_nonneg _ _)]
        refine not_lt.1 fun h ↦ ?_
        have := (hmem a).2 ⟨ha, h⟩
        simp [hFe] at this
    have hpos := (Real.sqrt_pos.2 hT).trans_le hlow
    have h1 : rhoSet z Λ ≤ 1 := rhoSet_le (mem_insert _ _)
    have h2 := Real.log_le_log (Real.sqrt_pos.2 hT) hlow
    rw [Real.log_sqrt hT.le] at h2
    have h3 := Real.log_nonpos hpos.le h1
    rw [hFe, Finset.sum_empty, zero_add, abs_of_nonpos h3]
    exact ⟨hpos, by linarith⟩
  obtain ⟨a₀, ha₀, hmin⟩ := F.exists_min_image (fun a ↦ rho a z) hFne
  have ha₀Λ := ((hmem a₀).1 ha₀).1
  have hm : rhoSet z Λ = rho a₀ z := by
    refine le_antisymm ?_ (le_csInf (insert_nonempty _ _) fun x hx ↦ ?_)
    · exact rhoSet_le (mem_insert_of_mem _ ⟨a₀, ha₀Λ, rho_comm _ _⟩)
    rcases hx with rfl | ⟨a, ha, rfl⟩
    · exact (hρ a₀ ha₀Λ).2.le
    rw [rho_comm z]
    by_cases h : a ∈ F
    · exact hmin a h
    have h1 : 1 - Real.exp (-Y) ≤ rho a z ^ 2 := not_lt.1 fun h' ↦ h ((hmem a).2 ⟨ha, h'⟩)
    exact (pow_le_pow_iff_left₀ (rho_nonneg _ _) (rho_nonneg _ _) two_ne_zero).1
      (((hmem a₀).1 ha₀).2.le.trans h1)
  have hrest : ∑ a ∈ F.erase a₀, smoothProfile Y (rho a z ^ 2) ≤ N * Real.log (2 / δ) := by
    have h1 : ∀ a ∈ F.erase a₀, smoothProfile Y (rho a z ^ 2) ≤ Real.log (2 / δ) := by
      intro a ha
      obtain ⟨hne, haF⟩ := Finset.mem_erase.1 ha
      have haΛ := ((hmem a).1 haF).1
      have h2 := hsep.separated a haΛ a₀ ha₀Λ hne
      have h3 := rho_le_add (hΛ.subset haΛ) (hΛ.subset ha₀Λ) hz
      rw [rho_comm z] at h3
      have h4 : δ / 2 ≤ rho a z := by linarith [hmin a haF]
      refine (smoothProfile_sq_bounds hY (hρ a haΛ).1 (hρ a haΛ).2).2.trans ?_
      rw [← Real.log_inv]
      refine Real.log_le_log (inv_pos.2 (hρ a haΛ).1) ?_
      rw [inv_le_comm₀ (hρ a haΛ).1 (div_pos two_pos hδ), inv_div]
      exact h4
    refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (hcard z hz F fun a ha ↦ (hmem a).1 ha)) hl
    exact_mod_cast Finset.card_erase_le
  have hrest0 : 0 ≤ ∑ a ∈ F.erase a₀, smoothProfile Y (rho a z ^ 2) :=
    Finset.sum_nonneg fun a _ ↦ smoothProfile_nonneg (sq_nonneg _)
  have h0 := smoothProfile_sq_bounds hY (hρ a₀ ha₀Λ).1 (hρ a₀ ha₀Λ).2
  rw [hm, ← Finset.add_sum_erase _ _ ha₀, abs_le]
  exact ⟨(hρ a₀ ha₀Λ).1, by linarith [h0.1], by linarith [h0.2]⟩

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
          ∑ a ∈ F, (1 - rho a z ^ 2) * (1 - Real.log (1 / (1 - rho a z ^ 2)) / Y) / Y := by
  obtain ⟨C, hC⟩ := exists_sum_profile_bound hΛ hY
  refine ⟨smoothed Y f Λ, fun z hz ↦ (smoothed_spec hΛ hf hY hz).1.contDiffWithinAt,
    ⟨C, fun z hz ↦ ?_⟩, fun z hz F hF ↦ ?_⟩
  · by_cases hzΛ : z ∈ Λ
    · rw [rhoSet_of_mem hzΛ, (hf.eq_zero_iff z hz).2 hzΛ, norm_zero, zero_mul, zero_mul]
      exact ⟨le_rfl, le_rfl⟩
    obtain ⟨hpos, h⟩ := hC z hz hzΛ
    have hfz : 0 < ‖f z‖ := norm_pos_iff.2 fun h0 ↦ hzΛ ((hf.eq_zero_iff z hz).1 h0)
    rw [abs_le] at h
    have hm : ∀ x, rhoSet z Λ * Real.exp x = Real.exp (Real.log (rhoSet z Λ) + x) := fun x ↦ by
      rw [Real.exp_add, Real.exp_log hpos]
    rw [hm, hm, ← Real.le_log_iff_exp_le hfz, ← Real.log_le_iff_le_exp hfz, smoothed,
      ite_eq_right hzΛ, raw]
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  · obtain ⟨-, S, hSΛ, hFS, hΔ⟩ := smoothed_spec hΛ hf hY hz
    have hsub : F ⊆ S := fun a ha ↦ hFS a ((hF a).1 ha).1 ((hF a).1 ha).2
    rw [hΔ, ← Finset.sum_subset hsub fun a ha haF ↦ ?_]
    · refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [max_eq_of_le_cut hY ((hF a).1 ha).2.le]
    · have h1 : 1 - Real.exp (-Y) ≤ rho a z ^ 2 :=
        not_lt.1 fun h ↦ haF ((hF a).2 ⟨hSΛ ha, h⟩)
      rw [max_eq_zero_of_cut_le hY h1
        (rho_sq_lt_one (hΛ.subset (hSΛ ha)) hz),
        mul_zero, zero_div]

/-! ## The weighted sum `m_Y` -/

/-- `∑_{a ∈ F} (1 - ρ²) (1 - y_a / Y) / Y`, where `y_a = log (1 / (1 - ρ(a, z)²))`. -/
private def mSum (Y : ℝ) (F : Finset ℂ) (z : ℂ) : ℝ :=
  ∑ a ∈ F, (1 - rho a z ^ 2) * (1 - Real.log (1 / (1 - rho a z ^ 2)) / Y) / Y

/-- The factor `1 - y / Y` of a term of `m_Y` lies in `[0, 1]`. -/
private theorem one_sub_div_mem_Icc (hY : 0 < Y) (h0 : 0 ≤ t) (h : t < 1 - Real.exp (-Y)) :
    1 - Real.log (1 / (1 - t)) / Y ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 ((div_le_one hY).2 (log_le_of_le_cut h.le)), sub_le_self _
    (div_nonneg (log_one_div_one_sub_nonneg ⟨h0, h.trans cut_lt_one⟩) hY.le)⟩

/-- `0 ≤ m_Y`. -/
private theorem mSum_nonneg (hY : 0 < Y) {F : Finset ℂ} {z : ℂ}
    (hF : ∀ a ∈ F, rho a z ^ 2 < 1 - Real.exp (-Y)) : 0 ≤ mSum Y F z :=
  Finset.sum_nonneg fun a ha ↦ div_nonneg (mul_nonneg
    (sub_nonneg.2 ((hF a ha).trans cut_lt_one).le)
    (one_sub_div_mem_Icc hY (sq_nonneg _) (hF a ha)).1) hY.le

/-- `m_Y` is at most the number of its terms divided by `Y`. -/
private theorem mSum_le_card_div (hY : 0 < Y) {F : Finset ℂ} {z : ℂ}
    (hF : ∀ a ∈ F, rho a z ^ 2 < 1 - Real.exp (-Y)) : mSum Y F z ≤ F.card / Y := by
  rw [mSum, ← Finset.sum_div, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun a ha ↦ ?_) hY.le
  obtain ⟨h1, h2⟩ := one_sub_div_mem_Icc hY (sq_nonneg _) (hF a ha)
  exact (mul_le_of_le_one_left h1 (sub_le_self _ (sq_nonneg _))).trans h2

/-- For large `Y` the error `B / Y` is at most `d / 2`. -/
private theorem exists_div_le_half {B d : ℝ} (hB : 0 ≤ B) (hd : 0 < d) :
    ∃ Y : ℝ, 0 < Y ∧ B / Y ≤ d / 2 := by
  have hY : 0 < 2 * B / d + 1 := by positivity
  refine ⟨_, hY, ?_⟩
  rw [div_le_iff₀ hY]
  have : d / 2 * (2 * B / d + 1) = B + d / 2 := by field_simp
  linarith

/-- The integral of a finite sum of step functions. -/
private theorem integral_sum_step {ι : Type*} (F : Finset ι) (w y : ι → ℝ)
    (h0 : ∀ a ∈ F, 0 ≤ y a) (h1 : ∀ a ∈ F, y a ≤ Y) (hY : 0 ≤ Y) :
    IntervalIntegrable (fun t ↦ ∑ a ∈ F, (Ioi (y a)).indicator (fun _ ↦ w a) t) volume 0 Y ∧
      ∫ t in (0 : ℝ)..Y, ∑ a ∈ F, (Ioi (y a)).indicator (fun _ ↦ w a) t =
        ∑ a ∈ F, w a * (Y - y a) := by
  have hi : ∀ a ∈ F, IntervalIntegrable ((Ioi (y a)).indicator fun _ ↦ w a) volume 0 Y := by
    intro a _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hY]
    exact (integrableOn_const measure_Ioc_lt_top.ne).indicator measurableSet_Ioi
  refine ⟨by simpa only [Finset.sum_fn] using IntervalIntegrable.sum F hi, ?_⟩
  rw [intervalIntegral.integral_finsetSum hi]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have e : Ioc 0 Y ∩ Ioi (y a) = Ioc (y a) Y := by
    rw [Ioc_inter_Ioi, max_eq_right (h0 a ha)]
  rw [intervalIntegral.integral_of_le hY, setIntegral_indicator measurableSet_Ioi, e,
    setIntegral_const, Real.volume_real_Ioc_of_le (h1 a ha), smul_eq_mul, mul_comm]

/-- `m_Y = Y⁻² ∫₀^Y N(t) dt`, with `N(t) = ∑_{y_a < t} (1 - ρ²)`. -/
private theorem mSum_eq_integral (hY : 0 < Y) {F : Finset ℂ} {z : ℂ}
    (hF : ∀ a ∈ F, rho a z ^ 2 < 1 - Real.exp (-Y)) :
    let N : ℝ → ℝ := fun t ↦ ∑ a ∈ F,
      (Ioi (Real.log (1 / (1 - rho a z ^ 2)))).indicator (fun _ ↦ 1 - rho a z ^ 2) t
    IntervalIntegrable N volume 0 Y ∧ mSum Y F z = (∫ t in (0 : ℝ)..Y, N t) / Y ^ 2 := by
  intro N
  have h0 : ∀ a ∈ F, 0 ≤ Real.log (1 / (1 - rho a z ^ 2)) := fun a ha ↦
    log_one_div_one_sub_nonneg ⟨sq_nonneg _, (hF a ha).trans cut_lt_one⟩
  obtain ⟨hi, he⟩ := integral_sum_step F (fun a ↦ 1 - rho a z ^ 2)
    (fun a ↦ Real.log (1 / (1 - rho a z ^ 2))) h0
    (fun a ha ↦ log_le_of_le_cut (hF a ha).le) hY.le
  refine ⟨hi, ?_⟩
  rw [he, mSum, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have := hY.ne'
  field_simp

/-- A sum of step functions at `t` is the sum over the jumps before `t`. -/
private theorem step_sum_eq (F : Finset ℂ) (w y : ℂ → ℝ) (t : ℝ) :
    ∑ a ∈ F, (Ioi (y a)).indicator (fun _ ↦ w a) t = ∑ a ∈ F with y a < t, w a := by
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun a _ ↦ by simp [indicator_apply]

/-- The integral of an affine function. -/
private theorem integral_linear (A B Y : ℝ) :
    ∫ t in (0 : ℝ)..Y, (A * t + B) = A * Y ^ 2 / 2 + B * Y := by
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    intervalIntegrable_const, intervalIntegral.integral_const_mul, integral_id,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- `y_a < t` is `ρ(a, z) < √(1 - e^{-t})`. -/
private theorem log_lt_iff_sq_lt {r t : ℝ} (hr : r ^ 2 < 1) :
    Real.log (1 / (1 - r ^ 2)) < t ↔ r ^ 2 < 1 - Real.exp (-t) := by
  rw [one_div, Real.log_inv, neg_lt, Real.lt_log_iff_exp_lt (sub_pos.2 hr), lt_sub_comm]

/-- Lower bound `m_Y ≥ α' - C / Y`. -/
private theorem exists_le_mSum (hΛ : IsSeparatedSeq Λ) {α' C₀ : ℝ} (hα : 0 ≤ α')
    (hL : LowerSum Λ α' C₀) (hC₀ : 0 ≤ C₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ Y : ℝ, 0 < Y → ∀ z ∈ 𝔻, ∀ F : Finset ℂ,
      (∀ a, a ∈ F ↔ a ∈ Λ ∧ rho a z ^ 2 < 1 - Real.exp (-Y)) → α' - B / Y ≤ mSum Y F z := by
  obtain ⟨δ, hδ, hδ1, hsep⟩ := hΛ.exists_sepBy
  obtain ⟨C₂, hC₂, H⟩ := exists_sum_sq_le hδ hδ1
  refine ⟨2 * C₀ + C₂, by positivity, fun Y hY z hz F hF ↦ ?_⟩
  have hF' : ∀ a ∈ F, rho a z ^ 2 < 1 - Real.exp (-Y) := fun a ha ↦ ((hF a).1 ha).2
  obtain ⟨hi, he⟩ := mSum_eq_integral hY hF'
  have key : ∀ t ∈ Icc 0 Y, 2 * α' * t + -(2 * C₀ + C₂) ≤ ∑ a ∈ F,
      (Ioi (Real.log (1 / (1 - rho a z ^ 2)))).indicator (fun _ ↦ 1 - rho a z ^ 2) t := by
    intro t ht
    set R := √(1 - Real.exp (-t))
    have he0 : 0 ≤ 1 - Real.exp (-t) :=
      sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 ht.1))
    have hR2 : R ^ 2 = 1 - Real.exp (-t) := Real.sq_sqrt he0
    obtain ⟨hR0, hR1⟩ : R ∈ Ico (0 : ℝ) 1 := sqrt_cut_mem t
    obtain ⟨G, hG, hsum⟩ := hL z hz R ⟨hR0, hR1⟩
    have hlog : t ≤ Real.log (1 / (1 - R)) := by
      refine le_log_of_cut_le ?_ hR1
      have : R ^ 2 ≤ R := by
        rw [sq]
        exact mul_le_of_le_one_right hR0 hR1.le
      linarith
    have hG2 : ∀ a ∈ G, rho a z ^ 2 < 1 - Real.exp (-t) := fun a ha ↦
      hR2 ▸ pow_lt_pow_left₀ (hG a ha).2 (rho_nonneg _ _) two_ne_zero
    have hρ : ∀ a ∈ G, rho a z < 1 := fun a ha ↦ (hG a ha).2.trans hR1
    have hsq : ∑ a ∈ G, (1 - rho a z) ^ 2 ≤ C₂ := by
      refine le_trans (Finset.sum_le_sum fun a ha ↦ ?_)
        (H G (hsep.mono fun a ha ↦ (hG a ha).1) z hz)
      have h1 := hρ a ha
      have h0 := rho_nonneg a z
      refine pow_le_pow_left₀ (by linarith) (sub_le_sub_left ?_ 1) 2
      rw [sq]
      exact mul_le_of_le_one_right h0 h1.le
    have hsplit : ∑ a ∈ G, (1 - rho a z ^ 2) =
        2 * ∑ a ∈ G, (1 - rho a z) - ∑ a ∈ G, (1 - rho a z) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    have hsub : G ⊆ {a ∈ F | Real.log (1 / (1 - rho a z ^ 2)) < t} := by
      intro a ha
      have h2 : rho a z ^ 2 < 1 := pow_lt_one₀ (rho_nonneg _ _) (hρ a ha) two_ne_zero
      refine Finset.mem_filter.2 ⟨(hF a).2 ⟨(hG a ha).1, (hG2 a ha).trans_le ?_⟩,
        (log_lt_iff_sq_lt h2).2 (hG2 a ha)⟩
      exact sub_le_sub_left (Real.exp_le_exp.2 (neg_le_neg ht.2)) 1
    rw [step_sum_eq F (fun a ↦ 1 - rho a z ^ 2) fun a ↦ Real.log (1 / (1 - rho a z ^ 2))]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun a ha _ ↦ ?_)
    · have := mul_le_mul_of_nonneg_left hlog hα
      linarith
    · exact sub_nonneg.2 ((hF' a (Finset.mem_filter.1 ha).1).trans cut_lt_one).le
  have hint := intervalIntegral.integral_mono_on hY.le
    (Continuous.intervalIntegrable (by fun_prop) _ _) hi key
  rw [integral_linear] at hint
  rw [he, le_div_iff₀ (pow_pos hY 2)]
  refine le_trans (le_of_eq ?_) hint
  have := hY.ne'
  field_simp
  ring

/-- Upper bound `m_Y ≤ α' + C / Y`. -/
private theorem exists_mSum_le {α' C₀ : ℝ} (hα : 0 ≤ α')
    (hU : UpperSum Λ α' C₀) (hC₀ : 0 ≤ C₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ Y : ℝ, 0 < Y → ∀ z ∈ 𝔻, ∀ F : Finset ℂ,
      (∀ a, a ∈ F ↔ a ∈ Λ ∧ rho a z ^ 2 < 1 - Real.exp (-Y)) → mSum Y F z ≤ α' + B / Y := by
  refine ⟨2 * α' * Real.log 2 + 2 * C₀, by positivity, fun Y hY z hz F hF ↦ ?_⟩
  have hF' : ∀ a ∈ F, rho a z ^ 2 < 1 - Real.exp (-Y) := fun a ha ↦ ((hF a).1 ha).2
  obtain ⟨hi, he⟩ := mSum_eq_integral hY hF'
  have key : ∀ t ∈ Icc 0 Y, ∑ a ∈ F,
      (Ioi (Real.log (1 / (1 - rho a z ^ 2)))).indicator (fun _ ↦ 1 - rho a z ^ 2) t ≤
        2 * α' * t + (2 * α' * Real.log 2 + 2 * C₀) := by
    intro t ht
    set R := √(1 - Real.exp (-t))
    have he0 : 0 ≤ 1 - Real.exp (-t) :=
      sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 ht.1))
    have hR2 : R ^ 2 = 1 - Real.exp (-t) := Real.sq_sqrt he0
    obtain ⟨hR0, hR1⟩ : R ∈ Ico (0 : ℝ) 1 := sqrt_cut_mem t
    have hlog : Real.log (1 / (1 - R)) ≤ t + Real.log 2 := by
      have h1 : Real.exp (-t) / 2 ≤ 1 - R := by
        have : (1 - R) * (1 + R) = Real.exp (-t) := by linear_combination -hR2
        have h2 : (1 - R) * (1 + R) ≤ (1 - R) * 2 :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        linarith
      have h3 := Real.log_le_log (div_pos (Real.exp_pos _) two_pos) h1
      rw [Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp] at h3
      rw [one_div, Real.log_inv]
      linarith
    rw [step_sum_eq F (fun a ↦ 1 - rho a z ^ 2) fun a ↦ Real.log (1 / (1 - rho a z ^ 2))]
    set G := {a ∈ F | Real.log (1 / (1 - rho a z ^ 2)) < t}
    have hGm : ∀ a ∈ G, a ∈ Λ ∧ rho a z < R := by
      intro a ha
      obtain ⟨haF, hat⟩ := Finset.mem_filter.1 ha
      have h2 : rho a z ^ 2 < 1 := (hF' a haF).trans cut_lt_one
      exact ⟨((hF a).1 haF).1, Real.lt_sqrt_of_sq_lt ((log_lt_iff_sq_lt h2).1 hat)⟩
    have hsum := hU z hz R ⟨hR0, hR1⟩ G hGm
    have h2 : ∑ a ∈ G, (1 - rho a z ^ 2) ≤ 2 * ∑ a ∈ G, (1 - rho a z) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      nlinarith [sq_nonneg (1 - rho a z)]
    have := mul_le_mul_of_nonneg_left hlog hα
    linarith
  have hint := intervalIntegral.integral_mono_on hY.le hi
    (Continuous.intervalIntegrable (by fun_prop) _ _) key
  rw [integral_linear] at hint
  rw [he, div_le_iff₀ (pow_pos hY 2)]
  refine hint.trans (le_of_eq ?_)
  have := hY.ne'
  field_simp

/-! ## Application of Theorem A -/

/-- `log (1 / (1 - |z|²))` is `C²` and its Laplacian is `4 / (1 - |z|²)²`. -/
private theorem contDiffAt_logWeight {z : ℂ} (hz : z ∈ 𝔻) :
    ContDiffAt ℝ 2 (fun w : ℂ ↦ -Real.log (1 - ‖w‖ ^ 2)) z ∧
      Laplacian.laplacian (fun w : ℂ ↦ -Real.log (1 - ‖w‖ ^ 2)) z =
        4 / (1 - ‖z‖ ^ 2) ^ 2 := by
  have ht : 0 < 1 - ‖z‖ ^ 2 :=
    TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.1 hz)
  have hF : ContDiffAt ℝ 2 (fun t : ℝ ↦ -Real.log (1 - t)) (‖z‖ ^ 2) :=
    ((contDiffAt_const.sub contDiffAt_id).log ht.ne').neg
  have hcomp := hF.comp z (contDiff_norm_sq ℝ).contDiffAt
  refine ⟨hcomp, ?_⟩
  have h1 : ∀ t < (1 : ℝ), HasDerivAt (fun t : ℝ ↦ -Real.log (1 - t)) (1 - t)⁻¹ t := by
    intro t h
    refine ((((hasDerivAt_id t).const_sub 1).log (sub_pos.2 h).ne').neg).congr_deriv ?_
    simp [neg_div]
  have h2 : deriv (fun t : ℝ ↦ -Real.log (1 - t)) =ᶠ[𝓝 (‖z‖ ^ 2)] fun t ↦ (1 - t)⁻¹ := by
    filter_upwards [Iio_mem_nhds (sub_pos.1 ht)] with t h using (h1 t h).deriv
  have h3 : HasDerivAt (fun t : ℝ ↦ (1 - t)⁻¹) (-(-1) / (1 - ‖z‖ ^ 2) ^ 2) (‖z‖ ^ 2) :=
    ((hasDerivAt_id _).const_sub 1).inv ht.ne'
  rw [laplacian_radial hF, h2.deriv_eq, h2.self_of_nhds, h3.deriv]
  have := ht.ne'
  field_simp
  ring

/-- `Δ (v - α log (1 / (1 - |z|²))) = 4 (m - α) / (1 - |z|²)²` if `(1 - |z|²)² Δv / 4 = m`. -/
private theorem laplacian_sub_logWeight {v : ℂ → ℝ} (hv : ContDiffOn ℝ 2 v 𝔻) {z : ℂ}
    (hz : z ∈ 𝔻) {m : ℝ} (hm : (1 - ‖z‖ ^ 2) ^ 2 / 4 * Laplacian.laplacian v z = m) :
    Laplacian.laplacian (fun w ↦ v w - α * -Real.log (1 - ‖w‖ ^ 2)) z =
      4 * (m - α) / (1 - ‖z‖ ^ 2) ^ 2 := by
  have ht : 1 - ‖z‖ ^ 2 ≠ 0 :=
    (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.1 hz)).ne'
  obtain ⟨hp, hpΔ⟩ := contDiffAt_logWeight hz
  have hvz := hv.contDiffAt (isOpen_ball.mem_nhds hz)
  have h1 := hvz.laplacian_sub (hp.const_smul α)
  have h2 : Laplacian.laplacian (fun w : ℂ ↦ α • -Real.log (1 - ‖w‖ ^ 2)) z =
      α • Laplacian.laplacian (fun w : ℂ ↦ -Real.log (1 - ‖w‖ ^ 2)) z :=
    InnerProductSpace.laplacian_smul α hp
  change Laplacian.laplacian (v - fun w : ℂ ↦ α • -Real.log (1 - ‖w‖ ^ 2)) z = _
  rw [h1, h2, hpΔ, ← hm, smul_eq_mul]
  field_simp

/-- `v - α log (1 / (1 - |z|²))` is `C²` if `v` is. -/
private theorem contDiffOn_sub_logWeight {v : ℂ → ℝ} (hv : ContDiffOn ℝ 2 v 𝔻) :
    ContDiffOn ℝ 2 (fun w ↦ v w - α * -Real.log (1 - ‖w‖ ^ 2)) 𝔻 :=
  hv.sub fun _ hz ↦ (contDiffAt_const.mul (contDiffAt_logWeight hz).1).contDiffWithinAt

/-- Theorem A for a weight with `Δ Ψ = 4 m / (1 - |z|²)²`, `m ≃ 1`. -/
private theorem apply_theoremA (hA : TheoremA) {Ψ m : ℂ → ℝ} (hΨ : ContDiffOn ℝ 2 Ψ 𝔻)
    {c₁ c₂ : ℝ} (hc : 0 < c₁) (hm : ∀ z ∈ 𝔻, c₁ ≤ m z ∧ m z ≤ c₂ ∧
      Laplacian.laplacian Ψ z = 4 * m z / (1 - ‖z‖ ^ 2) ^ 2) :
    ∃ (g : ℂ → ℂ) (S : Set ℂ), HasZeroSet g S ∧ IsUniformlyDense S ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z ∈ 𝔻, c * (rhoSet z S * Real.exp (Ψ z)) ≤ ‖g z‖ ∧
        ‖g z‖ ≤ C * (rhoSet z S * Real.exp (Ψ z)) := by
  obtain ⟨g, S, hg, hS, c, C, hc0, H⟩ := hA Ψ hΨ
    ⟨4 * c₁, 4 * c₂, by positivity, fun z hz ↦ by
      obtain ⟨h1, h2, h3⟩ := hm z hz
      rw [h3]
      exact ⟨div_le_div_of_nonneg_right (by linarith) (sq_nonneg _),
        div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)⟩⟩
  refine ⟨g, S, hg, hS, c, max C 1, hc0, lt_max_of_lt_right one_pos, fun z hz ↦
    ⟨(H z hz).1, (H z hz).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)⟩⟩
  exact mul_nonneg (rhoSet_nonneg _ _) (Real.exp_pos _).le

/-- **Lemma 4.1** (p. 913), from Theorem A. The quotient estimate
`|f| / |g| ≃ (ρ(z, Λ) / ρ(z, Σ)) (1 - |z|²)^{-α}` is written without denominators. The paper
assumes `α > 0`, which is not needed, and `Λ` uniformly dense, which follows from `D⁻(Λ) > α`. -/
theorem lemma4_1 (hA : TheoremA) (hΛ : IsSeparatedSeq Λ)
    (h : ENNReal.ofReal α < lowerDensity Λ) {f : ℂ → ℂ} (hf : HasZeroSet f Λ) :
    ∃ (g : ℂ → ℂ) (S : Set ℂ), HasZeroSet g S ∧ IsUniformlyDense S ∧
      ∃ c C : ℝ, 0 < c ∧ ∀ z ∈ 𝔻,
        c * (‖g z‖ * rhoSet z Λ * (1 - ‖z‖ ^ 2) ^ (-α)) ≤ ‖f z‖ * rhoSet z S ∧
        ‖f z‖ * rhoSet z S ≤ C * (‖g z‖ * rhoSet z Λ * (1 - ‖z‖ ^ 2) ^ (-α)) := by
  obtain ⟨α', hα', hαα', hα'D⟩ := ENNReal.lt_iff_exists_real_btwn.1 h
  have hlt : α < α' := (ENNReal.ofReal_lt_ofReal_iff'.1 hαα').1
  obtain ⟨C₀, hC₀, hL⟩ := exists_lowerSum hα'D
  obtain ⟨B, hB, hlow⟩ := exists_le_mSum hΛ hα' hL hC₀
  have hd : 0 < α' - α := sub_pos.2 hlt
  obtain ⟨Y, hY, hBY⟩ := exists_div_le_half hB hd
  obtain ⟨v, hv, ⟨Cf, hvf⟩, hvΔ⟩ := exists_smoothing hΛ hf hY
  obtain ⟨N, -, hcard⟩ := exists_card_near (Y := Y) hΛ
  choose! F hF using fun z (hz : z ∈ 𝔻) ↦ exists_finset_near Y hΛ hz
  have hmle : ∀ z ∈ 𝔻, mSum Y (F z) z ≤ N / Y := fun z hz ↦
    (mSum_le_card_div hY fun a ha ↦ ((hF z hz a).1 ha).2).trans
      (div_le_div_of_nonneg_right (hcard z hz (F z) fun a ha ↦ (hF z hz a).1 ha) hY.le)
  obtain ⟨g, S, hg, hS, c, C, hc, hC, H⟩ := apply_theoremA hA
    (m := fun z ↦ mSum Y (F z) z - α) (c₁ := (α' - α) / 2) (c₂ := N / Y - α)
    (contDiffOn_sub_logWeight (α := α) hv) (half_pos hd) fun z hz ↦
      ⟨by linarith [hlow Y hY z hz (F z) (hF z hz)], sub_le_sub_right (hmle z hz) _,
        laplacian_sub_logWeight hv hz (hvΔ z hz (F z) (hF z hz))⟩
  refine ⟨g, S, hg, hS, Real.exp (-Cf) / C, Real.exp Cf / c,
    div_pos (Real.exp_pos _) hC, fun z hz ↦ ?_⟩
  have ht : 0 < 1 - ‖z‖ ^ 2 :=
    TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.1 hz)
  have he : Real.exp (v z - α * -Real.log (1 - ‖z‖ ^ 2)) * (1 - ‖z‖ ^ 2) ^ (-α) =
      Real.exp (v z) := by
    rw [Real.rpow_def_of_pos ht, ← Real.exp_add]
    ring_nf
  set M := rhoSet z Λ * rhoSet z S * Real.exp (v z) with hM
  have hP : 0 ≤ rhoSet z Λ * (1 - ‖z‖ ^ 2) ^ (-α) :=
    mul_nonneg (rhoSet_nonneg _ _) (Real.rpow_nonneg ht.le _)
  have hA1 : c * M ≤ ‖g z‖ * rhoSet z Λ * (1 - ‖z‖ ^ 2) ^ (-α) := by
    refine le_of_eq_of_le ?_ ((mul_le_mul_of_nonneg_right (H z hz).1 hP).trans_eq (by ring))
    rw [hM, ← he]
    ring
  have hA2 : ‖g z‖ * rhoSet z Λ * (1 - ‖z‖ ^ 2) ^ (-α) ≤ C * M := by
    refine le_of_le_of_eq (le_of_eq_of_le (by ring)
      (mul_le_mul_of_nonneg_right (H z hz).2 hP)) ?_
    rw [hM, ← he]
    ring
  have hB1 : Real.exp (-Cf) * M ≤ ‖f z‖ * rhoSet z S := by
    refine le_of_eq_of_le ?_
      (mul_le_mul_of_nonneg_right (hvf z hz).1 (rhoSet_nonneg z S))
    rw [hM, sub_eq_add_neg, Real.exp_add]
    ring
  have hB2 : ‖f z‖ * rhoSet z S ≤ Real.exp Cf * M := by
    refine (mul_le_mul_of_nonneg_right (hvf z hz).2 (rhoSet_nonneg z S)).trans_eq ?_
    rw [hM, Real.exp_add]
    ring
  constructor
  · refine le_trans ?_ hB1
    rw [div_mul_eq_mul_div, div_le_iff₀ hC]
    exact (mul_le_mul_of_nonneg_left hA2 (Real.exp_pos _).le).trans_eq (by ring)
  · refine hB2.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    refine le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left hA1 (Real.exp_pos _).le)

/-- **Lemma 4.2** (p. 914), from Theorem A. -/
theorem lemma4_2 (hA : TheoremA) (hΛ : IsSeparatedSeq Λ)
    (h : upperDensity Λ < ENNReal.ofReal α) {f : ℂ → ℂ} (hf : HasZeroSet f Λ) :
    ∃ (g : ℂ → ℂ) (S : Set ℂ), HasZeroSet g S ∧ IsUniformlyDense S ∧
      ∃ c C : ℝ, 0 < c ∧ ∀ z ∈ 𝔻,
        c * (rhoSet z Λ * rhoSet z S * (1 - ‖z‖ ^ 2) ^ (-α)) ≤ ‖f z * g z‖ ∧
        ‖f z * g z‖ ≤ C * (rhoSet z Λ * rhoSet z S * (1 - ‖z‖ ^ 2) ^ (-α)) := by
  obtain ⟨α', hα', hDα', hα'α⟩ := ENNReal.lt_iff_exists_real_btwn.1 h
  have hlt : α' < α := (ENNReal.ofReal_lt_ofReal_iff'.1 hα'α).1
  obtain ⟨C₀, hC₀, hU⟩ := exists_upperSum hDα'
  obtain ⟨B, hB, hup⟩ := exists_mSum_le hα' hU hC₀
  have hd : 0 < α - α' := sub_pos.2 hlt
  obtain ⟨Y, hY, hBY⟩ := exists_div_le_half hB hd
  obtain ⟨v, hv, ⟨Cf, hvf⟩, hvΔ⟩ := exists_smoothing hΛ hf hY
  choose! F hF using fun z (hz : z ∈ 𝔻) ↦ exists_finset_near Y hΛ hz
  have hm0 : ∀ z ∈ 𝔻, 0 ≤ mSum Y (F z) z := fun z hz ↦
    mSum_nonneg hY fun a ha ↦ ((hF z hz a).1 ha).2
  have hΨ : ContDiffOn ℝ 2 (fun w ↦ -(v w - α * -Real.log (1 - ‖w‖ ^ 2))) 𝔻 :=
    (contDiffOn_sub_logWeight hv).neg
  obtain ⟨g, S, hg, hS, c, C, hc, -, H⟩ := apply_theoremA hA
    (m := fun z ↦ α - mSum Y (F z) z) (c₁ := (α - α') / 2) (c₂ := α) hΨ (half_pos hd)
    fun z hz ↦ by
      refine ⟨by linarith [hup Y hY z hz (F z) (hF z hz)], sub_le_self _ (hm0 z hz), ?_⟩
      have e := laplacian_sub_logWeight (α := α) hv hz (hvΔ z hz (F z) (hF z hz))
      refine (congrFun InnerProductSpace.laplacian_neg z).trans ?_
      rw [Pi.neg_apply, e, ← neg_div, ← mul_neg, neg_sub]
      rfl
  refine ⟨g, S, hg, hS, Real.exp (-Cf) * c, Real.exp Cf * C,
    mul_pos (Real.exp_pos _) hc, fun z hz ↦ ?_⟩
  have ht : 0 < 1 - ‖z‖ ^ 2 :=
    TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.1 hz)
  have he : Real.exp (-(v z - α * -Real.log (1 - ‖z‖ ^ 2))) =
      (1 - ‖z‖ ^ 2) ^ (-α) * Real.exp (-v z) := by
    rw [Real.rpow_def_of_pos ht, ← Real.exp_add]
    ring_nf
  set M := rhoSet z Λ * rhoSet z S * (1 - ‖z‖ ^ 2) ^ (-α) with hM
  have hone : Real.exp (v z) * Real.exp (-v z) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hg1 := (H z hz).1
  have hg2 := (H z hz).2
  rw [he] at hg1 hg2
  have hq : 0 ≤ rhoSet z S * ((1 - ‖z‖ ^ 2) ^ (-α) * Real.exp (-v z)) :=
    mul_nonneg (rhoSet_nonneg _ _)
      (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)
  rw [norm_mul]
  constructor
  · refine le_of_eq_of_le ?_ (mul_le_mul (hvf z hz).1 hg1 (mul_nonneg hc.le hq) (norm_nonneg _))
    rw [hM, sub_eq_add_neg (v z), Real.exp_add]
    linear_combination (-(Real.exp (-Cf) * c * rhoSet z Λ * rhoSet z S *
      (1 - ‖z‖ ^ 2) ^ (-α))) * hone
  · refine (mul_le_mul (hvf z hz).2 hg2 (norm_nonneg _)
      (mul_nonneg (rhoSet_nonneg _ _) (Real.exp_pos _).le)).trans_eq ?_
    rw [hM, Real.exp_add]
    linear_combination (Real.exp Cf * C * rhoSet z Λ * rhoSet z S *
      (1 - ‖z‖ ^ 2) ^ (-α)) * hone

end HMD
