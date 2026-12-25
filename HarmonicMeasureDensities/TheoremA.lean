/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicMeasureDensities.Disc
public import OrtegaCerdaMultipliers.SeparatedMultiplier
public import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple

/-!
# Theorem A: approximation of a subharmonic function by `log |g|`

`HMD.theoremA` is Theorem A of the paper (p. 912), which the paper quotes from K. Seip, *On
Korenblum's density condition for the zero sequences of `A^{-α}`*, J. Anal. Math. **67** (1995),
for functions of class `C²`.

The function `g` is the multiplier `OC.exists_separated_multiplier_disc`, whose construction is
vendored from the formalization of another paper (`OrtegaCerdaMultipliers/VENDORED.md`). Its
zeros are simple, separated, and form a net of the disk; `|g| ≤ C min(1, d(z, w)) e^Ψ` for every
zero `w`, with `d` the hyperbolic distance, and `|g| ≥ c e^Ψ` away from the zeros. What remains is
to write these bounds with `ρ`, and the lower estimate near a zero.

## Implementation notes

* The lower estimate near a zero `w` (`le_norm_of_isolated_zero`) uses that `Ψ - log |g / b_w|`
  is subharmonic, where `b_w` is the Blaschke factor of `w`: by the maximum principle it is enough
  to know the estimate on a circle around `w`. No comparison of the values of `Ψ` at different
  points is needed; there is none, because `Ψ` can have any harmonic part.
* `rhoSet_nonneg` and `rhoSet_le` are the two elementary properties of `ρ(z, Λ)`.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory Metric InnerProductSpace
open scoped ENNReal Topology ComplexConjugate

namespace HMD

variable {Λ : Set ℂ} {Ψ : ℂ → ℝ} {z w : ℂ}

/-- `ρ(z, Λ) ≥ 0`. -/
theorem rhoSet_nonneg (z : ℂ) (Λ : Set ℂ) : 0 ≤ rhoSet z Λ := by
  refine le_csInf (insert_nonempty _ _) fun x hx ↦ ?_
  rcases hx with rfl | ⟨a, -, rfl⟩
  exacts [zero_le_one, rho_nonneg _ _]

/-- `ρ(z, Λ)` is at most `1` and at most `ρ(z, a)` for `a ∈ Λ`. -/
theorem rhoSet_le {x : ℝ} (hx : x ∈ insert 1 (rho z '' Λ)) : rhoSet z Λ ≤ x :=
  csInf_le ⟨0, fun y hy ↦ by
    rcases hy with rfl | ⟨a, -, rfl⟩
    exacts [zero_le_one, rho_nonneg _ _]⟩ hx

/-! ## The two forms of the hyperbolic metric -/

/-- The pseudohyperbolic distance of the vendored library is `ρ`. -/
private theorem pseudoHyp_eq_rho (z w : ℂ) : OC.pseudoHyp z w = rho z w := by
  rw [OC.pseudoHyp, rho, norm_div, mul_comm w]

/-- The hyperbolic distance is at most `5 ρ`, as long as it is at most `1`. -/
private theorem hypDist_le_five_mul_rho (hz : z ∈ 𝔻) (hw : w ∈ 𝔻) (h : OC.hypDist z w ≤ 1) :
    OC.hypDist z w ≤ 5 * rho z w := by
  have := OC.div_five_le_tanh (OC.hypDist_nonneg z w) h
  rw [OC.tanh_hypDist hz hw, pseudoHyp_eq_rho] at this
  linarith

/-- If the hyperbolic distance is at least `1`, then `ρ ≥ 1 / 5`. -/
private theorem one_le_five_mul_rho (hz : z ∈ 𝔻) (hw : w ∈ 𝔻) (h : 1 ≤ OC.hypDist z w) :
    1 ≤ 5 * rho z w := by
  have h1 := OC.div_five_le_tanh zero_le_one le_rfl
  have h2 := not_lt.1 (mt (OC.hypDist_lt_iff hz hw 1).2 h.not_gt)
  rw [pseudoHyp_eq_rho] at h2
  linarith

/-- A lower bound of `ρ` gives one of the hyperbolic distance. -/
private theorem artanh_le_hypDist (hz : z ∈ 𝔻) (hw : w ∈ 𝔻) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    (h : t ≤ rho z w) : Real.artanh t ≤ OC.hypDist z w := by
  rw [OC.hypDist, pseudoHyp_eq_rho]
  exact (Real.artanh_le_artanh_iff ht
    ⟨neg_one_lt_zero.trans_le (rho_nonneg _ _), rho_lt_one hz hw⟩).2 h

/-! ## The Riesz measure of a function of class `C²` -/

/-- If `a ≤ (1 - |z|²)² ΔΨ ≤ b` in the disk, then `Ψ` is a weight, and its Riesz measure is
between `a` and `b` times the hyperbolic area. -/
private theorem exists_rieszMeasure (hΨ : ContDiffOn ℝ 2 Ψ 𝔻) {a b : ℝ} (ha : 0 < a)
    (h : ∀ z ∈ 𝔻, a / (1 - ‖z‖ ^ 2) ^ 2 ≤ Laplacian.laplacian Ψ z ∧
      Laplacian.laplacian Ψ z ≤ b / (1 - ‖z‖ ^ 2) ^ 2) :
    ∃ μ : Measure ℂ, OC.IsSubharmonicWeight 𝔻 Ψ μ ∧ ENNReal.ofReal a • OC.hypArea ≤ μ ∧
      μ ≤ ENNReal.ofReal b • OC.hypArea := by
  refine ⟨_, OC.isSubharmonicWeight_of_contDiffOn isOpen_ball hΨ fun z hz ↦
    (div_nonneg ha.le (sq_nonneg _)).trans (h z hz).1, ?_, ?_⟩ <;>
  rw [withDensity_indicator measurableSet_ball, OC.hypArea,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top] <;>
  refine withDensity_mono (ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦ ?_) <;>
  simp only [Pi.smul_apply, smul_eq_mul] <;>
  rw [← ENNReal.ofReal_mul' (by positivity), inv_pow, ← div_eq_mul_inv]
  exacts [ENNReal.ofReal_le_ofReal (h z hz).1, ENNReal.ofReal_le_ofReal (h z hz).2]

/-! ## The lower estimate near a zero -/

/-- The boundary of a pseudohyperbolic disk is contained in the unit disk and in the
pseudohyperbolic circle. -/
private theorem rho_eq_of_mem_frontier (hw : w ∈ 𝔻) {t : ℝ} (ht1 : t < 1)
    (hz : z ∈ frontier (pdisk w t)) : z ∈ 𝔻 ∧ rho w z = t := by
  obtain ⟨hz𝔻, hle⟩ := (isClosed_pdisk hw ht1).frontier_subset hz
  refine ⟨hz𝔻, hle.antisymm (not_lt.1 fun hlt ↦ hz.2 (mem_interior_iff_mem_nhds.2 ?_))⟩
  have hc := ((continuousOn_rho hw).mono ball_subset_closedBall).continuousAt
    (isOpen_ball.mem_nhds hz𝔻)
  filter_upwards [isOpen_ball.mem_nhds hz𝔻, hc.eventually (gt_mem_nhds hlt)] with y hy hy'
  exact ⟨hy, hy'.le⟩

/-- **Lower estimate near a zero.** Let `Ψ` be subharmonic of class `C²`, and let `w` be a simple
zero of `h` and its only zero in the disk `D(w, t)`. If `|h| ≥ c e^Ψ` on the boundary of
`D(w, t)`, then `|h(z)| ≥ c ρ(w, z) e^{Ψ(z)}` in `D(w, t)`. -/
private theorem le_norm_of_isolated_zero (hΨ : ContDiffOn ℝ 2 Ψ 𝔻)
    (hΔ : ∀ z ∈ 𝔻, 0 ≤ Laplacian.laplacian Ψ z) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h 𝔻)
    (hw : w ∈ 𝔻) (h0 : h w = 0) (hd : deriv h w ≠ 0) {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t)
    (ht1 : t < 1) (honly : ∀ ζ ∈ pdisk w t, h ζ = 0 → ζ = w)
    (hbd : ∀ ζ ∈ 𝔻, rho w ζ = t → c * Real.exp (Ψ ζ) ≤ ‖h ζ‖) (hz : z ∈ pdisk w t) :
    c * (rho w z * Real.exp (Ψ z)) ≤ ‖h z‖ := by
  -- the quotient of `h` and the Blaschke factor, without the removable singularity
  set g : ℂ → ℂ := fun ζ ↦ dslope h w ζ * (1 - conj w * ζ)
  have hden : ∀ ζ ∈ 𝔻, 1 - conj w * ζ ≠ 0 := fun ζ hζ ↦
    one_sub_conj_mul_ne_zero hw (ball_subset_closedBall hζ)
  have hg : DifferentiableOn ℂ g 𝔻 :=
    ((differentiableOn_dslope (isOpen_ball.mem_nhds hw)).2 hh).mul (by fun_prop)
  have hfac : ∀ ζ ∈ 𝔻, ‖h ζ‖ = rho w ζ * ‖g ζ‖ := fun ζ hζ ↦ by
    have e := sub_smul_dslope h w ζ
    rw [h0, sub_zero, smul_eq_mul] at e
    have hne := norm_ne_zero_iff.2 (hden ζ hζ)
    rw [mul_comm (conj w)] at hne
    rw [← e, rho, norm_div, norm_mul, norm_mul, norm_sub_rev w, mul_comm (conj w)]
    field_simp
  have hg0 : ∀ ζ ∈ pdisk w t, g ζ ≠ 0 := fun ζ hζ ↦ by
    by_cases hζw : ζ = w
    · subst hζw
      exact mul_ne_zero (by rwa [dslope_same]) (hden ζ hζ.1)
    · intro h1
      refine hζw (honly ζ hζ (norm_eq_zero.1 ?_))
      rw [hfac ζ hζ.1, h1, norm_zero, mul_zero]
  have hharm : ∀ ζ ∈ pdisk w t, HarmonicAt (fun ζ ↦ Real.log ‖g ζ‖) ζ := fun ζ hζ ↦
    (hg.analyticAt (isOpen_ball.mem_nhds hζ.1)).harmonicAt_log_norm (hg0 ζ hζ)
  have hΨat : ∀ ζ ∈ 𝔻, ContDiffAt ℝ 2 Ψ ζ := fun ζ hζ ↦ hΨ.contDiffAt (isOpen_ball.mem_nhds hζ)
  have hK : IsCompact (pdisk w t) := by
    rw [pdisk_eq_closedBall hw ht ht1]
    exact isCompact_closedBall _ _
  -- the maximum principle for `Ψ - log |g|`
  have hmax : Ψ z - Real.log ‖g z‖ ≤ -Real.log c := by
    refine TauCeti.le_of_laplacian_nonneg_le_frontier hK
      (f := Ψ - fun ζ ↦ Real.log ‖g ζ‖) (fun ζ hζ ↦ ?_) (fun ζ hζ ↦ ?_) (fun ζ hζ ↦ ?_)
      (fun ζ hζ ↦ ?_) hz
    · exact ((hΨat ζ hζ.1).sub (hharm ζ hζ).1).continuousAt.continuousWithinAt
    · exact (hΨat ζ (interior_subset hζ).1).sub (hharm ζ (interior_subset hζ)).1
    · have hζ' := interior_subset hζ
      rw [(hΨat ζ hζ'.1).laplacian_sub (hharm ζ hζ').1, (hharm ζ hζ').2.self_of_nhds]
      simpa using hΔ ζ hζ'.1
    · obtain ⟨hζ𝔻, hζt⟩ := rho_eq_of_mem_frontier hw ht1 hζ
      have h1 : c * Real.exp (Ψ ζ) ≤ ‖g ζ‖ := (hbd ζ hζ𝔻 hζt).trans <| by
        rw [hfac ζ hζ𝔻, hζt]
        exact mul_le_of_le_one_left (norm_nonneg _) ht1.le
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_mul hc.ne' (Real.exp_ne_zero _), Real.log_exp] at h2
      rw [Pi.sub_apply]
      linarith
  have hgz : 0 < ‖g z‖ := norm_pos_iff.2 (hg0 z hz)
  have h3 : c * Real.exp (Ψ z) ≤ ‖g z‖ := by
    rw [← Real.exp_log hc, ← Real.exp_add, ← Real.le_log_iff_exp_le hgz]
    linarith
  rw [hfac z hz.1, mul_left_comm]
  exact mul_le_mul_of_nonneg_left h3 (rho_nonneg _ _)

/-- A zero of order one is simple. -/
private theorem deriv_ne_zero_of_order_eq_one {h : ℂ → ℂ} (hh : AnalyticAt ℂ h w)
    (h0 : h w = 0) (h1 : analyticOrderAt h w = 1) : deriv h w ≠ 0 := by
  have h2 := hh.analyticOrderAt_deriv_add_one
  simp only [h0, sub_zero, h1] at h2
  refine hh.deriv.analyticOrderAt_eq_zero.1 ?_
  exact (ENat.add_left_injective_of_ne_top ENat.one_ne_top) (by simpa using h2)

/-- **Theorem A** of the paper (p. 912; K. Seip, J. Anal. Math. **67** (1995)), for `Ψ` of class
`C²`: if `ΔΨ ≃ (1 - |z|²)⁻²` in `𝔻`, there is `g` analytic in `𝔻` with `Z(g)` uniformly dense and
`|g(z)| ≃ ρ(z, Z(g)) e^{Ψ(z)}`. -/
theorem theoremA (hΨ : ContDiffOn ℝ 2 Ψ 𝔻)
    (hΔ : ∃ c C : ℝ, 0 < c ∧ ∀ z ∈ 𝔻, c / (1 - ‖z‖ ^ 2) ^ 2 ≤ Laplacian.laplacian Ψ z ∧
      Laplacian.laplacian Ψ z ≤ C / (1 - ‖z‖ ^ 2) ^ 2) :
    ∃ (g : ℂ → ℂ) (S : Set ℂ), HasZeroSet g S ∧ IsUniformlyDense S ∧
      ∃ c C : ℝ, 0 < c ∧ ∀ z ∈ 𝔻, c * (rhoSet z S * Real.exp (Ψ z)) ≤ ‖g z‖ ∧
        ‖g z‖ ≤ C * (rhoSet z S * Real.exp (Ψ z)) := by
  obtain ⟨a, b, ha, hab⟩ := hΔ
  obtain ⟨μ, hμ, hlow, hup⟩ := exists_rieszMeasure hΨ ha hab
  obtain ⟨δ, C, K, c, hδ, hC, hc, H⟩ := OC.exists_separated_multiplier_disc (b := b) ha
  obtain ⟨h, hh, hC1, hC2, hnet, hfar, hord, hsep⟩ := H Ψ μ hμ hlow hup
  set S : Set ℂ := {w | w ∈ 𝔻 ∧ h w = 0}
  have hderiv : ∀ w ∈ 𝔻, h w = 0 → deriv h w ≠ 0 := fun w hw h0 ↦
    deriv_ne_zero_of_order_eq_one (hh.analyticAt (isOpen_ball.mem_nhds hw)) h0 (hord w hw h0)
  -- the zeros are separated: `ρ ≥ s`
  set s := Real.tanh δ
  have hs : 0 < s := OC.tanh_pos_of_pos hδ
  have hs1 : s < 1 := Real.tanh_lt_one δ
  have hsepρ : ∀ w ∈ S, ∀ w' ∈ S, w ≠ w' → s ≤ rho w w' := fun w hw w' hw' hne ↦ by
    rw [← pseudoHyp_eq_rho]
    exact not_lt.1 (mt (OC.hypDist_lt_iff hw.1 hw'.1 δ).2
      (hsep w hw.1 w' hw'.1 hw.2 hw'.2 hne).not_gt)
  have hdense : IsUniformlyDense S := by
    refine ⟨⟨fun w hw ↦ hw.1, s, hs, hsepρ⟩, Real.tanh K, Real.tanh_lt_one K, ?_⟩
    refine Subset.antisymm (fun z hz ↦ ?_) (iUnion₂_subset fun w _ z hz ↦ hz.1)
    obtain ⟨w, hw, h0, hK⟩ := hnet z hz
    refine mem_iUnion₂.2 ⟨w, ⟨hw, h0⟩, hz, ?_⟩
    rw [rho_comm, ← pseudoHyp_eq_rho]
    exact (OC.hypDist_le_iff hz hw K).1 hK
  -- the estimate on the circles `ρ(w, ·) = s / 2` and away from them
  set t := s / 2 with ht
  have ht0 : 0 < t := half_pos hs
  have ht1 : t < 1 := by linarith
  set ε := Real.artanh t
  have hε : 0 < ε := Real.artanh_pos ⟨ht0, ht1⟩
  have hfar' : ∀ z ∈ 𝔻, (∀ w ∈ S, t ≤ rho z w) → c ε * Real.exp (Ψ z) ≤ ‖h z‖ := fun z hz H ↦
    hfar ε hε z hz fun w hw h0 ↦
      artanh_le_hypDist hz hw ⟨by linarith, ht1⟩ (H w ⟨hw, h0⟩)
  refine ⟨h, S, ⟨hh, fun z hz ↦ ⟨fun h0 ↦ ⟨hz, h0⟩, fun hS ↦ hS.2⟩, hderiv⟩, hdense, c ε, 5 * C,
    hc ε hε, fun z hz ↦ ⟨?_, ?_⟩⟩
  · by_cases hnear : ∃ w ∈ S, rho w z ≤ t
    · obtain ⟨w, hw, hwz⟩ := hnear
      refine le_trans ?_ (le_norm_of_isolated_zero hΨ (fun z hz ↦
        (div_nonneg ha.le (sq_nonneg _)).trans (hab z hz).1) hh hw.1 hw.2 (hderiv w hw.1 hw.2)
        (hc ε hε) ht0.le ht1 (fun ζ hζ h0 ↦ ?_) (fun ζ hζ hζt ↦ hfar' ζ hζ fun w' hw' ↦ ?_)
        ⟨hz, hwz⟩)
      · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
          (hc ε hε).le
        exact rhoSet_le (mem_insert_of_mem _ ⟨w, hw, rho_comm z w⟩)
      · by_contra hne
        linarith [hsepρ w hw ζ ⟨hζ.1, h0⟩ (Ne.symm hne), hζ.2]
      · by_cases hww' : w = w'
        · rw [← hww', rho_comm, hζt]
        · linarith [hsepρ w hw w' hw' hww', rho_le_add hw.1 hw'.1 hζ]
    · push Not at hnear
      refine le_trans ?_ (hfar' z hz fun w hw ↦ rho_comm z w ▸ (hnear w hw).le)
      refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (Real.exp_pos _).le ?_) (hc ε hε).le
      exact rhoSet_le (mem_insert _ _)
  · have hCe : 0 < 5 * C * Real.exp (Ψ z) := by positivity
    rw [show 5 * C * (rhoSet z S * Real.exp (Ψ z)) = rhoSet z S * (5 * C * Real.exp (Ψ z)) by ring,
      ← div_le_iff₀ hCe]
    refine le_csInf (insert_nonempty _ _) fun x hx ↦ (div_le_iff₀ hCe).2 ?_
    have hCe' : 0 < C * Real.exp (Ψ z) := by positivity
    rcases hx with rfl | ⟨w, hw, rfl⟩
    · linarith [hC1 z hz]
    · rcases le_total (OC.hypDist z w) 1 with h1 | h1
      · have h2 := mul_le_mul_of_nonneg_right (hypDist_le_five_mul_rho hz hw.1 h1) hCe'.le
        linarith [hC2 z hz w hw.1 hw.2]
      · have h2 := mul_le_mul_of_nonneg_right (one_le_five_mul_rho hz hw.1 h1) hCe'.le
        linarith [hC1 z hz]

end HMD
