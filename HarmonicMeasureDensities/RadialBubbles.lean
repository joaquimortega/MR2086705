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

/-- `log (1 / φ)` is bounded below by a positive constant on `(0, 1)`. -/
private theorem exists_le_log_inv (hφ : IsRadiusFunction φ) :
    ∃ m : ℝ, 0 < m ∧ ∀ t ∈ Ioo (0 : ℝ) 1, m ≤ Real.log (1 / φ t) := by
  obtain ⟨c, hc, h⟩ := hφ.bound
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hc0 : 0 < c := (hφ.pos _ hhalf).trans_le (h _ hhalf)
  refine ⟨-Real.log c, neg_pos.2 (Real.log_neg hc0 hc), fun t ht ↦ ?_⟩
  rw [one_div, Real.log_inv]
  exact neg_le_neg (Real.log_le_log (hφ.pos t ht) (h t ht))

private theorem log_inv_pos (hφ : IsRadiusFunction φ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < Real.log (1 / φ t) := by
  obtain ⟨m, hm, h⟩ := exists_le_log_inv hφ
  exact hm.trans_le (h t ht)

private theorem monotoneOn_log_inv (hφ : IsRadiusFunction φ) :
    MonotoneOn (fun t ↦ Real.log (1 / φ t)) (Ioo 0 1) := by
  intro x hx y hy hxy
  simp only [one_div, Real.log_inv]
  exact neg_le_neg (Real.log_le_log (hφ.pos y hy) (hφ.antitoneOn hx hy hxy))

/-- The points `1 - K⁻ʲ`, `j ≥ 1`, lie in `(0, 1)`. -/
private theorem one_sub_inv_pow_mem {K : ℝ} (hK : 1 < K) (j : ℕ) :
    1 - (K ^ (j + 1))⁻¹ ∈ Ioo (0 : ℝ) 1 := by
  have h1 : 1 < K ^ (j + 1) := one_lt_pow₀ hK j.succ_ne_zero
  have h2 : (K ^ (j + 1))⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  have h3 : 0 < (K ^ (j + 1))⁻¹ := inv_pos.2 (one_pos.trans h1)
  exact ⟨by linarith, by linarith⟩

private theorem monotone_one_sub_inv_pow {K : ℝ} (hK : 1 < K) :
    Monotone fun j : ℕ ↦ 1 - (K ^ j)⁻¹ := fun _ _ h ↦
  sub_le_sub_left (inv_anti₀ (pow_pos (one_pos.trans hK) _) (pow_le_pow_right₀ hK.le h)) 1

private theorem exists_lt_one_sub_inv_pow {K x : ℝ} (hK : 1 < K) (hx : x < 1) :
    ∃ n : ℕ, x < 1 - (K ^ n)⁻¹ := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.2 hx) (inv_lt_one_of_one_lt₀ hK)
  rw [inv_pow] at hn
  exact ⟨n, by linarith⟩

/-- `∫ dt / (1 - t)` over one of the intervals `[1 - K⁻ʲ, 1 - K⁻ʲ⁻¹)` is `log K`. -/
private theorem lintegral_Ico_inv_one_sub {K : ℝ} (hK : 1 < K) (j : ℕ) :
    ∫⁻ t in Ico (1 - (K ^ j)⁻¹) (1 - (K ^ (j + 1))⁻¹), ENNReal.ofReal (1 - t)⁻¹ =
      ENNReal.ofReal (Real.log K) := by
  set a := 1 - (K ^ j)⁻¹ with ha
  set b := 1 - (K ^ (j + 1))⁻¹ with hb
  have hab : a ≤ b := monotone_one_sub_inv_pow hK j.le_succ
  have hb1 : b < 1 := (one_sub_inv_pow_mem hK j).2
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 - t)⁻¹) (Icc a b) :=
    (continuousOn_const.sub continuousOn_id).inv₀ fun t ht ↦
      (sub_pos.2 (ht.2.trans_lt hb1)).ne'
  have hint : IntegrableOn (fun t : ℝ ↦ (1 - t)⁻¹) (Ico a b) :=
    hcont.integrableOn_Icc.mono_set Ico_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ico).2 (.of_forall fun t ht ↦
      inv_nonneg.2 (sub_nonneg.2 (ht.2.trans hb1).le)))]
  congr 1
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x⁻¹),
    integral_inv_of_pos (sub_pos.2 hb1) (sub_pos.2 (hab.trans_lt hb1))]
  congr 1
  rw [ha, hb, sub_sub_cancel, sub_sub_cancel, pow_succ]
  field_simp

/-- The integral over `[1 - 1/K, 1)` is finite if and only if the series of the integrals over the
dyadic-type blocks is finite; both are compared with `∑ 1 / log (1 / φ(1 - K⁻ʲ))`. -/
private theorem integrableOn_Ico_iff_summable (hφ : IsRadiusFunction φ) {K : ℝ} (hK : 1 < K)
    (hmeas : AEStronglyMeasurable (fun t ↦ 1 / ((1 - t) * Real.log (1 / φ t)))
      (volume.restrict (Ico (1 - (K ^ 1)⁻¹) 1))) :
    IntegrableOn (fun t ↦ 1 / ((1 - t) * Real.log (1 / φ t))) (Ico (1 - (K ^ 1)⁻¹) 1) ↔
      Summable fun j : ℕ ↦ 1 / Real.log (1 / φ (1 - (K ^ (j + 1))⁻¹)) := by
  set s : ℕ → ℝ := fun j ↦ 1 - (K ^ j)⁻¹
  set f : ℝ → ℝ := fun t ↦ 1 / ((1 - t) * Real.log (1 / φ t)) with hf
  set b : ℕ → ℝ := fun j ↦ 1 / Real.log (1 / φ (s (j + 1)))
  have hmem : ∀ j, s (j + 1) ∈ Ioo (0 : ℝ) 1 := one_sub_inv_pow_mem hK
  have hmono : Monotone s := monotone_one_sub_inv_pow hK
  have hL : ∀ j, 0 < Real.log (1 / φ (s (j + 1))) := fun j ↦ log_inv_pos hφ (hmem j)
  have hb0 : ∀ j, 0 ≤ b j := fun j ↦ (one_div_pos.2 (hL j)).le
  have hlK : 0 < Real.log K := Real.log_pos hK
  have hunion : (⋃ j, Ico (s (j + 1)) (s (j + 1 + 1))) = Ico (s 1) 1 := by
    refine Subset.antisymm (iUnion_subset fun j t ht ↦
      ⟨(hmono (Nat.le_add_left 1 j)).trans ht.1, ht.2.trans (hmem (j + 1)).2⟩) fun t ht ↦ ?_
    have hex : ∃ n, t < s (n + 1 + 1) := by
      obtain ⟨n, hn⟩ := exists_lt_one_sub_inv_pow hK ht.2
      exact ⟨n, hn.trans_le (hmono (show n ≤ n + 1 + 1 by lia))⟩
    classical
    refine mem_iUnion.2 ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    cases h : Nat.find hex with
    | zero => exact ht.1
    | succ n => exact not_lt.1 (Nat.find_min hex (show n < Nat.find hex by lia))
  have hpt : ∀ j, ∀ t ∈ Ico (s (j + 1)) (s (j + 1 + 1)),
      b (j + 1) * (1 - t)⁻¹ ≤ f t ∧ f t ≤ b j * (1 - t)⁻¹ := by
    intro j t ht
    have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨(hmem j).1.trans_le ht.1, ht.2.trans (hmem (j + 1)).2⟩
    have hft : f t = 1 / Real.log (1 / φ t) * (1 - t)⁻¹ := by
      rw [hf]
      simp only [one_div, mul_inv_rev]
    have h1 : 0 ≤ (1 - t)⁻¹ := inv_nonneg.2 (sub_nonneg.2 ht01.2.le)
    rw [hft]
    exact ⟨mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (log_inv_pos hφ ht01)
        (monotoneOn_log_inv hφ ht01 (hmem (j + 1)) ht.2.le)) h1,
      mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (hL j)
        (monotoneOn_log_inv hφ (hmem j) ht01 ht.1)) h1⟩
  have hconst : ∀ (j : ℕ) (β : ℝ), 0 ≤ β →
      ∫⁻ t in Ico (s (j + 1)) (s (j + 1 + 1)), ENNReal.ofReal (β * (1 - t)⁻¹) =
        ENNReal.ofReal (Real.log K) * ENNReal.ofReal β := by
    intro j β hβ
    simp_rw [ENNReal.ofReal_mul hβ]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ico_inv_one_sub hK,
      mul_comm]
  set I : ℕ → ℝ≥0∞ := fun j ↦ ∫⁻ t in Ico (s (j + 1)) (s (j + 1 + 1)), ENNReal.ofReal (f t)
  have hI : ∫⁻ t in Ico (s 1) 1, ENNReal.ofReal (f t) = ∑' j, I j := by
    rw [← hunion]
    refine lintegral_iUnion (fun _ ↦ measurableSet_Ico) ?_ _
    exact (pairwise_disjoint_on _).2 fun i j hij ↦ disjoint_left.2 fun t hi hj ↦
      (hi.2.trans_le ((hmono (show i + 1 + 1 ≤ j + 1 by lia)).trans hj.1)).false
  have hupper : ∀ j, I j ≤ ENNReal.ofReal (Real.log K) * ENNReal.ofReal (b j) := fun j ↦
    (setLIntegral_mono' measurableSet_Ico fun t ht ↦
      ENNReal.ofReal_le_ofReal (hpt j t ht).2).trans_eq (hconst j _ (hb0 j))
  have hlower : ∀ j, ENNReal.ofReal (Real.log K) * ENNReal.ofReal (b (j + 1)) ≤ I j := fun j ↦
    (hconst j _ (hb0 (j + 1))).symm.trans_le (setLIntegral_mono' measurableSet_Ico fun t ht ↦
      ENNReal.ofReal_le_ofReal (hpt j t ht).1)
  have hf0 : 0 ≤ᵐ[volume.restrict (Ico (s 1) 1)] f := by
    refine (ae_restrict_iff' measurableSet_Ico).2 (.of_forall fun t ht ↦ ?_)
    have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨(hmem 0).1.trans_le ht.1, ht.2⟩
    exact one_div_nonneg.2 (mul_nonneg (sub_nonneg.2 ht.2.le) (log_inv_pos hφ ht01).le)
  change Integrable f (volume.restrict (Ico (s 1) 1)) ↔ Summable b
  rw [Integrable, and_iff_right hmeas, hasFiniteIntegral_iff_ofReal hf0, hI]
  constructor
  · intro h
    have h' : ∑' j, ENNReal.ofReal (Real.log K) * ENNReal.ofReal (b (j + 1)) ≠ ∞ :=
      ((tsum_le_tsum hlower).trans_lt h).ne
    have h'' := (ENNReal.summable_toReal h').mul_left (Real.log K)⁻¹
    refine (summable_nat_add_iff 1).1 (h''.congr fun j ↦ ?_)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hlK.le, ENNReal.toReal_ofReal (hb0 _),
      inv_mul_cancel_left₀ hlK.ne']
  · intro h
    refine (tsum_le_tsum hupper).trans_lt ?_
    rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg hb0 h]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- **Equivalence of (2.1) and (2.2)** (p. 908), for every `K > 1`. -/
theorem integrableOn_iff_summable (hφ : IsRadiusFunction φ) {K : ℝ} (hK : 1 < K) :
    IntegrableOn (fun t ↦ 1 / ((1 - t) * Real.log (1 / φ t))) (Ioo 0 1) ↔
      Summable fun j : ℕ ↦ 1 / Real.log (1 / φ (1 - (K ^ (j + 1))⁻¹)) := by
  set s : ℝ := 1 - (K ^ 1)⁻¹
  have hs01 : s ∈ Ioo (0 : ℝ) 1 := one_sub_inv_pow_mem hK 0
  set f : ℝ → ℝ := fun t ↦ 1 / ((1 - t) * Real.log (1 / φ t)) with hf
  have hmeas : AEStronglyMeasurable f (volume.restrict (Ioo 0 1)) := by
    have hL : AEMeasurable (fun t ↦ Real.log (1 / φ t)) (volume.restrict (Ioo (0 : ℝ) 1)) :=
      aemeasurable_restrict_of_monotoneOn measurableSet_Ioo (monotoneOn_log_inv hφ)
    exact (aemeasurable_const.div
      ((aemeasurable_const.sub aemeasurable_id).mul hL)).aestronglyMeasurable
  have hsplit : Ioo (0 : ℝ) 1 = Ioo 0 s ∪ Ico s 1 := (Ioo_union_Ico_eq_Ioo hs01.1 hs01.2.le).symm
  have hsub : Ico s 1 ⊆ Ioo (0 : ℝ) 1 := fun t ht ↦ ⟨hs01.1.trans_le ht.1, ht.2⟩
  have hfirst : IntegrableOn f (Ioo 0 s) := by
    obtain ⟨m, hm, hle⟩ := exists_le_log_inv hφ
    have hs1 : 0 < 1 - s := sub_pos.2 hs01.2
    refine IntegrableOn.of_bound measure_Ioo_lt_top
      (hmeas.mono_set (Ioo_subset_Ioo_right hs01.2.le)) (1 / ((1 - s) * m)) ?_
    refine (ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun t ht ↦ ?_)
    have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hs01.2⟩
    have h1 : (1 - s) * m ≤ (1 - t) * Real.log (1 / φ t) :=
      mul_le_mul (sub_le_sub_left ht.2.le 1) (hle t ht01) hm.le (sub_nonneg.2 ht01.2.le)
    have h2 : 0 < (1 - s) * m := mul_pos hs1 hm
    rw [hf, Real.norm_of_nonneg (one_div_nonneg.2 (h2.le.trans h1))]
    exact one_div_le_one_div_of_le h2 h1
  rw [hsplit, integrableOn_union, and_iff_right hfirst]
  exact integrableOn_Ico_iff_summable hφ hK (hmeas.mono_set hsub)

/-- Summation over dyadic annuli: a nonnegative function on a separated sequence that is bounded by
`2⁻ʲ w_j` on the `j`-th annulus, with `w` summable, is summable. -/
private theorem summable_of_dyadic_le (hΛ : IsSeparatedSeq Λ) {g : ℂ → ℝ}
    (hg : ∀ a ∈ Λ, 0 ≤ g a) {w : ℕ → ℝ} (hw0 : ∀ j, 0 ≤ w j) (hw : Summable w)
    (h : ∀ a ∈ Λ, ∀ j : ℕ, 1 - (2 ^ j)⁻¹ ≤ ‖a‖ → ‖a‖ < 1 - (2 ^ (j + 1))⁻¹ →
      g a ≤ (2 ^ j)⁻¹ * w j) :
    Summable fun a : Λ ↦ g a := by
  obtain ⟨δ, hδ, hδ1, hsep⟩ := hΛ.exists_sepBy
  obtain ⟨C, hC, hcard⟩ := exists_card_le hδ hδ1
  have hex : ∀ a : Λ, ∃ n : ℕ, (2 : ℝ) ^ n ≤ (1 - ‖(a : ℂ)‖)⁻¹ ∧
      (1 - ‖(a : ℂ)‖)⁻¹ < 2 ^ (n + 1) := fun a ↦ by
    have h1 := mem_ball_zero_iff.1 (hΛ.subset a.property)
    refine exists_nat_pow_near ((one_le_inv₀ (sub_pos.2 h1)).2 ?_) one_lt_two
    exact sub_le_self 1 (norm_nonneg _)
  choose J hJ using hex
  have hJb : ∀ a : Λ, 1 - (2 ^ J a)⁻¹ ≤ ‖(a : ℂ)‖ ∧ ‖(a : ℂ)‖ < 1 - (2 ^ (J a + 1))⁻¹ := by
    intro a
    have h1 : 0 < 1 - ‖(a : ℂ)‖ := sub_pos.2 (mem_ball_zero_iff.1 (hΛ.subset a.property))
    have e1 := (le_inv_comm₀ (by positivity) h1).1 (hJ a).1
    have e2 := (inv_lt_comm₀ h1 (by positivity)).1 (hJ a).2
    exact ⟨by linarith, by linarith⟩
  refine summable_of_sum_le (c := 2 * C * ∑' j, w j) (fun a ↦ hg a a.property) fun F ↦ ?_
  rw [← Finset.sum_fiberwise_of_maps_to (t := F.image J) (g := J)
    fun a ha ↦ Finset.mem_image_of_mem J ha]
  have hblock : ∀ j, ∑ a ∈ F with J a = j, g a ≤ 2 * C * w j := by
    intro j
    set G := F.filter fun a ↦ J a = j
    have hGJ : ∀ a ∈ G, J a = j := fun a ha ↦ (Finset.mem_filter.1 ha).2
    set s : ℝ := 1 - (2 ^ (j + 1))⁻¹ with hs
    have hs01 : s ∈ Ioo (0 : ℝ) 1 := one_sub_inv_pow_mem one_lt_two j
    have hcardG : (G.card : ℝ) ≤ C / (1 - s) := by
      have := hcard (G.map (Function.Embedding.subtype _)) (hsep.mono (by simp)) s
        ⟨hs01.1.le, hs01.2⟩ (by
          simp only [Finset.mem_map, Function.Embedding.coe_subtype]
          rintro x ⟨a, ha, rfl⟩
          exact (hGJ a ha ▸ (hJb a).2).le)
      simpa using this
    have hle : ∀ a ∈ G, g a ≤ (2 ^ j)⁻¹ * w j := fun a ha ↦
      h a a.property j (hGJ a ha ▸ (hJb a).1) (hGJ a ha ▸ (hJb a).2)
    refine (Finset.sum_le_card_nsmul G _ _ hle).trans ?_
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcardG
      (mul_nonneg (by positivity) (hw0 j))).trans_eq ?_
    rw [hs, sub_sub_cancel, pow_succ]
    field_simp
  refine (Finset.sum_le_sum fun j _ ↦ hblock j).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hw.sum_le_tsum _ fun j _ ↦ hw0 j) (by positivity)

/-- The nonzero points of a separated sequence stay away from `0`. -/
private theorem exists_le_norm_of_ne_zero (hΛ : IsSeparatedSeq Λ) :
    ∃ m : ℝ, 0 < m ∧ ∀ a ∈ Λ, a ≠ 0 → m ≤ ‖a‖ := by
  have hfin : {a | a ∈ Λ ∩ closedBall 0 (1 / 2) ∧ a ≠ 0}.Finite :=
    (hΛ.finite_inter_closedBall (by norm_num)).subset fun _ h ↦ h.1
  have h : ∀ T : Set ℂ, T.Finite → (∀ a ∈ T, a ≠ 0) → ∃ m : ℝ, 0 < m ∧ ∀ a ∈ T, m ≤ ‖a‖ := by
    intro T hT
    refine hT.induction_on (motive := fun T _ ↦ (∀ a ∈ T, a ≠ 0) →
      ∃ m : ℝ, 0 < m ∧ ∀ a ∈ T, m ≤ ‖a‖) _ (fun _ ↦ ⟨1, one_pos, by simp⟩) ?_
    intro x T _ _ ih hne
    obtain ⟨m, hm, hle⟩ := ih fun a ha ↦ hne a (mem_insert_of_mem x ha)
    refine ⟨min m ‖x‖, lt_min hm (norm_pos_iff.2 (hne x (mem_insert x T))), fun a ha ↦ ?_⟩
    rcases mem_insert_iff.1 ha with rfl | ha
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hle a ha)
  obtain ⟨m, hm, hle⟩ := h _ hfin fun a ha ↦ ha.2
  refine ⟨min m (1 / 2), lt_min hm (by norm_num), fun a ha ha0 ↦ ?_⟩
  rcases le_or_gt ‖a‖ (1 / 2) with h2 | h2
  · exact (min_le_left _ _).trans (hle a ⟨⟨ha, mem_closedBall_zero_iff.2 h2⟩, ha0⟩)
  · exact (min_le_right _ _).trans h2.le

private theorem norm_mem_Ioo (hΛ : Λ ⊆ 𝔻) (h0 : (0 : ℂ) ∉ Λ) {a : ℂ} (ha : a ∈ Λ) :
    ‖a‖ ∈ Ioo (0 : ℝ) 1 :=
  ⟨norm_pos_iff.2 (ne_of_mem_of_not_mem ha h0), mem_ball_zero_iff.1 (hΛ ha)⟩

/-- Sufficiency: the series of the union bound converges at `0`. -/
theorem summable_green_zero (hΛ : IsSeparatedSeq Λ) (h0 : (0 : ℂ) ∉ Λ) (hφ : IsRadiusFunction φ)
    (hI : IntegrableOn (fun t ↦ 1 / ((1 - t) * Real.log (1 / φ t))) (Ioo 0 1)) :
    Summable fun a : Λ ↦ green a 0 / Real.log (1 / φ ‖(a : ℂ)‖) := by
  obtain ⟨m, hm, hm'⟩ := exists_le_norm_of_ne_zero hΛ
  obtain ⟨M, hM, hM'⟩ := exists_le_log_inv hφ
  have hb := (integrableOn_iff_summable hφ one_lt_two).1 hI
  set w : ℕ → ℝ := fun j ↦
    if j = 0 then 1 / M else 1 / Real.log (1 / φ (1 - (2 ^ j)⁻¹))
  have hwsucc : ∀ j, w (j + 1) = 1 / Real.log (1 / φ (1 - (2 ^ (j + 1))⁻¹)) := fun j ↦
    ite_eq_right j.succ_ne_zero
  have hw0 : ∀ j, 0 ≤ w j := by
    rintro (_ | j)
    · exact (one_div_pos.2 hM).le
    · rw [hwsucc]
      exact (one_div_pos.2 (log_inv_pos hφ (one_sub_inv_pow_mem one_lt_two j))).le
  have hw : Summable w :=
    (summable_nat_add_iff 1).1 (hb.congr fun j ↦ (hwsucc j).symm)
  refine summable_of_dyadic_le (g := fun a ↦ green a 0 / Real.log (1 / φ ‖a‖)) hΛ
    (fun a ha ↦ ?_) (w := fun j ↦ m⁻¹ * w j)
    (fun j ↦ mul_nonneg (inv_nonneg.2 hm.le) (hw0 j)) (hw.mul_left _) fun a ha j hj _ ↦ ?_
  · exact div_nonneg (green_nonneg (hΛ.subset ha) (by simp))
      (log_inv_pos hφ (norm_mem_Ioo hΛ.subset h0 ha)).le
  have ha01 := norm_mem_Ioo hΛ.subset h0 ha
  have hL := log_inv_pos hφ ha01
  have hma : m ≤ ‖a‖ := hm' a ha (ne_of_mem_of_not_mem ha h0)
  have hG : green a 0 ≤ (2 ^ j)⁻¹ * m⁻¹ := by
    rw [green, rho_zero_right]
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.2 ha01.1)
    rw [Real.log_inv] at h1
    refine h1.trans ?_
    have e : ‖a‖⁻¹ - 1 = (1 - ‖a‖) * ‖a‖⁻¹ := by
      rw [sub_mul, one_mul, mul_inv_cancel₀ ha01.1.ne']
    rw [e]
    exact mul_le_mul (by linarith) (inv_anti₀ hm hma) (inv_nonneg.2 ha01.1.le) (by positivity)
  have hinv : 1 / Real.log (1 / φ ‖a‖) ≤ w j := by
    cases j with
    | zero => exact one_div_le_one_div_of_le hM (hM' _ ha01)
    | succ n =>
      rw [hwsucc]
      have hs := one_sub_inv_pow_mem one_lt_two n
      exact one_div_le_one_div_of_le (log_inv_pos hφ hs) (monotoneOn_log_inv hφ hs ha01 hj)
  rw [div_eq_mul_one_div, ← mul_assoc]
  exact mul_le_mul hG hinv (one_div_nonneg.2 hL.le) (by positivity)

private theorem one_sub_rho_sq_le {a z : ℂ} (ha : a ∈ 𝔻) (hz : z ∈ 𝔻) :
    1 - rho a z ^ 2 ≤ 4 * (1 - ‖z‖) / (1 - ‖a‖) := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.1 ha
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have ha0 := norm_nonneg a
  have hd : 1 - ‖a‖ ≤ ‖1 - z * conj a‖ := by
    refine le_trans ?_ (norm_sub_norm_le _ _)
    rw [norm_one, norm_mul, norm_conj]
    exact sub_le_sub_left (mul_le_of_le_one_left ha0 hz1.le) 1
  have h1a : 0 < 1 - ‖a‖ := sub_pos.2 ha1
  have hz2 : 0 ≤ 1 - ‖z‖ ^ 2 := (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz1).le
  have ha2 : 0 ≤ 1 - ‖a‖ ^ 2 := (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha1).le
  rw [one_sub_rho_sq ha hz]
  refine (div_le_div_of_nonneg_left (mul_nonneg ha2 hz2) (pow_pos h1a 2)
    (pow_le_pow_left₀ h1a.le hd 2)).trans ?_
  rw [div_le_div_iff₀ (pow_pos h1a 2) h1a]
  have h2 : (1 + ‖a‖) * (1 + ‖z‖) ≤ 4 :=
    (mul_le_mul (by linarith : 1 + ‖a‖ ≤ 2) (by linarith : 1 + ‖z‖ ≤ 2)
      (by positivity) zero_le_two).trans_eq (by norm_num)
  have h3 : 0 ≤ (1 - ‖z‖) * (1 - ‖a‖) ^ 2 := mul_nonneg (sub_nonneg.2 hz1.le) (sq_nonneg _)
  calc (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) * (1 - ‖a‖)
      = (1 + ‖a‖) * (1 + ‖z‖) * ((1 - ‖z‖) * (1 - ‖a‖) ^ 2) := by ring
    _ ≤ 4 * ((1 - ‖z‖) * (1 - ‖a‖) ^ 2) := mul_le_mul_of_nonneg_right h2 h3
    _ = 4 * (1 - ‖z‖) * (1 - ‖a‖) ^ 2 := by ring

/-- The Green function is small near the unit circle, uniformly on circles. -/
private theorem green_le_of_near_sphere {a z : ℂ} (ha : a ∈ 𝔻) (hz : z ∈ 𝔻)
    (h : 4 * (1 - ‖z‖) / (1 - ‖a‖) ≤ 1 / 2) :
    green a z ≤ 8 * (1 - ‖z‖) / (1 - ‖a‖) := by
  have h1 := (one_sub_rho_sq_le ha hz).trans h
  have h2 : (1 / 2 : ℝ) ≤ rho a z := by
    have := rho_nonneg a z
    nlinarith
  refine (green_le_of_le_rho ha hz (by norm_num) h2).trans ?_
  calc (1 - rho a z ^ 2) / (1 / 2) = 2 * (1 - rho a z ^ 2) := by ring
    _ ≤ 2 * (4 * (1 - ‖z‖) / (1 - ‖a‖)) := by linarith [one_sub_rho_sq_le ha hz]
    _ = 8 * (1 - ‖z‖) / (1 - ‖a‖) := by ring

/-- The circle average of the Green function is at most its value at the centre. -/
private theorem lintegral_green_circle_le {a : ℂ} (ha : a ∈ 𝔻) (ha0 : a ≠ 0) {s L : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hsa : s ≠ ‖a‖) (hL : 0 < L) :
    ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal (green a (circleMap 0 s θ) / L) ≤
      ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (green a 0 / L) := by
  have hsph : ∀ z ∈ sphere (0 : ℂ) |s|, z ∈ 𝔻 ∧ z - a ≠ 0 := by
    intro z hz
    rw [abs_of_pos hs, mem_sphere_zero_iff_norm] at hz
    refine ⟨mem_ball_zero_iff.2 (hz.trans_lt hs1), sub_ne_zero.2 fun e ↦ hsa ?_⟩
    rw [← hz, e]
  have hden : ∀ z ∈ closedBall (0 : ℂ) |s|, 1 - conj a * z ≠ 0 := by
    intro z hz
    rw [abs_of_pos hs] at hz
    exact TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      ((mem_closedBall_zero_iff.1 hz).trans hs1.le) (mem_ball_zero_iff.1 ha)
  set f : ℂ → ℝ := fun z ↦ Real.log ‖1 - conj a * z‖ with hf
  set g : ℂ → ℝ := fun z ↦ Real.log ‖z - a‖ with hg
  have hfh : HarmonicOnNhd f (closedBall 0 |s|) := fun z hz ↦
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).harmonicAt_log_norm (hden z hz)
  have hfc : CircleIntegrable f 0 s := by
    refine ContinuousOn.circleIntegrable' fun z hz ↦ ?_
    exact (hfh z (sphere_subset_closedBall hz)).1.continuousAt.continuousWithinAt
  have hgc : CircleIntegrable g 0 s := by
    refine ContinuousOn.circleIntegrable' ?_
    exact ((continuousOn_id.sub continuousOn_const).norm).log fun z hz ↦
      norm_ne_zero_iff.2 (hsph z hz).2
  have heq : EqOn (green a) (f - g) (sphere 0 |s|) := by
    intro z hz
    have h1 := hden z (sphere_subset_closedBall hz)
    rw [Pi.sub_apply, green, rho, norm_div, mul_comm z, norm_sub_rev a,
      Real.log_div (norm_ne_zero_iff.2 (hsph z hz).2) (norm_ne_zero_iff.2 h1), neg_sub]
  have hGc : CircleIntegrable (green a) 0 s := by
    refine ContinuousOn.circleIntegrable' ?_
    refine (continuousOn_green ha).mono fun z hz ↦ ⟨?_, fun e ↦ (hsph z hz).2 ?_⟩
    · exact ball_subset_closedBall (hsph z hz).1
    · rw [mem_singleton_iff.1 e, sub_self]
  have havg : Real.circleAverage (green a) 0 s ≤ green a 0 := by
    rw [Real.circleAverage_congr_sphere heq, Real.circleAverage_sub hfc hgc,
      InnerProductSpace.HarmonicOnNhd.circleAverage_eq hfh, hg,
      circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hs.ne']
    have h1 : Real.log ‖a‖ ≤ Real.log s + Real.posLog (s⁻¹ * ‖(0 : ℂ) - a‖) := by
      rw [zero_sub, norm_neg]
      have h2 : Real.log (s⁻¹ * ‖a‖) ≤ Real.posLog (s⁻¹ * ‖a‖) := le_max_right _ _
      rw [Real.log_mul (inv_ne_zero hs.ne') (norm_ne_zero_iff.2 ha0), Real.log_inv] at h2
      linarith
    simp only [hf, mul_zero, sub_zero, norm_one, Real.log_one, green, rho_zero_right]
    linarith
  have h0 : ∀ θ, 0 ≤ green a (circleMap 0 s θ) / L := fun θ ↦ by
    refine div_nonneg (green_nonneg ha (ball_subset_closedBall (hsph _ ?_).1)) hL.le
    exact circleMap_mem_sphere' 0 s θ
  have hint : IntegrableOn (fun θ ↦ green a (circleMap 0 s θ) / L) (Ioc 0 (2 * Real.pi)) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).1 hGc).div_const L
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall h0),
    ← ENNReal.ofReal_mul Real.two_pi_pos.le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_div, ← intervalIntegral.integral_of_le Real.two_pi_pos.le, mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ hL.le
  rw [Real.circleAverage_def, smul_eq_mul, inv_mul_le_iff₀ Real.two_pi_pos] at havg
  exact havg

/-- On a circle of radius different from all `|a i|`, a series `∑ G_{a i} / L_i` that is small at
the centre is small at some point. -/
private theorem exists_circle_tsum_le {ι : Type*} [Countable ι] {a : ι → ℂ} {L : ι → ℝ} {s : ℝ}
    (ha : ∀ i, a i ∈ 𝔻) (ha0 : ∀ i, a i ≠ 0) (hs : 0 < s) (hs1 : s < 1)
    (hsa : ∀ i, s ≠ ‖a i‖) (hL : ∀ i, 0 < L i) (hsum : Summable fun i ↦ green (a i) 0 / L i)
    (htail : ∑' i, green (a i) 0 / L i < 1 / 8) :
    ∃ θ : ℝ, ∑' i, ENNReal.ofReal (green (a i) (circleMap 0 s θ) / L i) ≤
      ENNReal.ofReal (1 / 4) := by
  have hmeas : ∀ i, Measurable fun θ ↦ ENNReal.ofReal (green (a i) (circleMap 0 s θ) / L i) := by
    intro i
    have : Measurable fun z : ℂ ↦ green (a i) z := by
      unfold green rho
      fun_prop
    exact ((this.comp (continuous_circleMap 0 s).measurable).div_const _).ennreal_ofReal
  have hterm : ∀ i, ∫⁻ θ in Ioc 0 (2 * Real.pi),
      ENNReal.ofReal (green (a i) (circleMap 0 s θ) / L i) ≤
        ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (green (a i) 0 / L i) := fun i ↦
    lintegral_green_circle_le (ha i) (ha0 i) hs hs1 (hsa i) (hL i)
  have hTint : ∫⁻ θ in Ioc 0 (2 * Real.pi),
      ∑' i, ENNReal.ofReal (green (a i) (circleMap 0 s θ) / L i) ≤
        ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (1 / 8) := by
    rw [lintegral_tsum fun i ↦ (hmeas i).aemeasurable]
    refine (tsum_le_tsum hterm).trans ?_
    rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg
      (fun i ↦ div_nonneg (green_nonneg (ha i) (by simp)) (hL i).le) hsum]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal htail.le) _
  by_contra! h
  have h1 : ENNReal.ofReal (1 / 4) * ENNReal.ofReal (2 * Real.pi) ≤
      ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (1 / 8) := by
    refine le_trans ?_ hTint
    refine le_of_eq_of_le ?_ (setLIntegral_mono' measurableSet_Ioc fun θ _ ↦ (h θ).le)
    rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
  rw [mul_comm, ENNReal.mul_le_mul_iff_right
    (by simpa using Real.pi_pos) ENNReal.ofReal_ne_top,
    ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h1
  norm_num at h1

/-- A circle, of radius different from all `|a|`, on which the finitely many terms in `F` of the
series of the union bound add up to at most `1/4`. -/
private theorem exists_good_radius (hΛ : IsSeparatedSeq Λ) {L : Λ → ℝ} (hL : ∀ a, 0 < L a)
    (F : Finset Λ) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ (∀ a ∈ Λ, s ≠ ‖a‖) ∧ ∀ z : ℂ, ‖z‖ = s →
      ∑ a ∈ F, green a z / L a ≤ 1 / 4 := by
  have hev : ∀ᶠ s : ℝ in 𝓝 1, 0 < s ∧ (∀ a ∈ F, 4 * (1 - s) / (1 - ‖(a : ℂ)‖) < 1 / 2) ∧
      ∑ a ∈ F, 8 * (1 - s) / (1 - ‖(a : ℂ)‖) / L a < 1 / 4 := by
    refine (eventually_gt_nhds one_pos).and (Filter.Eventually.and ?_ ?_)
    · refine (eventually_all_finset F).2 fun a _ ↦ ?_
      refine Tendsto.eventually_lt_const (v := 0) (by norm_num) ?_
      exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
    · refine Tendsto.eventually_lt_const (v := 0) (by norm_num) ?_
      exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
  obtain ⟨l, hl, hsub⟩ := exists_Ioc_subset_of_mem_nhds' hev zero_lt_one
  obtain ⟨s, hs, hls⟩ := ((hΛ.countable.image norm).dense_compl ℝ).exists_between hl.2
  have h := hsub ⟨hls.1, hls.2.le⟩
  refine ⟨s, h.1, hls.2, fun a ha e ↦ hs ⟨a, ha, e.symm⟩, fun z hz ↦ ?_⟩
  refine (Finset.sum_le_sum fun a ha ↦ ?_).trans h.2.2.le
  refine div_le_div_of_nonneg_right ?_ (hL a).le
  rw [← hz]
  refine green_le_of_near_sphere (hΛ.subset a.property) (mem_ball_zero_iff.2 (hz.trans_lt hls.2)) ?_
  rw [hz]
  exact (h.2.1 a ha).le

/-- Sufficiency: if the integral converges, `ω(z, ∂𝔻, Ω) > 0` for some `z`. -/
theorem exists_harmonicMeasure_pos (hΛ : IsSeparatedSeq Λ) (h0 : (0 : ℂ) ∉ Λ)
    (hφ : IsRadiusFunction φ)
    (hI : IntegrableOn (fun t ↦ 1 / ((1 - t) * Real.log (1 / φ t))) (Ioo 0 1)) :
    ∃ z ∈ radialChampagne Λ φ,
      0 < (harmonicMeasure (radialChampagne Λ φ) z).real (sphere (0 : ℂ) 1) := by
  obtain ⟨c, hc, hbd⟩ := hφ.bound
  have h01 : ∀ a ∈ Λ, ‖a‖ ∈ Ioo (0 : ℝ) 1 := fun a ha ↦ norm_mem_Ioo hΛ.subset h0 ha
  set L : Λ → ℝ := fun a ↦ Real.log (1 / φ ‖(a : ℂ)‖)
  have hL : ∀ a, 0 < L a := fun a ↦ log_inv_pos hφ (h01 a a.property)
  have : Countable Λ := hΛ.countable.to_subtype
  have hsum := summable_green_zero hΛ h0 hφ hI
  obtain ⟨F, hF⟩ := ((tendsto_tsum_compl_atTop_zero fun a : Λ ↦ green a 0 / L a).eventually_lt_const
    (show (0 : ℝ) < 1 / 8 by norm_num)).exists
  obtain ⟨s, hs, hs1, hsa, hfin⟩ := exists_good_radius hΛ hL F
  obtain ⟨θ, hθ⟩ := exists_circle_tsum_le (ι := {a : Λ // a ∉ F}) (a := fun a ↦ a.val.val)
    (L := fun a ↦ L a.val) (fun a ↦ hΛ.subset a.val.property)
    (fun a ↦ ne_of_mem_of_not_mem a.val.property h0) hs hs1 (fun a ↦ hsa _ a.val.property)
    (fun a ↦ hL a.val) (hsum.subtype _) hF
  set z := circleMap 0 s θ with hz
  have hzs : ‖z‖ = s := by rw [hz, norm_circleMap_zero, abs_of_pos hs]
  have hzD : z ∈ 𝔻 := mem_ball_zero_iff.2 (hzs.trans_lt hs1)
  have hS : ∑' a : Λ, ENNReal.ofReal (green a z / L a) ≤ ENNReal.ofReal (1 / 2) := by
    rw [← sum_add_tsum_compl F fun a : Λ ↦ ENNReal.ofReal (green a z / L a),
      show (1 / 2 : ℝ) = 1 / 4 + 1 / 4 by norm_num,
      ENNReal.ofReal_add (by norm_num) (by norm_num)]
    refine add_le_add ?_ hθ
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦
      div_nonneg (green_nonneg (hΛ.subset a.property) (ball_subset_closedBall hzD)) (hL a).le]
    exact ENNReal.ofReal_le_ofReal (hfin z hzs)
  have hzΩ : z ∈ radialChampagne Λ φ := by
    refine mem_champagne.2 ⟨hzD, fun a ha ↦ lt_of_not_ge fun hle ↦ ?_⟩
    have hza : a ≠ z := fun e ↦ hsa a ha (by rw [e, hzs])
    have hρ := rho_pos (hΛ.subset ha) (ball_subset_closedBall hzD) hza
    have hG : L ⟨a, ha⟩ ≤ green a z := by
      change Real.log (1 / φ ‖a‖) ≤ -Real.log (rho a z)
      rw [one_div, Real.log_inv]
      exact neg_le_neg (Real.log_le_log hρ hle)
    have h1 : ENNReal.ofReal 1 ≤ ENNReal.ofReal (1 / 2) :=
      (ENNReal.ofReal_le_ofReal ((one_le_div (hL ⟨a, ha⟩)).2 hG)).trans
        ((le_tsum (f := fun b : Λ ↦ ENNReal.ofReal (green b z / L b)) ⟨a, ha⟩).trans hS)
    rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h1
    norm_num at h1
  refine ⟨z, hzΩ, ?_⟩
  have h := (one_sub_harmonicMeasure_champagne_le hΛ hc (fun a ha ↦ hφ.pos _ (h01 a ha))
    (fun a ha ↦ hbd _ (h01 a ha)) hzΩ).trans hS
  rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h
  change 0 < (harmonicMeasure (champagne Λ fun a ↦ φ ‖a‖) z).real (sphere (0 : ℂ) 1)
  linarith

/-- One step of the iteration in the proof of necessity: a bubble that is met before the circle
`|z| = σ` decreases the bound for the harmonic measure of the exterior boundary by a fixed
factor. -/
private theorem necessity_step {S : Set ℂ} {r : ℂ → ℝ} {a : ℂ} {u : ℂ → ℝ}
    {c σ L c₁ M : ℝ} (hS : IsSeparatedSeq S) (hc : c < 1) (hr0 : ∀ b ∈ S, 0 < r b)
    (hr : ∀ b ∈ S, r b ≤ c) (hu : HarmonicOnNhd u (champagne S r))
    (huc : ContinuousOn u (closure (champagne S r)))
    (hu0 : ∀ z ∈ closure (champagne S r), ∀ b ∈ S, rho b z = r b → u z = 0)
    (hσ : σ < 1) (ha : a ∈ S) (hL : 0 < L) (haL : -Real.log (r a) ≤ L) (hc₁ : 0 ≤ c₁)
    (hfar : ∀ z ∈ 𝔻, ‖z‖ = σ → green a z ≤ c₁ / 2) (hM : 0 ≤ M)
    (huM : ∀ z ∈ champagne S r, ‖z‖ ≤ σ → u z ≤ M)
    {z₀ : ℂ} (hz₀ : z₀ ∈ champagne S r) (hz₀σ : ‖z₀‖ < σ) (hz₀a : c₁ ≤ green a z₀) :
    u z₀ ≤ M * (1 - c₁ / (2 * L)) := by
  set D := champagne S r ∩ ball 0 σ
  have hDo : IsOpen D := (isOpen_champagne hS hc hr).inter isOpen_ball
  have hDb : Bornology.IsBounded D := isBounded_ball.subset inter_subset_right
  have haD := hS.subset ha
  have hcl : closure D ⊆ closure (champagne S r) := closure_mono inter_subset_left
  have hclσ : closure D ⊆ closedBall 0 σ :=
    closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall
  have hne : ∀ z ∈ closure D, a ≠ z := by
    rintro z hz rfl
    have h := le_rho_of_mem_closure hS.subset ha (hcl hz)
    rw [rho_self] at h
    exact (hr0 a ha).not_ge h
  have hsub1 : closure D ⊆ closedBall (0 : ℂ) 1 \ {a} := fun z hz ↦
    ⟨closedBall_subset_closedBall hσ.le (hclσ hz), (hne z hz).symm⟩
  set w : ℂ → ℝ := fun z ↦ M * (1 - (green a z - c₁ / 2) / L) with hw
  have hwh : HarmonicOnNhd w D := by
    have h : HarmonicOnNhd (fun z ↦ (M * (1 + c₁ / 2 / L)) - (M / L) • green a z) D := by
      refine HarmonicOnNhd.sub (fun _ _ ↦ harmonicAt_const _)
        (HarmonicOnNhd.const_smul (c := M / L) fun z hz ↦ ?_)
      exact harmonicOnNhd_green haD z
        ⟨(mem_champagne.1 hz.1).1, (hne z (subset_closure hz)).symm⟩
    have e : w = fun z ↦ (M * (1 + c₁ / 2 / L)) - (M / L) • green a z := by
      funext z
      simp only [hw, smul_eq_mul]
      ring
    rwa [e]
  have hwc : ContinuousOn w (closure D) :=
    continuousOn_const.mul (continuousOn_const.sub
      ((((continuousOn_green haD).mono hsub1).sub continuousOn_const).div_const _))
  have hfr : ∀ z ∈ frontier D, u z ≤ w z := by
    intro z hz
    rw [hDo.frontier_eq] at hz
    have hzcl := hcl hz.1
    have hzσ : ‖z‖ ≤ σ := mem_closedBall_zero_iff.1 (hclσ hz.1)
    have hbdry : z ∉ champagne S r → u z = 0 := by
      intro hzn
      have hzf : z ∈ frontier (champagne S r) := by
        rw [(isOpen_champagne hS hc hr).frontier_eq]
        exact ⟨hzcl, hzn⟩
      rcases mem_frontier_champagne hS hc hr hzf with h | ⟨_, b, hb, he⟩
      · exact absurd (mem_sphere_zero_iff_norm.1 h) (hzσ.trans_lt hσ).ne
      · exact hu0 z hzcl b hb he
    rcases hzσ.lt_or_eq with h | h
    · rw [hbdry fun h' ↦ hz.2 ⟨h', mem_ball_zero_iff.2 h⟩]
      have hle := le_rho_of_mem_closure hS.subset ha hzcl
      have hG : green a z ≤ L :=
        (neg_le_neg (Real.log_le_log (hr0 a ha) hle)).trans haL
      refine mul_nonneg hM (sub_nonneg.2 ((div_le_one hL).2 ?_))
      linarith
    · have hzD : z ∈ 𝔻 := mem_ball_zero_iff.2 (h.trans_lt hσ)
      have huz : u z ≤ M := by
        by_cases hz' : z ∈ champagne S r
        · exact huM z hz' hzσ
        · rw [hbdry hz']
          exact hM
      refine huz.trans (le_mul_of_one_le_right hM ?_)
      have : (green a z - c₁ / 2) / L ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hfar z hzD h)) hL.le
      linarith
  have h := le_of_le_frontier hDo hDb (hu.mono inter_subset_left) (huc.mono hcl) hwh hwc hfr z₀
    (subset_closure ⟨hz₀, mem_ball_zero_iff.2 hz₀σ⟩)
  refine h.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ 1) hM)
  rw [← div_div]
  exact div_le_div_of_nonneg_right (by linarith) hL.le

/-- The constant `K` of the proof of necessity: for a covering radius `r₀`, the next bubble met
by a point of `|z| ≤ 1 - K⁻ʲ` lies in `|a| < 1 - K⁻ʲ⁻¹` and is far from the circle
`|z| = 1 - K⁻ʲ⁻¹`. -/
private theorem exists_scale {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀1 : r₀ < 1) :
    ∃ K : ℝ, 1 < K ∧ ∀ j : ℕ, ∀ z₀ ∈ 𝔻, ∀ a ∈ 𝔻, ‖z₀‖ ≤ 1 - (K ^ j)⁻¹ → rho a z₀ ≤ r₀ →
      ‖a‖ < 1 - (K ^ (j + 1))⁻¹ ∧
        ∀ z ∈ 𝔻, ‖z‖ = 1 - (K ^ (j + 1))⁻¹ → green a z ≤ -Real.log r₀ / 2 := by
  set c₁ := -Real.log r₀
  have hc0 : 0 < c₁ := neg_pos.2 (Real.log_neg hr₀ hr₀1)
  set d := 1 - r₀
  have hd0 : 0 < d := sub_pos.2 hr₀1
  set K := max (16 / d) (32 / (d * c₁))
  have hK16 : 16 ≤ K * d := (div_le_iff₀ hd0).1 (le_max_left _ _)
  have hKc : 32 ≤ K * (d * c₁) := (div_le_iff₀ (mul_pos hd0 hc0)).1 (le_max_right _ _)
  have hK1 : 1 < K := by
    refine lt_of_lt_of_le ?_ (le_max_left _ _)
    rw [one_lt_div hd0]
    linarith
  have hK0 : 0 < K := one_pos.trans hK1
  refine ⟨K, hK1, fun j z₀ hz₀ a ha hz hρ ↦ ?_⟩
  set e := (K ^ (j + 1))⁻¹ with he
  have he0 : 0 < e := inv_pos.2 (pow_pos hK0 _)
  have hej : (K ^ j)⁻¹ = K * e := by
    rw [he, pow_succ, mul_inv, mul_comm (K ^ j)⁻¹, mul_inv_cancel_left₀ hK0.ne']
  have h1a : K * d / 2 * e ≤ 1 - ‖a‖ := by
    have h := one_sub_norm_ge hz₀ ha
    rw [rho_comm] at h
    refine le_trans ?_ h
    have h2 : d / 2 ≤ (1 - rho a z₀) / (1 + rho a z₀) :=
      div_le_div₀ (by linarith) (by linarith) (by linarith [rho_nonneg a z₀]) (by linarith)
    have h3 : K * e ≤ 1 - ‖z₀‖ := by
      rw [← hej]
      linarith
    calc K * d / 2 * e = (K * e) * (d / 2) := by ring
      _ ≤ (1 - ‖z₀‖) * ((1 - rho a z₀) / (1 + rho a z₀)) :=
        mul_le_mul h3 h2 (by positivity) ((mul_pos hK0 he0).le.trans h3)
  have h1a0 : 0 < 1 - ‖a‖ := sub_pos.2 (mem_ball_zero_iff.1 ha)
  refine ⟨?_, fun z hzD hzn ↦ ?_⟩
  · have : e < K * d / 2 * e := lt_mul_of_one_lt_left he0 (by linarith)
    linarith
  have h4 : 4 * (1 - ‖z‖) / (1 - ‖a‖) ≤ 8 / (K * d) := by
    rw [hzn, sub_sub_cancel, div_le_div_iff₀ h1a0 (mul_pos hK0 hd0)]
    linear_combination 8 * h1a
  have h5 : 8 / (K * d) ≤ 1 / 2 := by
    rw [div_le_iff₀ (mul_pos hK0 hd0)]
    linarith
  refine (green_le_of_near_sphere ha hzD (h4.trans h5)).trans ?_
  have h6 : 8 * (1 - ‖z‖) / (1 - ‖a‖) = 2 * (4 * (1 - ‖z‖) / (1 - ‖a‖)) := by ring
  have h7 : 2 * (8 / (K * d)) ≤ c₁ / 2 := by
    rw [mul_div_assoc', div_le_iff₀ (mul_pos hK0 hd0)]
    linear_combination (1 / 2 : ℝ) * hKc
  rw [h6]
  exact (mul_le_mul_of_nonneg_left h4 zero_le_two).trans h7

/-- Under the hypotheses of the necessity part, the radii are positive and bounded away from `1`,
also for a bubble centred at `0`. -/
private theorem exists_radius_bound (hΛ : Λ ⊆ 𝔻) (hφ : IsRadiusFunction φ)
    (h0 : (0 : ℂ) ∈ Λ → φ 0 < 1 ∧ ∀ t ∈ Ioo (0 : ℝ) 1, φ t ≤ φ 0) :
    ∃ c : ℝ, c < 1 ∧ ∀ a ∈ Λ, 0 < φ ‖a‖ ∧ φ ‖a‖ ≤ c ∧
      ∀ σ ∈ Ioo (0 : ℝ) 1, ‖a‖ < σ → -Real.log (φ ‖a‖) ≤ Real.log (1 / φ σ) := by
  obtain ⟨c, hc, hbd⟩ := hφ.bound
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have key : ∀ a ∈ Λ, a ≠ 0 → 0 < φ ‖a‖ ∧ φ ‖a‖ ≤ c ∧
      ∀ σ ∈ Ioo (0 : ℝ) 1, ‖a‖ < σ → -Real.log (φ ‖a‖) ≤ Real.log (1 / φ σ) := by
    intro a ha ha0
    have h01 : ‖a‖ ∈ Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.2 ha0, mem_ball_zero_iff.1 (hΛ ha)⟩
    refine ⟨hφ.pos _ h01, hbd _ h01, fun σ hσ h ↦ ?_⟩
    have := monotoneOn_log_inv hφ h01 hσ h.le
    refine le_trans ?_ this
    simp only [one_div, Real.log_inv, le_refl]
  by_cases h : (0 : ℂ) ∈ Λ
  · obtain ⟨h1, h2⟩ := h0 h
    refine ⟨max c (φ 0), max_lt hc h1, fun a ha ↦ ?_⟩
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [norm_zero]
      refine ⟨(hφ.pos _ hhalf).trans_le (h2 _ hhalf), le_max_right _ _, fun σ hσ _ ↦ ?_⟩
      rw [one_div, Real.log_inv]
      exact neg_le_neg (Real.log_le_log (hφ.pos σ hσ) (h2 σ hσ))
    · obtain ⟨p, q, r⟩ := key a ha ha0
      exact ⟨p, q.trans (le_max_left _ _), r⟩
  · exact ⟨c, hc, fun a ha ↦ key a ha (ne_of_mem_of_not_mem ha h)⟩

/-- Necessity: if the integral diverges, `ω(z, ∂𝔻, Ω) = 0` for all `z`. The hypothesis
`h0` is empty if `0 ∉ Λ`. -/
theorem harmonicMeasure_eq_zero_of_not_integrableOn (hΛ : IsUniformlyDense Λ)
    (hφ : IsRadiusFunction φ)
    (h0 : (0 : ℂ) ∈ Λ → φ 0 < 1 ∧ ∀ t ∈ Ioo (0 : ℝ) 1, φ t ≤ φ 0)
    (hI : ¬ IntegrableOn (fun t ↦ 1 / ((1 - t) * Real.log (1 / φ t))) (Ioo 0 1)) :
    ∀ z ∈ radialChampagne Λ φ,
      (harmonicMeasure (radialChampagne Λ φ) z).real (sphere (0 : ℂ) 1) = 0 := by
  intro z hz
  have hsep := hΛ.toIsSeparatedSeq
  obtain ⟨c, hc, hrad⟩ := exists_radius_bound hsep.subset hφ h0
  obtain ⟨r, hr1, hcov⟩ := hΛ.covering
  set r₀ := max r (1 / 2)
  have hr₀ : 0 < r₀ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hr₀1 : r₀ < 1 := max_lt hr1 (by norm_num)
  set c₁ := -Real.log r₀
  have hc0 : 0 < c₁ := neg_pos.2 (Real.log_neg hr₀ hr₀1)
  obtain ⟨K, hK, hscale⟩ := exists_scale hr₀ hr₀1
  set σ : ℕ → ℝ := fun j ↦ 1 - (K ^ j)⁻¹
  have hσ01 : ∀ j, σ (j + 1) ∈ Ioo (0 : ℝ) 1 := one_sub_inv_pow_mem hK
  set b : ℕ → ℝ := fun j ↦ 1 / Real.log (1 / φ (σ (j + 1))) with hb
  have hL : ∀ j, 0 < Real.log (1 / φ (σ (j + 1))) := fun j ↦ log_inv_pos hφ (hσ01 j)
  have hb0 : ∀ j, 0 ≤ b j := fun j ↦ (one_div_pos.2 (hL j)).le
  have hdiv : ¬ Summable b := fun h ↦ hI ((integrableOn_iff_summable hφ hK).2 h)
  have hzD : z ∈ 𝔻 := (mem_champagne.1 hz).1
  obtain ⟨j₀, hj₀⟩ := exists_lt_one_sub_inv_pow hK (mem_ball_zero_iff.1 hzD)
  have hmain : ∀ N, j₀ ≤ N →
      (harmonicMeasure (radialChampagne Λ φ) z).real (sphere (0 : ℂ) 1) ≤
        Real.exp (-(c₁ / 2 * ∑ i ∈ Finset.Ico j₀ N, b i)) := by
    intro N hN
    set S := Λ ∩ closedBall 0 (σ N)
    have hσN : σ N < 1 := sub_lt_self 1 (inv_pos.2 (pow_pos (one_pos.trans hK) _))
    have hS : S.Finite := hsep.finite_inter_closedBall hσN
    have hSD : S ⊆ 𝔻 := inter_subset_left.trans hsep.subset
    have hSsep := isSeparatedSeq_of_finite hS hSD
    have hr0S : ∀ a ∈ S, 0 < φ ‖a‖ := fun a ha ↦ (hrad a ha.1).1
    have hrS : ∀ a ∈ S, φ ‖a‖ ≤ c := fun a ha ↦ (hrad a ha.1).2.1
    obtain ⟨u, hu, huc, hu01, _, hu0, hueq⟩ := exists_outer_solution (r := fun a ↦ φ ‖a‖) hS hSD
      hr0S fun a ha ↦ (hrS a ha).trans_lt hc
    have hzS : z ∈ champagne S fun a ↦ φ ‖a‖ := mem_champagne.2
      ⟨hzD, fun a ha ↦ (mem_champagne.1 hz).2 a ha.1⟩
    have hiter : ∀ j, j ≤ N → ∀ w ∈ champagne S (fun a ↦ φ ‖a‖), ‖w‖ ≤ σ j →
        u w ≤ Real.exp (-(c₁ / 2 * ∑ i ∈ Finset.Ico j N, b i)) := by
      intro j hj
      refine Nat.decreasingInduction (motive := fun j _ ↦ ∀ w ∈ champagne S (fun a ↦ φ ‖a‖),
        ‖w‖ ≤ σ j → u w ≤ Real.exp (-(c₁ / 2 * ∑ i ∈ Finset.Ico j N, b i)))
        (fun k hk ih w hw hwk ↦ ?_) (fun w hw _ ↦ ?_) hj
      · have hwD := (mem_champagne.1 hw).1
        obtain ⟨a, ha, haw⟩ : ∃ a ∈ Λ, rho a w ≤ r₀ := by
          rw [hcov] at hwD
          obtain ⟨a, ha, h⟩ := mem_iUnion₂.1 hwD
          exact ⟨a, ha, h.2.trans (le_max_left _ _)⟩
        obtain ⟨haσ, hfar⟩ := hscale k w (mem_champagne.1 hw).1 a (hsep.subset ha) hwk haw
        have haS : a ∈ S := ⟨ha, mem_closedBall_zero_iff.2
          (haσ.le.trans (monotone_one_sub_inv_pow hK hk))⟩
        have hwa : a ≠ w := by
          rintro rfl
          have h := (mem_champagne.1 hw).2 a haS
          rw [rho_self] at h
          exact (hr0S a haS).not_gt h
        have hG : c₁ ≤ green a w := neg_le_neg (Real.log_le_log
          (rho_pos (hsep.subset ha) (ball_subset_closedBall (mem_champagne.1 hw).1) hwa) haw)
        have hwσ : ‖w‖ < σ (k + 1) := hwk.trans_lt (sub_lt_sub_left
          (inv_strictAnti₀ (pow_pos (one_pos.trans hK) _) (pow_lt_pow_right₀ hK k.lt_succ_self)) 1)
        have hstep := necessity_step (S := S) (a := a) (c₁ := c₁) hSsep hc hr0S hrS hu huc hu0
          (hσ01 k).2 haS (hL k) ((hrad a ha).2.2 _ (hσ01 k) haσ) hc0.le hfar
          (Real.exp_nonneg _) ih hw hwσ hG
        rw [Finset.sum_eq_sum_Ico_succ_bot hk, mul_add, neg_add_rev, Real.exp_add]
        refine hstep.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _))
        have e : c₁ / (2 * Real.log (1 / φ (σ (k + 1)))) = c₁ / 2 * b k := by
          rw [hb]
          ring
        rw [e]
        exact Real.one_sub_le_exp_neg _
      · simpa using (hu01 w (subset_closure hw)).2
    refine (harmonicMeasure_champagne_mono hsep hc (fun a ha ↦ (hrad a ha).1)
      (fun a ha ↦ (hrad a ha).2.1) hS inter_subset_left hz).trans ?_
    rw [hueq z hzS]
    exact hiter j₀ hN z hzS hj₀.le
  have hlim : Tendsto (fun N ↦ Real.exp (-(c₁ / 2 * ∑ i ∈ Finset.Ico j₀ N, b i)))
      atTop (𝓝 0) := by
    refine Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop (half_pos hc0) ?_)
    have h := tendsto_atTop_add_const_right atTop (-∑ i ∈ Finset.range j₀, b i)
      ((not_summable_iff_tendsto_nat_atTop_of_nonneg hb0).1 hdiv)
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop j₀] with N hN
    rw [Finset.sum_Ico_eq_sub _ hN, sub_eq_add_neg]
  exact le_antisymm (ge_of_tendsto hlim ((eventually_ge_atTop j₀).mono hmain))
    measureReal_nonneg

/-- **Theorem 2.1** (p. 908). Let `Λ` be uniformly dense and let the disks `D(a, φ(|a|))` be
pairwise disjoint. The exterior boundary of `Ω(Λ, φ)` has positive harmonic measure if and only if
`∫₀¹ dt / ((1 - t) log (1 / φ(t))) < ∞`. The paper states it for `z = 0 ∈ Ω(Λ, φ)`. -/
theorem theorem2_1 (hΛ : IsUniformlyDense Λ) (h0 : (0 : ℂ) ∉ Λ) (hφ : IsRadiusFunction φ)
    (hd : Λ.PairwiseDisjoint fun a ↦ pdisk a (φ ‖a‖)) {z : ℂ} (hz : z ∈ radialChampagne Λ φ) :
    0 < (harmonicMeasure (radialChampagne Λ φ) z).real (sphere (0 : ℂ) 1) ↔
      IntegrableOn (fun t ↦ 1 / ((1 - t) * Real.log (1 / φ t))) (Ioo 0 1) := by
  obtain ⟨c, hc, hbd⟩ := hφ.bound
  have hsep := hΛ.toIsSeparatedSeq
  have h01 : ∀ a ∈ Λ, ‖a‖ ∈ Ioo (0 : ℝ) 1 := fun a ha ↦ norm_mem_Ioo hsep.subset h0 ha
  have hr0 : ∀ a ∈ Λ, 0 < φ ‖a‖ := fun a ha ↦ hφ.pos _ (h01 a ha)
  have hr : ∀ a ∈ Λ, φ ‖a‖ ≤ c := fun a ha ↦ hbd _ (h01 a ha)
  refine ⟨fun h ↦ ?_, fun hI ↦ ?_⟩
  · by_contra hI
    exact h.ne' (harmonicMeasure_eq_zero_of_not_integrableOn hΛ hφ (fun h' ↦ absurd h' h0) hI z hz)
  obtain ⟨z', hz', hpos⟩ := exists_harmonicMeasure_pos hsep h0 hφ hI
  rcases harmonicMeasure_eq_zero_or_pos (isOpen_champagne hsep hc hr)
    (isPreconnected_champagne hsep hc hr0 hr hd) (isBounded_champagne Λ _)
    (isDirichletDomain_champagne hsep hc hr0 hr) isClosed_sphere.measurableSet with h | h
  · exact absurd (h z' hz') hpos.ne'
  · exact h z hz

/-- For the radii `c (1 - |a|)^γ` the lengths of the boundaries of the bubbles are summable. -/
private theorem summable_length (hΛ : IsSeparatedSeq Λ) {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c)
    (hc2 : c ≤ 1 / 2) (hφc : ∀ t, φ t = c * (1 - t) ^ γ) :
    Summable fun a : Λ ↦ 2 * Real.pi *
      (φ ‖(a : ℂ)‖ * (1 - ‖(a : ℂ)‖ ^ 2) / (1 - φ ‖(a : ℂ)‖ ^ 2 * ‖(a : ℂ)‖ ^ 2)) := by
  have hbase : Summable fun a : Λ ↦ (1 - ‖(a : ℂ)‖) ^ γ * (1 - ‖(a : ℂ)‖) := by
    have h2 : (2 : ℝ) ^ (-γ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hγ)
    have h20 : (0 : ℝ) ≤ 2 ^ (-γ) := Real.rpow_nonneg zero_le_two _
    refine summable_of_dyadic_le (g := fun a ↦ (1 - ‖a‖) ^ γ * (1 - ‖a‖)) hΛ (fun a ha ↦ ?_)
      (w := fun j ↦ (2 ^ (-γ)) ^ j) (fun j ↦ pow_nonneg h20 j)
      (summable_geometric_of_lt_one h20 h2) fun a ha j hj _ ↦ ?_
    · have := sub_nonneg.2 (mem_ball_zero_iff.1 (hΛ.subset ha)).le
      exact mul_nonneg (Real.rpow_nonneg this _) this
    have h1 := sub_nonneg.2 (mem_ball_zero_iff.1 (hΛ.subset ha)).le
    have h3 : 1 - ‖a‖ ≤ (2 ^ j)⁻¹ := by linarith
    have e : ((2 ^ j : ℝ)⁻¹) ^ γ = (2 ^ (-γ)) ^ j := by
      rw [Real.inv_rpow (by positivity), Real.rpow_neg zero_le_two, inv_pow,
        Real.rpow_pow_comm zero_le_two]
    rw [mul_comm ((2 ^ j : ℝ)⁻¹), ← e]
    exact mul_le_mul (Real.rpow_le_rpow h1 h3 hγ.le) h3 h1 (Real.rpow_nonneg (by positivity) _)
  have hbounds : ∀ a : Λ, 0 ≤ φ ‖(a : ℂ)‖ ∧ φ ‖(a : ℂ)‖ ≤ 1 / 2 ∧ ‖(a : ℂ)‖ < 1 := by
    intro a
    have h1 : ‖(a : ℂ)‖ < 1 := mem_ball_zero_iff.1 (hΛ.subset a.property)
    have h2 : 0 ≤ 1 - ‖(a : ℂ)‖ := sub_nonneg.2 h1.le
    have h3 : (1 - ‖(a : ℂ)‖) ^ γ ≤ 1 :=
      Real.rpow_le_one h2 (sub_le_self 1 (norm_nonneg _)) hγ.le
    rw [hφc]
    exact ⟨mul_nonneg hc.le (Real.rpow_nonneg h2 _),
      (mul_le_of_le_one_right hc.le h3).trans hc2, h1⟩
  have hden : ∀ a : Λ, 3 / 4 ≤ 1 - φ ‖(a : ℂ)‖ ^ 2 * ‖(a : ℂ)‖ ^ 2 := by
    intro a
    obtain ⟨h1, h2, h3⟩ := hbounds a
    have h4 : φ ‖(a : ℂ)‖ ^ 2 * ‖(a : ℂ)‖ ^ 2 ≤ (1 / 2) ^ 2 * 1 :=
      mul_le_mul (pow_le_pow_left₀ h1 h2 2) (pow_le_one₀ (norm_nonneg _) h3.le)
        (sq_nonneg _) (sq_nonneg _)
    linarith
  have hnum : ∀ a : Λ, 0 ≤ 1 - ‖(a : ℂ)‖ ^ 2 := fun a ↦
    (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (hbounds a).2.2).le
  refine Summable.of_nonneg_of_le (fun a ↦ ?_) (fun a ↦ ?_) (hbase.mul_left (8 * Real.pi))
  · exact mul_nonneg Real.two_pi_pos.le (div_nonneg (mul_nonneg (hbounds a).1 (hnum a))
      (le_trans (by norm_num) (hden a)))
  obtain ⟨_, _, h3⟩ := hbounds a
  have h1a : 0 ≤ 1 - ‖(a : ℂ)‖ := sub_nonneg.2 h3.le
  set p := (1 - ‖(a : ℂ)‖) ^ γ * (1 - ‖(a : ℂ)‖) with hp
  have hp0 : 0 ≤ p := mul_nonneg (Real.rpow_nonneg h1a _) h1a
  have h4 : φ ‖(a : ℂ)‖ * (1 - ‖(a : ℂ)‖ ^ 2) ≤ p := by
    have h5 : 1 - ‖(a : ℂ)‖ ^ 2 ≤ 2 * (1 - ‖(a : ℂ)‖) := by
      nlinarith [sq_nonneg (1 - ‖(a : ℂ)‖)]
    refine (mul_le_mul_of_nonneg_left h5 (hbounds a).1).trans ?_
    have e : φ ‖(a : ℂ)‖ * (2 * (1 - ‖(a : ℂ)‖)) = (2 * c) * p := by
      rw [hφc, hp]
      ring
    rw [e]
    exact mul_le_of_le_one_left hp0 (by linarith)
  have h6 : φ ‖(a : ℂ)‖ * (1 - ‖(a : ℂ)‖ ^ 2) / (1 - φ ‖(a : ℂ)‖ ^ 2 * ‖(a : ℂ)‖ ^ 2) ≤
      4 * p := by
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) (hden a))]
    have := mul_le_mul_of_nonneg_left (hden a) (mul_nonneg zero_le_four hp0)
    linarith
  refine (mul_le_mul_of_nonneg_left h6 Real.two_pi_pos.le).trans_eq ?_
  ring

/-- For the radii `c (1 - t)^γ` the integral (2.1) diverges. -/
private theorem not_integrableOn_power {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) (hc1 : c < 1)
    (hφ : IsRadiusFunction φ) (hφc : ∀ t, φ t = c * (1 - t) ^ γ) :
    ¬ IntegrableOn (fun t ↦ 1 / ((1 - t) * Real.log (1 / φ t))) (Ioo 0 1) := by
  intro h
  have hs := (integrableOn_iff_summable hφ one_lt_two).1 h
  set A := -Real.log c + γ * Real.log 2 with hA
  have hlc : 0 < -Real.log c := neg_pos.2 (Real.log_neg hc hc1)
  have hA0 : 0 < A := add_pos hlc (mul_pos hγ (Real.log_pos one_lt_two))
  have hle : ∀ j : ℕ, A⁻¹ * (1 / ((j + 1 : ℕ) : ℝ)) ≤
      1 / Real.log (1 / φ (1 - (2 ^ (j + 1))⁻¹)) := by
    intro j
    have hL := log_inv_pos hφ (one_sub_inv_pow_mem one_lt_two j)
    have e : Real.log (1 / φ (1 - (2 ^ (j + 1))⁻¹)) =
        -Real.log c + ((j + 1 : ℕ) : ℝ) * (γ * Real.log 2) := by
      rw [one_div, Real.log_inv, hφc, sub_sub_cancel,
        Real.log_mul hc.ne' (Real.rpow_pos_of_pos (by positivity) _).ne',
        Real.log_rpow (by positivity), Real.log_inv, Real.log_pow]
      ring
    have hj : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 j
    rw [mul_one_div, div_eq_mul_inv, ← mul_inv, ← one_div]
    refine one_div_le_one_div_of_le hL ?_
    rw [e, hA, add_mul, mul_comm (γ * Real.log 2)]
    exact add_le_add_left (le_mul_of_one_le_right hlc.le hj) _
  have h1 : Summable fun j : ℕ ↦ A⁻¹ * (1 / ((j + 1 : ℕ) : ℝ)) :=
    Summable.of_nonneg_of_le
      (fun j ↦ mul_nonneg (inv_nonneg.2 hA0.le) (by positivity)) hle hs
  have h2 := (summable_mul_left_iff (inv_ne_zero hA0.ne')).1 h1
  exact Real.not_summable_one_div_natCast
    ((summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ)) 1).1 h2)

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
        (harmonicMeasure (radialChampagne Λ φ) z).real (sphere (0 : ℂ) 1) = 0 := by
  have hsep := hΛ.toIsSeparatedSeq
  obtain ⟨δ, hδ, hsepδ⟩ := hsep.separated
  obtain ⟨m, hm, hm'⟩ := exists_le_norm_of_ne_zero hsep
  refine ⟨min (δ / 2) (min m (1 / 2)), lt_min (half_pos hδ) (lt_min hm (by norm_num)),
    fun c hc φ hφc ↦ ?_⟩
  obtain ⟨hc0, hclt⟩ := hc
  have hcδ : c < δ / 2 := hclt.trans_le (min_le_left _ _)
  have hcm : c < m := hclt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hc2 : c < 1 / 2 := hclt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hc1 : c < 1 := hc2.trans (by norm_num)
  have hrad : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → φ t ≤ c := fun t ht ht1 ↦ by
    rw [hφc]
    exact mul_le_of_le_one_right hc0.le
      (Real.rpow_le_one (sub_nonneg.2 ht1) (sub_le_self 1 ht) hγ.le)
  have hradΛ : ∀ a ∈ Λ, φ ‖a‖ ≤ c := fun a ha ↦
    hrad _ (norm_nonneg _) (mem_ball_zero_iff.1 (hsep.subset ha)).le
  have hφ0 : φ 0 = c := by rw [hφc, sub_zero, Real.one_rpow, mul_one]
  have hφ : IsRadiusFunction φ := by
    refine ⟨fun x _ y hy hxy ↦ ?_, fun t ht ↦ ?_, c, hc1, fun t ht ↦ hrad t ht.1.le ht.2.le⟩
    · rw [hφc, hφc]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (sub_nonneg.2 hy.2.le) (sub_le_sub_left hxy 1) hγ.le) hc0.le
    · rw [hφc]
      exact mul_pos hc0 (Real.rpow_pos_of_pos (sub_pos.2 ht.2) _)
  refine ⟨fun a ha b hb hab ↦ ?_, fun h0 ↦ ?_,
    summable_length hsep hγ hc0 hc2.le hφc, ?_⟩
  · refine disjoint_left.2 fun w hwa hwb ↦ ?_
    have h := rho_le_add (hsep.subset ha) (hsep.subset hb) hwa.1
    rw [rho_comm w b] at h
    have h1 := hwa.2.trans (hradΛ a ha)
    have h2 := hwb.2.trans (hradΛ b hb)
    linarith [hsepδ a ha b hb hab]
  · refine mem_champagne.2 ⟨mem_ball_self one_pos, fun a ha ↦ ?_⟩
    rw [rho_zero_right]
    exact (hradΛ a ha).trans_lt (hcm.trans_le (hm' a ha (ne_of_mem_of_not_mem ha h0)))
  · refine harmonicMeasure_eq_zero_of_not_integrableOn hΛ hφ (fun _ ↦ ?_)
      (not_integrableOn_power hγ hc0 hc1 hφ hφc)
    rw [hφ0]
    exact ⟨hc1, fun t ht ↦ hrad t ht.1.le ht.2.le⟩

/-!
## Implementation notes

* (2.1) ⟺ (2.2): the integral is split at `1 - K⁻¹`; both `lintegral`s over the blocks
  `[1 - K⁻ʲ, 1 - K⁻ʲ⁻¹)` are compared with `log K / log (1 / φ)` at the endpoints.
* The summations over annuli (for the Green function and for the lengths of the bubbles) are one
  lemma, `summable_of_dyadic_le`.
* Sufficiency: the radius `s` of the circle is chosen with `s ≠ |a|` for all `a ∈ Λ` (because of the
  junk value `green a a = 0`). The finitely many first terms are bounded on the circle by the
  explicit estimate `1 - ρ(a, z)² ≤ 4 (1 - |z|) / (1 - |a|)`, instead of a compactness argument.
* Necessity: the same estimate gives (†), with `K = max (16 / (1 - r₀)) (32 / ((1 - r₀) c₁))`.
-/

end HMD
