/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OrtegaCerdaMultipliers.Multiplier.Theorem4

/-!
# Colourings of the cells and measures comparable to the hyperbolic area

Extracts of the files `SeveralMultipliers.lean` and `Theorem2.lean` of the vendored project (see
`VENDORED.md`): the coloured cells of the disc have separated centres
(`OC.exists_separated_coloring_disc`), and a measure comparable to the hyperbolic area belongs to
the class of measures of Theorem 4, with explicit constants (`OC.measClassDisc_of_le_hypArea`).
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace OC

namespace Prop2

/-- A free colour for vertex `i`, given the colours `g` of the earlier vertices. -/
theorem exists_free_colour (adj : ℕ → ℕ → Prop) (D : ℕ) (hdeg : ∀ i, {j | adj i j}.encard ≤ D)
    (i : ℕ) (g : ℕ → Fin (D + 1)) :
    ∃ c : Fin (D + 1), ∀ j < i, adj i j → g j ≠ c := by
  classical
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ((Finset.range i).filter (adj i ·)).image g) (t := Finset.univ) (by
      refine (Finset.card_image_le).trans_lt ?_
      rw [Finset.card_univ, Fintype.card_fin]
      have h1 : (((Finset.range i).filter (adj i ·) : Finset ℕ) : Set ℕ).encard ≤ D :=
        (Set.encard_le_encard fun j hj ↦ by simpa using (Finset.mem_filter.1 hj).2).trans (hdeg i)
      rw [Set.encard_coe_eq_coe_finsetCard] at h1
      exact Nat.lt_succ_of_le (by exact_mod_cast h1))
  refine ⟨c, fun j hj hadj hgc ↦ hc ?_⟩
  exact Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, hadj⟩, hgc⟩

/-- The greedy colouring. -/
def greedy (adj : ℕ → ℕ → Prop) (D : ℕ) (hdeg : ∀ i, {j | adj i j}.encard ≤ D) :
    ℕ → Fin (D + 1) :=
  Nat.strongRec fun i prev ↦ Classical.choose
    (exists_free_colour adj D hdeg i fun j ↦ if h : j < i then prev j h else 0)

theorem greedy_spec (adj : ℕ → ℕ → Prop) (D : ℕ) (hdeg : ∀ i, {j | adj i j}.encard ≤ D)
    (i : ℕ) : ∀ j < i, adj i j → greedy adj D hdeg j ≠ greedy adj D hdeg i := by
  intro j hj hadj
  have hspec := Classical.choose_spec (exists_free_colour adj D hdeg i
    fun j ↦ if j < i then greedy adj D hdeg j else 0) j hj hadj
  simp only [hj, ↓reduceIte] at hspec
  convert hspec using 1
  rw [greedy, Nat.strongRec_eq]
  rfl

end Prop2

/-- Greedy colouring of a symmetric graph on `ℕ` of degree `≤ D`. -/
theorem exists_coloring_nat (adj : ℕ → ℕ → Prop) (hsymm : ∀ i j, adj i j → adj j i) (D : ℕ)
    (hdeg : ∀ i, {j | adj i j}.encard ≤ D) :
    ∃ col : ℕ → Fin (D + 1), ∀ i j, i ≠ j → adj i j → col i ≠ col j := by
  refine ⟨Prop2.greedy adj D hdeg, fun i j hij hadj ↦ ?_⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact Prop2.greedy_spec adj D hdeg j i h (hsymm i j hadj)
  · exact (Prop2.greedy_spec adj D hdeg i j h hadj).symm

namespace Prop2

/-- Bounded degree from a uniform bound on finite neighbourhoods. -/
theorem encard_le_of_finset {S : Set ℕ} {D : ℕ}
    (h : ∀ F : Finset ℕ, (↑F : Set ℕ) ⊆ S → F.card ≤ D) : S.encard ≤ D := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t, hts, htc⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hcon)
  have htf : t.Finite := Set.finite_of_encard_eq_coe htc
  have hF := h htf.toFinset (by simpa using hts)
  have : (htf.toFinset.card : ℕ∞) = D + 1 := by
    rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset, htc]
  have : htf.toFinset.card = D + 1 := by exact_mod_cast this
  omega

/-- Generic separated colouring. -/
theorem sepColoring_generic {Ω : Set ℂ} {d : ℂ → ℂ → ℝ} {ρ : ℂ → ℝ} {ν : Measure ℂ} {N : ℕ}
    {A L CL : ℝ} {R : ℕ → Set ℂ} {c : ℕ → ℂ} (Cm : ℝ≥0)
    (hRm : ∀ i, MeasurableSet (R i)) (hdisj : Pairwise (Function.onFun Disjoint R))
    (hRN : ∀ i, ν (R i) = N) (hN : 1 ≤ N) (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hsymm : ∀ x ∈ Ω, ∀ y ∈ Ω, d x y = d y x)
    (htri : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ z ∈ Ω, d x z ≤ d x y + d y z)
    (hcl : ∀ x ∈ Ω, ∀ y ∈ Ω, d x y ≤ (2 * L) * max (ρ x) (ρ y) → ρ x ≤ CL * ρ y)
    (hRΩ : ∀ i, R i ⊆ Ω) (hcR : ∀ i, c i ∈ R i) (hsub : ∀ i, ∀ w ∈ R i, d (c i) w ≤ A * ρ (c i))
    (hmass : ∀ i, ν {w | w ∈ Ω ∧ d (c i) w < (L + (L + A) * CL) * ρ (c i)} ≤ Cm) :
    ∃ col : ℕ → Fin (⌊(Cm : ℝ)⌋₊ + 1), ∀ i j, i ≠ j → col i = col j →
      L * (ρ (c i) + ρ (c j)) ≤ d (c i) (c j) := by
  classical
  have hcΩ : ∀ k, c k ∈ Ω := fun k ↦ hRΩ k (hcR k)
  set adj : ℕ → ℕ → Prop := fun i j ↦ i ≠ j ∧ d (c i) (c j) < L * (ρ (c i) + ρ (c j))
  have hsymm' : ∀ i j, adj i j → adj j i := fun i j ⟨hij, h⟩ ↦
    ⟨hij.symm, by rw [hsymm _ (hcΩ j) _ (hcΩ i), add_comm]; exact h⟩
  have hdeg : ∀ i, {j | adj i j}.encard ≤ ⌊(Cm : ℝ)⌋₊ := by
    intro i
    apply encard_le_of_finset
    intro F hF
    have hsubF : (⋃ j ∈ F, R j) ⊆
        {w | w ∈ Ω ∧ d (c i) w < (L + (L + A) * CL) * ρ (c i)} := by
      intro w hw
      simp only [mem_iUnion] at hw
      obtain ⟨j, hjF, hwj⟩ := hw
      obtain ⟨-, hij⟩ := hF hjF
      have hji : ρ (c j) ≤ CL * ρ (c i) := by
        apply hcl _ (hcΩ j) _ (hcΩ i)
        rw [hsymm _ (hcΩ j) _ (hcΩ i)]
        have h1 : L * ρ (c i) ≤ L * max (ρ (c j)) (ρ (c i)) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) hL
        have h2 : L * ρ (c j) ≤ L * max (ρ (c j)) (ρ (c i)) :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) hL
        linarith only [hij, h1, h2]
      refine ⟨hRΩ j hwj, ?_⟩
      have h1 := htri _ (hcΩ i) _ (hcΩ j) _ (hRΩ j hwj)
      have h2 := hsub j w hwj
      have h3 : (L + A) * ρ (c j) ≤ (L + A) * (CL * ρ (c i)) :=
        mul_le_mul_of_nonneg_left hji (by linarith)
      linarith only [h1, h2, h3, hij]
    have hmeas := (measure_mono hsubF).trans (hmass i)
    rw [measure_biUnion_finset (fun j _ k _ hjk ↦ hdisj hjk) (fun j _ ↦ hRm j)] at hmeas
    simp only [hRN, Finset.sum_const, nsmul_eq_mul] at hmeas
    have : ((F.card : ℝ≥0) : ℝ≥0∞) ≤ Cm := by
      refine le_trans ?_ hmeas
      rw [ENNReal.coe_natCast]
      calc (F.card : ℝ≥0∞) = F.card * 1 := (mul_one _).symm
        _ ≤ F.card * N := by gcongr; exact_mod_cast hN
    rw [ENNReal.coe_le_coe] at this
    exact Nat.le_floor (by exact_mod_cast this)
  obtain ⟨col, hcol⟩ := exists_coloring_nat adj hsymm' _ hdeg
  refine ⟨col, fun i j hij hcij ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  exact hcol i j hij ⟨hij, hlt⟩ hcij

/-- Cells of a measure in the class have positive mass (disc). -/
theorem one_le_N_disc {ν : Measure ℂ} {Cd : ℝ≥0} {R₀ : ℝ} {N : ℕ} {η A : ℝ} {R : ℕ → Set ℂ}
    {c : ℕ → ℂ} (hν : MeasClassDisc ν Cd R₀)
    (hC : IsCells 𝔻 hypDist (massRadiusDisc ν) ν N η A R c) : 1 ≤ N := by
  by_contra h
  have hN0 : N = 0 := by omega
  have h1 := hν.mass 0 (mem_ball_self one_pos)
  have h2 : ν 𝔻 = 0 := by
    rw [← hC.iUnion_eq]
    exact measure_iUnion_null fun i ↦ by rw [hC.measure_eq, hN0]; simp
  rw [measure_mono_null (hypBall_subset_disc 0 R₀) h2] at h1
  simp at h1

end Prop2

/-- Separated colouring of the cells (disc). -/
theorem exists_separated_coloring_disc (Cd : ℝ≥0) (R₀ η A L : ℝ) :
    ∃ n : ℕ, ∀ (ν : Measure ℂ) (N : ℕ) (R : ℕ → Set ℂ) (c : ℕ → ℂ),
      MeasClassDisc ν Cd R₀ → IsCells 𝔻 hypDist (massRadiusDisc ν) ν N η A R c →
      ∃ col : ℕ → Fin n, ∀ i j, i ≠ j → col i = col j →
        L * (massRadiusDisc ν (c i) + massRadiusDisc ν (c j)) ≤ hypDist (c i) (c j) := by
  set L' := max L 0
  set A' := max A 0
  obtain ⟨CL, -, hcl⟩ := claim1_disc_quant Cd R₀ (2 * L')
  obtain ⟨Cm, hCm⟩ := measure_hypBall_massRadius_quant Cd R₀ (L' + (L' + A') * CL)
  refine ⟨⌊(Cm : ℝ)⌋₊ + 1, fun ν N R c hν hC ↦ ?_⟩
  have hRΩ : ∀ i, R i ⊆ 𝔻 := fun i ↦ hC.iUnion_eq ▸ subset_iUnion R i
  have hcD : ∀ i, c i ∈ 𝔻 := fun i ↦ hRΩ i (hC.center_mem i)
  have hρ : ∀ x ∈ 𝔻, 0 < massRadiusDisc ν x := fun x hx ↦ (hcl ν hν x hx x hx).1
  obtain ⟨col, hcol⟩ := Prop2.sepColoring_generic (Ω := 𝔻) (d := hypDist)
    (ρ := massRadiusDisc ν) (L := L') (A := A') (CL := CL) Cm hC.measurableSet
    hC.pairwise_disjoint hC.measure_eq (Prop2.one_le_N_disc hν hC) (le_max_right _ _)
    (le_max_right _ _) (fun x _ y _ ↦ hypDist_comm x y)
    (fun x hx y hy z hz ↦ hypDist_triangle hx hy hz)
    (fun x hx y hy ↦ (hcl ν hν x hx y hy).2.2) hRΩ hC.center_mem
    (fun i w hw ↦ (hC.subset i w hw).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hρ _ (hcD i)).le))
    (fun i ↦ hCm ν hν (c i) (hcD i))
  refine ⟨col, fun i j hij hcij ↦ le_trans ?_ (hcol i j hij hcij)⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _)
    (add_nonneg (hρ _ (hcD i)).le (hρ _ (hcD j)).le)

namespace Prop2

/-- Upper bound `|h| ≤ C² e^ψ` from the Theorem-4 upper bound and the Remark `d ≤ C ρ`. -/
theorem upper_of_bounds {D : ℝ≥0∞} {ρ x ψ : ℝ} {C : ℝ≥0}
    (h1 : ENNReal.ofReal (x * Real.exp (-ψ)) ≤ C * (D / ENNReal.ofReal ρ))
    (h2 : D ≤ C * ENNReal.ofReal ρ) : x ≤ (C : ℝ) ^ 2 * Real.exp ψ := by
  have h3 : D / ENNReal.ofReal ρ ≤ C := ENNReal.div_le_of_le_mul h2
  have h4 : ENNReal.ofReal (x * Real.exp (-ψ)) ≤ ENNReal.ofReal ((C : ℝ) ^ 2) := by
    rw [ENNReal.ofReal_pow C.coe_nonneg, ENNReal.ofReal_coe_nnreal, sq]
    exact h1.trans (by gcongr)
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
  calc x = x * Real.exp (-ψ) * Real.exp ψ := by rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ (C : ℝ) ^ 2 * Real.exp ψ := mul_le_mul_of_nonneg_right h4 (Real.exp_pos ψ).le

/-- Lower bound `C⁻¹ c₆^M e^ψ ≤ |h|` from the Theorem-4 lower bound and `d ≥ c₆ ρ`. -/
theorem lower_of_bounds {D : ℝ≥0∞} {ρ c₆ x ψ : ℝ} {C : ℝ≥0} {M : ℕ} (hρ : 0 < ρ)
    (hc₆ : 0 ≤ c₆) (hC : 0 < C) (hx : 0 ≤ x) (hD : ENNReal.ofReal (c₆ * ρ) ≤ D)
    (h1 : ((C⁻¹ : ℝ≥0) : ℝ≥0∞) * (D / ENNReal.ofReal ρ) ^ M ≤
      ENNReal.ofReal (x * Real.exp (-ψ))) :
    (C : ℝ)⁻¹ * c₆ ^ M * Real.exp ψ ≤ x := by
  have h2 : ENNReal.ofReal c₆ ≤ D / ENNReal.ofReal ρ := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hρ)) (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_mul hc₆]
    exact hD
  have hC' : (0 : ℝ) < C := hC
  have h3 : ENNReal.ofReal ((C : ℝ)⁻¹ * c₆ ^ M) ≤ ENNReal.ofReal (x * Real.exp (-ψ)) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hc₆,
      ENNReal.ofReal_inv_of_pos hC', ENNReal.ofReal_coe_nnreal, ← ENNReal.coe_inv hC.ne']
    exact le_trans (by gcongr) h1
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  calc (C : ℝ)⁻¹ * c₆ ^ M * Real.exp ψ ≤ x * Real.exp (-ψ) * Real.exp ψ :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos ψ).le
    _ = x := by rw [mul_assoc, ← Real.exp_add]; simp

theorem cosh_le_two_of_le_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : Real.cosh r ≤ 2 := by
  have h1 := Real.abs_exp_sub_one_sub_id_le (x := r) (by rw [abs_of_nonneg hr0]; exact hr1)
  have h2 : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  rw [Real.cosh_eq]
  have h3 := (abs_le.1 h1).2
  nlinarith

/-- `hypArea` is locally doubling with constant `16`. -/
theorem isLocallyDoublingDiscWith_hypArea : IsLocallyDoublingDiscWith hypArea 16 := by
  intro z hz s hs h2s
  rw [hypArea_hypBall hz (by linarith), hypArea_hypBall hz hs.le, Real.sinh_two_mul]
  have hc := cosh_le_two_of_le_one hs.le (by linarith)
  have hc0 := Real.cosh_pos s
  have : Real.pi * (2 * Real.sinh s * Real.cosh s) ^ 2 ≤ 16 * (Real.pi * Real.sinh s ^ 2) := by
    have : (2 * Real.sinh s * Real.cosh s) ^ 2 = 4 * Real.sinh s ^ 2 * Real.cosh s ^ 2 := by ring
    rw [this]
    have hcs : Real.cosh s ^ 2 ≤ 4 := by nlinarith
    have := sq_nonneg (Real.sinh s)
    have := Real.pi_pos
    nlinarith [mul_le_mul_of_nonneg_left hcs (mul_nonneg this.le (sq_nonneg (Real.sinh s)))]
  calc ENNReal.ofReal (Real.pi * (2 * Real.sinh s * Real.cosh s) ^ 2)
      ≤ ENNReal.ofReal (16 * (Real.pi * Real.sinh s ^ 2)) := ENNReal.ofReal_le_ofReal this
    _ = ((16 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (Real.pi * Real.sinh s ^ 2) := by
        rw [ENNReal.ofReal_mul (by norm_num)]; simp

/-- Transfer of local doubling along `a • μ ≤ ν ≤ b • μ`. -/
theorem isLocallyDoublingDiscWith_of_le_of_le {μ ν : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsLocallyDoublingDiscWith μ Cd) {a b : ℝ≥0} (ha : a ≠ 0)
    (h₁ : (a : ℝ≥0∞) • μ ≤ ν) (h₂ : ν ≤ (b : ℝ≥0∞) • μ) :
    IsLocallyDoublingDiscWith ν (b * Cd / a) := by
  intro z hz s hs h2s
  calc ν (hypBall z (2 * s)) ≤ b * μ (hypBall z (2 * s)) := h₂ _
    _ ≤ b * (Cd * μ (hypBall z s)) := by gcongr; exact hμ z hz s hs h2s
    _ = ((b * Cd / a : ℝ≥0) : ℝ≥0∞) * (a * μ (hypBall z s)) := by
        symm
        rw [← mul_assoc, ← ENNReal.coe_mul, div_mul_cancel₀ _ ha, ENNReal.coe_mul, mul_assoc]
    _ ≤ ((b * Cd / a : ℝ≥0) : ℝ≥0∞) * ν (hypBall z s) := by gcongr; exact h₁ _

/-- `hypArea` is finite on compact subsets of `𝔻`. -/
theorem hypArea_lt_top_of_isCompact {K : Set ℂ} (hK : K ⊆ 𝔻) (hKc : IsCompact K) :
    hypArea K < ∞ := by
  obtain ⟨r', hr'1, hKr'⟩ := exists_lt_subset_ball hKc.isClosed hK
  calc hypArea K ≤ hypArea (ball 0 r') := measure_mono hKr'
    _ = ∫⁻ z in ball 0 r' ∩ 𝔻, ENNReal.ofReal ((1 - ‖z‖ ^ 2)⁻¹ ^ 2) := by
        rw [hypArea, withDensity_apply _ measurableSet_ball, Measure.restrict_restrict
          measurableSet_ball]
    _ ≤ ∫⁻ _ in ball 0 r' ∩ 𝔻, ENNReal.ofReal ((1 - r' ^ 2)⁻¹ ^ 2) := by
        apply setLIntegral_mono measurable_const
        intro z hz
        apply ENNReal.ofReal_le_ofReal
        have hz' : ‖z‖ < r' := by simpa using hz.1
        have hz0 := norm_nonneg z
        have h1 : 0 < 1 - r' ^ 2 := by nlinarith
        have h2 : 1 - r' ^ 2 ≤ 1 - ‖z‖ ^ 2 := by nlinarith
        have h3 : 0 ≤ (1 - ‖z‖ ^ 2)⁻¹ := inv_nonneg.2 (by linarith)
        gcongr
    _ = ENNReal.ofReal ((1 - r' ^ 2)⁻¹ ^ 2) * volume (ball 0 r' ∩ 𝔻) := setLIntegral_const _ _
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top)

end Prop2

/-- Mass of hyperbolic balls for a measure dominating `a · hypArea`, with an explicit radius
depending only on `a`. -/
theorem one_lt_measure_hypBall_of_le {a : ℝ} (ha : 0 < a) {μ : Measure ℂ}
    (h₁ : ENNReal.ofReal a • hypArea ≤ μ) {z : ℂ} (hz : z ∈ 𝔻) :
    1 < μ (hypBall z ((2 * ⌈1 / (a * Real.pi)⌉₊ + 1) * 1)) := by
  have hm : ∀ z ∈ 𝔻, ENNReal.ofReal (a * Real.pi) ≤ μ (hypBall z 1) := fun z hz ↦ by
    calc ENNReal.ofReal (a * Real.pi) ≤ ENNReal.ofReal a * hypArea (hypBall z 1) := by
          rw [hypArea_hypBall hz zero_le_one, ← ENNReal.ofReal_mul ha.le]
          apply ENNReal.ofReal_le_ofReal
          have h1 : (1 : ℝ) ≤ Real.sinh 1 := Real.self_le_sinh_iff.2 zero_le_one
          have h2 : (1 : ℝ) ≤ Real.sinh 1 ^ 2 := by nlinarith
          have := Real.pi_pos
          have : Real.pi ≤ Real.pi * Real.sinh 1 ^ 2 := by nlinarith
          nlinarith
      _ ≤ μ (hypBall z 1) := h₁ _
  have := ofReal_lt_measure_hypBall one_pos (by positivity) hm 1 hz
  rwa [ENNReal.ofReal_one] at this

/-- The class `(Cd, R₀)` of a measure comparable to `hypArea`, with explicit constants depending
only on the comparison constants. -/
theorem measClassDisc_of_le_hypArea {a b : ℝ} (ha : 0 < a) {μ : Measure ℂ}
    (h₁ : ENNReal.ofReal a • hypArea ≤ μ) (h₂ : μ ≤ ENNReal.ofReal b • hypArea) :
    MeasClassDisc μ (b.toNNReal * 16 / a.toNNReal) ((2 * ⌈1 / (a * Real.pi)⌉₊ + 1) * 1) := by
  refine ⟨Prop2.isLocallyDoublingDiscWith_of_le_of_le
    Prop2.isLocallyDoublingDiscWith_hypArea (by simpa using ha) h₁ h₂,
    fun z hz ↦ one_lt_measure_hypBall_of_le ha h₁ hz, fun K hK hKc ↦ (h₂ K).trans_lt ?_⟩
  rw [smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Prop2.hypArea_lt_top_of_isCompact hK hKc)

end OC
