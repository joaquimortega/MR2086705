/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OrtegaCerdaMultipliers.CircleNodes

/-!
# Multipliers in the disc with simple and separated zeros

For a weight `ψ` on the disc whose Laplacian is comparable to the hyperbolic area, a holomorphic
function `h` with simple and uniformly separated zeros, which form a net of the disc, and with
`|h|` comparable to `e^ψ` away from its zeros (`OC.exists_separated_multiplier_disc`). It is
Theorem 4 of the vendored project with the nodes of `CircleNodes.lean`.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology
open scoped ENNReal NNReal ComplexConjugate

namespace OC

/-- If `μ ≤ b' · hypArea` then the mass radius of `lapNorm μ` is bounded from below by
`arsinh √(2 / b')`. -/
private theorem arsinh_le_massRadiusDisc_lapNorm {μ : Measure ℂ} {b' r₀ : ℝ} (hb'0 : 0 < b')
    (hup : μ ≤ ENNReal.ofReal b' • hypArea) (hr₀ : 0 < r₀)
    (hmass : ∀ z ∈ 𝔻, 1 ≤ lapNorm μ (hypBall z r₀)) {z : ℂ} (hz : z ∈ 𝔻) :
    Real.arsinh (Real.sqrt (2 / b')) ≤ massRadiusDisc (lapNorm μ) z := by
  refine le_csInf ⟨r₀, hr₀, hmass z hz⟩ fun r ⟨hr, h1⟩ ↦ ?_
  have h2 : lapNorm μ (hypBall z r) ≤ ENNReal.ofReal (b' / 2 * Real.sinh r ^ 2) := by
    have h3 := hup (hypBall z r)
    rw [smul_apply, hypArea_hypBall hz hr.le, smul_eq_mul,
      ← ENNReal.ofReal_mul hb'0.le] at h3
    rw [lapNorm, smul_apply, smul_eq_mul]
    refine (mul_le_mul_right h3 _).trans_eq ?_
    rw [← ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  have h4 := ENNReal.one_le_ofReal.1 (h1.trans h2)
  have h5 : Real.sqrt (2 / b') ≤ Real.sinh r := by
    rw [Real.sqrt_le_left (Real.sinh_nonneg_iff.2 hr.le), div_le_iff₀ hb'0]
    linarith
  simpa using Real.arsinh_le_arsinh.2 h5

/-- If points of one colour are at distance at least `M / r` times the sum of their radii, and
the radii are at least `r`, then at most `n` other points are within distance `M` of a point,
where `n` is the number of colours. -/
private theorem card_le_of_separated_coloring {n : ℕ} {c : ℕ → ℂ} (hc : ∀ i, c i ∈ 𝔻)
    {ρ : ℂ → ℝ} {r M : ℝ} (hr : 0 < r) (hM : 0 < M) (hρ : ∀ z ∈ 𝔻, r ≤ ρ z) (col : ℕ → Fin n)
    (hcolor : ∀ i j, i ≠ j → col i = col j → M / r * (ρ (c i) + ρ (c j)) ≤ hypDist (c i) (c j))
    (i : ℕ) (s : Finset ℕ) (hs : ∀ j ∈ s, j ≠ i ∧ hypDist (c i) (c j) < M) : s.card ≤ n := by
  have hinj : Set.InjOn col s := by
    intro j hj j' hj' e
    by_contra hne
    have h1 := hcolor j j' hne e
    have h2 := hypDist_triangle (hc j) (hc i) (hc j')
    rw [hypDist_comm (c j) (c i)] at h2
    have h3 : M / r * (r + r) ≤ M / r * (ρ (c j) + ρ (c j')) :=
      mul_le_mul_of_nonneg_left (add_le_add (hρ _ (hc j)) (hρ _ (hc j'))) (by positivity)
    have h4 : M / r * (r + r) = M + M := by field_simp
    linarith [(hs j hj).2, (hs j' hj').2]
  have := Finset.card_le_card_of_injOn col (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _) hinj
  rwa [Finset.card_univ, Fintype.card_fin] at this

/-- Twelve points on a small circle about the barycentre of each cell of mass twelve form a
system of nodes: they lie near the centre of the cell and have the same two first moments as the
cell. -/
private theorem isNodes_circleNode {ν : Measure ℂ} {A r : ℝ} {R : ℕ → Set ℂ} {c β : ℕ → ℂ}
    {τ : ℕ → ℝ} (hr : 0 < r) (hρ : ∀ z ∈ 𝔻, r ≤ massRadiusDisc ν z) (hc : ∀ i, c i ∈ 𝔻)
    (hmass : ∀ i, ν (R i) = 12) (hβ : ∀ i, β i = (12 : ℂ)⁻¹ * ∫ ζ in R i, ζ ∂ν)
    (hβD : ∀ i, β i ∈ 𝔻) (hcβ : ∀ i, hypDist (c i) (β i) ≤ A * massRadiusDisc ν (c i))
    (hτ0 : ∀ i, 0 ≤ τ i) (hτ : ∀ i, τ i ≤ 1 / 6) :
    IsNodes 𝔻 hypDist (massRadiusDisc ν) ν 12 (A + 1 / r) R c (fun _ ↦ 2)
      fun i ↦ (Multiset.range 12).map (Disc.circleNode (β i) (τ i)) := by
  have hmem : ∀ i l, Disc.circleNode (β i) (τ i) l ∈ 𝔻 ∧
      hypDist (β i) (Disc.circleNode (β i) (τ i) l) ≤ 1 := fun i l ↦ by
    have h := Disc.circleNode_mem (hβD i) (hτ0 i) (hτ i) l
    exact ⟨h.1, h.2.trans (by linarith [hτ i])⟩
  refine ⟨fun i ↦ by simp, fun i w hw ↦ ?_, fun i w hw ↦ ?_, fun i j hj ↦ ?_⟩
  · obtain ⟨l, -, rfl⟩ := Multiset.mem_map.1 hw
    exact (hmem i l).1
  · obtain ⟨l, -, rfl⟩ := Multiset.mem_map.1 hw
    have h1 := hypDist_triangle (hc i) (hβD i) (hmem i l).1
    have h2 : 1 ≤ 1 / r * massRadiusDisc ν (c i) := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hr, one_mul]
      exact hρ _ (hc i)
    rw [add_mul]
    linarith [hcβ i, (hmem i l).2]
  · have hsum : (((Multiset.range 12).map (Disc.circleNode (β i) (τ i))).map (· ^ j)).sum =
        ∑ l ∈ Finset.range 12, Disc.circleNode (β i) (τ i) l ^ j := by
      rw [Multiset.map_map]
      rfl
    rw [hsum]
    have hj' : j = 0 ∨ j = 1 := by lia
    rcases hj' with rfl | rfl
    · have hreal : ν.real (R i) = 12 := by simp [Measure.real, hmass]
      simp [hreal]
    · simp only [pow_one]
      rw [Disc.sum_circleNode, hβ, mul_inv_cancel_left₀ (by norm_num)]

/-- A holomorphic function whose zeros are the nodes of a uniformly separated family, with the
multiplicity of the nodes, has simple and uniformly separated zeros. -/
private theorem simple_separated_zeros {h : ℂ → ℂ} {node : ℕ → ℕ → ℂ} {N : ℕ} {δ : ℝ}
    (hδ : 0 < δ) (hmem : ∀ i l, node i l ∈ 𝔻)
    (hsep : ∀ i j, ∀ l < N, ∀ k < N, (i, l) ≠ (j, k) → δ ≤ hypDist (node i l) (node j k))
    (hzero : ∀ w ∈ 𝔻, h w = 0 → ∃ i, w ∈ (Multiset.range N).map (node i))
    (hord : ∀ w ∈ 𝔻, analyticOrderAt h w =
      nodeCount (fun i ↦ (Multiset.range N).map (node i)) w) :
    (∀ w ∈ ball (0 : ℂ) 1, h w = 0 → analyticOrderAt h w = 1) ∧
      ∀ w ∈ ball (0 : ℂ) 1, ∀ w' ∈ ball (0 : ℂ) 1, h w = 0 → h w' = 0 → w ≠ w' →
        δ ≤ hypDist w w' := by
  have hinj : ∀ i j, ∀ l < N, ∀ k < N, node i l = node j k → i = j ∧ l = k := by
    intro i j l hl k hk e
    by_contra hne
    have h1 := hsep i j l hl k hk (by rwa [Ne, Prod.mk.injEq])
    rw [e, (hypDist_eq_zero_iff (hmem j k) (hmem j k)).2 rfl] at h1
    linarith
  have hnode : ∀ w ∈ 𝔻, h w = 0 → ∃ i, ∃ l < N, node i l = w := fun w hw h0 ↦ by
    obtain ⟨i, hi⟩ := hzero w hw h0
    obtain ⟨l, hl, e⟩ := Multiset.mem_map.1 hi
    exact ⟨i, l, Multiset.mem_range.1 hl, e⟩
  refine ⟨fun w hw h0 ↦ ?_, fun w hw w' hw' h0 h0' hne ↦ ?_⟩
  · obtain ⟨i, l, hl, rfl⟩ := hnode w hw h0
    have hnd : ((Multiset.range N).map (node i)).Nodup :=
      (Multiset.nodup_range N).map_on fun x hx y hy e ↦
        (hinj i i x (Multiset.mem_range.1 hx) y (Multiset.mem_range.1 hy) e).2
    have hcount : nodeCount (fun i ↦ (Multiset.range N).map (node i)) (node i l) = 1 := by
      rw [nodeCount, finsum_eq_single _ i]
      · exact Multiset.count_eq_one_of_mem hnd
          (Multiset.mem_map_of_mem _ (Multiset.mem_range.2 hl))
      · intro j hj
        refine Multiset.count_eq_zero.2 fun hm ↦ ?_
        obtain ⟨k, hk, e⟩ := Multiset.mem_map.1 hm
        exact hj (hinj j i k (Multiset.mem_range.1 hk) l hl e).1
    rw [hord _ hw, hcount, Nat.cast_one]
  · obtain ⟨i, l, hl, rfl⟩ := hnode w hw h0
    obtain ⟨j, k, hk, rfl⟩ := hnode w' hw' h0'
    refine hsep i j l hl k hk fun e ↦ hne ?_
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    rfl

/-- The upper bound of Theorem 4 at one zero `w`, when the mass radius `ρ` is at least `s`. -/
private theorem norm_le_of_bounds {h : ℂ → ℂ} {ψ : ℂ → ℝ} {C : ℝ≥0} {ρ s : ℝ} {z w : ℂ}
    (hs : 0 < s) (hρ : s ≤ ρ) (hw : w ∈ 𝔻) (h0 : h w = 0)
    (H : ENNReal.ofReal (‖h z‖ * Real.exp (-ψ z)) ≤
      C * (hypDistSet z {w | w ∈ 𝔻 ∧ h w = 0} / ENNReal.ofReal ρ)) :
    ‖h z‖ ≤ C / s * hypDist z w * Real.exp (ψ z) := by
  have hd := hypDist_nonneg z w
  have hρ0 : 0 < ρ := hs.trans_le hρ
  have h1 : hypDistSet z {w | w ∈ 𝔻 ∧ h w = 0} ≤ ENNReal.ofReal (hypDist z w) :=
    iInf₂_le w ⟨hw, h0⟩
  have h2 : ENNReal.ofReal (‖h z‖ * Real.exp (-ψ z)) ≤
      ENNReal.ofReal (C * (hypDist z w / ρ)) := by
    rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_div_of_pos hρ0]
    exact H.trans (by gcongr)
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  calc ‖h z‖ = ‖h z‖ * Real.exp (-ψ z) * Real.exp (ψ z) := by
        rw [mul_assoc, ← Real.exp_add]
        simp
    _ ≤ C * (hypDist z w / ρ) * Real.exp (ψ z) := by gcongr
    _ ≤ C * (hypDist z w / s) * Real.exp (ψ z) := by gcongr
    _ = C / s * hypDist z w * Real.exp (ψ z) := by ring

/-- The bounds of Theorem 4 in terms of the hyperbolic distance, when the mass radius of `μ` is
between two positive constants. -/
private theorem growth_of_bounds {h : ℂ → ℂ} {ψ : ℂ → ℝ} {μ : Measure ℂ} {N : ℕ} {C : ℝ≥0}
    {s R₀ : ℝ} (hs : 0 < s) (hR₀ : 0 < R₀) (hC : 0 < C)
    (hρ : ∀ z ∈ 𝔻, s ≤ massRadiusDisc μ z ∧ massRadiusDisc μ z ≤ R₀)
    (hbd : Thm4BoundsDisc ψ μ h N C) :
    (∀ z ∈ 𝔻, ‖h z‖ ≤ max ((C : ℝ) ^ 2) (C / s) * Real.exp (ψ z)) ∧
      (∀ z ∈ 𝔻, ∀ w ∈ 𝔻, h w = 0 →
        ‖h z‖ ≤ max ((C : ℝ) ^ 2) (C / s) * hypDist z w * Real.exp (ψ z)) ∧
      (∀ z ∈ 𝔻, ∃ w ∈ 𝔻, h w = 0 ∧ hypDist z w ≤ C * R₀ + 1) ∧
      ∀ ε > 0, ∀ z ∈ 𝔻, (∀ w ∈ 𝔻, h w = 0 → ε ≤ hypDist z w) →
        (C : ℝ)⁻¹ * (ε / R₀) ^ N * Real.exp (ψ z) ≤ ‖h z‖ := by
  refine ⟨fun z hz ↦ ?_, fun z hz w hw h0 ↦ ?_, fun z hz ↦ ?_, fun ε hε z hz hfar ↦ ?_⟩
  · exact (Prop2.upper_of_bounds (hbd z hz).2.1 (hbd z hz).2.2).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · refine (norm_le_of_bounds hs (hρ z hz).1 hw h0 (hbd z hz).2.1).trans ?_
    have := hypDist_nonneg z w
    gcongr
    exact le_max_right _ _
  · have h1 : hypDistSet z {w | w ∈ 𝔻 ∧ h w = 0} < ENNReal.ofReal (C * R₀ + 1) := by
      refine (hbd z hz).2.2.trans_lt ?_
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
      refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
      linarith [mul_le_mul_of_nonneg_left (hρ z hz).2 C.coe_nonneg]
    obtain ⟨w, hw⟩ := iInf_lt_iff.1 h1
    obtain ⟨hwZ, hw⟩ := iInf_lt_iff.1 hw
    exact ⟨w, hwZ.1, hwZ.2, ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hw).le⟩
  · have hD : ENNReal.ofReal (ε / R₀ * massRadiusDisc μ z) ≤
        hypDistSet z {w | w ∈ 𝔻 ∧ h w = 0} := by
      refine le_iInf₂ fun w hw ↦ ENNReal.ofReal_le_ofReal ?_
      refine le_trans ?_ (hfar w hw.1 hw.2)
      rw [div_mul_eq_mul_div, div_le_iff₀ hR₀]
      exact mul_le_mul_of_nonneg_left (hρ z hz).2 hε.le
    exact Prop2.lower_of_bounds (hs.trans_le (hρ z hz).1) (by positivity) hC (norm_nonneg _) hD
      (hbd z hz).1

/-- **Multiplier with separated zeros.** For a weight on the disc whose Laplacian is comparable
to the hyperbolic area there is a holomorphic `h` with `|h| ≤ C e^ψ` and `|h| ≤ C d(z, w) e^ψ` for
every zero `w`, and with `|h| ≥ c(ε) e^ψ` at distance at least `ε` from the zeros. The zeros are
simple and uniformly separated, and every point of the disc is at distance at most `K` from one
of them. The constants depend only on `a` and `b`. -/
theorem exists_separated_multiplier_disc {a b : ℝ} (ha : 0 < a) :
    ∃ (δ C K : ℝ) (c : ℝ → ℝ), 0 < δ ∧ 0 < C ∧ (∀ ε > 0, 0 < c ε) ∧
      ∀ (ψ : ℂ → ℝ) (μ : Measure ℂ), IsSubharmonicWeight 𝔻 ψ μ →
        ENNReal.ofReal a • hypArea ≤ μ → μ ≤ ENNReal.ofReal b • hypArea →
        ∃ h : ℂ → ℂ, DifferentiableOn ℂ h 𝔻 ∧
          (∀ z ∈ 𝔻, ‖h z‖ ≤ C * Real.exp (ψ z)) ∧
          (∀ z ∈ 𝔻, ∀ w ∈ 𝔻, h w = 0 → ‖h z‖ ≤ C * hypDist z w * Real.exp (ψ z)) ∧
          (∀ z ∈ 𝔻, ∃ w ∈ 𝔻, h w = 0 ∧ hypDist z w ≤ K) ∧
          (∀ ε > 0, ∀ z ∈ 𝔻, (∀ w ∈ 𝔻, h w = 0 → ε ≤ hypDist z w) →
            c ε * Real.exp (ψ z) ≤ ‖h z‖) ∧
          (∀ w ∈ 𝔻, h w = 0 → analyticOrderAt h w = 1) ∧
          ∀ w ∈ 𝔻, ∀ w' ∈ 𝔻, h w = 0 → h w' = 0 → w ≠ w' → δ ≤ hypDist w w' := by
  -- constants, depending only on `a` and `b`
  set b' := max b 1
  have hb'0 : 0 < b' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set Cd : ℝ≥0 := b'.toNNReal * 16 / a.toNNReal
  set R₀ : ℝ := (2 * ⌈1 / (a * Real.pi)⌉₊ + 1) * 1
  have hR₀ : 0 < R₀ := by positivity
  set ρu : ℝ := 15 * R₀
  have hρu : 0 < ρu := by positivity
  set ρl : ℝ := Real.arsinh (Real.sqrt (2 / b'))
  have hρl : 0 < ρl := Real.arsinh_pos_iff.2 (Real.sqrt_pos.2 (by positivity))
  obtain ⟨η, A, hη, hA, hpart⟩ := lemma4_disc_quant Cd ρu 12 (by norm_num)
  set K := A * ρu
  set M := 2 * K + 3
  have hM : 0 < M := by positivity
  set L := M / ρl
  obtain ⟨n₀, hcol⟩ := exists_separated_coloring_disc Cd ρu η A L
  set n := n₀ + 1
  set B := A + 1 / ρl
  have hB : 0 ≤ B := by positivity
  obtain ⟨N, C, -, hC1, hmult⟩ :=
    multiplier_of_nodes_disc Cd R₀ η A B (ρl / 2) 12 hη hA hB (by positivity) (by norm_num)
  obtain ⟨C₁, -, hcl⟩ := claim1_disc_quant Cd R₀ 0
  have hC0 : (0 : ℝ≥0) < C := lt_of_lt_of_le one_pos hC1
  obtain ⟨Cρ, hCρ, hρcomp⟩ := massRadiusDisc_lapNorm_quant Cd R₀
  have hCρ0 : 0 < Cρ := one_pos.trans_le hCρ
  refine ⟨1 / (36 * (12 * n + 1)), max ((C : ℝ) ^ 2) (C / (ρl / Cρ)), C * R₀ + 1,
    fun ε ↦ (C : ℝ)⁻¹ * (ε / R₀) ^ N, by positivity, lt_max_of_lt_left (by positivity),
    fun ε hε ↦ by positivity, fun ψ μ hψ hlow hup ↦ ?_⟩
  have hup' : μ ≤ ENNReal.ofReal b' • hypArea := by
    refine hup.trans (Measure.le_iff.2 fun s _ ↦ ?_)
    rw [smul_apply, smul_apply]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _
  have hcls : MeasClassDisc μ Cd R₀ := measClassDisc_of_le_hypArea ha hlow hup'
  have hν : MeasClassDisc (lapNorm μ) Cd ρu := hcls.lapNorm
  set ν := lapNorm μ
  -- bounds for the mass radius of `ν`
  have hρup : ∀ z ∈ 𝔻, massRadiusDisc ν z ≤ ρu := fun z hz ↦
    massRadiusDisc_le hρu (fun w hw ↦ (hν.mass w hw).le) hz
  have hρlow : ∀ z ∈ 𝔻, ρl ≤ massRadiusDisc ν z := fun z hz ↦
    arsinh_le_massRadiusDisc_lapNorm hb'0 hup' hρu (fun w hw ↦ (hν.mass w hw).le) hz
  -- the cells, their barycentres, and the nodes
  obtain ⟨R, hR⟩ := hpart ν hν
  obtain ⟨c, hc⟩ := hR.exists_cells
  have hcD : ∀ i, c i ∈ 𝔻 := hc.center_mem'
  have hmass : ∀ i, ν (R i) = 12 := fun i ↦ by rw [hc.measure_eq]; norm_num
  have hcell : ∀ i, ∀ w ∈ R i, hypDist (c i) w ≤ A * massRadiusDisc ν (c i) := hc.subset
  set β : ℕ → ℂ := fun i ↦ (12 : ℂ)⁻¹ * ∫ ζ in R i, ζ ∂ν
  have hbary : ∀ i, β i ∈ 𝔻 ∧ hypDist (c i) (β i) ≤ A * massRadiusDisc ν (c i) :=
    fun i ↦ barycentre_mem (hcD i) (hc.measurableSet i) (hc.subset_univ i) (hcell i)
      (hmass i)
  have hK : ∀ i, hypDist (c i) (β i) ≤ K := fun i ↦
    (hbary i).2.trans (mul_le_mul_of_nonneg_left (hρup _ (hcD i)) hA.le)
  obtain ⟨col, hcolor⟩ := hcol ν 12 R c hν hc
  have hnear : ∀ i, ∀ s : Finset ℕ, (∀ j ∈ s, j ≠ i ∧ hypDist (c i) (c j) < M) →
      s.card ≤ n := fun i s hs ↦
    (card_le_of_separated_coloring hcD hρl hM hρlow col hcolor i s hs).trans (Nat.le_succ n₀)
  obtain ⟨τ, hτ, hsep⟩ := Disc.exists_separated_circleNodes (n := n) (by lia) hcD
    (fun i ↦ (hbary i).1) hK le_rfl hnear
  set δ : ℝ := 1 / (36 * (12 * n + 1))
  have hδ0 : 0 < δ := by positivity
  set node : ℕ → ℕ → ℂ := fun i l ↦ Disc.circleNode (β i) (τ i) l
  have hτ0 : ∀ i, 0 ≤ τ i := fun i ↦ le_trans (by norm_num) (hτ i).1
  have hmem : ∀ i l, node i l ∈ 𝔻 := fun i l ↦
    (Disc.circleNode_mem (hbary i).1 (hτ0 i) (hτ i).2 l).1
  set Λ : ℕ → Multiset ℂ := fun i ↦ (Multiset.range 12).map (node i)
  have hnodes : IsNodes 𝔻 hypDist (massRadiusDisc ν) ν 12 B R c (fun _ ↦ 2) Λ :=
    isNodes_circleNode hρl hρlow hcD hmass (fun _ ↦ rfl) (fun i ↦ (hbary i).1)
      (fun i ↦ (hbary i).2) hτ0 fun i ↦ (hτ i).2
  obtain ⟨h, hhol, hzero, hord, hbd⟩ := hmult ψ μ ⟨hψ, hcls⟩ R c (fun _ ↦ 2) Λ hc
    hnodes (fun _ ↦ le_rfl) (fun i hi ↦ absurd (hρlow _ (hcD i)) (by
      rw [not_le]
      exact lt_of_le_of_lt hi (by linarith)))
  have hρμ : ∀ z ∈ 𝔻, ρl / Cρ ≤ massRadiusDisc μ z ∧ massRadiusDisc μ z ≤ R₀ := fun z hz ↦
    ⟨(div_le_iff₀' hCρ0).2 ((hρlow z hz).trans (hρcomp μ hcls z hz).2),
      (hcl μ hcls z hz z hz).2.1⟩
  obtain ⟨hsimple, hapart⟩ := simple_separated_zeros hδ0 hmem hsep
    (fun w hw h0 ↦ (hzero w hw).1 h0) hord
  obtain ⟨h1, h2, h3, h4⟩ := growth_of_bounds (by positivity) hR₀ hC0 hρμ hbd
  exact ⟨h, hhol, h1, h2, h3, h4, hsimple, hapart⟩

end OC
