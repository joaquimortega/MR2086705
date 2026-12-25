# M11 TheoremA — Theorem A for functions of class C²
Depends: M01, and the vendored library `OrtegaCerdaMultipliers` (`../OrtegaCerdaMultipliers/VENDORED.md`). Used by M10.

The paper quotes Theorem A from K. Seip, *On Korenblum's density condition for the zero sequences of `A^{-α}`*, J. Anal. Math. 67 (1995).
Until December 2026 it was an explicit hypothesis `HMD.TheoremA` of Lemmas 4.1 and 4.2; now it is a theorem.
```lean
theorem theoremA (hΨ : ContDiffOn ℝ 2 Ψ 𝔻)
    (hΔ : ∃ c C : ℝ, 0 < c ∧ ∀ z ∈ 𝔻, c / (1 - ‖z‖ ^ 2) ^ 2 ≤ Laplacian.laplacian Ψ z ∧
      Laplacian.laplacian Ψ z ≤ C / (1 - ‖z‖ ^ 2) ^ 2) :
    ∃ (g : ℂ → ℂ) (S : Set ℂ), HasZeroSet g S ∧ IsUniformlyDense S ∧
      ∃ c C : ℝ, 0 < c ∧ ∀ z ∈ 𝔻, c * (rhoSet z S * Real.exp (Ψ z)) ≤ ‖g z‖ ∧
        ‖g z‖ ≤ C * (rhoSet z S * Real.exp (Ψ z))
```
**Step 1, the weight.** `μ = ΔΨ dm` satisfies `a·A ≤ μ ≤ b·A`, with `A = dm/(1-|z|²)²` the hyperbolic area (`exists_rieszMeasure`), and `Ψ` is a weight with
Riesz measure `μ` (Green's formula, vendored).

**Step 2, the multiplier** (`OC.exists_separated_multiplier_disc`). The disk is cut into cells `R_i` of mass `μ(R_i)/2π = 12` and hyperbolic diameter bounded above and below. In
each cell twelve points on a small circle around the barycentre have the same two first moments as `μ/2π`. The radii of the circles are chosen one after the other so that all
the points are uniformly separated. The sum of `log ρ(z, ·)` over the points minus the potential of `μ/2π`, cell by cell, converges, and `Ψ` plus this sum is `log|h|` with `h`
holomorphic. The zeros of `h` are the points, simple. With `d` the hyperbolic distance:
(i) `|h| ≤ C e^Ψ` and `|h(z)| ≤ C d(z,w) e^{Ψ(z)}` for every zero `w`; (ii) every `z` has a zero at distance `≤ K`; (iii) `|h(z)| ≥ c(ε) e^{Ψ(z)}` if all the zeros are at distance `≥ ε`.
(The bounds of the vendored Theorem 4 have a power `d^M` in the lower estimate, so near the zeros they are not enough.)

**Step 3, upper estimate.** `d ≤ 5ρ` if `d ≤ 1`, and `ρ ≥ 1/5` if `d ≥ 1`; so (i) gives `|h(z)| ≤ 5C min(1, ρ(z,w)) e^{Ψ(z)}` for every zero `w`; take the infimum.

**Step 4, the zeros are uniformly dense.** Separated by Step 2, and `ρ(z, w) ≤ tanh K` by (ii).

**Step 5, lower estimate** (`le_norm_of_isolated_zero`). Let `s` be the separation of the zeros for `ρ`, and `t = s/2`. If `ρ(z, w) > t` for all the zeros, (iii) is enough. Otherwise
let `ρ(z, w) ≤ t`. In `D(w, t)` the only zero is `w`, and on its boundary all the zeros are at distance `≥ t`, so `|h| ≥ c e^Ψ` there. Let `b_w` be the Blaschke factor and `g = h/b_w`,
without zeros in `D(w, t)`. The function `Ψ - log|g|` is `C²` near `D(w, t)`, with Laplacian `ΔΨ ≥ 0`, and on the boundary it is at most `-log c`, because `|g| ≥ |h|`. By the maximum principle
it is at most `-log c` in `D(w, t)`: `|h(z)| = ρ(z, w)|g(z)| ≥ c ρ(z, w) e^{Ψ(z)}`.
The values of `e^Ψ` at two points of the disk `D(w, t)` need not be comparable, because `Ψ` may have any harmonic part; the argument does not need it.

**Generality.** `C²` is used only in Step 1 and in the maximum principle of Step 5; the multiplier of Step 2 exists for continuous weights with Laplacian in the sense of distributions. The case `C²` is enough for M10.
