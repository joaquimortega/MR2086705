# M07 Recursion — parts 1 and 3 of the proof of Theorem 3.1
Depends: M03, M05.

**Setting.** `r ∈ (1/2,1)`, `A = log 1/(1-r)` (called `a` in the paper), bubbles of radius `1-r = e^{-A}`, `S = {a ∈ Λ | 1/2 < |a| < r}`, `Ω = localChampagne Λ 0 r`, `u` its outer solution
(M03); `ω(0) = u(0)`. `n ≥ 1` fixed, `x = A/n`, `s_j = 1 - e^{-jx}`, `s_0 = 0`, `s_n = r`. `s_j^± = 1 - 2^{∓1}(1-s_j)`. `δ₀ = min(δ/2, 1/3)`. All constants `C` depend on `n` and the parameters, not
on `r, Λ`; "large `A`" means `r ≥ r₀`.
Facts: (F1) on `closure Ω`, `ρ(a,z) ≥ e^{-A}`, so `G_a(z) ≤ A`, for `a ∈ S`. (F2) For given `z` at most one `a ∈ S` has `ρ(a,z) < δ₀` (`rho_le_add`). (F3) `ρ(a,z) ≤ 1/3 ⇒ (1-|z|)/2 ≤ 1-|a| ≤ 2(1-|z|)`.
(F4) A boundary point of `Ω ∩ ball 0 s_j` is either in `closure Ω`, `|z| = s_j`, or in `∂Ω`, `|z| ≤ s_j < 1` — there `u = 0` and `ρ(a,z) = e^{-A}` for some `a ∈ S`. (For `j = n` as well: `r < 1`.)

```lean
theorem exists_harmonicMeasure_le (hδ : 0 < δ) (hδ1 : δ < 1) (hα : 0 ≤ α) (hC₀ : 0 ≤ C₀)
    (hε : 0 < ε) :
    ∃ r₀ ∈ Ioo (1 / 2 : ℝ) 1, ∀ r ∈ Ioo r₀ 1, ∀ Λ : Set ℂ, SepBy δ Λ → LowerSum Λ α C₀ →
      (harmonicMeasure (localChampagne Λ 0 r) 0).real (sphere (0 : ℂ) 1) ≤
        Real.exp (-(α - ε))
```
Take `β`, and `C₀` for the upper sums, from `exists_upperSum_of_sepBy` (they depend only on `δ`; only a crude upper bound is needed here).
If `α ≤ ε` the claim is `ω ≤ 1 ≤ e^{ε-α}`. Let `M_j = sup{u(z) : z ∈ closure Ω, |z| = s_j}` (or "a bound `M_j ≥ 0`"). `M_n ≤ 1`.
Let `A_j = {a ∈ S | s_{j-1} < |a| ≤ s_j^-}`, `U_j = ∑_{A_j} G_a`. With `b = βx + C`:
1. On `|z| = s_j`: `U_j(z) ≤ C`. (`1-|a| ≥ 2(1-|z|)`, so `ρ ≥ 1/3 ≥ δ₀`; `exists_sum_green_le` with `s = s_j^- ≤ |z|`: `log⁺ = 0`.)
2. On `closure Ω`: `U_j ≤ A + b` (F1, F2, `exists_sum_green_annulus_le` with `s' = s_{j-1}`, `s = s_j^-`).
3. On `|z| = s_{j-1}`: `U_j(z) ≥ αx - C`. (`exists_le_sum_green_annulus` with `s' = max(s_{j-1}, 1/2)`, `s = s_j^-`, `F = {a ∈ Λ | s' < |a| ≤ s}`, which is `⊆ A_j` as `s_j^- < r`;
   `log((1-s')/(1-s)) ≥ x - 2 log 2`. Need `s' ≤ s`: true for `x ≥ 2 log 2`.)
4. Compare `u` with `w = M_j(1 - (U_j - C)/(A+b))` in `Ω ∩ ball 0 s_j`: `w ≥ M_j ≥ u` on `|z| = s_j` by 1; `w ≥ 0 = u` on the bubbles by 2. So
   `M_{j-1} ≤ M_j(1-θ)`, `θ = (αx - 2C)/(A+b)`.
5. `u(0) = M_0 ≤ (1-θ)^n ≤ e^{-nθ}` (`θ ≤ 1`, or use `M_j ≥ 0`), `nθ = (αA - 2nC)/(A(1+β/n)+C)`, which tends to `α/(1+β/n)` as `A → ∞`. Choose `n` with `α/(1+β/n) ≥ α - ε/2`, then `r₀`.

```lean
theorem exists_harmonicMeasure_ge (hδ : 0 < δ) (hδ1 : δ < 1) (hβ : 0 ≤ β) (hC₀ : 0 ≤ C₀)
    (hε : 0 < ε) :
    ∃ r₀ ∈ Ioo (1 / 2 : ℝ) 1, ∀ r ∈ Ioo r₀ 1, ∀ Λ : Set ℂ, SepBy δ Λ → UpperSum Λ β C₀ →
      Real.exp (-(β + ε)) ≤
        (harmonicMeasure (localChampagne Λ 0 r) 0).real (sphere (0 : ℂ) 1)
```
Let `n ≥ 4(β+1)`. Put `κ = (βx + C)/A = β/n + C/A` and `A* = A(1-κ)`; for large `A`, `κ ≤ 1/2`, `A* ≥ A/2`. Let `g(z) = ∑_{a∈S, ρ(a,z)<δ₀} G_a(z)`. Claim, for `0 ≤ j ≤ n`, `m_j = (1-κ)^{n-j+1}`:
> (P_j) `u(z) ≥ m_j(1 - g(z)/A*)` for `z ∈ Ω`, `|z| = s_j`.
* (P_n). In all `Ω`, `u ≥ 1 - ∑_S G_a/A` (compare: on the circle `1 ≤ 1`; on bubbles `≤ 0`). For `|z| = r`: `∑_{S, ρ≥δ₀} G_a(z) ≤ C` (`exists_sum_green_le`, `s = r`). So
  `u ≥ 1 - κ - g/A = (1-κ)(1 - g/A*)`.
* (P_j) ⇒ (P_{j-1}). Weights: `c_a = 1/A*` if `s_j^- < |a| ≤ s_j^+` ("near"), `c_a = 1/A` if `|a| ≤ s_j^-` ("far"); `V = ∑_{a∈S, |a| ≤ s_j^+} c_a G_a`. Compare `u` with `w = m_j(1-V)` in `Ω ∩ ball 0 s_j`:
  - on the bubble of `a` (F4), `|z| ≤ s_j` and `ρ(a,z) = e^{-A} ≤ 1/3`, so `|a| ≤ s_j^+` (F3) and `V ≥ c_a A ≥ 1`: `w ≤ 0 = u`;
  - at `z ∈ Ω`, `|z| = s_j`: each `a` with `ρ(a,z) < δ₀` is near (F3), so `V ≥ g/A*` and `w ≤ m_j(1-g/A*) ≤ u`.
  At `z ∈ Ω`, `|z| = s_{j-1}`: the `a` with `ρ(a,z) < δ₀` satisfy `|a| ≤ s_{j-1}^+ ≤ s_j^-` (for `x ≥ 2 log 2`), so they are far and contribute `g/A`. The others:
  `(1/A)∑_{|a|≤s_j^+, ρ≥δ₀} G_a + (1/A* - 1/A)∑_{near, ρ≥δ₀} G_a ≤ (β(x + log 2) + C)/A + (1/A)(β log 4 + C)` (`exists_sum_green_le` with `s = s_j^+`; `exists_sum_green_annulus_le` with `s' = max(s_j^-,0)`),
  `≤ κ` for the right choice of `C` in `κ`. So `V ≤ κ + g/A` and `u ≥ m_j(1-κ-g/A) = m_j(1-κ)(1-g/A*)`.
* `j = 0`: `z = 0`, `ρ(a,0) = |a| > 1/2 > δ₀`, `g(0) = 0`: `u(0) ≥ (1-κ)^{n+1}`.
* `(1-κ)^{n+1} → (1-β/n)^{n+1}` as `A → ∞`, and `→ e^{-β}` as `n → ∞`: choose `n` with `(1-β/n)^{n+1} > e^{-(β+ε/2)}`, then `r₀`. (`Real.tendsto_one_add_div_pow_exp`.)

## Implementation notes
* The common setting is in `HarmonicMeasureDensities/Annuli.lean` (also used by M08): the radii `level x j = s_j`, the domain `holes S r`, the comparison principles `le_on_holes` and
  `le_on_holes_level`, and (F1)–(F3). For a fixed `Λ` the estimates of M05 for the sums of Green functions are the hypotheses `DiskSumLE Λ β δ₀ K`, `AnnulusSumLE Λ β δ₀ K` and
  `LEAnnulusSum Λ α K`; the private lemmas of M07 and M08 use only these, not `UpperSum` and `LowerSum`.
* Quantitative estimates are proved for `n` annuli of
  log-width `x` with `1 - r = e^{-nx}`, `x ≥ 3 log 2`; `n` and `r₀` are then chosen by separate real-variable lemmas (no limits are used).
* First part: the factor is `max 0 (1 - θ)`, so `θ ≤ 1` is not needed.
* Third part: `δ₀ = min(δ/2, 1/4)` instead of `min(δ/2, 1/3)`, so that `ρ(a, z) < δ₀` gives the strict inequalities
  `s_j^- < |a| < s_j^+` and the near points are exactly in the range that gets the weight `1/A*`. The induction is on
  `(1 - κ)^{n-j+1} (1 - g/A*) ≤ u`, and `(1 - κ)^{n+1}` is bounded below by `1 - y ≥ e^{-y/(1-y)}` instead of
  `Real.tendsto_one_add_div_pow_exp`.
