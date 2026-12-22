# M08 WeightedSums — parts 2 and 4 of the proof of Theorem 3.1
Depends: M03, M05. Same setting and facts (F1)–(F4) as M07. Annuli `A_j = {a ∈ S | s_{j-1} < |a| ≤ s_j}`, `1 ≤ j ≤ n`: a partition of `S`. `U_j = ∑_{A_j} G_a`, `U = ∑_j w_j U_j`:
harmonic in `Ω`, continuous on the closure, `0` on the circle. Shared helpers with M07 (setting, facts) should be put in a common file, e.g. `Annuli.lean`, by whoever comes first.

```lean
theorem weights_identity (q : ℝ) (m : ℕ) : q ^ m + (1 - q) * ∑ l ∈ Finset.range m, q ^ l = 1
```
`mul_geom_sum`/induction.
```lean
theorem exists_harmonicMeasure_ge_of_center (hδ : 0 < δ) (hδ1 : δ < 1) (hε : 0 < ε) :
    ∃ ε' : ℝ, 0 < ε' ∧ ∀ α ∈ Icc 0 B, ∀ C₀ : ℝ, 0 ≤ C₀ →
      ∃ r₀ ∈ Ioo (1 / 2 : ℝ) 1, ∀ r ∈ Ioo r₀ 1, ∀ Λ : Set ℂ, SepBy δ Λ → LowerSum Λ α C₀ →
      (∀ F : Finset ℂ, (∀ a ∈ F, a ∈ Λ ∧ 1 / 2 < ‖a‖ ∧ ‖a‖ < r) →
        ∑ a ∈ F, green a 0 ≤ (α + ε') * Real.log (1 / (1 - r)) + C₀) →
      Real.exp (-(α + ε)) ≤
        (harmonicMeasure (localChampagne Λ 0 r) 0).real (sphere (0 : ℂ) 1)
```
(If `B < 0` there is nothing to prove, `ε' = 1`.) `b = max(0, αx - C)`, `q = 1 - b/A ∈ [0,1]`, `w_j = q^{n-j}/A`.
1. *`U ≥ 1` on the bubbles.* Let `ρ(c,z) = e^{-A}`, `c ∈ A_i`. `U_i(z) ≥ G_c(z) = A`. For `j > i`: `1-|z| ≥ (1-|c|)/2 ≥ (1-s_{j-1})/2`, so `|z| ≤ s' := max(s_{j-1}^+, 1/2)`, and
   `exists_le_sum_green_annulus` (`s = s_j`; points `|a| < r` for `j = n`: apply it with all points `s' < |a| ≤ s_j` of `Λ`; for `j = n` a point with `|a| = r` is not in `S`; use `s = r^- `, i.e. `1-s = 2(1-r)`)
   gives `U_j(z) ≥ αx - C`, hence `≥ b` (`U_j ≥ 0`). So `U(z) ≥ w_iA + b∑_{j>i}w_j = q^{n-i} + (b/A)∑_{l<n-i}q^l = 1`.
2. So `ω(0) ≥ 1 - U(0)` (`le_harmonicMeasure` with `1-U`: `= 1` on the circle, `≤ 0` on bubbles).
3. `U_j(0) ≥ b` for every `j` (same lemma, `z = 0`), `∑_j U_j(0) = ∑_S G_a(0) ≤ (α+ε')A + C₀`, `0 ≤ w_j ≤ 1/A`. So
   `U(0) = b∑w_j + ∑w_j(U_j(0)-b) ≤ 1 - q^n + ((α+ε')A + C₀ - nb)/A ≤ 1 - q^n + ε' + C/A` (`nb ≥ αA - nC`).
4. `ω(0) ≥ q^n - ε' - C/A`, `q ≥ 1 - α/n`. For `n ≥ n₀(B, ε)`, `(1-α/n)^n ≥ e^{-α}(1-…)`: uniformly for `α ∈ [0, B]`, `(1-α/n)^n ≥ e^{-α} - η`, e.g. `(1-α/n)^n ≥ e^{-α}(1-α²/n)`
   (`log(1-y) ≥ -y - y²` for `0 ≤ y ≤ 1/2`, and `e^{-y'} ≥ 1-y'`). Choose `η`, `ε'` and `C/A` each at most `(e^{-α}-e^{-(α+ε)})/3`, which is `≥ e^{-B}(1-e^{-ε})/3`.
   Order of choices: `ε'` from `B, ε`; then `n`; then `α, C₀`; then `r₀`.
```lean
theorem exists_harmonicMeasure_le_of_center (hδ : 0 < δ) (hδ1 : δ < 1) (hε : 0 < ε) :
    ∃ ε' : ℝ, 0 < ε' ∧ ∀ β ∈ Icc 0 B, ∀ C₀ : ℝ, 0 ≤ C₀ →
      ∃ r₀ ∈ Ioo (1 / 2 : ℝ) 1, ∀ r ∈ Ioo r₀ 1, ∀ Λ : Set ℂ, SepBy δ Λ → UpperSum Λ β C₀ →
      (∃ F : Finset ℂ, (∀ a ∈ F, a ∈ Λ ∧ 1 / 2 < ‖a‖ ∧ ‖a‖ < r) ∧
        (β - ε') * Real.log (1 / (1 - r)) - C₀ ≤ ∑ a ∈ F, green a 0) →
      (harmonicMeasure (localChampagne Λ 0 r) 0).real (sphere (0 : ℂ) 1) ≤
        Real.exp (-(β - ε))
```
`b = βx + C`, `q = A/(A+b)`, `w_j = q^{n-j}/(A+b)`.
1. *`U ≤ 1` on the bubbles.* `ρ(c,z) = e^{-A}`, `c ∈ A_i`; `c` is the only point with `ρ < δ₀`. For `j > i`, `U_j(z) ≤ b` (`exists_sum_green_annulus_le`). As `w_j` increases with `j`,
   `∑_{j≤i}w_jU_j(z) ≤ w_i∑_{|a|≤s_i}G_a(z) ≤ w_i(A + β log⁺((1-|z|)/(1-s_i)) + C) ≤ w_i(A+b)`, since `1-|z| ≤ 2(1-|c|) ≤ 2(1-s_{i-1})` (`exists_sum_green_le`, `s = s_i`).
   Total `≤ q^{n-i} + (b/(A+b))∑_{l<n-i}q^l = 1` (`1-q = b/(A+b)`).
2. `ω(0) ≤ 1 - U(0)` (`harmonicMeasure_le` with `1-U`: `≥ 0` on `∂Ω`, `= 1` on the circle).
3. `U_j(0) ≤ b` (`ρ(a,0) = |a| > 1/2 ≥ δ₀`), `∑U_j(0) ≥ (β-ε')A - C₀` (terms `≥ 0`, `F ⊆ S`), `w_j ≤ 1/(A+b)`:
   `U(0) = b∑w_j - ∑w_j(b-U_j(0)) ≥ 1 - q^n - (nb - (β-ε')A + C₀)/(A+b) ≥ 1 - q^n - ε' - C/A`.
4. `ω(0) ≤ q^n + ε' + C/A`, `q^n ≤ (1+β/n)^{-n}` (as `b/A ≥ β/n`), and `(1+β/n)^n ≥ e^{β-β²/n}` (`log(1+y) ≥ y - y²`). Choose `n`, `ε'`, `r₀` as before, uniformly in `β ∈ [0, B]`.

## Implementation notes
* The annuli are indexed from `0`: `(s_i, s_{i+1}]`, `i < n`, with weights `q^{n-1-i}/A` resp. `q^{n-1-i}/(A+b)`.
* In part 2 the lower estimate for the annulus `(s_j, s_{j+1}]` is applied, for every `j`, to the points with
  `|a| ≤ s_{j+1}^- = 1 - 2(1 - s_{j+1})` (`le_sum_green_level` in `Annuli.lean`, shared with M07), so the last annulus needs no special case.
* `(1 - α/n)^n` and `(1 + β/n)^n` are estimated by `e^{-t/(1-t)} ≤ 1 - t` (`exp_neg_div_le_one_sub`), with
  `ε' = e^{-(B+ε)} ε/4` in part 2 and `e^{-B} ε/4` in part 4.
