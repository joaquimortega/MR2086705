# rv0 — independent audit of MR2086705 (Ortega-Cerdà–Seip, *Harmonic measure and uniform densities*)

Source of truth: the 19 pages of `2004Indiana.pdf`, read as images (pp. 905–923). TeX = `champrev6.tex` (line numbers `l.`).
Abbreviations: `L = log 1/η(r)`, `a = log 1/δ(r)`, `ℓ(r) = log 1/(1-r)`, so `nL = ℓ(r)`.
All computations were redone by hand. Checked also by script (numerical or sympy): the integral of Lemma 5.1, the Laplacian of `log 1/(1-|z|²)`, both weight recursions, both formulas for `U_n(0)`, the smoothing kernel of Lemma 4.1, the example of A-01.
Not checked: results quoted from other papers (Theorem A from [8], Theorem B from [5], the results of [6] and [7]).

**Overall.** Theorem 2.1 (with the hypothesis of N-02) and Theorem 3.1 (with the `D⁺` of N-01) are correct. Every problem below can be repaired without changing the method.

## 1. Verdict on N-01…N-19

| Id | Verdict | Page, printed text, comment |
|---|---|---|
| N-01 | **Confirmed (E)** | p. 910, denominator of `D⁺(Λ)` printed `1/(1 - r)`; in `D⁻` it is `log 1/(1-r)`. Introduced by the journal: the TeX (l. 347–348) is right. With the printed text `D⁺ = 0` for every separated `Λ`, and `D⁻ ≤ D⁺` just below fails. |
| N-02 | **Confirmed (E)** | p. 908: "assume that φ is a nonincreasing function on (0, 1) such that the closed disks … are pairwise disjoint". P. 906 has "a nonincreasing function bounded by some constant less than 1". Example: `m = min\|λ\| > 0`, `φ(t) = 1-t²` near `0`, tiny from some `t < m` on; the disks do not see `φ` near `0`, but `∫_0 dt/log(1/φ) = ∫_0 dt/t² = ∞`. Only the behaviour at `t → 1` matters. Correction: "a nonincreasing function on (0,1), bounded by some constant less than 1, such that …". |
| N-03 | **Confirmed (E)** | p. 920, `U_j(z) = (log(1/\|h(z)\|) + j(α+ε)log(1/η(r)) + C)/(log(1/δ(r)) + (α+ε)log(1/η(r)))`. On `∂D(λ,δ)` one has only `log 1/\|h\| ≥ a - (α+ε) log 1/(1-\|λ\|) - C`. For `λ` near `C_j` the numerator is about `a`, so `U_j ≈ a/(a+(α+ε)L) < 1`. With denominator `a`: `R_j ≥ (a-(α+ε)L-2C)/a`, and `log 1/P_n ≤ n((α+ε)L+2C)/a·(1+o(1))`, the same final line. The printed bound for `R_j` is stronger than what is proved, since `1/(1+x) > 1-x`. (The denominator is right in part 1, p. 916, where an upper bound by 1 is needed.) |
| N-04 | **Confirmed (T)** | p. 920: "is bounded from below by 0 on C_j(r) and above by 1 on ∂D(λ, δ(r))" → "from below by 0 on `C_j(r)` and by 1 on …". Next display "U_j(z) ≥ ((α+ε)log(1/η(r)) + 2C)/…" → `≤`. Same in the TeX. |
| N-05 | **Confirmed (G)** | p. 921: `d(r) = inf_{λ∈Λ} log\|B_λ(λ)\|` and "by our definition of α", while `D⁺` is a supremum over `z ∈ 𝔻`. The result is true. Caution: Harnack at a fixed distance is not enough, because it loses a multiplicative factor on a quantity of size `ℓ(r)`. Take `λ` with `ρ(z*,λ) = s` and `z*` a maximum point given by the maximum principle; Harnack gives a factor `1 - O(s)`; let `s → 0` after `r → 1`. Also, `λ` may be far from `z`, so one must check that the points with `ρ(·,z) < r`, `ρ(·,λ) ≥ r` contribute `O(1)`; they do. Blueprint M05 does use small `δ₁`. |
| N-06 | **Confirmed as a gap; the printed claim is nevertheless true** | p. 917 and p. 921: "note that by our definition of α, ε = ε(r) → 0 when r → 1". The definition gives this only along a sequence, and that suffices. But the lower and upper limits in `D^±` are in fact limits, see A-02, so "`ε(r) → 0`" is correct as printed and only its justification is missing. The notebook should say so. |
| N-07 | **Confirmed (T)** | p. 922: "ω(0, ∂𝔻, Ω_δ(0, r)) ≥ (a/(a+b))^n + (ξ+ε)…" → `≤`. Same in the TeX. The last term has a further error, A-03. |
| N-08 | **Confirmed (G)** | p. 916 "by slightly perturbing a finite number of points λ. (Alternatively, … circles with small detours …)"; p. 920 "We may assume the sequence Λ ∪ Σ is bounded away from the circles C_j(r). (Alternatively, we may make small detours around the points.)". If a circle meets a bubble, `R_j = 0`. A circle avoiding all points uniformly need not exist near `C_j`; moving `λ` changes the domain. The detours do work. The case `j = 1`, where `C_0 = {0}`, is a separate problem: A-04. |
| N-09 | **Confirmed (S)** | I checked the idea: with `U_j = ∑ log 1/ρ` over one annulus, `1-Q_j ≥ ((D⁻-ξ)L - C)/(a+(D⁺+ξ)L)` and `1-R_j ≤ ((D⁺+ξ)L+C)/a`; the relative error is `O(L/a) + O(1/L) + o(1)`. A simplification, not a defect. |
| N-10 | **Confirmed (S), only for `δ(r) = 1-r`** | p. 916. Then `L/a = 1/n` and the total error is `O(1/n)`. For general `δ`, as in the paper's "general argument", `n` must grow like `log(1/(1-r))/log(1/δ)` times something tending to infinity. Add the restriction. |
| N-11 | **Confirmed (T)** | p. 915, proof of Lemma 5.1: `∑_{λ∈Λ}` three times (once in `log\|B(z)\|`, twice in the display of `1-ρ²`); must be `λ ∈ Λ, \|λ\| < r`. As printed the sums diverge when `Λ` is uniformly dense. |
| N-12 | **Refuted as an error** | p. 909, `sup_j sup_{z∈C_j} ρ(z, λ_z) < 1`. The circles are defined for `j = 0, 1, …` and `λ_z` is defined for `z ∈ C_{j-1}`, `j ≥ 1`, i.e. for `z` on any circle. So the supremum over `j ≥ 0`, `z ∈ C_j` is the same as over `j ≥ 1`, `z ∈ C_{j-1}`. Writing `C_{j-1}` is a matter of taste. The real problem at this place is A-05. |
| N-13 | **Confirmed (C)** | p. 908: "we may safely disregard a finite number of points". Short proof: let `v = ω(·,∂𝔻,Ω(Λ_r,φ)) > 0` and let `F` be the removed bubbles. If `ω(·,∂𝔻,Ω(Λ,φ)) ≡ 0`, then `v ≤ max_F v` on `Ω(Λ,φ)`, so `v` has an interior maximum and is constant, against `v = 0` on the remaining bubbles. Then use connectedness to reach `0`. |
| N-14 | **Confirmed (C)** | p. 908, "for some K > 1". The printed text is correct; "equivalently for every" is a remark. |
| N-15 | **Confirmed (T)** | p. 906 "of a set A ∈ ∂Ω"; p. 907 "with norm less than 1" (the norm equals 1). |
| N-16 | **Confirmed (T)** | p. 912 "The proof of Theorem 2 combines"; p. 915 heading "5. Proof of Theorem 2". The text on p. 915 "We turn to the proof of Theorem 3.1" is right. In the TeX, numbers are typed by hand at l. 442, 608, 643. |
| N-17 | **Confirmed (T)** | p. 919: "(the first term is bounded and the second tends to 0)" → "bounded away from 0". The first term tends to `e^{-α}` for `δ = 1-r`. |
| N-18 | **Not a defect of the paper; keep only as a formalization remark** | p. 913. `Δu_r` does jump where `ρ(z,λ) = r`. But Theorem A as printed (p. 912) asks only that the Laplacian satisfy (4.1), not that `Ψ ∈ C²`. Whether [8] assumes more was not checked. |
| N-19 | **Confirmed (C)** | p. 910: "Note that we always have D⁻(Λ) ≤ D⁺(Λ) < ∞, and that D⁻(Λ) > 0 if and only if Λ is a uniformly dense sequence." True, with standard short proofs. |

## 2. New findings

Types as in the notebook. Ordered by weight. All are also in the TeX unless noted.

**A-01 (E, harmless) p. 908.** Printed: `∑_{|λ|≥r} log(1/|λ|)/log(1/φ(|λ|)) ≲ ∫_r^1 dt/((1-t)log(1/φ(t)))`.
Reason: false with a constant independent of `r`. `φ` is nonincreasing, so the term of `λ` is controlled by the integral over an interval to the *left* of `|λ|`. Example: `r_k = 1-2^{-k}`, `Λ` with about `2^k` points on `|z| = r_k`, `log 1/φ = m·m!` on `(r_{m-1}, r_m]`. At `r = r_k` the ratio sum/integral grows like `k` (computed: 6.5, 10.5, 19.0, 36.2 for `k = 3, 6, 12, 24`).
Correction: lower limit `2r-1` (with `1/2 < r < 1`) in the integral. The conclusion is unchanged, since that integral also tends to 0. Also `|λ| ≥ r` should be `|λ| > r` to match `Λ_r` (trivial).

**A-02 (G; completes N-06) pp. 917, 921.** The lower and upper limits defining `D^±` are limits, which justifies "`ε(r) → 0`".
Proof: put `S(t) = inf_z ∑_{ρ(λ,z)<1-e^{-t}} (1-ρ(λ,z))`. Move `z` to 0 and let `F` be the sum of `log 1/ρ(·,λ)` over `1-e^{-s} ≤ |λ| < 1-e^{-s-t}`. On `|w| = 1-e^{-s}`, `F(w) ≥ S(t) - C`: the points inside the circle contribute `O(1)` by the computation of Lemma 5.1, and so does the outermost shell. By the minimum principle `F(0) ≥ S(t) - C`, so `S(s+t) ≥ S(s) + S(t) - C`; Fekete's lemma gives the limit of `S(t)/t`. For the supremum, leave out the points near the circle and use the maximum principle: subadditivity up to `C`.
Correction: either add this remark or write "along a suitable sequence `r_k → 1`", which is enough.

**A-03 (E, harmless) p. 922.** Printed: `U(0) ≥ 1-(a/(a+b))^n - n(ξ+ε) log(1/η)/(log(1/δ)+log(1/η))`, and the same factor `(ξ+ε)·log(1/(1-r))/(log(1/δ)+log(1/η))` in the next display.
Reason: the line above gives `U_n(0) ≥ b - n(ξ-ε)L` (correct), and `w_n = 1/(a+b)`, `b = (α+ξ)L`. So the error term is `n(ξ-ε)L/(a+b)`. The printed term has the wrong sign of `ε` (which matters if `ε < 0`, not excluded) and the wrong denominator (too large if `α+ξ < 1`, so the printed inequality does not follow).
Correction: replace by `n(ξ-ε) log(1/η)/(a+b)` and `(ξ-ε) log(1/(1-r))/(a+b)`, together with N-07.

**A-04 (E/G) pp. 916–918, 920–922: the points with `|λ| ≤ 1/2` and the centre.** The domain `Ω_δ(0,r)` has bubbles only for `1/2 < |λ| < r`, but the auxiliary functions use all of `Λ`.
- p. 917: "Let `B_j` be the Blaschke product with zeros λ ∈ Λ such that `1-η^{j-1}(r) ≤ |λ| < 1-η^j(r)`". For `j = 1` this includes `|λ| ≤ 1/2`. Then the first inequality of `∑ U_j(0) ≤ log 1/|B_0(0)|` (p. 918) goes the wrong way, because `B_0` has only the zeros with `1/2 < |λ| < r`.
- p. 921, "let `B_j` and `U_j` be as before": here `0 = λ* ∈ Λ`, so `B_1(0) = 0`, `U_1(0) = +∞`, and "`U_j(0) ≤ (α+ξ)log(1/η)`" (p. 922) is false for `j = 1`.
- p. 920 (`h = fg`): again `0 = λ ∈ Λ`, so `h(0) = 0` and `U_1 = +∞` on `C_0 = {0}`; the estimate of `R_1` says nothing. On p. 916 (`h = f/g`) a pole of `h` near `0` spoils the lower bound of `U_1` on `C_0`.

Correction: in the definition of `B_j` add "`and |λ| > 1/2`" (then `∑_j U_j(0) = log 1/|B_0(0)|`). In parts 1 and 3 divide out of `h` the zeros and poles in `|z| ≤ 1/2`; there is a bounded number of them, and `log|h|` changes by `O(1)` on the circles `C_j`, `j ≥ 1`, and on the bubbles.

**A-05 (G) pp. 909–910.** Printed: "This harmonic measure can be estimated because sup ρ(z, λ_z) < 1".
Reason: this is not sufficient. The domain is `D_j ∖ D_{λ_z}`, and if `λ_z` is very close to `C_j` the harmonic measure of `∂D_{λ_z}` is not `≳ 1/log(1/φ)`; the disk may even cross `C_j`. One needs `λ_z` at a fixed pseudohyperbolic distance from `C_j`.
Correction: choose `K` so large that `λ_z` can be taken with also `1-|λ_z| ≥ 2K^{-j}`; possible since `Λ` is uniformly dense. If `D_{λ_z}` still crosses `C_j`, replace it by a smaller concentric disk of comparable radius.

**A-06 (G) pp. 915–916, 919–920: "By conformal invariance, we may assume z = 0".** The estimate `|h(z)| ≃ (1-|z|)^{-α+ε}` is not conformally invariant, and the constant `C` must not depend on `z` (or `λ`), because `D_h^±` contain an infimum (supremum) over the centre.
Correction: with `φ_z(w) = (z-w)/(1-z̄w)`, replace `h` by `h(φ_z(w))·((1-|z|²)/(1-z̄w)²)^{α-ε}` (exponent `α+ε` in part 3). The factor has no zeros, `1-|φ_z(w)|² = (1-|z|²)(1-|w|²)/|1-z̄w|²`, and the constants are the same for all `z`. Similarly, the constant of Lemma 5.1 depends on `Λ` only through its separation constant, and should be stated so: it is applied to images of `Λ` under automorphisms.

**A-07 (G, small) p. 916.** "we disregard the points from Λ on the inside of C_{j-1}(r). We may also disregard the points … close to C_j(r) (correspondingly, we divide out these zeros from h …)".
Reason: the zeros inside `C_{j-1}` must be divided out too. Otherwise `U_j = +∞` at these points, which are no longer covered by bubbles, and `U_j` is not subharmonic; if the bubbles are kept, `U_j > 1` on them. By Lemma 5.1 this changes `log|h|` by `O(1)` on `C_{j-1}` and outside. The next sentence should define `U_j` outside the remaining bubbles only.

**A-08 (C) pp. 915–917: `α = 0`.** Part 1 uses Lemma 4.1 with `α-ε`, which needs `D⁻ > 0` and `Λ` uniformly dense. If `D⁻(Λ) = 0`, then `D⁻ ≤ D_h⁻` is trivial. In parts 2 and 4 the last lines "`n(b/a)(1+o(1)) = α(…)(1+o(1))`" should have an additive `+o(1)` when `α = 0`; part 4 is trivial then.
Correction: "We may assume α > 0", and `+o(1)` in part 2.

**A-09 (C) pp. 917, 921.** "by our definition of α" also uses that `∑_{1/2<ρ<r} log 1/ρ` and `∑_{ρ<r}(1-ρ)` differ by `O(1)` uniformly in the centre. True, because `∑(1-ρ)²` is bounded for separated `Λ`. Worth one line, since the definition on p. 910 uses the second sum and the proof the first.

**A-10 (T) pp. 917, 919, 921.** Printed three times: `log 1/ω(λ, ∂𝔻, Ω(λ, r))` in estimates whose right-hand side contains `log(1/δ(r))`. Must be `Ω_δ(λ, r)`; on p. 917 the centre is moreover an arbitrary `z ∈ 𝔻`, now `0`, not a point `λ`: `ω(0, ∂𝔻, Ω_δ(0,r))`.

**A-11 (T) p. 921.** `log 1/δ(z)` in the bound of `∑ U_j(z)` → `log 1/δ(r)`.

**A-12 (T) p. 918.** "This estimate is first proved for `|z| = 1-η^{j-1}(r)` by `|z|` using the definition" → delete "by `|z|`".

**A-13 (C) pp. 913–914.** Lemma 4.1 is claimed for all `z`, but the proof compares `u_r` and `u` only for `ρ(z,Λ) ≥ ε`. Near `λ` the same formula gives, with `w = ρ(z,λ)`, `(2π/c_r)∫_w^r log(s/w) s ds/(1-s²) = log(1/w) + O(1)` (checked numerically), hence `e^{u_r} ≃ |f|/ρ(z,Λ)` everywhere, as needed. Also: the terms of the sum on p. 914 are `≥ 0`, and its supremum depends on `r` as well as on `ε`, which is harmless because `r` is fixed.

**A-14 (T) pp. 915, 920.** Lemma 5.1 assumes `|z| > r`, but it is applied on `C_n(r)`, where `|z| = r`. State it for `|z| ≥ r`; the proof is the same.

**A-15 (C) p. 911, Theorem B.** `Ω(Λ_λ, c)` is defined on p. 908 only for uniformly dense sequences and disjoint disks. Here `φ ≡ c`, and `c` must be small enough for the disks to be disjoint and not to contain `λ`.

**A-16 (T, journal only; the TeX is right).** p. 916 last display: denominator printed `log(1/δ(r)) + (α-ε)log(1/η(r)`, a `)` is missing. P. 919: numerator printed `log(1/(1-r)`, a `)` is missing. P. 915, Lemma 5.1: "separated sequence and, let B be" → "sequence, and let B be". P. 923: "Departement", "Deptartment".

**A-17 (C) p. 921.** `d(r) = inf_{λ∈Λ}` requires `Λ ≠ ∅`; for `Λ = ∅`, `D_h⁺` is a supremum over the empty set.

Matters of taste, not to be corrected as errors: "worst case is that `U_n(0)` is maximal" (p. 918; correct rearrangement, uses `0 < b < a`); the superfluous `+o(1)` in the bound of `U(0)` on p. 919; the condition `log 1/η = o(log 1/(1-r))` on p. 916 (says that `n → ∞`); "`Ω(z,r)` is a finitely connected domain" only for `r` near 1 (p. 911–912); "disk bounded by `C_j`" called `D_j`, close to the notation `D(z,r)`.

Verified without objection: (1.1)–(1.4) and the example `φ = c(1-t)^γ` (`c` small); the Blaschke remark p. 906 (disks disjoint by (1.1)); (2.1) ⇔ (2.2); (2.3); (2.6); heuristics p. 909; normalisation of `D^±` against `A^{-α}` (p. 911); `c_r`, `Δu_r`, `ΔΨ`, the change of variables and both forms of `ρ(t,w)` (pp. 913–914); the integral `π log(1+|z|²)`; `Q_j` and its product (pp. 916–917); all weights `w_{n-j}` (pp. 918, 922); `U_n(0)` in both parts.

## 3. TeX versus printed PDF

The wording was compared automatically (all words and punctuation outside formulas) and the formulas by eye. **There is exactly one mathematical difference, D-1, and there the TeX is right.** No statement, hypothesis, estimate or argument was added, removed or rewritten.

### 3a. Mathematical

| # | Place | TeX | PDF | Action |
|---|---|---|---|---|
| D-1 | l. 346–348 / p. 910, `D⁺` | `{\log \frac1{1-r}}` | `1/(1 - r)` | Keep the TeX; mark as a correction to the printed paper (N-01). |

Missing parentheses of A-16 are also only in the PDF: keep the TeX (l. 711–715 and l. 868).

### 3b. Numbering

The set of numbered objects and their order are the same. PDF numbers by section:

| Object (TeX label) | TeX | PDF |
|---|---|---|
| Theorem `dichotomy` / `denshar` | 1 / 2 | 2.1 / 3.1 |
| Lemma `divisor` / `multiplicador` / `blaschkelow` | 1 / 2 / 3 | 4.1 / 4.2 / 5.1 |
| Theorems A, B | A, B | A, B |
| `domain`, `rectify`, `logint`, `blaschke0` | (1)–(4) | (1.1)–(1.4) |
| `logint2`, `alternative`, `onehole`, `except`, `blaschke`, `Qprod` | (5)–(10) | (2.1)–(2.6) |
| `nine` / `bolet` | (11) / (12) | (4.1) / (5.1) |

To apply: `\numberwithin{equation}{section}`; `\newtheorem{theorem}{Theorem}[section]`; lemmas numbered by section. Theorems and lemmas never occur in the same section, so a shared or a separate counter give the same numbers. Hand-typed "Theorem 2": l. 442 and l. 608 are printed "Theorem 2" (error N-16); l. 643 "the proof of Theorem~2" is printed "Theorem 3.1". Use `\ref{denshar}` in all three.

### 3c. Text and punctuation, in order

| # | TeX | PDF |
|---|---|---|
| 1 | l. 45 ``` ``champagne subdomains''. ``` (abstract) and l. 96 (item II) | p. 905, 906: full stop inside the quotes |
| 2 | l. 206 `i.e.` followed by a displayed `ω(0,∂𝔻,Ω(Λ,φ))>0,` | p. 908: "i.e.," and the formula in the line |
| 3 | l. 256 "It was proved in [6] that with $m$ denoting" | p. 909: "that, with *m* denoting" |
| 4 | l. 322–325 display ends with `\qquad \forall z\in C_{j-1}.` | p. 910: display without it; text "for all z ∈ C_{j-1}. Combining this estimate with" |
| 5 | l. 344 `and \emph{the upper uniform density}` | p. 910: "and the *upper uniform density*" (article not in italics) |
| 6 | l. 399 "Carleson's theorem [4] was given:" | p. 911: "was given." |
| 7 | l. 484–485 "analytic function $g$ on $\D$ with $Z(g)=\Sigma$ such that" | p. 913, Lemma 4.1: "on 𝔻, with Z(g) = Σ, such that" |
| 8 | l. 593–596 "function on $\D$ with $Z(f)=\Lambda$", "on $\D$ with $Z(g)=\Sigma$ such that" | p. 914, Lemma 4.2: "on 𝔻, with Z(f) = Λ"; "on 𝔻, with Z(g) = Σ, such that" |
| 9 | l. 611 "separated sequence and let $B$ be" | p. 915: "separated sequence and, let B be" (misplaced comma; keep the TeX) |
| 10 | l. 639 `\pi  \ln(1+\|z\|^2)` | p. 915: `π log(1 + \|z\|²)` |
| 11 | l. 171 `\mathcal C(\partial\Omega)` | p. 907: `C(∂Ω)`, italic |

### 3d. Layout of formulas (same content)

- In line in the PDF, displayed in the TeX: `P_j ≤ Q_j P_{j-1}` (l. 295–297, 687–689; p. 909, 916) and `P_j ≥ R_j P_{j-1}` (l. 893–895; p. 920), each followed by ", and so by induction".
- `\log\frac1x` is printed `log(1/x)` inside fractions (pp. 908, 913, 916–922), and `ρ(\frac{λ-t}{1-\barλ t},z)` as `ρ((λ-t)/(1-\barλ t),z)` (p. 914).
- The chains of l. 723–731 and l. 923–931 are printed on three lines instead of two (pp. 917, 920).
- l. 875–881: the two conditions on `η(r)` are printed in one display joined by "and" (p. 919).
- `1/2<ρ(ζ,λ)<r` in the text of l. 737 and l. 953 is printed with a small fraction ½ (pp. 917, 921).
- Commas or full stops were added after some displays (e.g. `D⁻` p. 910; `c(r)` p. 917; `b :=` p. 918; the `C_j` p. 909, 919).

### 3e. Front and back matter

- Support (`\thanks`, l. 10–14) is printed at the end, p. 922, as "**Acknowledgement.**", same text.
- Section titles and paper title in capitals style; "&" between the authors.
- Addresses p. 923: "Departement Matemàtica Aplicada i Anàlisi" and "Deptartment of Mathematical Sciences" (both misspelt), TeX "Dept.\ …". Same e-mails.
- p. 923: "2000 Mathematics Subject Classification: 30C85, 31C05." and "Received: May 14th, 2003; revised: October 1st, 2003." Footer p. 905: "Indiana University Mathematics Journal ©, Vol. 53, No. 3 (2004)". TeX has `\date{\today}`.

### 3f. Bibliography

Same eight items in the same order. PDF uses numbers [1]–[8]; TeX uses alphabetic labels (`[Ake02]`…): remove the optional arguments of `\bibitem`. Correspondence: Akeroyd02 = 1, Bass95 = 2, BerOrt95 = 3, Carleson58 = 4, GGJ83 = 5, LyuSei97b = 6, Seip93 = 7, Seip95b = 8.

| Item | PDF against TeX |
|---|---|
| 1 | "John R. Akeroyd"; no "no. 2"; adds "DOI 10.1007/s002080100303" and http://dx.doi.org/10.1007/s002080100303; "MR 2003c:30020" instead of "MR 1 913 043" |
| 2 | "Richard F. Bass"; title not in italics; "Probability and its Applications (New York)"; adds "ISBN 0-387-94387-0" |
| 3 | "Bo Berndtsson and Joaquim Ortega Cerdà" |
| 4 | "Lennart Carleson" |
| 5 | no "no. 6" |
| 6 | "Yurii I. Lyubarskii and Kristian Seip"; no "no. 1" |
| 7 | "Kristian Seip"; no "no. 1" |
| 8 | the same |

Volumes, years, pages and the other MR numbers agree. The commented item `Ullrich85` (l. 1079–1081) is not in the PDF.
