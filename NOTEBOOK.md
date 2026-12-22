# NOTEBOOK — MR2086705, Harmonic measure and uniform densities

Mistakes, gaps, clarifications and possible simplifications found in the source while formalizing it. Pages are those of the journal.
Types: **E** error, **G** gap, **T** typo, **C** clarification, **S** simplification.

| Id | Page | Type | Entry |
|---|---|---|---|
| N-01 | 910 | E | The denominator in the definition of `D⁺(Λ)` is printed `1/(1-r)`. It must be `log 1/(1-r)`, as in `D⁻`; otherwise `D⁺ = 0` for every separated `Λ`. |
| N-02 | 908 | C | Theorem 2.1 needs `φ` bounded by a constant less than 1, as assumed on p. 906. Section 2 only asks that `φ` be nonincreasing with disjoint disks: with `φ(t) = 1-t²` near `0` the integral (2.1) diverges at `0`, whatever happens near the circle. |
| N-03 | 920 | E | The normalisation of `U_j` is wrong. With the denominator `log 1/δ + (α+ε) log 1/η`, `U_j` is only about `log(1/δ) / (log 1/δ + (α+ε) log 1/η) < 1` on the bubbles near `C_j`. The denominator must be `log 1/δ(r)`. Then `R_j ≥ (log 1/δ - (α+ε) log 1/η - 2C)/log 1/δ`, and the conclusion is the same to first order. |
| N-04 | 920 | T | "above by 1 on `∂D(λ, δ(r))`" must be "below by 1"; the estimate of `U_j` on `C_{j-1}` must be `≤`, not `≥`. |
| N-05 | 921 | G | `D⁺` is a supremum over all `z ∈ 𝔻`, but the centre `λ*` is taken in `Λ` with "by our definition of `α`". That the supremum over `Λ` gives the same limit needs an argument: maximum principle for `∑ log 1/ρ(·,λ)` and Harnack's inequality (blueprint M05, `exists_le_center`). |
| N-06 | 917, 921 | G | "`ε(r) → 0` when `r → 1`": `D⁻` is a lower limit and `D⁺` an upper limit, so this is clear only along a sequence `r_k → 1`. That is enough, since `D_h^±` are also a lower and an upper limit. |
| N-07 | 921, 922 | T | `log 1/δ(z)` must be `log 1/δ(r)` (p. 921). In the last estimates `(ξ+ε)` must be `(ξ-ε)`, by the preceding bound for `U_n(0)`. The last estimate must be `ω(0, ∂𝔻, Ω_δ(0,r)) ≤ (a/(a+b))^n + …`, not `≥`. |
| N-08 | 916, 920 | G | The circles `C_j` may cross bubbles, so the supremum/infimum over `C_{j-1}` is delicate ("perturbing a finite number of points", "small detours"). For the infimum `R_j` this matters: harmonic measure is `0` on the bubbles. Handled by leaving out the points near the circle (upper estimate) or giving them a larger weight (lower estimate), blueprint M07. |
| N-09 | 912–920 | S | Theorem A and Lemmas 4.1, 4.2 are not needed for Theorem 3.1. The sums `∑ log 1/ρ(z,λ)` over the points of one annulus, used by the paper in parts 2 and 4, also give parts 1 and 3, because the error is of second order in `log(1/η)/log(1/δ)`. |
| N-10 | 916 | S | The number `n` of annuli can be kept fixed while `r → 1`, with `n → ∞` at the end; no choice of `η(r)` with several little-oh conditions is needed. |
| N-11 | 915 | T | In the proof of Lemma 5.1 the sums run over `λ ∈ Λ`, `|λ| < r`. |
| N-12 | 909 | T | `sup_j sup_{z ∈ C_j}` must be `sup_j sup_{z ∈ C_{j-1}}`. |
| N-13 | 908 | C | The step "we may safely disregard a finite number of points" uses that `Ω(Λ, φ)` is connected, which follows from the disjointness of the disks (blueprint M03). Without disjointness the theorem fails: finitely many bubbles could separate `0` from the circle. |
| N-14 | 908 | C | (2.2) holds for some `K > 1` iff it holds for every `K > 1`. |
| N-15 | 906, 907 | T | `A ∈ ∂Ω` must be `A ⊂ ∂Ω`; "norm less than 1" must be "norm at most 1". |
| N-16 | 912, 915 | T | "Theorem 2" is Theorem 3.1. |
| N-17 | 917, 919 | T | In the estimate for `D_h⁻` on p. 917 the centre is `z`, not `λ`. P. 919: "the first term is bounded": bounded below by a positive constant is what is used. |
| N-18 | 913 | C | `Δu_r` is discontinuous (sharp cut-off `ρ < r`), so `Ψ` is not `C²`. Either Theorem A is applied to functions with bounded, measurable Laplacian, or the cut-off is softened (blueprint M10). |
| N-19 | 910 | C | `D⁻ > 0` iff `Λ` is uniformly dense, and `D⁺ < ∞`, are stated without proof; proofs in blueprint M05. |
