# Blueprint: Harmonic measure and uniform densities (MR2086705)

Paper: `literature/2004Indiana.pdf` (authoritative; pp. 905–923). TeX: `literature/champrev6.tex` (an earlier version).
Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, Tau Ceti `b1f62893` (`.lake/packages/TauCeti`; search it first). Namespace `HMD`.

## 1. Scope
Everything the paper proves:
* harmonic measure as on p. 907 (Dirichlet problem + Riesz representation), its existence for champagne domains, harmonicity in `z`, the dichotomy;
* Theorem 2.1 with (2.1) ⟺ (2.2), formula (2.3), and the application to Akeroyd's question (p. 906);
* `D⁻ ≤ D⁺ < ∞`, and `D⁻ > 0` iff `Λ` is uniformly dense (p. 910, stated without proof);
* Lemma 5.1 and **Theorem 3.1** (`D^± = D_h^±`), without any quoted result;
* **Theorem A** for functions of class `C²`, which the paper quotes from [8], and Lemmas 4.1 and 4.2, which follow from it. (In the first version, 22 December 2026, Theorem A was a hypothesis.)

Not formalized (quoted, or heuristic, and not used in the proofs): Seip's sampling/interpolation theorems for `A^{-α}` [7], Theorem B [5], the results
on essential minorants [6] with (2.4), (2.5), and the probabilistic description of harmonic measure (Brownian motion).

## 2. Route, and where it differs from the paper
* **No Brownian motion.** Every probability estimate is a comparison of harmonic functions (maximum principle).
* **Theorem A and Lemmas 4.1, 4.2 are not needed for Theorem 3.1.** The paper uses the functions `h = f/g`, `h = fg` of Section 4 in the first and third parts of the
  proof. We use the finite sums `U_j = ∑_{a in the annulus j} log 1/ρ(a, z)` in all four parts. Their values on the bubbles are not constant, but the variation is
  `≤ b = β log(1/η) + C`, small relative to `a = log(1/(1-r))`.
* **The number `n` of annuli is fixed** while `r → 1` (`η = (1-r)^{1/n}`); at the end `n → ∞`. The paper lets `η(r) → 0` with `log 1/η = o(log 1/(1-r))`.
  So all `o(1)` are of the form `C(n)/a`.
* **Circles that cross bubbles** (the paper perturbs points or makes detours): in the upper estimate the points near the circle are left out of `U_j`; in the lower
  one they get a slightly larger weight `1/a*` (see M07).
* All constants are uniform over the Möbius images of `Λ`: the densities enter only through the invariant inequalities `UpperSum`, `LowerSum`.
* The centre of `D⁺` can be taken in `Λ` (used without comment on p. 921): maximum principle + Harnack (M05, `exists_le_center`).

## 3. Modules
| Module | File | Content | Depends |
|---|---|---|---|
| M00 | Defs | definitions of the statements (Mathlib only) | – |
| M01 | Disc | `ρ`, Möbius maps, Green function, finiteness | M00 |
| M02 | HarmonicMeasure | existence, uniqueness, comparison, harmonicity in `z` | M00 |
| M03 | Champagne | topology, Dirichlet problem, connectedness, union bound, invariance, (2.3) | M01, M02 |
| M04 | Sums | sums over separated points versus integrals; Lemma 5.1 | M01 |
| M05 | Density | densities, sums of Green functions on annuli, good centres | M04 |
| M06 | RadialBubbles | Theorem 2.1, (2.2), Akeroyd | M03, M04 |
| M07 | Annuli | common setting of the four parts of Theorem 3.1: the circles `s_j`, the domain `holes S r`, comparison, sums over annuli | M03, M05 |
| M07 | Recursion | parts 1 and 3 of Theorem 3.1 | Annuli |
| M08 | WeightedSums | parts 2 and 4 of Theorem 3.1 | Annuli |
| M09 | HarmonicDensity | Theorem 3.1 | M07, M08 |
| M10 | AnalyticGrowth | Lemmas 4.1, 4.2 from Theorem A | M05, M11 |
| M11 | TheoremA | Theorem A for `C²` functions | M01, vendored library `OrtegaCerdaMultipliers` |

All statements are proved in Lean, without `sorry`. Each module document `Mxx_*.md` has the statements, the proofs as planned, and "Implementation notes" with the differences between the plan
and the Lean proof. The statement in the Lean file is the binding one. The document of `Annuli` is M07. The final quality pass is described in `QUALITY_PASS.md`.
Conventions: `GUIDE_impl.md`; files ≤ 1500 lines, lines ≤ 100, declarations ≤ 100 lines.

## 4. Notation used in the module documents
`h ≍`: comparable. `G_a(z) = green a z = log 1/ρ(a,z)`. `a_r = log 1/(1-r)`. "Uniform" constants depend only on the parameters listed in the statement.
