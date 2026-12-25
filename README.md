# Formalization of Ortega-Cerdà–Seip, *Harmonic measure and uniform densities* (2004)

A Lean 4 / Mathlib formalization of

> J. Ortega-Cerdà, K. Seip, *Harmonic measure and uniform densities*, Indiana Univ. Math. J. **53** (2004), 905–923. MR2086705.

Page numbers are those of the journal. The formalization was directed by one of the authors (J. Ortega-Cerdà).

## What is proved

A *champagne subdomain* is the unit disk `𝔻` without small pseudohyperbolic disks ("bubbles") around the points of a separated sequence `Λ`. The paper asks when
the exterior boundary `∂𝔻` has positive harmonic measure, and it recovers the uniform densities `D⁻(Λ)`, `D⁺(Λ)` from the harmonic measure of such domains.

| Paper | Lean (namespace `HMD`) |
|---|---|
| Harmonic measure exists and is unique; champagne domains are Dirichlet domains (p. 907) | `existsUnique_isHarmonicMeasure`, `isDirichletDomain_champagne` |
| `z ↦ ω(z, A, Ω)` is harmonic, and identically `0` or positive (p. 907) | `harmonicOnNhd_harmonicMeasure`, `harmonicMeasure_eq_zero_or_pos` |
| Formula (2.3) for one bubble | `harmonicMeasure_single_bubble` |
| **Theorem 2.1**: `ω(z, ∂𝔻, Ω(Λ,φ)) > 0` iff `∫₀¹ dt/((1-t) log(1/φ(t))) < ∞` | `theorem2_1` |
| (2.1) ⟺ (2.2), for every `K > 1` | `integrableOn_iff_summable` |
| Akeroyd's question (p. 906): bubbles of finite total length, `ω(∂𝔻) = 0` | `akeroyd_question` |
| `D⁻ ≤ D⁺ < ∞`; `D⁻ > 0` iff `Λ` is uniformly dense (p. 910) | `lowerDensity_le_upperDensity`, `upperDensity_lt_top`, `lowerDensity_pos_iff` |
| Lemma 5.1 | `lemma5_1` |
| **Theorem 3.1**: `D⁻(Λ) = D_h⁻(Λ)` and `D⁺(Λ) = D_h⁺(Λ)` | `theorem3_1`, `eventually_harmonicMeasure_localChampagne_pos` |
| **Theorem A** (quoted from Seip 1995), for functions of class `C²` | `theoremA` |
| Lemmas 4.1 and 4.2 | `lemma4_1`, `lemma4_2` |

All definitions used in these statements are in [`HarmonicMeasureDensities/Defs.lean`](HarmonicMeasureDensities/Defs.lean), which imports only Mathlib.

**No hypothesis from the literature.** The paper quotes Theorem A, the approximation theorem for subharmonic functions, from K. Seip, *On Korenblum's density condition for the zero
sequences of `A^{-α}`*, J. Anal. Math. 67 (1995). Here it is proved, for functions of class `C²`, which is enough for Lemmas 4.1 and 4.2 (`blueprint/M11_TheoremA.md`). The proof uses a construction of
holomorphic functions with prescribed growth, vendored from the formalization of another paper ([`OrtegaCerdaMultipliers/VENDORED.md`](OrtegaCerdaMultipliers/VENDORED.md)).
Theorems 2.1 and 3.1 do not depend on it.

**Not formalized**: the results the paper only quotes (Seip's sampling and interpolation theorems for `A^{-α}`, Theorem B of Garnett–Gehring–Jones, essential minorants and
(2.4)–(2.5)) and the description of harmonic measure by Brownian motion. The probabilistic arguments of the paper are replaced by the maximum principle.
Theorem 3.1 is proved for bubbles of radius `1 - r`, as it is stated, not for the general `δ(r)` that appears in parts of the paper's proof.

## What the formalization found

Theorems 2.1 and 3.1 are correct, with the misprint N-01 corrected. [`NOTEBOOK.md`](NOTEBOOK.md) has 30 entries; the main ones:

- **Misprint in a definition** (N-01): the denominator of `D⁺(Λ)` must be `log 1/(1-r)`; with the printed `1/(1-r)`, `D⁺ = 0` for every separated `Λ`.
- **Errors in proofs, all repairable** (N-03, N-21, N-22, N-23): the normalisation of `U_j` on p. 920, an integral with the wrong lower limit on p. 908, the points `|λ| ≤ 1/2`, which are not
  bubbles, and an error term on p. 922.
- **Gaps** (N-05, N-06, N-24): the centre for `D⁺` can be taken in `Λ` (maximum principle and Harnack's inequality); `ε(r) → 0` needs an argument, or a sequence; the uniformity in the centre.
- **Simplification** (N-09, N-10): Theorem 3.1 does not need Theorem A nor Lemmas 4.1 and 4.2, and the number of annuli can be kept fixed while `r → 1`.

A corrected version of the paper is [`fixed/harmonic_measure_fixed.pdf`](fixed/harmonic_measure_fixed.pdf).

## Status

**No `sorry`.** The main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`, and none has a hypothesis from the literature. The 17
theorems of [`comparator/statements.lean`](comparator/statements.lean) are accepted by [comparator](https://github.com/leanprover/comparator) against the self-contained file
[`HMDChallenge.lean`](HMDChallenge.lean) (see [`comparator/README.md`](comparator/README.md)). The library (7533 lines, 13 files) and the vendored one (22193 lines, 43 files) build without warnings with the
Mathlib standard linter set, and `#lint` reports no error; see [`blueprint/QUALITY_PASS.md`](blueprint/QUALITY_PASS.md) for the quality pass.

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893` (Perron's method, Harnack's inequality, maximum principles, pseudohyperbolic distance).

```sh
lake exe cache get
lake build HarmonicMeasureDensities   # the Tau Ceti modules used are compiled on the first build
```

## Repository

| Path | Content |
|---|---|
| `HarmonicMeasureDensities/` | the formalization, one file per module (`blueprint/README.md`, §3) |
| `OrtegaCerdaMultipliers/` | vendored library, used only for Theorem A |
| `HMDChallenge.lean`, `HMDSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | design, one detailed proof document per module, quality pass |
| `reviews/` | independent reviews: paper audit (rv0), scaffold (rv1, rv2), Theorem A (rv3) |
| `NOTEBOOK.md` | errors, gaps, clarifications and simplifications found in the paper |
| `fixed/` | the corrected paper (46 changes; the TeX and the red-marked version are kept locally) |

Made with Claude Code: design by Claude Opus 5.6, independent reviews by Claude Opus 5.6, implementation by Claude Sonnet 5.6. License: Apache-2.0.
