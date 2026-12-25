# Review rv3: Theorem A (25 December 2026)

Independent referee (Claude Opus 5.6), on the branch `theoremA`, before the merge. It read `TheoremA.lean`, `SeparatedMultiplier.lean`, the statements and the paper (pp. 912–915).

## Verdicts
1. **Statement of `theoremA`: correct.** The former `def TheoremA : Prop` is accepted by Lean as an instance of the new theorem without changes. It is the printed theorem for `Ψ ∈ C²(𝔻)`, with the pointwise
   Laplacian; subharmonicity follows from the lower bound of `ΔΨ`. No junk values: the Laplacian is used only in the open disk, and the covering gives `S ≠ ∅`. The hypotheses are satisfied by `-log(1-|z|²)`.
2. **`lemma4_1`, `lemma4_2`: correct.** Only the hypothesis was removed; no other main statement changed.
3. **Argument: correct**, and as described in the docstrings, except for the findings 2 and 7.
4. **Challenge file: agrees** with the project (17 theorems).
5. **No** `sorry`, `axiom`, `native_decide`, `set_option`, `nolint`; standard axioms only.

## Findings and what was done
| No. | Finding | Action |
|---|---|---|
| 1 | `VENDORED.md` was cited and did not exist yet | written |
| 2 | wrong docstring of `rho_eq_of_mem_frontier` | corrected |
| 3 | README, yaml and blueprint still said that Theorem A was a hypothesis | updated |
| 4 | comparator to be rerun with the 17 theorems | done |
| 5 | with Theorem A proved, `C²` is a restriction, not a merit | NOTEBOOK N-18 and formalization.yaml corrected |
| 6 | `C²` is used only for the Riesz measure and the maximum principle; with a maximum principle for continuous subharmonic functions the theorem would be close to the printed generality | remark, noted in blueprint M11 |
| 7 | the multiplier gives the upper estimate with the hyperbolic distance, not with `ρ` | module docstring corrected |
| 8, 9 | unused `OC.TheoremOCS`, and references to files of the source project, in the vendored files | noted in `VENDORED.md` |
| 10 | `scripts/__pycache__/` | ignored |
