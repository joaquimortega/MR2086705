## Quality pass (Tau Ceti filters)

Final pass (December 2026) on the finished formalization, with the criteria of the companion project
`../MR2036925/blueprint/QUALITY_PASS.md`. It started at commit `336ccf1`, on branch `impl/qp`.

Mechanical checks on the final tree:

* `grep` finds no `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `nolint`,
  `maxHeartbeats`, `have _ :=` or `(_h` in `HarmonicMeasureDensities/`.
* The axioms of all 16 main theorems are `propext`, `Classical.choice` and `Quot.sound`
  (`#print axioms`).
* `scripts/lbuild HarmonicMeasureDensities HMDChallenge HMDSolution`: 0 errors; the only warnings are
  the 16 intended `sorry`s of `HMDChallenge.lean`.
* `#lint in HarmonicMeasureDensities` (14 linters): 0 errors in 372 declarations, plus 169
  automatically generated ones.
* `linter.flexible`, run by hand on a copy of every file except `Defs.lean`, gives no warning. (It was
  first tested that the linter reports a deliberate violation placed at the end of each copy.)
* 12 files, 7304 lines (7424 before the pass). No line is longer than 100 characters; the longest file
  is `AnalyticGrowth.lean`, 1106 lines; the longest declaration is `lintegral_weight_le`, 98 lines.
* `scripts/check_binders.py`: 0 binders to review.
* `scripts/check_statements.py scaffold-reviewed .` reports one declaration (table below) and no main
  theorem. `Defs.lean` is unchanged.

**Open point: the statement files do not regenerate byte for byte.** `scripts/extract_statements.py`
and `scripts/make_challenge.py` change four `variable` lines in `comparator/statements.lean` and in
`HMDChallenge.lean`: `{Λ : Set ℂ}` becomes `{Λ : Set ℂ} {α β C C' r : ℝ} {z : ℂ}` (twice, for
HarmonicDensity) and `{α Y : ℝ}` becomes `{α Y t s : ℝ}` (twice, for AnalyticGrowth). This is not an
effect of the pass: the scripts give the same output on the starting commit `336ccf1`. The proofs of
M09 and M10 extended the `variable` lines of these two files after the statement files had been
generated. The 16 statements and their docstrings are the same in both versions, and the new variables do
not occur in them. `config.json` does not change. The pass left the `variable` lines and the committed
statement files as they were. To close the point, either commit the regenerated files, or restore the
two `variable` lines of the scaffold and bind the extra variables in the private lemmas.

**Side effect outside the worktree.** The first build of `Disc.lean` with its new imports compiled
eight Tau Ceti modules that had no `.olean` yet, and lake wrote their build files into the shared
package store (`.lake/packages/TauCeti/.lake/build`): `Conformal.SchwarzPick.Basic`,
`UnitDisc.Automorphism.Basic`, `SchwarzPick.Isometry`, `Hyperbolic.Distance`, `Hyperbolic.Triangle`,
`Poincare.MetricSpace`, `Poincare.Ball` and `SpecialFunctions.Artanh`. No source file of the store
changed, and nothing was deleted from it. The library now needs these modules.

### Q1–Q6

- **Q1, library duplicates: changed.** Now taken from Tau Ceti:
  - Disc: `rho_triangle`, `rho_le_add`, `rho_mob_mob`, `mob_mob` and `pdisk_eq_closedBall` (same
    statements, proofs from the results on `pseudoHyperbolicExpr` and `unitDiscMoebiusFormula`);
  - Sums: `lintegral_Ioi_rpow` is `lintegral_ofReal_rpow_Ioi_of_lt`;
  - Density: the areas of disks are `Complex.volume_real_ball`, `Complex.volume_real_closedBall`;
  - HarmonicMeasure, Disc, Annuli: `HarmonicOnNhd.sum`, instead of inductions over finite sets.

  Kept: `lintegral_ball_eq_polar` (Tau Ceti's polar formula uses another interval of angles, and its
  module was not compiled), `harmonicAt_comp_analyticAt`, `HarmonicOnNhd.congr_of_isOpen`, the
  connectedness of the open annulus (Tau Ceti has the closed one), `le_norm_one_sub_mul_exp`,
  `ofReal_sum_le_tsum`, `IsSeparatedSeq.finite_inter_closedBall`, `weights_identity`.

  Search: `grep` in Mathlib and Tau Ceti, and `exact?` on 22 general-purpose statements: no hit, 15
  failures and 7 heartbeat timeouts. A timeout is not a proof of absence. The other helpers were only
  searched by keyword.
- **Q2, project duplicates: changed.** Now one public copy, in the lowest module:
  - Disc: the denominators (`one_sub_conj_mul_ne_zero`, `one_sub_norm_le_norm_one_sub_mul_conj`), sums
    of Green functions on a set without poles (`harmonicOnNhd_sum_green`, `continuousOn_sum_green`),
    transport by `mob` (`norm_mob'`, `mob_injOn`, `rho_mob_left`, `rho_mob_self`), `rho_sq_lt_one`, and
    `one_sub_norm_mul_le`, `one_sub_norm_mul_half_le`;
  - Sums: `SepBy.image_mob`, `log_one_div_one_sub_pos`, `log_one_div_one_sub_nonneg`,
    `le_log_one_div_iff`, `log_one_div_le_iff`;
  - Champagne: `champagne_subset_sdiff`, `closure_champagne_subset_sdiff`, and the private
    `exists_bubble_solution` (the normalized Green function, constructed twice before);
  - Annuli: the radii (`level_zero`, `level_lt_one`, `level_nonneg`, `level_eq`, `log_level_ratio`,
    `one_sub_eq_exp`, `exp_level_succ_le_eighth`), and the predicates `DiskSumLE`, `AnnulusSumLE` and
    `LEAnnulusSum` for hypotheses that were written out in nine statements of M07 and M08;
  - AnalyticGrowth (private): `sqrt_cut_mem`, `one_sub_div_mem_Icc`, `mSum_nonneg`,
    `mSum_le_card_div`, `exists_div_le_half`, and one use of `exists_finset_near` instead of two copies.
- **Q3, hypotheses and imports: changed.** Dropped: `UpperSum`/`LowerSum` hypotheses in nine lemmas of
  Annuli, Recursion and WeightedSums (contained in the new predicates); `n x = A` in two lemmas of
  WeightedSums; `ρ(a, z) < 1` in `mSum_eq_integral` and `Λ ⊆ 𝔻` in `exists_mSum_le`. The
  unused-variables linter and `unusedArguments` are silent. Redundant imports were found from the import
  graph and removed; each remaining direct import of Disc, HarmonicMeasure, Champagne, Sums, Density,
  Annuli, RadialBubbles and AnalyticGrowth (except `Defs`) was then removed in turn, and the file no
  longer compiled. Whether each hypothesis could be weakened was not tested systematically.
- **Q4, proofs: changed.** No declaration has more than 100 lines. Of the 15 `classical` tactics,
  14 (in Density, Sums, Annuli and RadialBubbles) were needless (tested by deletion); one remains, in
  `ofReal_sum_le_tsum`. `open Classical in` remains in three places in AnalyticGrowth. Leftover `have`s
  were removed where the new lemmas made them superfluous.
- **Q5, names and docstrings: changed.** Every declaration, private ones included, has a docstring.
  "Implementation notes" were added to Density, Annuli, Recursion, WeightedSums and HarmonicDensity, and
  moved to the module docstring in HarmonicMeasure and RadialBubbles. Private lemmas renamed after what
  they state: `log_inv_*` is now `log_one_div_*`; the lemma `one_sub_rho_sq_le` of RadialBubbles, which
  had the same name as another one in Sums, is now `one_sub_rho_sq_le_div`.
- **Q6, blueprint: changed.** M01–M04 now have implementation notes; M05 and M07 and the module table
  (with `Annuli`) were updated. The Lean statements and the names quoted in `Mxx_*.md` were compared
  with the code by script. The plans above the notes are the original ones and still mention alternatives
  that were not used. The status section of the root `README.md` is still the placeholder `@@STATUS@@`.

Not run in this pass: `lake comparator`.

### Changes relative to `scaffold-reviewed`

| Declaration | Change | Reason |
|---|---|---|
| `SepBy.image_mob` (Density) | moved to Sums, same statement; `δ` and `Λ` are now bound in the statement, because Sums has no `variable` line | it is needed in `exists_sum_sq_le` |

### Changes of public declarations that are not in the scaffold (Annuli)

| Declaration | Change | Reason |
|---|---|---|
| `harmonicOnNhd_sum_green`, `continuousOn_sum_green` | renamed `…_holes` | the general statements are now in Disc under the old names |
| `le_sum_green_level` | hypothesis `LEAnnulusSum Λ α K` instead of `LowerSum Λ α C₀` and an estimate for all `Λ` | shorter, and one hypothesis less |

Removed private lemmas: `den_ne_zero`, `rho_le_norm_add` (Disc); `lintegral_Ioi_rpow` (Sums);
`log_inv_pos`, `log_inv_nonneg`, `mob_injOn`, `harmonicOnNhd_sum_green` (Density); `omega_mob`,
`le_log_one_div`, `log_one_div_le`, `log_one_div_one_sub_nonneg` (HarmonicDensity).
