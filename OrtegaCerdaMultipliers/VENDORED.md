# Vendored code

This library is used only in the proof of Theorem A (`HarmonicMeasureDensities/TheoremA.lean`). It constructs, for a weight on the
disc, a holomorphic function `h` with `|h| ≈ e^ψ` away from its zeros. Apache 2.0, author Joaquim Ortega-Cerdà.

Source: the project MR2439653 (https://github.com/joaquimortega/MR2439653), commit `d15366bb418eb656f0d8167811b61096e3199ce9`, which took the folder
`OrtegaCerdaMultipliers/` from MR1949832 (https://github.com/joaquimortega/MR1949832, commit `dfa122bccafff335d0ea82fe6f6cac19ef0320ae`)
and ported it to Lean v4.37.0-rc2.

## Unmodified files
The 40 files of the import closure of `Multiplier/Theorem4.lean`:

- `OrtegaCerdaMultipliers/Defs.lean`
- `OrtegaCerdaMultipliers/Doubling/Abstract.lean`
- `OrtegaCerdaMultipliers/Doubling/AbstractBase.lean`
- `OrtegaCerdaMultipliers/Doubling/Export.lean`
- `OrtegaCerdaMultipliers/Doubling/HypDisc.lean`
- `OrtegaCerdaMultipliers/Doubling/Line.lean`
- `OrtegaCerdaMultipliers/Doubling/Plane.lean`
- `OrtegaCerdaMultipliers/Doubling/Quant.lean`
- `OrtegaCerdaMultipliers/Doubling/Uniform.lean`
- `OrtegaCerdaMultipliers/Foundations/Basic.lean`
- `OrtegaCerdaMultipliers/Foundations/DiscGeometry.lean`
- `OrtegaCerdaMultipliers/Foundations/Hyperbolic.lean`
- `OrtegaCerdaMultipliers/Foundations/HyperbolicExtra.lean`
- `OrtegaCerdaMultipliers/Foundations/Polar.lean`
- `OrtegaCerdaMultipliers/Foundations/Pompeiu.lean`
- `OrtegaCerdaMultipliers/Foundations/Separated.lean`
- `OrtegaCerdaMultipliers/Foundations/Wirtinger.lean`
- `OrtegaCerdaMultipliers/LogModulus.lean`
- `OrtegaCerdaMultipliers/LogModulusWeak.lean`
- `OrtegaCerdaMultipliers/ModelKernels.lean`
- `OrtegaCerdaMultipliers/ModelKernelsBase.lean`
- `OrtegaCerdaMultipliers/Multiplier/Assembly.lean`
- `OrtegaCerdaMultipliers/Multiplier/Basic.lean`
- `OrtegaCerdaMultipliers/Multiplier/CellBounds.lean`
- `OrtegaCerdaMultipliers/Multiplier/Cells.lean`
- `OrtegaCerdaMultipliers/Multiplier/Defs.lean`
- `OrtegaCerdaMultipliers/Multiplier/Estimates.lean`
- `OrtegaCerdaMultipliers/Multiplier/Kernel.lean`
- `OrtegaCerdaMultipliers/Multiplier/NearField.lean`
- `OrtegaCerdaMultipliers/Multiplier/Nodes.lean`
- `OrtegaCerdaMultipliers/Multiplier/Potential.lean`
- `OrtegaCerdaMultipliers/Multiplier/Theorem4.lean`
- `OrtegaCerdaMultipliers/Partition/Cayley.lean`
- `OrtegaCerdaMultipliers/Partition/Lemma4.lean`
- `OrtegaCerdaMultipliers/Partition/LineCuts.lean`
- `OrtegaCerdaMultipliers/Partition/Rectangles.lean`
- `OrtegaCerdaMultipliers/Potential/Fundamental.lean`
- `OrtegaCerdaMultipliers/Potential/Radial.lean`
- `OrtegaCerdaMultipliers/Potential/Weyl.lean`
- `OrtegaCerdaMultipliers/Quadrature.lean`

## Adapted files
- `OrtegaCerdaMultipliers/DiscExtracts.lean`: the declarations of `SeveralMultipliers.lean` and `Theorem2.lean` that are needed
  (colouring of the cells of the disc, measures comparable to the hyperbolic area), with the same statements and proofs.
- `OrtegaCerdaMultipliers/CircleNodes.lean`: `FiniteRiemannSurfaces/Disc/Nodes.lean`, with the namespace `OC.Disc`.
- `OrtegaCerdaMultipliers/SeparatedMultiplier.lean`: from `FiniteRiemannSurfaces/Disc/Tools.lean`. The theorem
  `exists_multiplier_disc` is written with the definitions of this library, and its conclusion is stronger: also
  `|h(z)| ≤ C d(z, w) e^ψ(z)` for every zero `w`, and every point of the disc is at bounded distance from a zero
  (`exists_separated_multiplier_disc`).

## Notes
- The docstrings of the unmodified files cite files of the source project (`blueprint/M0x_*.md`, `comparator/`, `Challenge.lean`), which are not here.
- `OC.TheoremOCS` in `Defs.lean` is a hypothesis of another theorem of the source project. Nothing uses it here.
