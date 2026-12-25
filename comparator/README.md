# Checking the main results with comparator

[comparator](https://github.com/leanprover/comparator) (`lake comparator`) checks for every theorem of `config.json` that it is
stated in `HMDSolution` exactly as in `HMDChallenge`, with the same definitions, that it uses no axioms beyond `propext`, `Quot.sound`
and `Classical.choice`, and that the Lean kernel accepts it.

| File | Role |
|---|---|
| `../HMDChallenge.lean` | **The self-contained file with the main results**: imports only `Mathlib`, contains the definitions (a verbatim copy of `HarmonicMeasureDensities/Defs.lean`) and the 17 main statements with `sorry`. Generated. |
| `statements.lean` | The statements, copied verbatim from the project by `../scripts/extract_statements.py`. Generated. |
| `../HMDSolution.lean` | Imports the project. |
| `config.json`, `last_run.log` | Configuration (generated) and log of the last run. |

```sh
python3 scripts/extract_statements.py
python3 scripts/make_challenge.py
lake build HMDChallenge HMDSolution
scripts/run_comparator.sh
```

`lake comparator` needs `bubblewrap`. The wrapper `scripts/bwrap-pkgs` is only needed when `.lake/packages` is a symlink to a directory outside the project.
