# legalize-es Lean 4 Formal Verification

Pure Lean 4.36.0 structural checker, cryptographic Markdown-to-Lean traceability, and formal legal specifications for `legalize-es`.

## Build

```sh
cd lean
lake build
```

Building compiles all kernel-checked proofs (`LegalizeEs.Corpus`, `LegalizeEs.Checker`, `LegalizeEs.SpecAnchor`, `LegalizeEs.Deontic`, `LegalizeEs.Counterexample`, `LegalizeEs.Specs.*`, and `LegalizeEs.Examples.*`) with zero `sorry`.

## `legalize-check` (Structural, Cross-Law & Traceability CLI)

Run the default check on `BOE-A-2015-11430`, `BOE-A-1995-7730`, and `BOE-A-1978-31229`:

```sh
lake exe legalize-check
```

Check specific BOE identifiers or Markdown files (including cross-law resolution via `(rank, official_number)`):

```sh
lake exe legalize-check BOE-A-2015-11430 BOE-A-2011-15936 BOE-A-1978-31229
```

Verify all `SpecAnchor` SHA-256 digests against live `.md` statutes, or compute an anchor digest:

```sh
lake exe legalize-check --check-specs
lake exe legalize-check --print-anchor BOE-A-2015-11430 art-56
```

Check a directory or the entire repository (`es/` and `es-*/`), optionally in JSON format:

```sh
lake exe legalize-check --dir ../es/70
lake exe legalize-check --all
lake exe legalize-check --format json BOE-A-2015-11430
```

## `legalize-et` (Verified ET Calculator, Contract Validator & Counterexample Audit)

Compute Estatuto de los Trabajadores Art. 56 + DT 11 severance (`despido improcedente`):

```sh
lake exe legalize-et severance --pre-months 240 --post-months 60 --daily-cents 10000
```

Validate a labor agreement against checked ET Art. 6 and Art. 34 constraints (`--annual-avg-weekly-minutes` uses the annual average in minutes, max `2400`; under-16 spectacles under Art. 6.4 require explicit `--no-risk`):

```sh
lake exe legalize-et contract --age 17 --annual-avg-weekly-minutes 2100 --daily-minutes 420 --rest-minutes 720 --continuous-minutes 300 --break-minutes 30
```

Run the property-based & exhaustive counterexample audit suite (including negative controls):

```sh
lake exe legalize-et audit
```

## Exit codes

- `0`: all checks passed (warnings for unloaded external acts do not fail the run).
- `1`: one or more checker errors (`duplicate_act_id`, `duplicate_article_id`, `missing_article`, `reference_to_repealed_act`, `reference_to_repealed_article`, `hierarchy_violation`), stale `SpecAnchor`s, contract violations, or file parse errors.
- `2`: invalid CLI arguments, missing `.legalize.yml` manifest when required, or zero loaded acts.
