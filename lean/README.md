# legalize-es Lean 4 Checker

Pure Lean 4.36.0 parser and structural/referential checker for `legalize-es` Markdown statutes.

## Build

```sh
cd lean
lake build
```

## Usage

Run the default check on `BOE-A-2015-11430`, `BOE-A-1995-7730`, and `BOE-A-1978-31229`:

```sh
lake exe legalize-check
```

Check specific BOE identifiers or Markdown files:

```sh
lake exe legalize-check BOE-A-2015-11430 ../es-cn/82/BOE-A-2020-1566.md
```

Check all Markdown files under a directory or across the entire repository (`es/` and `es-*/`):

```sh
lake exe legalize-check --dir ../es/70
lake exe legalize-check --all
```

Emit machine-readable JSON diagnostics (includes `code`, `severity`, `act`, `path`, `line`, `message`):

```sh
lake exe legalize-check --format json BOE-A-2015-11430
```

## Exit codes

- `0`: all loaded acts passed with no parse failures or checker errors (warnings for unloaded external acts do not fail the run).
- `1`: one or more checker errors (`duplicate_act_id`, `duplicate_article_id`, `missing_article`, `reference_to_repealed_act`, `reference_to_repealed_article`, `hierarchy_violation`) or file parse errors.
- `2`: invalid CLI arguments, missing `.legalize.yml` manifest when required, or zero loaded acts.
