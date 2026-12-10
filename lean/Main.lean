import LegalizeEs

open LegalizeEs
open LegalizeEs.Parser
open LegalizeEs.Examples

private inductive CliMode where
  | allRepo
  | dir (path : System.FilePath)
  | targets (items : List String)

private def parseCliArgs : List String → Except String CliMode
  | ["--all"] => .ok .allRepo
  | ["--dir", d] => .ok (.dir d)
  | "--dir" :: _ => .error "Usage: legalize-check [--all | --dir <path> | <BOE-ID or .md path>...]"
  | "--all" :: _ => .error "Usage: legalize-check [--all | --dir <path> | <BOE-ID or .md path>...]"
  | items => .ok (.targets items)

private def detectRepoRoot : IO System.FilePath := do
  if ← (".legalize.yml" : System.FilePath).pathExists then
    return "."
  else
    return ".."

private def summarizeErrors (errors : List LegalError) : String :=
  let (dups, miss, repAct, repArt, hier) := errors.foldl (init := (0, 0, 0, 0, 0))
    fun (d, m, ra, rp, h) err =>
      match err with
      | .duplicateArticleId _ _ => (d + 1, m, ra, rp, h)
      | .missingArticle _ _ _ => (d, m + 1, ra, rp, h)
      | .referenceToRepealedAct _ _ _ => (d, m, ra + 1, rp, h)
      | .referenceToRepealedArticle _ _ _ _ => (d, m, ra, rp + 1, h)
      | .hierarchyViolation _ _ _ _ => (d, m, ra, rp, h + 1)
      | .unknownTargetAct _ _ => (d, m, ra, rp, h)
  s!"duplicates={dups}, missing_article={miss}, repealed_act={repAct}, repealed_article={repArt}, hierarchy={hier}"

def main (args : List String) : IO UInt32 := do
  let tStart ← IO.monoMsNow
  let mode ←
    match parseCliArgs args with
    | .ok m => pure m
    | .error msg =>
      IO.eprintln msg
      return 2

  let repoRoot ← detectRepoRoot
  let isDefaultDemo := match mode with | .targets [] => true | _ => false
  let mut acts : Array Act := #[]
  let mut parseFailures : Array (String × String) := #[]

  match mode with
  | .allRepo =>
    let (loaded, errs) ← loadAllRepo repoRoot
    acts := loaded
    parseFailures := errs.map fun (p, e) => (p.toString, e)
  | .dir d =>
    let (loaded, errs) ← loadDirectory d
    acts := loaded
    parseFailures := errs.map fun (p, e) => (p.toString, e)
  | .targets items =>
    let effective :=
      if items.isEmpty then ["BOE-A-2015-11430", "BOE-A-1995-7730", "BOE-A-1978-31229"]
      else items
    for tgt in effective do
      match ← resolveBoeFile repoRoot tgt with
      | none => parseFailures := parseFailures.push (tgt, "file not found")
      | some path =>
        match ← loadActFile path with
        | .ok act => acts := acts.push act
        | .error err => parseFailures := parseFailures.push (path.toString, err)

  let tParsed ← IO.monoMsNow
  let corpus := IndexedCorpus.ofActs acts.toList
  let diagnostics := checkIndexedCorpus corpus
  let errors := diagnostics.filter LegalError.isError
  let warnings := diagnostics.filter (!LegalError.isError ·)
  let tChecked ← IO.monoMsNow

  IO.println "=== Legalize-ES Pure Lean 4 Checker ==="
  IO.println s!"Loaded {acts.size} act(s) in {tParsed - tStart} ms, checked in {tChecked - tParsed} ms"

  if acts.size ≤ 10 then
    for act in acts do
      IO.println s!"  {act.identifier} ({act.status}): {act.articles.length} provisions, {act.references.length} refs"

  if !parseFailures.isEmpty then
    IO.println s!"\nParse failures ({parseFailures.size}):"
    for (p, err) in parseFailures.take 25 do
      IO.println s!"  {p}: {err}"

  IO.println s!"\nCorpus check: {errors.length} error(s) [{summarizeErrors errors}], {warnings.length} warning(s)"
  for err in errors.take 25 do
    IO.println s!"  {err}"
  if errors.length > 25 then
    IO.println s!"  ... and {errors.length - 25} more error(s)"

  if isDefaultDemo then
    IO.println "\n=== Synthetic Draft Reform Check (negative test) ==="
    let draftIndexed := IndexedAct.ofAct draftBrokenReform
    let demoErrors := checkActIndexed corpus draftIndexed
    IO.println s!"Detected {demoErrors.length} error(s) in {draftBrokenReform.identifier}:"
    for err in demoErrors do
      IO.println s!"  {err}"

  return if errors.isEmpty && parseFailures.isEmpty then 0 else 1
