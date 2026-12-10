import LegalizeEs

open LegalizeEs
open LegalizeEs.Parser
open LegalizeEs.SpecAnchor
open LegalizeEs.Examples
open LegalizeEs.Specs.BOE_A_2015_11430

private inductive OutputFormat where
  | text
  | json
  deriving BEq

private inductive CliMode where
  | allRepo
  | checkSpecs
  | printAnchor (boeId articleId : String)
  | dir (path : System.FilePath)
  | targets (items : List String)

private structure CliOptions where
  mode : CliMode
  format : OutputFormat

private def usageMsg : String :=
  "Usage: legalize-check [--format text|json] [--all | --dir <path> | --check-specs | --print-anchor <BOE-ID> <art-id> | <BOE-ID or .md path>...]"

private def parseCliArgs (args : List String) : Except String CliOptions :=
  let rec go (fmt : OutputFormat) (rest : List String) : Except String (OutputFormat × List String) :=
    match rest with
    | [] => .ok (fmt, [])
    | "--format" :: "json" :: tail => go .json tail
    | "--format" :: "text" :: tail => go .text tail
    | "--format" :: _ => .error usageMsg
    | x :: tail => do
      let (f, items) ← go fmt tail
      return (f, x :: items)
  do
    let (fmt, rem) ← go .text args
    match rem with
    | ["--all"] => return { mode := .allRepo, format := fmt }
    | ["--check-specs"] => return { mode := .checkSpecs, format := fmt }
    | ["--print-anchor", boeId, artId] => return { mode := .printAnchor boeId artId, format := fmt }
    | ["--dir", d] => return { mode := .dir d, format := fmt }
    | "--all" :: _ | "--dir" :: _ | "--check-specs" :: _ | "--print-anchor" :: _ =>
      throw usageMsg
    | items => return { mode := .targets items, format := fmt }

-- Walk up from current working directory to locate .legalize.yml manifest.
private def findRepoRoot : IO (Option System.FilePath) := do
  let mut cur ← IO.currentDir
  for _ in [0:16] do
    if ← (cur / ".legalize.yml").pathExists then
      return some cur
    match cur.parent with
    | some p =>
      if p == cur then break
      cur := p
    | none => break
  return none

private def jsonEscape (s : String) : String :=
  let escaped := s.foldl (init := "") fun acc c =>
    match c with
    | '"' => acc ++ "\\\""
    | '\\' => acc ++ "\\\\"
    | '\n' => acc ++ "\\n"
    | '\r' => acc ++ "\\r"
    | '\t' => acc ++ "\\t"
    | _ => acc.push c
  "\"" ++ escaped ++ "\""

private def diagToJson (corpus : IndexedCorpus) (d : LegalError) : String :=
  let sev := match d.severity with | .error => "error" | .warning => "warning"
  let actPath :=
    match corpus.findAct? d.actId with
    | some ia => ia.act.sourcePath
    | none => ""
  "{" ++
    s!"\"code\":{jsonEscape d.code}," ++
    s!"\"severity\":{jsonEscape sev}," ++
    s!"\"act\":{jsonEscape d.actId}," ++
    s!"\"path\":{jsonEscape actPath}," ++
    s!"\"line\":{d.line}," ++
    s!"\"message\":{jsonEscape (toString d)}" ++
  "}"

private def renderJsonReport
    (loadedCount : Nat)
    (parseMs checkMs : Nat)
    (parseFailures : Array (String × String))
    (corpus : IndexedCorpus)
    (errors warnings : List LegalError) : String :=
  let failJson := String.intercalate "," <|
    parseFailures.toList.map fun (p, e) =>
      "{" ++ s!"\"path\":{jsonEscape p},\"error\":{jsonEscape e}" ++ "}"
  let errJson := String.intercalate "," (errors.map (diagToJson corpus))
  let warnJson := String.intercalate "," (warnings.map (diagToJson corpus))
  "{" ++
    s!"\"loaded_acts\":{loadedCount}," ++
    s!"\"parse_ms\":{parseMs}," ++
    s!"\"check_ms\":{checkMs}," ++
    s!"\"parse_failures\":[{failJson}]," ++
    s!"\"errors\":[{errJson}]," ++
    s!"\"warnings\":[{warnJson}]" ++
  "}"

private def summarizeErrors (errors : List LegalError) : String :=
  let (dupAct, dups, miss, repAct, repArt, hier) := errors.foldl (init := (0, 0, 0, 0, 0, 0))
    fun (da, d, m, ra, rp, h) err =>
      match err with
      | .duplicateActId _ _ _ => (da + 1, d, m, ra, rp, h)
      | .duplicateArticleId _ _ => (da, d + 1, m, ra, rp, h)
      | .missingArticle _ _ _ => (da, d, m + 1, ra, rp, h)
      | .referenceToRepealedAct _ _ _ => (da, d, m, ra + 1, rp, h)
      | .referenceToRepealedArticle _ _ _ _ => (da, d, m, ra, rp + 1, h)
      | .hierarchyViolation _ _ _ _ => (da, d, m, ra, rp, h + 1)
      | .unknownTargetAct _ _ => (da, d, m, ra, rp, h)
  s!"duplicate_acts={dupAct}, duplicate_articles={dups}, missing_article={miss}, repealed_act={repAct}, repealed_article={repArt}, hierarchy={hier}"

private def failStartup (fmt : OutputFormat) (msg : String) : IO UInt32 := do
  if fmt == .json then
    IO.println ("{" ++ s!"\"error\":{jsonEscape msg}" ++ "}")
  else
    IO.eprintln s!"Error: {msg}"
  return 2

private def allSpecAnchors : List SpecAnchor :=
  Art6_34.anchors ++ Art56_DT11.anchors

private def runCheckSpecs (fmt : OutputFormat) (repoRoot : System.FilePath) : IO UInt32 := do
  let mut statuses : List AnchorStatus := []
  for a in allSpecAnchors do
    statuses := (← verifyAnchor repoRoot a) :: statuses
  let ordered := statuses.reverse
  let allOk := ordered.all fun s => match s with | .ok _ => true | _ => false
  if fmt == .json then
    let items := ordered.map fun st =>
      match st with
      | .ok a =>
        "{" ++ s!"\"status\":\"ok\",\"spec\":{jsonEscape a.specName},\"act\":{jsonEscape a.actId},\"article\":{jsonEscape a.articleId},\"sha256\":{jsonEscape a.expectedSha}" ++ "}"
      | .stale a actual =>
        "{" ++ s!"\"status\":\"stale\",\"spec\":{jsonEscape a.specName},\"act\":{jsonEscape a.actId},\"article\":{jsonEscape a.articleId},\"expected_sha256\":{jsonEscape a.expectedSha},\"actual_sha256\":{jsonEscape actual}" ++ "}"
      | .error a msg =>
        "{" ++ s!"\"status\":\"error\",\"spec\":{jsonEscape a.specName},\"act\":{jsonEscape a.actId},\"article\":{jsonEscape a.articleId},\"error\":{jsonEscape msg}" ++ "}"
    IO.println ("{" ++ s!"\"all_ok\":{allOk},\"anchors\":[{String.intercalate "," items}]" ++ "}")
  else
    IO.println s!"=== Legalize-ES SpecAnchor Traceability ({ordered.length} anchors) ==="
    for st in ordered do
      match st with
      | .ok a => IO.println s!"  [OK] {a.specName} -> {a.actId}#{a.articleId} ({a.expectedSha.take 12}...)"
      | .stale a actual => IO.println s!"  [STALE] {a.specName} -> {a.actId}#{a.articleId}: expected {a.expectedSha}, got {actual}"
      | .error a msg => IO.println s!"  [ERROR] {a.specName} -> {a.actId}#{a.articleId}: {msg}"
  return if allOk then 0 else 1

def main (args : List String) : IO UInt32 := do
  let tStart ← IO.monoMsNow
  let opts ←
    match parseCliArgs args with
    | .ok o => pure o
    | .error msg =>
      IO.eprintln msg
      return 2

  match opts.mode with
  | .checkSpecs =>
    let some repoRoot ← findRepoRoot
      | return ← failStartup opts.format "Could not find .legalize.yml in current directory or its parents"
    return ← runCheckSpecs opts.format repoRoot
  | .printAnchor boeId artId =>
    let some repoRoot ← findRepoRoot
      | return ← failStartup opts.format "Could not find .legalize.yml in current directory or its parents"
    match ← computeArticleAnchorSha repoRoot boeId artId with
    | .ok sha =>
      IO.println sha
      return 0
    | .error msg =>
      return ← failStartup opts.format msg
  | _ => pure ()

  let isDefaultDemo := match opts.mode with | .targets [] => true | _ => false
  let mut acts : Array Act := #[]
  let mut parseFailures : Array (String × String) := #[]

  match opts.mode with
  | .allRepo =>
    let some repoRoot ← findRepoRoot
      | return ← failStartup opts.format "Could not find .legalize.yml in current directory or its parents"
    let (loaded, errs) ← loadAllRepo repoRoot
    acts := loaded
    parseFailures := errs.map fun (p, e) => (p.toString, e)
  | .dir d =>
    if !(← d.pathExists) then
      return ← failStartup opts.format s!"Directory does not exist: {d}"
    let (loaded, errs) ← loadDirectory d
    acts := loaded
    parseFailures := errs.map fun (p, e) => (p.toString, e)
  | .targets items =>
    let rootOpt ← findRepoRoot
    if items.isEmpty && rootOpt.isNone then
      return ← failStartup opts.format "Could not find .legalize.yml in current directory or its parents"
    let repoRoot := rootOpt.getD "."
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
  | .checkSpecs | .printAnchor _ _ => pure ()

  if acts.isEmpty then
    let extra :=
      if parseFailures.isEmpty then ""
      else s!" ({parseFailures.size} load failure(s): {parseFailures[0]!.1}: {parseFailures[0]!.2})"
    return ← failStartup opts.format s!"Loaded 0 acts; aborting check{extra}"

  let tParsed ← IO.monoMsNow
  let corpus := IndexedCorpus.ofActs acts.toList
  let diagnostics := checkIndexedCorpusFull corpus
  let errors := diagnostics.filter LegalError.isError
  let warnings := diagnostics.filter (!LegalError.isError ·)
  let tChecked ← IO.monoMsNow

  if opts.format == .json then
    IO.println (renderJsonReport acts.size (tParsed - tStart) (tChecked - tParsed) parseFailures corpus errors warnings)
  else
    IO.println "=== Legalize-ES Pure Lean 4 Checker ==="
    IO.println s!"Loaded {acts.size} act(s) in {tParsed - tStart} ms, checked in {tChecked - tParsed} ms"

    if acts.size ≤ 10 then
      for act in acts do
        IO.println s!"  {act.identifier} ({act.status}) [{act.sourcePath}]: {act.articles.length} provisions, {act.references.length} refs, {act.externalCitations.length} ext-refs"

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
