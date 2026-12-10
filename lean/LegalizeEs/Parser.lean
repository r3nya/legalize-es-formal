import Std.Data.HashMap
import Std.Data.HashSet
import LegalizeEs.Types

namespace LegalizeEs.Parser

private def foldChar (c : Char) : Char :=
  match c with
  | 'á' | 'Á' | 'à' | 'À' => 'a'
  | 'é' | 'É' | 'è' | 'È' => 'e'
  | 'í' | 'Í' | 'ì' | 'Ì' => 'i'
  | 'ó' | 'Ó' | 'ò' | 'Ò' => 'o'
  | 'ú' | 'Ú' | 'ü' | 'Ü' => 'u'
  | 'ñ' | 'Ñ' => 'n'
  | _ => c.toLower

def normalizeLower (s : String) : String :=
  String.ofList (s.toList.map foldChar)

private def trimStr (s : String) : String :=
  s.trimAscii.toString

private def collapseSpaces (s : String) : String :=
  let parts := (s.splitOn " ").filter (!·.isEmpty)
  String.intercalate " " parts

private def stripEdgePunct (s : String) : String :=
  let isJunk (c : Char) : Bool :=
    c == '.' || c == ',' || c == ';' || c == ':' || c == ')' || c == '(' ||
    c == ']' || c == '[' || c == '"' || c == '*' || c == '«' || c == '»'
  let chars := s.toList.dropWhile isJunk |>.reverse |>.dropWhile isJunk |>.reverse
  String.ofList chars

private def isAsciiDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

private def takeLeadingDigits (s : String) : Option String :=
  let ds := s.toList.takeWhile isAsciiDigit
  if ds.isEmpty then none else some (String.ofList ds)

private def isAllDigits (s : String) : Bool :=
  !s.isEmpty && s.toList.all isAsciiDigit

private def latinSuffixes : List String :=
  ["bis", "ter", "quater", "quinquies", "sexies", "septies", "octies", "nonies", "decies"]

private def unitOrdinals : List (String × Nat) :=
  [ ("primera", 1), ("primero", 1), ("primer", 1)
  , ("segunda", 2), ("segundo", 2)
  , ("tercera", 3), ("tercero", 3), ("tercer", 3)
  , ("cuarta", 4), ("cuarto", 4)
  , ("quinta", 5), ("quinto", 5)
  , ("sexta", 6), ("sexto", 6)
  , ("septima", 7), ("septimo", 7)
  , ("octava", 8), ("octavo", 8)
  , ("novena", 9), ("noveno", 9)
  ]

private def unitOrdinalNames : List String :=
  unitOrdinals.map Prod.fst

private def smallOrdinalMap : Std.HashMap String String :=
  let entries : List (String × String) :=
    [ ("unica", "unica"), ("unico", "unica")
    , ("decima", "10"), ("decimo", "10")
    , ("undecima", "11"), ("undecimo", "11")
    , ("duodecima", "12"), ("duodecimo", "12")
    , ("decimotercera", "13"), ("decimotercero", "13")
    , ("decimocuarta", "14"), ("decimocuarto", "14")
    , ("decimoquinta", "15"), ("decimoquinto", "15")
    , ("decimosexta", "16"), ("decimosexto", "16")
    , ("decimoseptima", "17"), ("decimoseptimo", "17")
    , ("decimoctava", "18"), ("decimoctavo", "18")
    , ("decimonovena", "19"), ("decimonoveno", "19")
    ] ++ unitOrdinals.map fun (k, n) => (k, toString n)
  entries.foldl (init := Std.HashMap.emptyWithCapacity entries.length) fun m (k, v) =>
    m.insert k v

-- Include "decim" so spaced forms ("décima primera" .. "décima novena") resolve to 11..19.
private def tenStems : List (String × Nat) :=
  [ ("decim", 10)
  , ("vigesim", 20)
  , ("trigesim", 30)
  , ("cuadragesim", 40)
  , ("quincuagesim", 50)
  , ("sexagesim", 60)
  , ("septuagesim", 70)
  , ("octogesim", 80)
  , ("nonagesim", 90)
  ]

private def parseUnitOrdinal (s : String) : Option Nat :=
  (unitOrdinals.find? (·.1 == s)).map Prod.snd

private def parseCompoundTen (cleaned : String) : Option String :=
  tenStems.findSome? fun (stem, base) =>
    if !cleaned.startsWith stem then
      none
    else
      let tail := (cleaned.drop stem.length).toString
      if tail == "a" || tail == "o" then
        some (toString base)
      else if tail.startsWith "a " || tail.startsWith "o " then
        let unitPart := trimStr (tail.drop 2).toString
        (parseUnitOrdinal unitPart).map fun u => toString (base + u)
      else
        match parseUnitOrdinal tail with
        | some u => some (toString (base + u))
        | none =>
          if tail.startsWith "a" || tail.startsWith "o" then
            let unitPart := (tail.drop 1).toString
            (parseUnitOrdinal unitPart).map fun u => toString (base + u)
          else
            none

-- Normalize Spanish ordinals ("única", 1..99 in spaced/joined forms) and digits.
def ordinalToId (raw : String) : Option String :=
  let cleaned := collapseSpaces (normalizeLower (trimStr raw))
  match smallOrdinalMap.get? cleaned with
  | some v => some v
  | none =>
    match parseCompoundTen cleaned with
    | some v => some v
    | none => if isAllDigits cleaned then some cleaned else none

private def mapRank : String → NormRank
  | "constitucion" => .constitucion
  | "ley_organica" => .leyOrganica
  | "ley" => .ley
  | "real_decreto_ley" => .realDecretoLey
  | "real_decreto_legislativo" => .realDecretoLegislativo
  | "real_decreto" => .realDecreto
  | "orden" => .orden
  | "resolucion" => .resolucion
  | other => .other other

private def mapStatus : String → Status
  | "in_force" => .inForce
  | "repealed" => .repealed
  | "expired" => .expired
  | other => .unknown other

private def unquoteYamlScalar (raw : String) : String :=
  let val := trimStr raw
  if val.startsWith "\"" && val.endsWith "\"" && val.length ≥ 2 then
    let inner := (val.drop 1 |>.dropEnd 1).toString
    inner.replace "\\\"" "\"" |>.replace "\\\\" "\\"
  else if val.startsWith "'" && val.endsWith "'" && val.length ≥ 2 then
    (val.drop 1 |>.dropEnd 1).toString
  else
    val

-- Skip massive JSON blobs in frontmatter before splitting so parsing stays fast.
private def skipKey (line : String) : Bool :=
  line.startsWith "eli_metadata:" ||
  line.startsWith "subject_codes:" ||
  line.startsWith "alert_codes:" ||
  line.startsWith "reference_order:"

def parseFrontmatter (lines : Array String) : Except String (Std.HashMap String String × Nat × Nat) := do
  if lines.size == 0 || trimStr lines[0]! != "---" then
    throw "Missing YAML frontmatter opening delimiter"
  let mut endIdx : Option Nat := none
  for i in [1:lines.size] do
    if trimStr lines[i]! == "---" then
      endIdx := some i
      break
  let some closeIdx := endIdx
    | throw "Missing YAML frontmatter closing delimiter"

  let mut fm : Std.HashMap String String := Std.HashMap.emptyWithCapacity 32
  let mut refPrevLine : Nat := 0
  for i in [1:closeIdx] do
    let line := lines[i]!
    if !line.startsWith " " && !line.startsWith "-" && !skipKey line then
      match line.splitOn ":" with
      | [] => pure ()
      | [_] => pure ()
      | key :: rest =>
        let k := trimStr key
        if k == "references_previous" then
          refPrevLine := i + 1
        let val := String.intercalate ":" rest
        fm := fm.insert k (unquoteYamlScalar val)
  return (fm, closeIdx + 1, refPrevLine)

private def isBoeIdToken (tok : String) : Bool :=
  match tok.splitOn "-" with
  | [p0, p1, p2, p3] =>
    p0 == "BOE" && p1.length == 1 && isAllDigits p2 && isAllDigits p3
  | _ => false

private def extractBoeId (entry : String) : Option String :=
  let tokens := entry.splitOn " "
  tokens.findSome? fun raw =>
    let tok := stripEdgePunct raw
    if isBoeIdToken tok then some tok else none

private def dispPrefix? : String → Option (ProvisionKind × String)
  | "adicional" => some (.disposicionAdicional, "da")
  | "transitoria" => some (.disposicionTransitoria, "dt")
  | "derogatoria" => some (.disposicionDerogatoria, "dd")
  | "final" => some (.disposicionFinal, "df")
  | _ => none

-- Extract an unambiguous single article/disposicion target from a BOE frontmatter reference entry.
def extractFrontmatterTargetArticle (entry : String) : Option String :=
  let afterColon :=
    match entry.splitOn ":" with
    | _ :: rest =>
      if rest.isEmpty then "" else String.intercalate ":" rest
    | [] => ""
  let norm := normalizeLower (trimStr afterColon)
  if norm.isEmpty then
    none
  else if norm.contains "determinados preceptos" || norm.contains "arts." ||
      norm.contains "articulos" || norm.contains "disposiciones" ||
      norm.contains "anexo" || norm.contains "titulo" ||
      norm.contains "capitulo" || norm.contains "libro" ||
      norm.contains "anade" || norm.contains "suprime" ||
      norm.contains "prorroga" || norm.contains "suspende" ||
      norm.contains "deja sin efecto" || norm.contains "y la disposicion" ||
      norm.contains "y el art" then
    none
  else
    -- Isolate the provision phrase before the target statute name ("de la Ley ...", "del Real Decreto ...").
    let provisionPart :=
      let s1 := (norm.splitOn " de la ").headD norm
      let s2 := (s1.splitOn " del ").headD s1
      let s3 := (s2.splitOn " a la ").headD s2
      (s3.splitOn " al ").headD s3
    let tokens := ((provisionPart.splitOn " ").filter (!·.isEmpty)).toArray
    let artCount := tokens.foldl (init := 0) fun c t =>
      let w := stripEdgePunct t
      if w == "art" || w == "articulo" then c + 1 else c
    let dispCount := tokens.foldl (init := 0) fun c t =>
      if stripEdgePunct t == "disposicion" then c + 1 else c
    if artCount == 1 && dispCount == 0 then
      (List.range tokens.size).findSome? fun i =>
        let w := stripEdgePunct tokens[i]!
        if (w == "art" || w == "articulo") && i + 1 < tokens.size then
          let nextTok := stripEdgePunct tokens[i + 1]!
          match takeLeadingDigits nextTok with
          | some d =>
            let num :=
              if i + 2 < tokens.size then
                let s2 := stripEdgePunct tokens[i + 2]!
                if latinSuffixes.contains s2 then s!"{d}-{s2}" else d
              else d
            some s!"art-{num}"
          | none =>
            if nextTok == "unico" then some "art-unico" else none
        else
          none
    else if dispCount == 1 && artCount == 0 then
      (List.range tokens.size).findSome? fun i =>
        if stripEdgePunct tokens[i]! == "disposicion" && i + 2 < tokens.size then
          match dispPrefix? (stripEdgePunct tokens[i + 1]!) with
          | none => none
          | some (_, pfx) =>
            let w2 := stripEdgePunct tokens[i + 2]!
            let ordCand :=
              if i + 3 < tokens.size then
                let w3 := stripEdgePunct tokens[i + 3]!
                if unitOrdinalNames.contains w3 then s!"{w2} {w3}" else w2
              else w2
            (ordinalToId ordCand).map fun ordId => s!"{pfx}-{ordId}"
        else
          none
    else
      none

def parseFrontmatterRefs (rawPrev : String) (refLine : Nat := 0) : List CrossReference :=
  if rawPrev.isEmpty then []
  else
    (rawPrev.splitOn " | ").filterMap fun entry =>
      match extractBoeId entry with
      | none => none
      | some targetAct =>
        let kind : RefKind :=
          if entry.contains "DEROGA" then .repeals
          else if entry.contains "MODIFICA" then .amends
          else if entry.contains "CONFORMIDAD" then .inAccordanceWith
          else .cites
        let snippet := if entry.length > 140 then (entry.take 140).toString else entry
        some {
          sourceArticle := "frontmatter"
          targetAct := targetAct
          targetArticle := extractFrontmatterTargetArticle entry
          kind := kind
          rawText := snippet
          line := refLine
        }

-- Strip text inside Spanish guillemets «...» across single or multiple lines.
def stripGuillemetState (inQuote : Bool) (line : String) : String × Bool :=
  if !inQuote && !line.contains '«' && !line.contains '»' then
    (line, false)
  else
    let rec go (q : Bool) (acc : List Char) : List Char → String × Bool
      | [] => (String.ofList acc.reverse, q)
      | c :: cs =>
        if c == '«' then go true acc cs
        else if c == '»' then go false acc cs
        else if q then go true acc cs
        else go false (c :: acc) cs
    go inQuote [] line.toList

private def stripRepealChars (s : String) : String :=
  let isMark (c : Char) : Bool :=
    c == '*' || c == '(' || c == ')' || c == '.' || c == '#' || c == ' ' || c == '\t'
  normalizeLower (String.ofList (s.toList.filter (!isMark ·)))

def detectProvisionStatus (sliceLines : Array String) : Status :=
  let mainLines := sliceLines.filter fun l =>
    let t := trimStr l
    !t.isEmpty && !t.startsWith ">"
  if mainLines.isEmpty then
    .inForce
  else
    let allRepealed := mainLines.all fun l =>
      let clean := stripRepealChars l
      clean == "derogada" || clean == "derogado" ||
      clean == "derogadas" || clean == "derogados" ||
      clean == "sincontenido"
    if allRepealed then .repealed else .inForce

private structure ParsedHeading where
  article : Article
  isRange : Bool

-- Parse `###### Artículo ...`, `###### Artículos N a M.`, or `###### Disposición ...`.
private def parseHeading (line : String) (lineNo : Nat) : List ParsedHeading :=
  match line.dropPrefix? "###### " with
  | none => []
  | some restSlice =>
    let heading := trimStr restSlice.toString
    if heading.startsWith "«" then
      []
    else
      let norm := normalizeLower heading
      let words := (norm.splitOn " ").filter (!·.isEmpty)
      match words with
      | "articulo" :: w1 :: rest =>
        let t1 := stripEdgePunct w1
        if t1 == "unico" then
          [{ article := { id := "art-unico", kind := .articulo, number := "unico", heading := heading, status := .inForce, line := lineNo }, isRange := false }]
        else
          match takeLeadingDigits t1 with
          | none => []
          | some d =>
            let num :=
              match rest with
              | w2 :: _ =>
                let t2 := stripEdgePunct w2
                if latinSuffixes.contains t2 then s!"{d}-{t2}" else d
              | [] => d
            [{ article := { id := s!"art-{num}", kind := .articulo, number := num, heading := heading, status := .inForce, line := lineNo }, isRange := false }]
      | "articulos" :: w1 :: rest =>
        let t1 := stripEdgePunct w1
        match takeLeadingDigits t1 with
        | none => []
        | some d1 =>
          match rest with
          | "a" :: w3 :: _ =>
            match takeLeadingDigits (stripEdgePunct w3) with
            | some d2 =>
              let n1 := d1.toNat!
              let n2 := d2.toNat!
              if n1 ≤ n2 && n2 - n1 ≤ 50 then
                (List.range (n2 - n1 + 1)).map fun offset =>
                  let num := toString (n1 + offset)
                  { article := { id := s!"art-{num}", kind := .articulo, number := num, heading := heading, status := .inForce, line := lineNo }, isRange := true }
              else
                [{ article := { id := s!"art-{d1}", kind := .articulo, number := d1, heading := heading, status := .inForce, line := lineNo }, isRange := false }]
            | none =>
              [{ article := { id := s!"art-{d1}", kind := .articulo, number := d1, heading := heading, status := .inForce, line := lineNo }, isRange := false }]
          | _ =>
            [{ article := { id := s!"art-{d1}", kind := .articulo, number := d1, heading := heading, status := .inForce, line := lineNo }, isRange := false }]
      | "disposicion" :: kindTok :: ordToks =>
        match dispPrefix? (stripEdgePunct kindTok) with
        | none => []
        | some (kind, pfx) =>
          let afterDisp :=
            match (norm.splitOn "disposicion ").drop 1 with
            | seg :: _ => seg
            | [] => ""
          let firstSentence := (afterDisp.splitOn ".").headD ""
          let ordRaw :=
            match (firstSentence.splitOn " ").filter (!·.isEmpty) with
            | _ :: rest => String.intercalate " " rest
            | [] => ""
          let ordId :=
            match ordinalToId ordRaw with
            | some id => id
            | none =>
              match ordToks with
              | o1 :: _ => (ordinalToId (stripEdgePunct o1)).getD "unknown"
              | [] => "unknown"
          [{ article := { id := s!"{pfx}-{ordId}", kind := kind, number := ordId, heading := heading, status := .inForce, line := lineNo }, isRange := false }]
      | _ => []

private inductive RefTarget where
  | internal
  | external
  | ambiguous
  deriving BEq

private def selfTargetCues : List String :=
  [ "esta ley", "presente ley", "este real decreto", "este decreto"
  , "este texto", "esta norma", "este estatuto", "este reglamento"
  , "esta orden", "este codigo", "esta constitucion", "misma ley"
  , "la presente", "este mismo", "esta misma"
  ]

private def externalInstrumentWords : List String :=
  [ "tratado", "ley", "leyes", "real decreto", "decreto", "constitucion"
  , "texto refundido", "codigo", "estatuto", "reglamento", "orden"
  , "directiva", "resolucion", "decision", "convenio", "acuerdo"
  , "pacto", "carta", "norma", "instruccion", "circular"
  , "comunicacion", "directrices", "citado", "citada", "citados", "citadas"
  , "referido", "referida", "mencionado", "mencionada", "dicho", "dicha"
  , "mismo", "misma", "anterior", "vigente"
  ]

private def anaphoricPrefixes : List String :=
  ["citado", "citada", "dicho", "dicha", "referido", "referida", "mencionado", "mencionada", "su"]

private def subItemBridgeWords : List String :=
  [ "apartado", "apartados", "letra", "letras", "numero", "numeros"
  , "parrafo", "parrafos", "inciso", "incisos", "punto", "puntos"
  , "epigrafe", "subapartado", "regla", "reglas"
  , "articulo", "articulos", "disposicion", "disposiciones"
  , "y", "o", "a", "al", "en", "su", "sus", "el", "la", "los", "las"
  ]

private def isSubItemToken (tok : String) : Bool :=
  let w := stripEdgePunct tok
  subItemBridgeWords.contains w ||
  latinSuffixes.contains w ||
  (takeLeadingDigits w).isSome ||
  w.length == 1 ||
  (ordinalToId w).isSome

private def phraseStartsWith (phrase : String) (cues : List String) : Bool :=
  cues.any fun cue => phrase == cue || phrase.startsWith (cue ++ " ")

private def hasExternalContextInTokens (tokens : Array String) (limit : Nat) : Bool :=
  (List.range (min tokens.size limit)).any fun i =>
    let w := stripEdgePunct (normalizeLower tokens[i]!)
    externalInstrumentWords.contains w

-- Determine whether a specific citation points to the current act, an external norm, or is ambiguous.
private def classifyRefTarget (tokens : Array String) (refStartIdx afterRefIdx : Nat) : RefTarget := Id.run do
  let mut j := afterRefIdx
  let maxScan := min tokens.size (afterRefIdx + 12)
  while j < maxScan do
    let raw := tokens[j]!
    let normRaw := normalizeLower raw
    let w := stripEdgePunct normRaw

    if w == "del" || w == "de" then
      let mut k := j + 1
      if w == "de" && k < tokens.size then
        let art := stripEdgePunct (normalizeLower tokens[k]!)
        if art == "la" || art == "las" || art == "los" || art == "el" then
          k := k + 1
      let phrase := String.intercalate " " <|
        (List.range 3).filterMap fun off =>
          if k + off < tokens.size then
            some (stripEdgePunct (normalizeLower tokens[k + off]!))
          else none
      if phraseStartsWith phrase selfTargetCues then
        return .internal
      if phraseStartsWith phrase externalInstrumentWords then
        return .external
      j := j + 1
    else
      if raw.endsWith "." && (takeLeadingDigits w).isNone then
        break
      if !isSubItemToken normRaw then
        break
      j := j + 1

  if refStartIdx > 0 then
    let prev1 := stripEdgePunct (normalizeLower tokens[refStartIdx - 1]!)
    let prev2 := if refStartIdx ≥ 2 then stripEdgePunct (normalizeLower tokens[refStartIdx - 2]!) else ""
    if (anaphoricPrefixes.contains prev1 || anaphoricPrefixes.contains prev2) &&
       hasExternalContextInTokens tokens refStartIdx then
      return .ambiguous

  return .internal

private def hasSelfCue (norm : String) : Bool :=
  norm.contains "de esta ley" ||
  norm.contains "de la presente ley" ||
  norm.contains "de este real decreto" ||
  norm.contains "de la presente norma"

-- Detect provisions that amend an external statute so their target-article refs are skipped.
private def isAmendingProvision (heading : String) (sliceLines : Array String) : Bool :=
  let hNorm := normalizeLower heading
  if hNorm.contains "modificacion de" || hNorm.contains "modificacion del" ||
     hNorm.contains "modificacion a la" || hNorm.contains "nueva redaccion" then
    true
  else
    let firstMain := sliceLines.findSome? fun l =>
      let t := trimStr l
      if t.isEmpty || t.startsWith ">" then none else some (normalizeLower t)
    match firstMain with
    | none => false
    | some bodyNorm =>
      (bodyNorm.contains "se modifica" || bodyNorm.contains "queda redactad" ||
       bodyNorm.contains "se da nueva redaccion") &&
      (bodyNorm.contains "ley" || bodyNorm.contains "real decreto" ||
       bodyNorm.contains "texto refundido" || bodyNorm.contains "decreto" ||
       bodyNorm.contains "estatuto" || bodyNorm.contains "codigo")

private def isOfficialNumToken (s : String) : Bool :=
  match s.splitOn "/" with
  | [num, year] => isAllDigits num && isAllDigits year && year.length == 4
  | _ => false

private def parseExternalTargetPhrase (tokens : Array String) (startIdx : Nat) : Option (NormRank × String × String) :=
  let tok (offset : Nat) : String :=
    if startIdx + offset < tokens.size then stripEdgePunct (normalizeLower tokens[startIdx + offset]!)
    else ""
  let w0 := tok 0
  let w1 := tok 1
  let w2 := tok 2
  let w3 := tok 3
  if w0 == "constitucion" then
    some (.constitucion, "CE", "Constitución")
  else if w0 == "ley" && w1 == "organica" && isOfficialNumToken w2 then
    some (.leyOrganica, w2, s!"Ley Orgánica {w2}")
  else if w0 == "ley" && isOfficialNumToken w1 then
    some (.ley, w1, s!"Ley {w1}")
  else if w0 == "real" && w1 == "decreto" && w2 == "legislativo" && isOfficialNumToken w3 then
    some (.realDecretoLegislativo, w3, s!"Real Decreto Legislativo {w3}")
  else if w0 == "real" && w1 == "decreto-ley" && isOfficialNumToken w2 then
    some (.realDecretoLey, w2, s!"Real Decreto-ley {w2}")
  else if w0 == "real" && w1 == "decreto" && w2 == "ley" && isOfficialNumToken w3 then
    some (.realDecretoLey, w3, s!"Real Decreto-ley {w3}")
  else if w0 == "real" && w1 == "decreto" && isOfficialNumToken w2 then
    some (.realDecreto, w2, s!"Real Decreto {w2}")
  else
    none

private def extractExternalCitation?
    (tokens : Array String)
    (sourceArticle targetArticle rawRef : String)
    (afterRefIdx lineNo : Nat) : Option ExternalCitation := Id.run do
  let mut j := afterRefIdx
  let maxScan := min tokens.size (afterRefIdx + 12)
  while j < maxScan do
    let raw := tokens[j]!
    let normRaw := normalizeLower raw
    let w := stripEdgePunct normRaw
    if w == "del" || w == "de" then
      let mut k := j + 1
      if w == "de" && k < tokens.size then
        let art := stripEdgePunct (normalizeLower tokens[k]!)
        if art == "la" || art == "las" || art == "los" || art == "el" then
          k := k + 1
      if let some (rank, offNum, normLabel) := parseExternalTargetPhrase tokens k then
        return some {
          sourceArticle := sourceArticle
          targetRank := rank
          targetOfficialNumber := offNum
          targetArticle := targetArticle
          rawText := s!"{rawRef} ({normLabel})"
          line := lineNo
        }
      j := j + 1
    else
      if raw.endsWith "." && (takeLeadingDigits w).isNone then
        break
      if !isSubItemToken normRaw then
        break
      j := j + 1
  return none

-- Extract internal and catalog-resolvable external citations from one provision body.
private def extractBodyRefs
    (actId : String)
    (sourceArticle : String)
    (kind : ProvisionKind)
    (heading : String)
    (startBodyLine : Nat)
    (sliceLines : Array String) : List CrossReference × List ExternalCitation := Id.run do
  let skipUnlessSelf := kind == .disposicionDerogatoria || isAmendingProvision heading sliceLines
  let mut out : List CrossReference := []
  let mut extOut : List ExternalCitation := []
  let mut inQuote := false

  for offset in [0:sliceLines.size] do
    let lineNo := startBodyLine + offset
    let t := trimStr sliceLines[offset]!
    if t.isEmpty || t.startsWith ">" then
      continue
    let (cleanLine, nextQuote) := stripGuillemetState inQuote t
    inQuote := nextQuote
    let cleanTrimmed := trimStr cleanLine
    if cleanTrimmed.isEmpty then
      continue
    if skipUnlessSelf && !hasSelfCue (normalizeLower cleanTrimmed) then
      continue

    for clause in cleanTrimmed.splitOn ";" do
      let tokens := ((clause.splitOn " ").filter (!·.isEmpty)).toArray
      for i in [0:tokens.size] do
        let tok := stripEdgePunct (normalizeLower tokens[i]!)
        if tok == "articulo" || tok == "articulos" then
          if i + 1 < tokens.size then
            let nextTok := stripEdgePunct (normalizeLower tokens[i + 1]!)
            match takeLeadingDigits nextTok with
            | none => pure ()
            | some d =>
              let (num, afterIdx) :=
                if i + 2 < tokens.size then
                  let s2 := stripEdgePunct (normalizeLower tokens[i + 2]!)
                  if latinSuffixes.contains s2 then (s!"{d}-{s2}", i + 3) else (d, i + 2)
                else (d, i + 2)
              let rawSnippet := s!"{tokens[i]!} {tokens[i + 1]!}"
              match classifyRefTarget tokens i afterIdx with
              | .internal =>
                out := {
                  sourceArticle := sourceArticle
                  targetAct := actId
                  targetArticle := some s!"art-{num}"
                  kind := .cites
                  rawText := rawSnippet
                  line := lineNo
                } :: out
              | .external =>
                if let some ext := extractExternalCitation? tokens sourceArticle s!"art-{num}" rawSnippet afterIdx lineNo then
                  extOut := ext :: extOut
              | .ambiguous => pure ()
        else if tok == "disposicion" then
          if i + 2 < tokens.size then
            let kindTok := stripEdgePunct (normalizeLower tokens[i + 1]!)
            match dispPrefix? kindTok with
            | none => pure ()
            | some (_, pfx) =>
              let w2 := stripEdgePunct (normalizeLower tokens[i + 2]!)
              let (ordCandidate, rawTail, afterIdx) :=
                if i + 3 < tokens.size then
                  let w3 := stripEdgePunct (normalizeLower tokens[i + 3]!)
                  if unitOrdinalNames.contains w3 then (s!"{w2} {w3}", s!"{tokens[i + 2]!} {tokens[i + 3]!}", i + 4)
                  else (w2, tokens[i + 2]!, i + 3)
                else (w2, tokens[i + 2]!, i + 3)
              match ordinalToId ordCandidate with
              | none => pure ()
              | some ordId =>
                let rawSnippet := s!"{tokens[i]!} {tokens[i + 1]!} {rawTail}"
                match classifyRefTarget tokens i afterIdx with
                | .internal =>
                  out := {
                    sourceArticle := sourceArticle
                    targetAct := actId
                    targetArticle := some s!"{pfx}-{ordId}"
                    kind := .cites
                    rawText := rawSnippet
                    line := lineNo
                  } :: out
                | .external =>
                  if let some ext := extractExternalCitation? tokens sourceArticle s!"{pfx}-{ordId}" rawSnippet afterIdx lineNo then
                    extOut := ext :: extOut
                | .ambiguous => pure ()

  return (out.reverse, extOut.reverse)

private def deduplicateRefs (refs : List CrossReference) : List CrossReference :=
  let initSet : Std.HashSet String := Std.HashSet.emptyWithCapacity refs.length
  let (_, rev) := refs.foldl
    (init := (initSet, ([] : List CrossReference)))
    fun (seen, acc) r =>
      let key := s!"{r.sourceArticle}|{r.targetAct}|{r.targetArticle.getD ""}|{r.kind}"
      if seen.contains key then (seen, acc) else (seen.insert key, r :: acc)
  rev.reverse

private def deduplicateExternal (exts : List ExternalCitation) : List ExternalCitation :=
  let initSet : Std.HashSet String := Std.HashSet.emptyWithCapacity exts.length
  let (_, rev) := exts.foldl
    (init := (initSet, ([] : List ExternalCitation)))
    fun (seen, acc) e =>
      let key := s!"{e.sourceArticle}|{e.targetRank}|{e.targetOfficialNumber}|{e.targetArticle}"
      if seen.contains key then (seen, acc) else (seen.insert key, e :: acc)
  rev.reverse

def parseMarkdown (fallbackId : String) (content : String) (sourcePath : String := "") : Except String Act := do
  let lines := (content.splitOn "\n").toArray
  let (fm, bodyStart, refPrevLine) ← parseFrontmatter lines
  let actId := fm.getD "identifier" fallbackId

  let mut headings : Array (Nat × List ParsedHeading) := #[]
  let mut inQuote := false
  for idx in [bodyStart:lines.size] do
    let line := lines[idx]!
    let wasInQuote := inQuote
    let (_, nextQuote) := stripGuillemetState inQuote line
    inQuote := nextQuote
    if !wasInQuote then
      let parsed := parseHeading line (idx + 1)
      if !parsed.isEmpty then
        headings := headings.push (idx, parsed)

  -- Collect individual non-range IDs so repealed range headings (e.g. "Artículos 93 a 97") do not shadow them.
  let mut singleIds : Std.HashSet String := Std.HashSet.emptyWithCapacity headings.size
  for (_, hList) in headings do
    for h in hList do
      if !h.isRange then
        singleIds := singleIds.insert h.article.id

  let mut articles : List Article := []
  let mut refs : List CrossReference := parseFrontmatterRefs (fm.getD "references_previous" "") refPrevLine
  let mut extRefs : List ExternalCitation := []

  for hIdx in [0:headings.size] do
    let (startIdx, hList) := headings[hIdx]!
    let endIdx := if hIdx + 1 < headings.size then headings[hIdx + 1]!.1 else lines.size
    let sliceLines := lines.extract (startIdx + 1) endIdx
    let status := detectProvisionStatus sliceLines
    for h in hList do
      if h.isRange && status == .repealed && singleIds.contains h.article.id then
        continue
      let updatedArt := { h.article with status := status }
      articles := updatedArt :: articles
      let (internalRefs, externalRefs) := extractBodyRefs actId updatedArt.id updatedArt.kind updatedArt.heading (startIdx + 2) sliceLines
      refs := refs ++ internalRefs
      extRefs := extRefs ++ externalRefs

  let repealDate :=
    match fm.get? "repeal_date" with
    | some d => if trimStr d |>.isEmpty then none else some (trimStr d)
    | none => none

  return {
    identifier := actId
    title := fm.getD "title" ""
    scope := fm.getD "scope" ""
    rank := mapRank (fm.getD "rank" "")
    status := mapStatus (fm.getD "status" "")
    publicationDate := fm.getD "publication_date" ""
    lastUpdated := fm.getD "last_updated" ""
    repealDate := repealDate
    officialNumber := fm.getD "official_number" ""
    entryIntoForce := fm.getD "entry_into_force" ""
    sourcePath := sourcePath
    articles := articles.reverse
    references := deduplicateRefs refs
    externalCitations := deduplicateExternal extRefs
  }

-- Extract normalized body text (excluding BOE editorial blockquotes) for SpecAnchor SHA-256 verification.
def extractArticleBodyNormalized (content : String) (targetArticleId : String) : Except String String := do
  let lines := (content.splitOn "\n").toArray
  let (_, bodyStart, _) ← parseFrontmatter lines
  let mut headings : Array (Nat × List ParsedHeading) := #[]
  let mut inQuote := false
  for idx in [bodyStart:lines.size] do
    let line := lines[idx]!
    let wasInQuote := inQuote
    let (_, nextQuote) := stripGuillemetState inQuote line
    inQuote := nextQuote
    if !wasInQuote then
      let parsed := parseHeading line (idx + 1)
      if !parsed.isEmpty then
        headings := headings.push (idx, parsed)

  for hIdx in [0:headings.size] do
    let (startIdx, hList) := headings[hIdx]!
    if hList.any (·.article.id == targetArticleId) then
      let endIdx := if hIdx + 1 < headings.size then headings[hIdx + 1]!.1 else lines.size
      let sliceLines := lines.extract startIdx endIdx
      let bodyLines := sliceLines.toList.filterMap fun l =>
        let t := trimStr l
        if t.isEmpty || t.startsWith ">" then none else some t
      return String.intercalate "\n" bodyLines
  throw s!"Article '{targetArticleId}' not found"

def loadActFile (path : System.FilePath) : IO (Except String Act) := do
  let content ← IO.FS.readFile path
  let fallbackId := path.fileStem.getD path.toString
  return parseMarkdown fallbackId content path.toString

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('a'.toNat + n - 10)

private def hexPrefixes : List String :=
  (List.range 256).map fun i =>
    String.ofList [hexDigit (i / 16), hexDigit (i % 16)]

private def findInScope (scopeDir : System.FilePath) (boeId : String) : IO (Option System.FilePath) := do
  if !(← scopeDir.pathExists) then
    return none
  for pfx in hexPrefixes do
    let candidate := scopeDir / pfx / s!"{boeId}.md"
    if ← candidate.pathExists then
      return some candidate
  return none

-- Resolve either a direct .md path or a BOE identifier inside es/ and es-*/.
def resolveBoeFile (repoRoot : System.FilePath) (arg : String) : IO (Option System.FilePath) := do
  let direct : System.FilePath := arg
  if ← direct.pathExists then
    if !(← direct.isDir) then
      return some direct
  let rel := repoRoot / arg
  if ← rel.pathExists then
    if !(← rel.isDir) then
      return some rel

  let boeId := if arg.endsWith ".md" then (arg.dropEnd 3).toString else arg
  if let some found ← findInScope (repoRoot / "es") boeId then
    return some found

  for entry in ← repoRoot.readDir do
    if entry.fileName.startsWith "es-" then
      if let some found ← findInScope entry.path boeId then
        return some found
  return none

private def loadSlice (files : Array System.FilePath) : IO (Array Act × Array (System.FilePath × String)) := do
  let mut acts : Array Act := #[]
  let mut parseErrors : Array (System.FilePath × String) := #[]
  for p in files do
    match ← loadActFile p with
    | .ok act => acts := acts.push act
    | .error err => parseErrors := parseErrors.push (p, err)
  return (acts, parseErrors)

-- Parse files concurrently across dedicated worker tasks when the batch is large enough.
def loadFilesParallel (files : Array System.FilePath) (workers : Nat := 8) : IO (Array Act × Array (System.FilePath × String)) := do
  if files.size < 32 || workers ≤ 1 then
    return ← loadSlice files
  let chunkSize := (files.size + workers - 1) / workers
  let mut tasks : Array (Task (Except IO.Error (Array Act × Array (System.FilePath × String)))) := #[]
  let mut start := 0
  while start < files.size do
    let stop := min files.size (start + chunkSize)
    let slice := files.extract start stop
    let task ← IO.asTask (loadSlice slice) (prio := .dedicated)
    tasks := tasks.push task
    start := stop

  let mut allActs : Array Act := #[]
  let mut allErrs : Array (System.FilePath × String) := #[]
  for task in tasks do
    match ← IO.wait task with
    | .ok (acts, errs) =>
      allActs := allActs ++ acts
      allErrs := allErrs ++ errs
    | .error ioErr =>
      allErrs := allErrs.push (⟨"<worker>"⟩, toString ioErr)
  return (allActs, allErrs)

def loadDirectory (dir : System.FilePath) : IO (Array Act × Array (System.FilePath × String)) := do
  let files ← dir.walkDir
  let mdFiles := files.filter fun p => p.extension == some "md"
  loadFilesParallel mdFiles

-- Collect all statute files from es/ and all es-*/ autonomous community directories.
def loadAllRepo (repoRoot : System.FilePath) : IO (Array Act × Array (System.FilePath × String)) := do
  let mut mdFiles : Array System.FilePath := #[]
  let esDir := repoRoot / "es"
  if ← esDir.pathExists then
    let files ← esDir.walkDir
    mdFiles := mdFiles ++ files.filter fun p => p.extension == some "md"
  for entry in ← repoRoot.readDir do
    if entry.fileName.startsWith "es-" then
      if ← entry.path.isDir then
        let files ← entry.path.walkDir
        mdFiles := mdFiles ++ files.filter fun p => p.extension == some "md"
  loadFilesParallel mdFiles

end LegalizeEs.Parser
