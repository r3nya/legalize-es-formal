import Std.Data.HashMap
import Std.Data.HashSet
import LegalizeEs.Types
import LegalizeEs.Corpus

namespace LegalizeEs

inductive Severity where
  | error
  | warning
  deriving Repr, BEq, DecidableEq

-- Structural, referential, and norm-hierarchy diagnostics.
inductive LegalError where
  | duplicateActId (actId firstPath secondPath : String)
  | duplicateArticleId (actId articleId : String)
  | unknownTargetAct (sourceAct : String) (ref : CrossReference)
  | missingArticle (sourceAct : String) (ref : CrossReference) (targetArticleId : String)
  | referenceToRepealedAct (sourceAct : String) (ref : CrossReference) (targetStatus : Status)
  | referenceToRepealedArticle (sourceAct : String) (ref : CrossReference) (targetArticleId : String) (targetStatus : Status)
  | hierarchyViolation (sourceAct : String) (ref : CrossReference) (sourceRank targetRank : NormRank)
  deriving Repr, BEq, DecidableEq

def LegalError.severity : LegalError → Severity
  | .unknownTargetAct _ _ => .warning
  | _ => .error

def LegalError.isError (e : LegalError) : Bool :=
  e.severity == .error

def LegalError.code : LegalError → String
  | .duplicateActId _ _ _ => "duplicate_act_id"
  | .duplicateArticleId _ _ => "duplicate_article_id"
  | .unknownTargetAct _ _ => "unknown_target_act"
  | .missingArticle _ _ _ => "missing_article"
  | .referenceToRepealedAct _ _ _ => "reference_to_repealed_act"
  | .referenceToRepealedArticle _ _ _ _ => "reference_to_repealed_article"
  | .hierarchyViolation _ _ _ _ => "hierarchy_violation"

def LegalError.actId : LegalError → String
  | .duplicateActId actId _ _ => actId
  | .duplicateArticleId actId _ => actId
  | .unknownTargetAct sourceAct _ => sourceAct
  | .missingArticle sourceAct _ _ => sourceAct
  | .referenceToRepealedAct sourceAct _ _ => sourceAct
  | .referenceToRepealedArticle sourceAct _ _ _ => sourceAct
  | .hierarchyViolation sourceAct _ _ _ => sourceAct

def LegalError.line : LegalError → Nat
  | .duplicateActId _ _ _ => 0
  | .duplicateArticleId _ _ => 0
  | .unknownTargetAct _ ref => ref.line
  | .missingArticle _ ref _ => ref.line
  | .referenceToRepealedAct _ ref _ => ref.line
  | .referenceToRepealedArticle _ ref _ _ => ref.line
  | .hierarchyViolation _ ref _ _ => ref.line

private def formatLoc (sourceAct : String) (ref : CrossReference) : String :=
  if ref.line > 0 then s!"{sourceAct}:{ref.line} ({ref.sourceArticle})"
  else s!"{sourceAct} ({ref.sourceArticle})"

instance : ToString LegalError where
  toString
    | .duplicateActId actId firstPath secondPath =>
      let p1 := if firstPath.isEmpty then "<unknown>" else firstPath
      let p2 := if secondPath.isEmpty then "<unknown>" else secondPath
      s!"[ERROR] {actId}: duplicate act identifier in '{p1}' and '{p2}'"
    | .duplicateArticleId actId articleId =>
      s!"[ERROR] {actId}: duplicate article id '{articleId}'"
    | .unknownTargetAct sourceAct ref =>
      s!"[WARN] {formatLoc sourceAct ref}: target act '{ref.targetAct}' not loaded in corpus"
    | .missingArticle sourceAct ref targetArticleId =>
      s!"[ERROR] {formatLoc sourceAct ref}: missing target '{targetArticleId}' in {ref.targetAct} [{ref.rawText}]"
    | .referenceToRepealedAct sourceAct ref targetStatus =>
      s!"[ERROR] {formatLoc sourceAct ref}: {ref.kind} repealed/expired act {ref.targetAct} ({targetStatus}) [{ref.rawText}]"
    | .referenceToRepealedArticle sourceAct ref targetArticleId targetStatus =>
      s!"[ERROR] {formatLoc sourceAct ref}: {ref.kind} {targetStatus} provision '{targetArticleId}' in {ref.targetAct} [{ref.rawText}]"
    | .hierarchyViolation sourceAct ref sourceRank targetRank =>
      s!"[ERROR] {formatLoc sourceAct ref}: hierarchy violation ({sourceRank} {ref.kind} {targetRank} {ref.targetAct}) [{ref.rawText}]"

def checkDuplicateActs (acts : List Act) : List LegalError :=
  let rec go (seen : List (String × String)) (acc : List LegalError) : List Act → List LegalError
    | [] => acc.reverse
    | act :: rest =>
      match seen.find? (·.1 == act.identifier) with
      | some (_, firstPath) =>
        go seen (.duplicateActId act.identifier firstPath act.sourcePath :: acc) rest
      | none =>
        go ((act.identifier, act.sourcePath) :: seen) acc rest
  go [] [] acts

-- Tail-recursive pass to detect colliding normalized provision IDs in one act.
def checkDuplicateArticles (act : Act) : List LegalError :=
  let rec go (seen : List String) (acc : List LegalError) : List Article → List LegalError
    | [] => acc.reverse
    | art :: rest =>
      if seen.contains art.id then
        go seen (.duplicateArticleId act.identifier art.id :: acc) rest
      else
        go (art.id :: seen) acc rest
  go [] [] act.articles

-- Ignore references originating from repealed acts or already-repealed provisions.
def isSourceActive (sourceAct : Act) (ref : CrossReference) : Bool :=
  sourceAct.status.isActive &&
    (if ref.sourceArticle == "frontmatter" then
      true
    else
      match sourceAct.findArticle ref.sourceArticle with
      | some a => a.status.isActive
      | none => true)

-- Historical amendments published before the target act was repealed remain valid.
def shouldFlagRepealedTarget (sourceAct targetAct : Act) (ref : CrossReference) : Bool :=
  if ref.kind == .repeals then
    false
  else if ref.kind == .amends then
    match targetAct.repealDate with
    | some rd =>
      if !sourceAct.publicationDate.isEmpty && sourceAct.publicationDate < rd then
        false
      else
        targetAct.status.isRepealedOrExpired
    | none => targetAct.status.isRepealedOrExpired
  else
    targetAct.status.isRepealedOrExpired

-- Lower-ranked regulations (realDecreto, orden) cannot amend or repeal statutory laws.
def isHierarchyViolation (sourceAct targetAct : Act) (ref : CrossReference) : Bool :=
  sourceAct.status.isActive &&
    (ref.kind == .repeals || ref.kind == .amends) &&
    sourceAct.rank.isRegulatory &&
    targetAct.rank.isStatutory

-- Validate one reference against the loaded corpus; repealing clauses are allowed to point to repealed targets.
def checkReference (corpus : Corpus) (sourceAct : Act) (ref : CrossReference) : List LegalError :=
  match corpus.findAct ref.targetAct with
  | none => [.unknownTargetAct sourceAct.identifier ref]
  | some targetAct =>
    let active := isSourceActive sourceAct ref
    let actErrs :=
      if active && shouldFlagRepealedTarget sourceAct targetAct ref then
        [.referenceToRepealedAct sourceAct.identifier ref targetAct.status]
      else
        []
    let hierErrs :=
      if isHierarchyViolation sourceAct targetAct ref then
        [.hierarchyViolation sourceAct.identifier ref sourceAct.rank targetAct.rank]
      else
        []
    let artErrs :=
      match ref.targetArticle with
      | none => []
      | some artId =>
        match targetAct.findArticle artId with
        | none => [.missingArticle sourceAct.identifier ref artId]
        | some art =>
          if active && ref.kind != .repeals && art.status.isRepealedOrExpired then
            [.referenceToRepealedArticle sourceAct.identifier ref artId art.status]
          else
            []
    actErrs ++ hierErrs ++ artErrs

def checkAct (corpus : Corpus) (act : Act) : List LegalError :=
  checkDuplicateArticles act ++ act.references.flatMap (checkReference corpus act)

def checkCorpus (corpus : Corpus) : List LegalError :=
  checkDuplicateActs corpus ++ corpus.flatMap (checkAct corpus)

def checkCorpusErrors (corpus : Corpus) : List LegalError :=
  (checkCorpus corpus).filter LegalError.isError

-- Soundness: passing checkReference with a known target act and target article guarantees the article exists.
theorem checkReference_empty_target_article_exists
    (corpus : Corpus) (sourceAct targetAct : Act) (ref : CrossReference) (artId : String)
    (hFind : corpus.findAct ref.targetAct = some targetAct)
    (hArt : ref.targetArticle = some artId)
    (hOk : checkReference corpus sourceAct ref = []) :
    targetAct.hasArticle artId = true := by
  unfold checkReference at hOk
  rw [hFind] at hOk
  simp only [hArt] at hOk
  cases hFindArt : targetAct.findArticle artId with
  | none =>
    simp [hFindArt] at hOk
  | some art =>
    simp [Act.hasArticle, hFindArt]

def checkDuplicateActsFast (acts : List Act) : List LegalError :=
  let initMap : Std.HashMap String String := Std.HashMap.emptyWithCapacity acts.length
  let (_, errs) := acts.foldl (init := (initMap, ([] : List LegalError))) fun (seen, acc) act =>
    match seen.get? act.identifier with
    | some firstPath =>
      (seen, .duplicateActId act.identifier firstPath act.sourcePath :: acc)
    | none =>
      (seen.insert act.identifier act.sourcePath, acc)
  errs.reverse

-- O(n) HashSet-backed duplicate detector for large runtime corpora.
def checkDuplicateArticlesFast (act : Act) : List LegalError :=
  let initSet : Std.HashSet String := Std.HashSet.emptyWithCapacity act.articles.length
  let (_, errs) := act.articles.foldl
    (init := (initSet, ([] : List LegalError)))
    fun (seen, acc) art =>
      if seen.contains art.id then
        (seen, .duplicateArticleId act.identifier art.id :: acc)
      else
        (seen.insert art.id, acc)
  errs.reverse

def isSourceActiveIndexed (sourceAct : IndexedAct) (ref : CrossReference) : Bool :=
  sourceAct.act.status.isActive &&
    (if ref.sourceArticle == "frontmatter" then
      true
    else
      match sourceAct.findArticle? ref.sourceArticle with
      | some a => a.status.isActive
      | none => true)

def checkReferenceIndexed (ic : IndexedCorpus) (sourceAct : IndexedAct) (ref : CrossReference) : List LegalError :=
  match ic.findAct? ref.targetAct with
  | none => [.unknownTargetAct sourceAct.act.identifier ref]
  | some targetAct =>
    let active := isSourceActiveIndexed sourceAct ref
    let actErrs :=
      if active && shouldFlagRepealedTarget sourceAct.act targetAct.act ref then
        [.referenceToRepealedAct sourceAct.act.identifier ref targetAct.act.status]
      else
        []
    let hierErrs :=
      if isHierarchyViolation sourceAct.act targetAct.act ref then
        [.hierarchyViolation sourceAct.act.identifier ref sourceAct.act.rank targetAct.act.rank]
      else
        []
    let artErrs :=
      match ref.targetArticle with
      | none => []
      | some artId =>
        match targetAct.findArticle? artId with
        | none => [.missingArticle sourceAct.act.identifier ref artId]
        | some art =>
          if active && ref.kind != .repeals && art.status.isRepealedOrExpired then
            [.referenceToRepealedArticle sourceAct.act.identifier ref artId art.status]
          else
            []
    actErrs ++ hierErrs ++ artErrs

def checkActIndexed (ic : IndexedCorpus) (sourceAct : IndexedAct) : List LegalError :=
  checkDuplicateArticlesFast sourceAct.act ++
    sourceAct.act.references.flatMap (checkReferenceIndexed ic sourceAct)

-- Build IndexedAct per act directly so duplicate-ID files are both checked once.
def checkIndexedCorpus (ic : IndexedCorpus) : List LegalError :=
  checkDuplicateActsFast ic.acts ++
    ic.acts.flatMap fun act => checkActIndexed ic (IndexedAct.ofAct act)

end LegalizeEs
