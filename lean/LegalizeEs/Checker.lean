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

instance : ToString LegalError where
  toString
    | .duplicateArticleId actId articleId =>
      s!"[ERROR] {actId}: duplicate article id '{articleId}'"
    | .unknownTargetAct sourceAct ref =>
      s!"[WARN] {sourceAct} ({ref.sourceArticle}): target act '{ref.targetAct}' not loaded in corpus"
    | .missingArticle sourceAct ref targetArticleId =>
      s!"[ERROR] {sourceAct} ({ref.sourceArticle}): missing target '{targetArticleId}' in {ref.targetAct} [{ref.rawText}]"
    | .referenceToRepealedAct sourceAct ref targetStatus =>
      s!"[ERROR] {sourceAct} ({ref.sourceArticle}): {ref.kind} repealed/expired act {ref.targetAct} ({targetStatus}) [{ref.rawText}]"
    | .referenceToRepealedArticle sourceAct ref targetArticleId targetStatus =>
      s!"[ERROR] {sourceAct} ({ref.sourceArticle}): {ref.kind} {targetStatus} provision '{targetArticleId}' in {ref.targetAct} [{ref.rawText}]"
    | .hierarchyViolation sourceAct ref sourceRank targetRank =>
      s!"[ERROR] {sourceAct} ({ref.sourceArticle}): hierarchy violation ({sourceRank} {ref.kind} {targetRank} {ref.targetAct}) [{ref.rawText}]"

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
  corpus.flatMap (checkAct corpus)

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

def checkIndexedCorpus (ic : IndexedCorpus) : List LegalError :=
  ic.acts.flatMap fun act =>
    match ic.findAct? act.identifier with
    | some ia => checkActIndexed ic ia
    | none => []

end LegalizeEs
