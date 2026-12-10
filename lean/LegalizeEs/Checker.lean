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

-- Resolve external citations via the corpus catalog and check target articles when the statute is loaded.
def checkExternalCitationsIndexed (ic : IndexedCorpus) (act : Act) : List LegalError :=
  let ia := IndexedAct.ofAct act
  act.externalCitations.flatMap fun ext =>
    match ic.resolveCatalog? ext.targetRank ext.targetOfficialNumber with
    | none => []
    | some targetBoeId =>
      let ref : CrossReference := {
        sourceArticle := ext.sourceArticle
        targetAct := targetBoeId
        targetArticle := some ext.targetArticle
        kind := .cites
        rawText := ext.rawText
        line := ext.line
      }
      checkReferenceIndexed ic ia ref

def checkIndexedCorpusFull (ic : IndexedCorpus) : List LegalError :=
  checkIndexedCorpus ic ++ ic.acts.flatMap (checkExternalCitationsIndexed ic)

-- Kernel proofs establishing universal equivalence between the list and HashMap/HashSet checkers.

private theorem checkDuplicateArticles_step (act : Act)
    (arts : List Article) (seenList : List String) (seenSet : Std.HashSet String)
    (acc : List LegalError)
    (hInv : ∀ k, seenSet.contains k = seenList.contains k) :
    (arts.foldl (fun (p : Std.HashSet String × List LegalError) art =>
      if p.1.contains art.id then (p.1, .duplicateArticleId act.identifier art.id :: p.2)
      else (p.1.insert art.id, p.2)) (seenSet, acc)).2.reverse =
    checkDuplicateArticles.go act seenList acc arts := by
  induction arts generalizing seenList seenSet acc with
  | nil =>
    simp [checkDuplicateArticles.go]
  | cons art rest ih =>
    simp only [List.foldl_cons, checkDuplicateArticles.go]
    rw [hInv art.id]
    by_cases hC : seenList.contains art.id = true
    · simp only [hC, ↓reduceIte]
      exact ih seenList seenSet (.duplicateArticleId act.identifier art.id :: acc) hInv
    · have hCF : seenList.contains art.id = false := Bool.eq_false_iff.mpr hC
      simp only [hCF, Bool.false_eq_true, ↓reduceIte]
      apply ih (art.id :: seenList) (seenSet.insert art.id) acc
      intro k
      rw [Std.HashSet.contains_insert, List.contains_cons, hInv k]
      by_cases hEq : (art.id == k) = true
      · have hEq' : (k == art.id) = true := by
          have hs : art.id = k := eq_of_beq hEq
          rw [hs, beq_self_eq_true]
        simp [hEq, hEq']
      · have hEqF : (art.id == k) = false := Bool.eq_false_iff.mpr hEq
        have hEqF' : (k == art.id) = false := by
          by_cases hK : (k == art.id) = true
          · have hs : k = art.id := eq_of_beq hK
            rw [hs, beq_self_eq_true] at hEqF
            cases hEqF
          · exact Bool.eq_false_iff.mpr hK
        simp [hEqF, hEqF']

theorem checkDuplicateArticlesFast_eq (act : Act) :
    checkDuplicateArticlesFast act = checkDuplicateArticles act := by
  unfold checkDuplicateArticlesFast checkDuplicateArticles
  apply checkDuplicateArticles_step
  intro k
  rw [Std.HashSet.contains_emptyWithCapacity]
  rfl

private theorem checkDuplicateActs_step
    (acts : List Act) (seenList : List (String × String)) (seenMap : Std.HashMap String String)
    (acc : List LegalError)
    (hInv : ∀ k, seenMap.get? k = (seenList.find? (·.1 == k)).map Prod.snd) :
    (acts.foldl (fun (p : Std.HashMap String String × List LegalError) act =>
      match p.1.get? act.identifier with
      | some firstPath => (p.1, .duplicateActId act.identifier firstPath act.sourcePath :: p.2)
      | none => (p.1.insert act.identifier act.sourcePath, p.2)) (seenMap, acc)).2.reverse =
    checkDuplicateActs.go seenList acc acts := by
  induction acts generalizing seenList seenMap acc with
  | nil =>
    simp [checkDuplicateActs.go]
  | cons act rest ih =>
    simp only [List.foldl_cons, checkDuplicateActs.go]
    have hK := hInv act.identifier
    cases hFind : seenList.find? (·.1 == act.identifier) with
    | some pair =>
      have hMap : seenMap.get? act.identifier = some pair.2 := by rw [hK, hFind]; rfl
      rw [hMap]
      exact ih seenList seenMap (.duplicateActId act.identifier pair.2 act.sourcePath :: acc) hInv
    | none =>
      have hMap : seenMap.get? act.identifier = none := by rw [hK, hFind]; rfl
      rw [hMap]
      apply ih ((act.identifier, act.sourcePath) :: seenList) (seenMap.insert act.identifier act.sourcePath) acc
      intro k
      rw [Std.HashMap.get?_insert, List.find?_cons, hInv k]
      by_cases hEq : (act.identifier == k) = true
      · simp [hEq]
      · have hEqF : (act.identifier == k) = false := Bool.eq_false_iff.mpr hEq
        simp [hEqF]

theorem checkDuplicateActsFast_eq (acts : List Act) :
    checkDuplicateActsFast acts = checkDuplicateActs acts := by
  unfold checkDuplicateActsFast checkDuplicateActs
  apply checkDuplicateActs_step
  intro k
  rw [Std.HashMap.get?_emptyWithCapacity]
  rfl

private theorem indexedAct_act_eq (a : Act) : (IndexedAct.ofAct a).act = a := rfl

theorem isSourceActiveIndexed_eq (sourceAct : Act) (ref : CrossReference) :
    isSourceActiveIndexed (IndexedAct.ofAct sourceAct) ref = isSourceActive sourceAct ref := by
  unfold isSourceActiveIndexed isSourceActive
  rw [indexedAct_act_eq, IndexedAct.findArticle?_eq_findArticle]

theorem checkReferenceIndexed_eq (acts : List Act) (sourceAct : Act) (ref : CrossReference) :
    checkReferenceIndexed (IndexedCorpus.ofActs acts) (IndexedAct.ofAct sourceAct) ref =
    checkReference acts sourceAct ref := by
  unfold checkReferenceIndexed checkReference Corpus.findAct
  rw [IndexedCorpus.findAct?_eq_findAct]
  cases hFind : acts.find? (·.identifier == ref.targetAct) with
  | none =>
    rfl
  | some targetAct =>
    simp only [Option.map_some]
    rw [isSourceActiveIndexed_eq]
    cases ref.targetArticle with
    | none => rfl
    | some artId =>
      dsimp only
      rw [IndexedAct.findArticle?_eq_findArticle]
      rfl

private theorem flatMap_congr_fn {α β : Type} (xs : List α) (f g : α → List β)
    (h : ∀ x, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [List.flatMap_cons, h x, ih]

theorem checkActIndexed_eq (acts : List Act) (act : Act) :
    checkActIndexed (IndexedCorpus.ofActs acts) (IndexedAct.ofAct act) = checkAct acts act := by
  unfold checkActIndexed checkAct
  rw [checkDuplicateArticlesFast_eq]
  congr 1
  exact flatMap_congr_fn act.references _ _ (checkReferenceIndexed_eq acts act)

theorem checkIndexedCorpus_eq_checkCorpus (acts : List Act) :
    checkIndexedCorpus (IndexedCorpus.ofActs acts) = checkCorpus acts := by
  unfold checkIndexedCorpus checkCorpus
  rw [checkDuplicateActsFast_eq]
  congr 1
  exact flatMap_congr_fn acts _ _ (checkActIndexed_eq acts)

end LegalizeEs
