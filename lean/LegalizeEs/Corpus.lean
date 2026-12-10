import Std.Data.HashMap
import LegalizeEs.Types

namespace LegalizeEs

-- Simple list-based corpus kept transparent for kernel-verified proofs.
abbrev Corpus := List Act

def Act.findArticle (act : Act) (articleId : String) : Option Article :=
  act.articles.find? (·.id == articleId)

def Act.hasArticle (act : Act) (articleId : String) : Bool :=
  (act.findArticle articleId).isSome

def Corpus.findAct (corpus : Corpus) (actId : String) : Option Act :=
  corpus.find? (·.identifier == actId)

def catalogKey (rank : NormRank) (officialNumber : String) : Option String :=
  if rank == .constitucion then some "constitucion|CE"
  else if !officialNumber.isEmpty then some s!"{rank}|{officialNumber}"
  else none

-- Resolve (rank, officialNumber) uniquely across the corpus; ambiguous collisions return none.
def Corpus.resolveCatalog? (corpus : Corpus) (rank : NormRank) (officialNumber : String) : Option String :=
  match catalogKey rank officialNumber with
  | none => none
  | some key =>
    let hits := corpus.filter fun a => catalogKey a.rank a.officialNumber == some key
    match hits with
    | [] => none
    | a :: rest =>
      if rest.all (·.identifier == a.identifier) then some a.identifier else none

-- O(1) indexed representation for checking thousands of statutes at runtime.
structure IndexedAct where
  act : Act
  articles : Std.HashMap String Article

structure IndexedCorpus where
  acts : List Act
  byId : Std.HashMap String IndexedAct
  catalog : Std.HashMap String (Option String)

private def insertFirstArticle (acc : Std.HashMap String Article) (art : Article) : Std.HashMap String Article :=
  if acc.contains art.id then acc else acc.insert art.id art

def IndexedAct.ofAct (act : Act) : IndexedAct :=
  let map := act.articles.foldl insertFirstArticle (Std.HashMap.emptyWithCapacity act.articles.length)
  { act := act, articles := map }

def IndexedAct.findArticle? (ia : IndexedAct) (artId : String) : Option Article :=
  ia.articles.get? artId

private def insertFirstAct (acc : Std.HashMap String IndexedAct) (act : Act) : Std.HashMap String IndexedAct :=
  if acc.contains act.identifier then acc else acc.insert act.identifier (IndexedAct.ofAct act)

private def insertCatalogAct (acc : Std.HashMap String (Option String)) (act : Act) : Std.HashMap String (Option String) :=
  match catalogKey act.rank act.officialNumber with
  | none => acc
  | some key =>
    match acc.get? key with
    | none => acc.insert key (some act.identifier)
    | some (some prevId) => if prevId == act.identifier then acc else acc.insert key none
    | some none => acc

-- Keep the first occurrence on collision to match List.find? semantics in Corpus.findAct.
def IndexedCorpus.ofActs (acts : List Act) : IndexedCorpus :=
  let map := acts.foldl insertFirstAct (Std.HashMap.emptyWithCapacity acts.length)
  let cat := acts.foldl insertCatalogAct (Std.HashMap.emptyWithCapacity acts.length)
  { acts := acts, byId := map, catalog := cat }

def IndexedCorpus.findAct? (ic : IndexedCorpus) (actId : String) : Option IndexedAct :=
  ic.byId.get? actId

def IndexedCorpus.resolveCatalog? (ic : IndexedCorpus) (rank : NormRank) (officialNumber : String) : Option String :=
  match catalogKey rank officialNumber with
  | none => none
  | some key =>
    match ic.catalog.get? key with
    | some (some boeId) => some boeId
    | _ => none

private theorem foldl_insertFirstArticle_get? (arts : List Article) (m : Std.HashMap String Article) (id : String) :
    (arts.foldl insertFirstArticle m).get? id = (m.get? id).or (arts.find? (·.id == id)) := by
  induction arts generalizing m with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, List.find?_cons]
    rw [ih]
    unfold insertFirstArticle
    have hContains : m.contains a.id = (m.get? a.id).isSome := by
      rw [Std.HashMap.contains_eq_isSome_getElem?, Std.HashMap.get?_eq_getElem?]
    cases hGet : m.get? a.id with
    | none =>
      have hC : m.contains a.id = false := by rw [hContains, hGet]; rfl
      rw [hC]; simp only [Bool.false_eq_true, ↓reduceIte, Std.HashMap.get?_insert]
      by_cases hEq : (a.id == id) = true
      · simp only [hEq, ↓reduceIte]
        have hEqStr : a.id = id := eq_of_beq hEq
        rw [← hEqStr, hGet]
        simp
      · have hEqF : (a.id == id) = false := Bool.eq_false_iff.mpr hEq
        simp only [hEqF, Bool.false_eq_true, ↓reduceIte]
    | some prev =>
      have hC : m.contains a.id = true := by rw [hContains, hGet]; rfl
      rw [hC]; simp only [↓reduceIte]
      by_cases hEq : (a.id == id) = true
      · simp only [hEq]
        have hEqStr : a.id = id := eq_of_beq hEq
        rw [← hEqStr, hGet]
        simp
      · have hEqF : (a.id == id) = false := Bool.eq_false_iff.mpr hEq
        simp only [hEqF]

theorem IndexedAct.findArticle?_eq_findArticle (act : Act) (id : String) :
    (IndexedAct.ofAct act).findArticle? id = act.findArticle id := by
  unfold IndexedAct.findArticle? IndexedAct.ofAct Act.findArticle
  rw [foldl_insertFirstArticle_get?, Std.HashMap.get?_emptyWithCapacity]
  rfl

private theorem foldl_insertFirstAct_get? (acts : List Act) (m : Std.HashMap String IndexedAct) (id : String) :
    (acts.foldl insertFirstAct m).get? id = (m.get? id).or ((acts.find? (·.identifier == id)).map IndexedAct.ofAct) := by
  induction acts generalizing m with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, List.find?_cons]
    rw [ih]
    unfold insertFirstAct
    have hContains : m.contains a.identifier = (m.get? a.identifier).isSome := by
      rw [Std.HashMap.contains_eq_isSome_getElem?, Std.HashMap.get?_eq_getElem?]
    cases hGet : m.get? a.identifier with
    | none =>
      have hC : m.contains a.identifier = false := by rw [hContains, hGet]; rfl
      rw [hC]; simp only [Bool.false_eq_true, ↓reduceIte, Std.HashMap.get?_insert]
      by_cases hEq : (a.identifier == id) = true
      · simp only [hEq, ↓reduceIte]
        have hEqStr : a.identifier = id := eq_of_beq hEq
        rw [← hEqStr, hGet]
        simp
      · have hEqF : (a.identifier == id) = false := Bool.eq_false_iff.mpr hEq
        simp only [hEqF, Bool.false_eq_true, ↓reduceIte]
    | some prev =>
      have hC : m.contains a.identifier = true := by rw [hContains, hGet]; rfl
      rw [hC]; simp only [↓reduceIte]
      by_cases hEq : (a.identifier == id) = true
      · simp only [hEq]
        have hEqStr : a.identifier = id := eq_of_beq hEq
        rw [← hEqStr, hGet]
        simp
      · have hEqF : (a.identifier == id) = false := Bool.eq_false_iff.mpr hEq
        simp only [hEqF]

theorem IndexedCorpus.findAct?_eq_findAct (acts : List Act) (id : String) :
    (IndexedCorpus.ofActs acts).findAct? id = (acts.find? (·.identifier == id)).map IndexedAct.ofAct := by
  unfold IndexedCorpus.findAct? IndexedCorpus.ofActs
  rw [foldl_insertFirstAct_get?, Std.HashMap.get?_emptyWithCapacity]
  rfl

end LegalizeEs
