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

-- O(1) indexed representation for checking thousands of statutes at runtime.
structure IndexedAct where
  act : Act
  articles : Std.HashMap String Article

structure IndexedCorpus where
  acts : List Act
  byId : Std.HashMap String IndexedAct

def IndexedAct.ofAct (act : Act) : IndexedAct :=
  let map := act.articles.foldl (init := Std.HashMap.emptyWithCapacity act.articles.length) fun acc art =>
    if acc.contains art.id then acc else acc.insert art.id art
  { act := act, articles := map }

def IndexedAct.findArticle? (ia : IndexedAct) (artId : String) : Option Article :=
  ia.articles.get? artId

-- Keep the first occurrence on collision to match List.find? semantics in Corpus.findAct.
def IndexedCorpus.ofActs (acts : List Act) : IndexedCorpus :=
  let map := acts.foldl (init := Std.HashMap.emptyWithCapacity acts.length) fun acc act =>
    if acc.contains act.identifier then acc else acc.insert act.identifier (IndexedAct.ofAct act)
  { acts := acts, byId := map }

def IndexedCorpus.findAct? (ic : IndexedCorpus) (actId : String) : Option IndexedAct :=
  ic.byId.get? actId

end LegalizeEs
