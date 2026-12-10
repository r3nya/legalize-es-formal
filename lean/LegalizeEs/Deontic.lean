import LegalizeEs.Types

namespace LegalizeEs.Deontic

inductive Modality where
  | obligatory
  | forbidden
  | permitted
  deriving Repr, BEq, DecidableEq

def Modality.isConflicting : Modality → Modality → Bool
  | .obligatory, .forbidden => true
  | .forbidden, .obligatory => true
  | .permitted, .forbidden => true
  | .forbidden, .permitted => true
  | _, _ => false

-- Constitutional and collective-bargaining competence boundaries (Art. 149 CE & Art. 3 ET).
inductive CompetenceScope where
  | stateExclusive
  | stateBasic
  | autonomous (region : String)
  | collectiveAgreement
  | individualContract
  deriving Repr, BEq, DecidableEq

def CompetenceScope.tier : CompetenceScope → Nat
  | .stateExclusive => 1
  | .stateBasic => 2
  | .autonomous _ => 3
  | .collectiveAgreement => 4
  | .individualContract => 5

def CompetenceScope.canOverride (challenger target : CompetenceScope) : Bool :=
  match challenger, target with
  | .autonomous _, .stateExclusive => false
  | .collectiveAgreement, .stateExclusive => false
  | .collectiveAgreement, .stateBasic => false
  | .individualContract, .stateExclusive => false
  | .individualContract, .stateBasic => false
  | .individualContract, .autonomous _ => false
  | _, _ => true

structure DeonticRule (Fact Action : Type) where
  id : String
  sourceAct : String
  sourceArticle : String
  rank : NormRank
  scope : CompetenceScope
  effectiveDate : String
  specificity : Nat
  overrides : List String := []
  applies : Fact → Bool
  action : Action
  modality : Modality

inductive DeonticOutcome where
  | unregulated
  | decided (modality : Modality) (winnerId : String)
  | conflict (rule1 rule2 : String) (m1 m2 : Modality)
  deriving Repr, BEq, DecidableEq

private def rulePriorityKey {F A : Type} (r : DeonticRule F A) : Nat × Nat × Nat × String :=
  -- Smaller (scopeTier, rankLevel) wins; larger specificity and newer effectiveDate win.
  (r.scope.tier, r.rank.hierarchyLevel, r.specificity, r.effectiveDate)

-- Strict priority order: competence -> lex superior -> lex specialis -> lex posterior.
def outranks {F A : Type} (r1 r2 : DeonticRule F A) : Bool :=
  let (t1, l1, s1, d1) := rulePriorityKey r1
  let (t2, l2, s2, d2) := rulePriorityKey r2
  if r1.scope == .stateExclusive && (match r2.scope with | .autonomous _ => true | _ => false) then
    true
  else if r2.scope == .stateExclusive && (match r1.scope with | .autonomous _ => true | _ => false) then
    false
  else if l1 != l2 then l1 < l2
  else if t1 != t2 then t1 < t2
  else if s1 != s2 then s1 > s2
  else d1 > d2

def isDefeatedBy {F A : Type} (applicable : List (DeonticRule F A)) (r : DeonticRule F A) : Bool :=
  applicable.any fun exc =>
    exc.id != r.id && exc.overrides.contains r.id && exc.scope.canOverride r.scope

-- Keep applicable rules for (f, a) that are not defeated by a competent "salvo" override.
def activeRules {F A : Type} [BEq A] (rules : List (DeonticRule F A)) (f : F) (a : A) : List (DeonticRule F A) :=
  let app := rules.filter fun r => r.action == a && r.applies f
  app.filter fun r => !isDefeatedBy app r

def maximalRules {F A : Type} (active : List (DeonticRule F A)) : List (DeonticRule F A) :=
  active.filter fun r => !(active.any fun other => outranks other r)

def hasConflictingPair {F A : Type} (rs : List (DeonticRule F A)) : Option (DeonticRule F A × DeonticRule F A) :=
  rs.findSome? fun r1 =>
    rs.findSome? fun r2 =>
      if r1.modality.isConflicting r2.modality then some (r1, r2) else none

-- Combine obligatory + permitted consistently into obligatory.
private def combineConsistentModalities : List Modality → Modality
  | [] => .permitted
  | ms =>
    if ms.contains .obligatory then .obligatory
    else if ms.contains .forbidden then .forbidden
    else .permitted

def resolveDeontic {F A : Type} [BEq A] (rules : List (DeonticRule F A)) (f : F) (a : A) : DeonticOutcome :=
  let active := activeRules rules f a
  let top := maximalRules active
  match top with
  | [] => .unregulated
  | r :: rs =>
    match hasConflictingPair top with
    | some (r1, r2) => .conflict r1.id r2.id r1.modality r2.modality
    | none =>
      let finalMod := combineConsistentModalities (top.map (·.modality))
      -- Cite a rule whose modality matches the resolved outcome (e.g. obligatory over permitted).
      let winnerId := ((r :: rs).find? (·.modality == finalMod)).map (·.id) |>.getD r.id
      .decided finalMod winnerId

theorem override_defeats_base {F A : Type} [BEq A]
    (rules : List (DeonticRule F A)) (f : F) (a : A)
    (exc base : DeonticRule F A)
    (hExcIn : exc ∈ rules)
    (hExcAct : (exc.action == a) = true)
    (hExcApp : exc.applies f = true)
    (hNe : (exc.id != base.id) = true)
    (hOver : exc.overrides.contains base.id = true)
    (hComp : exc.scope.canOverride base.scope = true) :
    ¬ (base ∈ activeRules rules f a) := by
  intro hBaseActive
  unfold activeRules at hBaseActive
  simp only [List.mem_filter, Bool.not_eq_true'] at hBaseActive
  have hExcInApp : exc ∈ rules.filter (fun r => r.action == a && r.applies f) := by
    simp [List.mem_filter, hExcIn, hExcAct, hExcApp]
  have hDef : isDefeatedBy (rules.filter (fun r => r.action == a && r.applies f)) base = true := by
    unfold isDefeatedBy
    rw [List.any_eq_true]
    refine ⟨exc, hExcInApp, ?_⟩
    rw [hNe, hOver, hComp]
    rfl
  rw [hDef] at hBaseActive
  cases hBaseActive.2

theorem resolveDeontic_decided_no_conflict {F A : Type} [BEq A]
    (rules : List (DeonticRule F A)) (f : F) (a : A)
    (m : Modality) (w : String)
    (hDec : resolveDeontic rules f a = .decided m w) :
    hasConflictingPair (maximalRules (activeRules rules f a)) = none := by
  unfold resolveDeontic at hDec
  dsimp only at hDec
  cases hTop : maximalRules (activeRules rules f a) with
  | nil => simp [hTop] at hDec
  | cons r rs =>
    rw [hTop] at hDec
    dsimp only at hDec
    cases hConf : hasConflictingPair (r :: rs) with
    | none => rfl
    | some pair => simp [hConf] at hDec

end LegalizeEs.Deontic
