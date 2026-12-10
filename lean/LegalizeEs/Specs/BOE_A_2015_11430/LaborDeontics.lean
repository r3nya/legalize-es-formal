import LegalizeEs.Deontic
import LegalizeEs.SpecAnchor

namespace LegalizeEs.Specs.BOE_A_2015_11430.LaborDeontics

open LegalizeEs.Deontic
open LegalizeEs.SpecAnchor

def anchors : List SpecAnchor := [
  { specName := "LaborDeontics (Art. 3: Fuentes de la relación laboral)"
    actId := "BOE-A-2015-11430"
    articleId := "art-3"
    expectedSha := "6e5f49ad23146aae3472c1d49571603af39154924473362a007d45f4208fd13e" },
  { specName := "LaborDeontics (Art. 35: Horas extraordinarias)"
    actId := "BOE-A-2015-11430"
    articleId := "art-35"
    expectedSha := "60a7e071c3e6b5e0876f554aed8c389a3d5f46b5f11bf988bd68137c6e4493d9" }
]

structure WorkerCase where
  age : Nat
  isAuthorizedSpectacle : Bool
  voluntaryAgreement : Bool
  deriving Repr, BEq, DecidableEq

inductive LaborAction where
  | performWork
  | performOvertime
  deriving Repr, BEq, DecidableEq

def etLaborRules : List (DeonticRule WorkerCase LaborAction) := [
  { id := "ET-art-6.1"
    sourceAct := "BOE-A-2015-11430"
    sourceArticle := "art-6"
    rank := .realDecretoLegislativo
    scope := .stateExclusive
    effectiveDate := "2015-11-13"
    specificity := 10
    applies := fun w => decide (w.age < 16)
    action := .performWork
    modality := .forbidden },
  { id := "ET-art-6.4"
    sourceAct := "BOE-A-2015-11430"
    sourceArticle := "art-6"
    rank := .realDecretoLegislativo
    scope := .stateExclusive
    effectiveDate := "2015-11-13"
    specificity := 20
    overrides := ["ET-art-6.1"]
    applies := fun w => decide (w.age < 16) && w.isAuthorizedSpectacle
    action := .performWork
    modality := .permitted },
  { id := "ET-art-6.3"
    sourceAct := "BOE-A-2015-11430"
    sourceArticle := "art-6"
    rank := .realDecretoLegislativo
    scope := .stateExclusive
    effectiveDate := "2015-11-13"
    specificity := 20
    overrides := ["ET-art-35.4"]
    applies := fun w => decide (w.age < 18)
    action := .performOvertime
    modality := .forbidden },
  { id := "ET-art-35.4"
    sourceAct := "BOE-A-2015-11430"
    sourceArticle := "art-35"
    rank := .realDecretoLegislativo
    scope := .stateExclusive
    effectiveDate := "2015-11-13"
    specificity := 10
    applies := fun w => w.voluntaryAgreement
    action := .performOvertime
    modality := .permitted }
]

theorem under16_ordinary_work_forbidden :
    resolveDeontic etLaborRules { age := 14, isAuthorizedSpectacle := false, voluntaryAgreement := false } .performWork =
      .decided .forbidden "ET-art-6.1" := by
  native_decide

theorem under16_authorized_spectacle_permitted :
    resolveDeontic etLaborRules { age := 14, isAuthorizedSpectacle := true, voluntaryAgreement := false } .performWork =
      .decided .permitted "ET-art-6.4" := by
  native_decide

-- Art. 6 governs under-16 prohibitions/exceptions; Art. 7 contracting capacity is outside WorkerCase.
theorem age17_work_unregulated_by_art6_alone :
    resolveDeontic etLaborRules { age := 17, isAuthorizedSpectacle := false, voluntaryAgreement := false } .performWork =
      .unregulated := by
  native_decide

theorem minor_overtime_forbidden :
    resolveDeontic etLaborRules { age := 17, isAuthorizedSpectacle := false, voluntaryAgreement := true } .performOvertime =
      .decided .forbidden "ET-art-6.3" := by
  native_decide

theorem et_labor_rules_conflict_free :
    let ages := [12, 15, 16, 17, 18, 30]
    let bools := [false, true]
    let actions := [LaborAction.performWork, LaborAction.performOvertime]
    ages.all fun age =>
      bools.all fun spec =>
        bools.all fun vol =>
          actions.all fun act =>
            match resolveDeontic etLaborRules { age := age, isAuthorizedSpectacle := spec, voluntaryAgreement := vol } act with
            | .conflict _ _ _ _ => false
            | _ => true := by
  native_decide

-- Art. 149.1.7.ª CE competence guard: an autonomous rule cannot override state-exclusive ET Art. 6.1.
theorem autonomous_override_blocked_by_art149_1_7 :
    let regionalAttempt : DeonticRule WorkerCase LaborAction := {
      id := "AUTO-REG-1"
      sourceAct := "BOE-A-2026-REG"
      sourceArticle := "art-1"
      rank := .ley
      scope := .autonomous "es-xx"
      effectiveDate := "2026-01-01"
      specificity := 100
      overrides := ["ET-art-6.1"]
      applies := fun _ => true
      action := .performWork
      modality := .permitted
    }
    resolveDeontic (etLaborRules ++ [regionalAttempt])
      { age := 14, isAuthorizedSpectacle := false, voluntaryAgreement := false } .performWork =
      .decided .forbidden "ET-art-6.1" := by
  native_decide

-- Art. 3.3 ET (norma más favorable): collective agreement cannot worsen statutory floors.
structure ConvenioTerms where
  name : String
  maxAnnualAvgWeeklyMinutes : Nat
  minRestBetweenShiftsMinutes : Nat
  minorMaxDailyMinutes : Nat
  minAdultBreakMinutes : Nat
  severanceDaysPerYear : Nat
  deriving Repr, BEq, DecidableEq

def isConvenioFavorable (c : ConvenioTerms) : Bool :=
  decide (c.maxAnnualAvgWeeklyMinutes ≤ 2400) &&
  decide (c.minRestBetweenShiftsMinutes ≥ 720) &&
  decide (c.minorMaxDailyMinutes ≤ 480) &&
  decide (c.minAdultBreakMinutes ≥ 15) &&
  decide (c.severanceDaysPerYear ≥ 33)

def metalConvenioExample : ConvenioTerms := {
  name := "Convenio Colectivo de Prueba (favorable)"
  maxAnnualAvgWeeklyMinutes := 2280
  minRestBetweenShiftsMinutes := 720
  minorMaxDailyMinutes := 420
  minAdultBreakMinutes := 20
  severanceDaysPerYear := 35
}

theorem metalConvenioExample_is_favorable :
    isConvenioFavorable metalConvenioExample = true := by
  native_decide

end LegalizeEs.Specs.BOE_A_2015_11430.LaborDeontics
