import LegalizeEs.Specs.BOE_A_2015_11430.Art6_34
import LegalizeEs.Specs.BOE_A_2015_11430.Art56_DT11
import LegalizeEs.Specs.BOE_A_2015_11430.LaborDeontics

namespace LegalizeEs.Counterexample

open LegalizeEs.Specs.BOE_A_2015_11430.Art6_34
open LegalizeEs.Specs.BOE_A_2015_11430.Art56_DT11
open LegalizeEs.Specs.BOE_A_2015_11430.LaborDeontics

def lcgNext (seed : UInt64) : UInt64 :=
  seed * 6364136223846793005 + 1442695040888963407

-- Deterministic property-based search over `trials` generated inputs.
def findCounterexample {α : Type} (gen : Nat → α) (trials : Nat) (prop : α → Bool) : Option α :=
  let rec go (i : Nat) : Option α :=
    if i ≥ trials then none
    else
      let x := gen i
      if !prop x then some x
      else go (i + 1)
  termination_by trials - i
  go 0

def findCounterexampleExhaustive {α : Type} (space : List α) (prop : α → Bool) : Option α :=
  space.find? fun x => !prop x

private theorem findCounterexample_go_sound {α : Type} (gen : Nat → α) (trials : Nat) (prop : α → Bool)
    (i : Nat) (x : α) (h : findCounterexample.go gen trials prop i = some x) :
    prop x = false := by
  unfold findCounterexample.go at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · rename_i hFail
      cases h
      simpa using hFail
    · exact findCounterexample_go_sound gen trials prop (i + 1) x h
termination_by trials - i

theorem findCounterexample_sound {α : Type} (gen : Nat → α) (trials : Nat) (prop : α → Bool) (x : α)
    (h : findCounterexample gen trials prop = some x) :
    prop x = false :=
  findCounterexample_go_sound gen trials prop 0 x h

theorem findCounterexampleExhaustive_sound {α : Type} (space : List α) (prop : α → Bool) (x : α)
    (h : findCounterexampleExhaustive space prop = some x) :
    x ∈ space ∧ prop x = false := by
  unfold findCounterexampleExhaustive at h
  have hFind := List.find?_some h
  have hMem := List.mem_of_find?_eq_some h
  exact ⟨hMem, by simpa using hFind⟩

private def genMonthsPair (i : Nat) : Nat × Nat :=
  let s1 := lcgNext (i.toUInt64 + 1)
  let s2 := lcgNext s1
  ((s1 % 420).toNat, (s2 % 420).toNat)

private def genAgreement (i : Nat) : WorkAgreement :=
  let s1 := lcgNext (i.toUInt64 + 101)
  let s2 := lcgNext s1
  let s3 := lcgNext s2
  let s4 := lcgNext s3
  let age := 14 + (s1 % 10).toNat
  let riskVal : RiskAssessment :=
    match (s2 % 3).toNat with
    | 0 => .unknown
    | 1 => .confirmedNoRisk
    | _ => .confirmedRisk
  { workerAge := age
    isPublicSpectacle := (s2 % 4 == 0)
    hasWrittenLaborAuth := (s2 % 3 == 0)
    healthOrTrainingRisk := riskVal
    isNightWork := (s3 % 4 == 0)
    overtimeHoursYear := (s3 % 3).toNat * 10
    annualAvgWeeklyMinutes := 2100 + (s4 % 600).toNat
    dailyMinutes := 360 + (s4 % 240).toNat
    hasCollectiveDailyExemption := (s4 % 2 == 0)
    restBetweenShiftsMinutes := 660 + (s1 % 180).toNat
    continuousShiftMinutes := 240 + (s2 % 240).toNat
    breakMinutes := (s3 % 45).toNat }

-- Buggy severance formula missing the 42-month cap (negative control).
private def buggyUncappedSeverance (mPre mPost : Nat) : Nat :=
  45 * mPre + 33 * mPost

structure AuditReport where
  allPassed : Bool
  lines : List String

def runLegalAudits : AuditReport :=
  let sevCheck := findCounterexample genMonthsPair 500 fun (mPre, mPost) =>
    decide (severanceDayTwelfths mPre mPost ≤ 1260 * 12)
  let agCheck := findCounterexample genAgreement 500 fun a =>
    isLawfulAgreement a == (agreementViolations a).isEmpty
  let deonticCheck := findCounterexampleExhaustive
    ([12, 15, 16, 17, 18, 30].flatMap fun age =>
      [false, true].flatMap fun spec =>
        [false, true].flatMap fun vol =>
          [LaborAction.performWork, LaborAction.performOvertime].map fun act =>
            (age, spec, vol, act))
    fun (age, spec, vol, act) =>
      match Deontic.resolveDeontic etLaborRules { age := age, isAuthorizedSpectacle := spec, voluntaryAgreement := vol } act with
      | .conflict _ _ _ _ => false
      | _ => true

  -- Negative control 1: uncapped severance must yield a concrete counterexample.
  let buggySevCe := findCounterexample genMonthsPair 500 fun (mPre, mPost) =>
    decide (buggyUncappedSeverance mPre mPost ≤ 1260 * 12)

  -- Negative control 2: defective Convenio allowing 9h daily for minors violates Art. 34.3 ET.
  let badConvenio : ConvenioTerms := {
    metalConvenioExample with name := "Defective Convenio", minorMaxDailyMinutes := 540
  }
  let badConvenioCaught := !isConvenioFavorable badConvenio

  let ok1 := sevCheck.isNone
  let ok2 := agCheck.isNone
  let ok3 := deonticCheck.isNone
  let ok4 := buggySevCe.isSome
  let ok5 := badConvenioCaught

  let reportLines : List String := [
    s!"[PASS={ok1}] severance_cap_pbt (500 cases): counterexample={repr sevCheck}",
    s!"[PASS={ok2}] agreement_violations_consistent (500 cases): counterexample={repr agCheck}",
    s!"[PASS={ok3}] et_labor_deontic_exhaustive: counterexample={repr deonticCheck}",
    s!"[PASS={ok4}] negative_control_uncapped_severance: counterexample={repr buggySevCe}",
    s!"[PASS={ok5}] negative_control_bad_convenio_rejected: caught={badConvenioCaught}"
  ]
  { allPassed := ok1 && ok2 && ok3 && ok4 && ok5, lines := reportLines }

theorem runLegalAudits_passes :
    runLegalAudits.allPassed = true := by
  native_decide

end LegalizeEs.Counterexample
