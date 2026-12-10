import LegalizeEs.SpecAnchor

namespace LegalizeEs.Specs.BOE_A_2015_11430.Art6_34

open LegalizeEs.SpecAnchor

def anchors : List SpecAnchor := [
  { specName := "Art6_34 (Art. 6: Trabajo de los menores)"
    actId := "BOE-A-2015-11430"
    articleId := "art-6"
    expectedSha := "ba6e2d85ea42c5e7f4bd6d5d443d5e008d3b90f804317a85bd73e7307cd594f0" },
  { specName := "Art6_34 (Art. 34: Jornada)"
    actId := "BOE-A-2015-11430"
    articleId := "art-34"
    expectedSha := "ead4737125d53bcf0c8cf10ac67536c78d9c4e2418682deff5947f3240d20714" }
]

-- Explicit three-valued assessment so missing data never silently counts as confirmed safety.
inductive RiskAssessment where
  | unknown
  | confirmedNoRisk
  | confirmedRisk
  deriving Repr, BEq, DecidableEq

-- Statutory labor parameters governed by ET Arts. 6 and 34 (annual average expressed in minutes).
structure WorkAgreement where
  workerAge : Nat
  isPublicSpectacle : Bool
  hasWrittenLaborAuth : Bool
  healthOrTrainingRisk : RiskAssessment
  isNightWork : Bool
  overtimeHoursYear : Nat
  annualAvgWeeklyMinutes : Nat
  dailyMinutes : Nat
  hasCollectiveDailyExemption : Bool
  restBetweenShiftsMinutes : Nat
  continuousShiftMinutes : Nat
  breakMinutes : Nat
  deriving Repr, BEq, DecidableEq

-- Art. 6.1 and 6.4 ET: minimum age 16, unless authorized public spectacle with confirmed absence of risk.
def LawfulAge (a : WorkAgreement) : Prop :=
  a.workerAge ≥ 16 ∨
    (a.isPublicSpectacle = true ∧ a.hasWrittenLaborAuth = true ∧ a.healthOrTrainingRisk = .confirmedNoRisk)

-- Art. 6.2 and 6.3 ET: minors (< 18) cannot work night shifts or overtime.
def LawfulNightAndOvertime (a : WorkAgreement) : Prop :=
  a.workerAge < 18 → (a.isNightWork = false ∧ a.overtimeHoursYear = 0)

-- Art. 34.1 and 34.3 ET: 40h/week (2400 min) annual average, 12h rest, 8h/day minors, 9h/day general.
def LawfulWorkingTime (a : WorkAgreement) : Prop :=
  a.annualAvgWeeklyMinutes ≤ 40 * 60 ∧
  a.restBetweenShiftsMinutes ≥ 12 * 60 ∧
  (if a.workerAge < 18 then a.dailyMinutes ≤ 8 * 60
   else a.dailyMinutes ≤ 9 * 60 ∨ a.hasCollectiveDailyExemption = true)

-- Art. 34.4 ET: 30 min break after 4.5h continuous work for minors; 15 min after 6h for adults.
def LawfulBreak (a : WorkAgreement) : Prop :=
  (a.workerAge < 18 → a.continuousShiftMinutes > 270 → a.breakMinutes ≥ 30) ∧
  (a.workerAge ≥ 18 → a.continuousShiftMinutes > 360 → a.breakMinutes ≥ 15)

def LawfulAgreement (a : WorkAgreement) : Prop :=
  LawfulAge a ∧ LawfulNightAndOvertime a ∧ LawfulWorkingTime a ∧ LawfulBreak a

def isLawfulAge (a : WorkAgreement) : Bool :=
  decide (a.workerAge ≥ 16) ||
    (a.isPublicSpectacle && a.hasWrittenLaborAuth && decide (a.healthOrTrainingRisk = .confirmedNoRisk))

def isLawfulNightAndOvertime (a : WorkAgreement) : Bool :=
  !(decide (a.workerAge < 18)) || (!a.isNightWork && a.overtimeHoursYear == 0)

def isLawfulWorkingTime (a : WorkAgreement) : Bool :=
  decide (a.annualAvgWeeklyMinutes ≤ 40 * 60) &&
  decide (a.restBetweenShiftsMinutes ≥ 12 * 60) &&
  (if a.workerAge < 18 then decide (a.dailyMinutes ≤ 8 * 60)
   else decide (a.dailyMinutes ≤ 9 * 60) || a.hasCollectiveDailyExemption)

def isLawfulBreak (a : WorkAgreement) : Bool :=
  (!(decide (a.workerAge < 18) && decide (a.continuousShiftMinutes > 270)) || decide (a.breakMinutes ≥ 30)) &&
  (!(decide (a.workerAge ≥ 18) && decide (a.continuousShiftMinutes > 360)) || decide (a.breakMinutes ≥ 15))

def isLawfulAgreement (a : WorkAgreement) : Bool :=
  isLawfulAge a && isLawfulNightAndOvertime a && isLawfulWorkingTime a && isLawfulBreak a

def agreementViolations (a : WorkAgreement) : List String :=
  let v1 :=
    if isLawfulAge a then []
    else if a.isPublicSpectacle && a.hasWrittenLaborAuth && a.healthOrTrainingRisk == .unknown then
      ["ET art. 6.4: absence of health or training risk not confirmed (--no-risk required)"]
    else if a.isPublicSpectacle && a.hasWrittenLaborAuth && a.healthOrTrainingRisk == .confirmedRisk then
      ["ET art. 6.4: spectacle poses confirmed risk to health or training"]
    else
      ["ET art. 6.1/6.4: minimum age 16 without valid spectacle authorization"]
  let v2 := if !(decide (a.workerAge < 18) && a.isNightWork) then [] else ["ET art. 6.2: night work forbidden for workers under 18"]
  let v3 := if !(decide (a.workerAge < 18) && a.overtimeHoursYear > 0) then [] else ["ET art. 6.3: overtime forbidden for workers under 18"]
  let v4 := if decide (a.annualAvgWeeklyMinutes ≤ 2400) then [] else ["ET art. 34.1: annual average ordinary weekly working time exceeds 2400 minutes (40h)"]
  let v5 := if decide (a.restBetweenShiftsMinutes ≥ 720) then [] else ["ET art. 34.3: rest between shifts below 12 hours"]
  let v6 :=
    if a.workerAge < 18 then
      if a.dailyMinutes ≤ 480 then [] else ["ET art. 34.3: daily work exceeds 8 hours for minor"]
    else
      if a.dailyMinutes ≤ 540 || a.hasCollectiveDailyExemption then [] else ["ET art. 34.3: daily work exceeds 9 hours without collective agreement"]
  let v7 := if isLawfulBreak a then [] else ["ET art. 34.4: insufficient continuous-shift break"]
  v1 ++ v2 ++ v3 ++ v4 ++ v5 ++ v6 ++ v7

theorem isLawfulAge_iff (a : WorkAgreement) :
    isLawfulAge a = true ↔ LawfulAge a := by
  unfold isLawfulAge LawfulAge
  simp [Bool.or_eq_true, Bool.and_eq_true, and_assoc]

theorem isLawfulNightAndOvertime_iff (a : WorkAgreement) :
    isLawfulNightAndOvertime a = true ↔ LawfulNightAndOvertime a := by
  unfold isLawfulNightAndOvertime LawfulNightAndOvertime
  cases a.isNightWork <;> simp <;> omega

theorem isLawfulWorkingTime_iff (a : WorkAgreement) :
    isLawfulWorkingTime a = true ↔ LawfulWorkingTime a := by
  unfold isLawfulWorkingTime LawfulWorkingTime
  cases a.hasCollectiveDailyExemption <;> split <;> simp [Bool.and_eq_true] <;> omega

theorem isLawfulBreak_iff (a : WorkAgreement) :
    isLawfulBreak a = true ↔ LawfulBreak a := by
  unfold isLawfulBreak LawfulBreak
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, decide_eq_true_eq]
  constructor
  · intro ⟨h1, h2⟩
    constructor
    · intro hAge hCont
      rcases h1 with hNot | hBr
      · rcases hNot with hNAge | hNCont <;> contradiction
      · exact hBr
    · intro hAge hCont
      rcases h2 with hNot | hBr
      · rcases hNot with hNAge | hNCont <;> contradiction
      · exact hBr
  · intro ⟨h1, h2⟩
    constructor
    · by_cases hAge : a.workerAge < 18
      · by_cases hCont : a.continuousShiftMinutes > 270
        · exact Or.inr (h1 hAge hCont)
        · exact Or.inl (Or.inr hCont)
      · exact Or.inl (Or.inl hAge)
    · by_cases hAge : a.workerAge ≥ 18
      · by_cases hCont : a.continuousShiftMinutes > 360
        · exact Or.inr (h2 hAge hCont)
        · exact Or.inl (Or.inr hCont)
      · exact Or.inl (Or.inl hAge)

theorem isLawfulAgreement_iff (a : WorkAgreement) :
    isLawfulAgreement a = true ↔ LawfulAgreement a := by
  unfold isLawfulAgreement LawfulAgreement
  simp only [Bool.and_eq_true, isLawfulAge_iff, isLawfulNightAndOvertime_iff,
    isLawfulWorkingTime_iff, isLawfulBreak_iff, and_assoc]

-- Sigma-type witness: only agreements satisfying Arts. 6 and 34 can inhabit ValidContract.
structure ValidContract where
  agreement : WorkAgreement
  lawful : LawfulAgreement agreement

theorem minor_no_overtime (c : ValidContract) (hMinor : c.agreement.workerAge < 18) :
    c.agreement.overtimeHoursYear = 0 :=
  (c.lawful.2.1 hMinor).2

theorem minor_no_night_work (c : ValidContract) (hMinor : c.agreement.workerAge < 18) :
    c.agreement.isNightWork = false :=
  (c.lawful.2.1 hMinor).1

theorem minor_daily_cap_8h (c : ValidContract) (hMinor : c.agreement.workerAge < 18) :
    c.agreement.dailyMinutes ≤ 8 * 60 := by
  have hWT := c.lawful.2.2.1.2.2
  simp [hMinor] at hWT
  exact hWT

theorem under16_requires_spectacle_auth (c : ValidContract) (hAge : c.agreement.workerAge < 16) :
    c.agreement.isPublicSpectacle = true ∧
    c.agreement.hasWrittenLaborAuth = true ∧
    c.agreement.healthOrTrainingRisk = .confirmedNoRisk := by
  rcases c.lawful.1 with h16 | hSpec
  · omega
  · exact hSpec

theorem min_rest_12h (c : ValidContract) :
    c.agreement.restBetweenShiftsMinutes ≥ 12 * 60 :=
  c.lawful.2.2.1.2.1

def standardAdultContract : ValidContract := {
  agreement := {
    workerAge := 30
    isPublicSpectacle := false
    hasWrittenLaborAuth := false
    healthOrTrainingRisk := .unknown
    isNightWork := false
    overtimeHoursYear := 20
    annualAvgWeeklyMinutes := 2400
    dailyMinutes := 480
    hasCollectiveDailyExemption := false
    restBetweenShiftsMinutes := 720
    continuousShiftMinutes := 480
    breakMinutes := 30
  }
  lawful := by
    rw [← isLawfulAgreement_iff]
    native_decide
}

def standardMinorContract : ValidContract := {
  agreement := {
    workerAge := 17
    isPublicSpectacle := false
    hasWrittenLaborAuth := false
    healthOrTrainingRisk := .unknown
    isNightWork := false
    overtimeHoursYear := 0
    annualAvgWeeklyMinutes := 2100
    dailyMinutes := 420
    hasCollectiveDailyExemption := false
    restBetweenShiftsMinutes := 720
    continuousShiftMinutes := 300
    breakMinutes := 30
  }
  lawful := by
    rw [← isLawfulAgreement_iff]
    native_decide
}

-- Witness showing a 44h single week (528 min/day x 5d) with 40h (2400 min) annual average is lawful.
def week44WithinAnnualAvgContract : ValidContract := {
  agreement := {
    workerAge := 30
    isPublicSpectacle := false
    hasWrittenLaborAuth := false
    healthOrTrainingRisk := .unknown
    isNightWork := false
    overtimeHoursYear := 0
    annualAvgWeeklyMinutes := 2400
    dailyMinutes := 528
    hasCollectiveDailyExemption := false
    restBetweenShiftsMinutes := 720
    continuousShiftMinutes := 528
    breakMinutes := 30
  }
  lawful := by
    rw [← isLawfulAgreement_iff]
    native_decide
}

end LegalizeEs.Specs.BOE_A_2015_11430.Art6_34
