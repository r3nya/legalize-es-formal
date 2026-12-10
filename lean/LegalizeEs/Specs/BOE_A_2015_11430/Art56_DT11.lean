import LegalizeEs.SpecAnchor

namespace LegalizeEs.Specs.BOE_A_2015_11430.Art56_DT11

open LegalizeEs.SpecAnchor

def anchors : List SpecAnchor := [
  { specName := "Art56_DT11 (Art. 56: Despido improcedente)"
    actId := "BOE-A-2015-11430"
    articleId := "art-56"
    expectedSha := "ea3307f95eb9ba885ab4767d2574be95a56ba134ea539aa886b224cdeb360426" },
  { specName := "Art56_DT11 (DT 11: Indemnizaciones por despido improcedente)"
    actId := "BOE-A-2015-11430"
    articleId := "dt-11"
    expectedSha := "7c572e021d21189b9bf413b7a35b6b209d24b8ce60db7fe51046bb40af339a2f" }
]

inductive DismissalQualification where
  | procedente
  | improcedente
  | nulo
  deriving Repr, BEq, DecidableEq

inductive EmployerOrRepChoice where
  | reinstatement
  | severance
  deriving Repr, BEq, DecidableEq

-- Exact day-twelfths of daily salary under Art. 56.1 (33d/yr, cap 720d) and DT 11.2 (45d/yr pre-12/02/2012, cap 42m = 1260d).
def severanceDayTwelfths (mPre mPost : Nat) : Nat :=
  let pre := 45 * mPre
  let post := 33 * mPost
  if pre > 720 * 12 then
    min pre (1260 * 12)
  else
    min (pre + post) (720 * 12)

def severanceCents (dailyWageCents mPre mPost : Nat) : Nat :=
  (dailyWageCents * severanceDayTwelfths mPre mPost) / 12

-- Art. 56.3 & 56.4: silence defaults to reinstatement; worker representatives choose instead of the employer.
def resolveOption (_isWorkerRep : Bool) (choice : Option EmployerOrRepChoice) : EmployerOrRepChoice :=
  choice.getD .reinstatement

-- Art. 56.2 & 56.4: worker reps always receive back pay; regular workers receive it on reinstatement.
def getsBackPay (isWorkerRep : Bool) (resolved : EmployerOrRepChoice) : Bool :=
  isWorkerRep || (resolved == .reinstatement)

-- Art. 56.5: employer may claim from the State back pay exceeding 90 working days from claim filing to ruling.
def stateBackPayDays (workingDaysFromClaimToRuling : Nat) : Nat :=
  workingDaysFromClaimToRuling - 90

theorem postReform_eq_art56 (mPost : Nat) :
    severanceDayTwelfths 0 mPost = min (33 * mPost) (720 * 12) := by
  unfold severanceDayTwelfths
  simp

theorem severance_le_42_months (mPre mPost : Nat) :
    severanceDayTwelfths mPre mPost ≤ 1260 * 12 := by
  unfold severanceDayTwelfths
  dsimp only
  split <;> omega

theorem preReform_le_720_capped_at_720 (mPre mPost : Nat) (h : 45 * mPre ≤ 720 * 12) :
    severanceDayTwelfths mPre mPost ≤ 720 * 12 := by
  unfold severanceDayTwelfths
  have hNot : ¬ (45 * mPre > 720 * 12) := by omega
  simp [hNot]
  omega

theorem preReform_gt_720_freezes_post (mPre mPost : Nat) (h : 45 * mPre > 720 * 12) :
    severanceDayTwelfths mPre mPost = min (45 * mPre) (1260 * 12) := by
  unfold severanceDayTwelfths
  simp [h]

theorem severance_monotone_mPre (m1 m2 mPost : Nat) (h : m1 ≤ m2) :
    severanceDayTwelfths m1 mPost ≤ severanceDayTwelfths m2 mPost := by
  unfold severanceDayTwelfths
  dsimp only
  split <;> split <;> omega

theorem severance_monotone_mPost (mPre m1 m2 : Nat) (h : m1 ≤ m2) :
    severanceDayTwelfths mPre m1 ≤ severanceDayTwelfths mPre m2 := by
  unfold severanceDayTwelfths
  dsimp only
  split <;> omega

theorem silence_defaults_to_reinstatement (isRep : Bool) :
    resolveOption isRep none = .reinstatement := rfl

theorem representative_always_gets_backpay (opt : EmployerOrRepChoice) :
    getsBackPay true opt = true := rfl

theorem stateBackPay_zero_within_90_days (d : Nat) (h : d ≤ 90) :
    stateBackPayDays d = 0 := by
  unfold stateBackPayDays
  omega

end LegalizeEs.Specs.BOE_A_2015_11430.Art56_DT11
