import LegalizeEs

open LegalizeEs.Specs.BOE_A_2015_11430.Art6_34
open LegalizeEs.Specs.BOE_A_2015_11430.Art56_DT11
open LegalizeEs.Counterexample

private def findNatFlag (args : List String) (flag : String) (defaultVal : Nat) : Except String Nat :=
  let rec go : List String → Except String Nat
    | [] => .ok defaultVal
    | k :: v :: rest =>
      if k == flag then
        match v.toNat? with
        | some n => .ok n
        | none => .error s!"Expected natural number for {flag}, got '{v}'"
      else
        go (v :: rest)
    | [k] =>
      if k == flag then .error s!"Missing value for {flag}" else .ok defaultVal
  go args

private def hasBoolFlag (args : List String) (flag : String) : Bool :=
  args.contains flag

private def usage : String :=
  "Usage:\n" ++
  "  legalize-et severance [--pre-months N] [--post-months N] [--daily-cents N]\n" ++
  "  legalize-et contract [--age N] [--weekly-hours N] [--daily-minutes N] [--rest-minutes N] [--continuous-minutes N] [--break-minutes N] [--overtime N] [--spectacle] [--written-auth] [--night]\n" ++
  "  legalize-et audit"

def main (args : List String) : IO UInt32 := do
  match args with
  | "severance" :: rest =>
    match findNatFlag rest "--pre-months" 0,
          findNatFlag rest "--post-months" 0,
          findNatFlag rest "--daily-cents" 10000 with
    | .ok mPre, .ok mPost, .ok dailyCents =>
      let twelfths := severanceDayTwelfths mPre mPost
      let cents := severanceCents dailyCents mPre mPost
      IO.println s!"ET Art. 56 + DT 11 (despido improcedente):"
      IO.println s!"  pre-12/02/2012 months:  {mPre}"
      IO.println s!"  post-12/02/2012 months: {mPost}"
      IO.println s!"  daily wage (cents):     {dailyCents}"
      IO.println s!"  day-twelfths:           {twelfths} ({twelfths / 12}.{twelfths % 12}/12 days)"
      IO.println s!"  severance (cents):      {cents} ({cents / 100}.{if cents % 100 < 10 then "0" else ""}{cents % 100} EUR)"
      return 0
    | .error e, _, _ | _, .error e, _ | _, _, .error e =>
      IO.eprintln e
      return 2
  | "contract" :: rest =>
    match findNatFlag rest "--age" 25,
          findNatFlag rest "--weekly-hours" 40,
          findNatFlag rest "--daily-minutes" 480,
          findNatFlag rest "--rest-minutes" 720,
          findNatFlag rest "--continuous-minutes" 480,
          findNatFlag rest "--break-minutes" 30,
          findNatFlag rest "--overtime" 0 with
    | .ok age, .ok wk, .ok dm, .ok rm, .ok cm, .ok bm, .ok ot =>
      let ag : WorkAgreement := {
        workerAge := age
        isPublicSpectacle := hasBoolFlag rest "--spectacle"
        hasWrittenLaborAuth := hasBoolFlag rest "--written-auth"
        noHealthOrTrainingRisk := !hasBoolFlag rest "--risk"
        isNightWork := hasBoolFlag rest "--night"
        overtimeHoursYear := ot
        weeklyHours := wk
        dailyMinutes := dm
        hasCollectiveDailyExemption := hasBoolFlag rest "--collective-exemption"
        restBetweenShiftsMinutes := rm
        continuousShiftMinutes := cm
        breakMinutes := bm
      }
      let violations := agreementViolations ag
      if violations.isEmpty then
        IO.println "Contract complies with ET Arts. 6 and 34."
        return 0
      else
        IO.println s!"Contract violates {violations.length} ET rule(s):"
        for v in violations do
          IO.println s!"  - {v}"
        return 1
    | .error e, _, _, _, _, _, _ | _, .error e, _, _, _, _, _
    | _, _, .error e, _, _, _, _ | _, _, _, .error e, _, _, _
    | _, _, _, _, .error e, _, _ | _, _, _, _, _, .error e, _
    | _, _, _, _, _, _, .error e =>
      IO.eprintln e
      return 2
  | ["audit"] =>
    let rep := runLegalAudits
    IO.println "=== Legalize-ES Counterexample Audit ==="
    for l in rep.lines do
      IO.println s!"  {l}"
    return if rep.allPassed then 0 else 1
  | _ =>
    IO.eprintln usage
    return 2
