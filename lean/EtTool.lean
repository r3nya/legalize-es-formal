import LegalizeEs

open LegalizeEs.Specs.BOE_A_2015_11430.Art6_34
open LegalizeEs.Specs.BOE_A_2015_11430.Art56_DT11
open LegalizeEs.Counterexample

private structure SeveranceOpts where
  preMonths : Nat := 0
  postMonths : Nat := 0
  dailyCents : Nat := 10000

private structure ContractOpts where
  age : Nat := 25
  annualAvgWeeklyMinutes : Nat := 2400
  dailyMinutes : Nat := 480
  restMinutes : Nat := 720
  continuousMinutes : Nat := 480
  breakMinutes : Nat := 30
  overtime : Nat := 0
  isSpectacle : Bool := false
  hasWrittenAuth : Bool := false
  risk : RiskAssessment := .unknown
  isNight : Bool := false
  hasCollectiveExemption : Bool := false

private def parseNatArg (flag val : String) : Except String Nat :=
  match val.toNat? with
  | some n => .ok n
  | none => .error s!"Expected natural number for {flag}, got '{val}'"

private def parseSeveranceArgs (args : List String) : Except String SeveranceOpts :=
  let rec go (opts : SeveranceOpts) : List String → Except String SeveranceOpts
    | [] => .ok opts
    | "--pre-months" :: v :: rest => do go { opts with preMonths := ← parseNatArg "--pre-months" v } rest
    | "--post-months" :: v :: rest => do go { opts with postMonths := ← parseNatArg "--post-months" v } rest
    | "--daily-cents" :: v :: rest => do go { opts with dailyCents := ← parseNatArg "--daily-cents" v } rest
    | [k] =>
      if k == "--pre-months" || k == "--post-months" || k == "--daily-cents" then
        .error s!"Missing value for {k}"
      else
        .error s!"Unknown option: '{k}'"
    | tok :: _ => .error s!"Unknown option or unexpected argument: '{tok}'"
  go {} args

private def parseContractArgs (args : List String) : Except String ContractOpts :=
  let rec go (opts : ContractOpts) : List String → Except String ContractOpts
    | [] => .ok opts
    | "--age" :: v :: rest => do go { opts with age := ← parseNatArg "--age" v } rest
    | "--annual-avg-weekly-minutes" :: v :: rest => do
      go { opts with annualAvgWeeklyMinutes := ← parseNatArg "--annual-avg-weekly-minutes" v } rest
    | "--daily-minutes" :: v :: rest => do go { opts with dailyMinutes := ← parseNatArg "--daily-minutes" v } rest
    | "--rest-minutes" :: v :: rest => do go { opts with restMinutes := ← parseNatArg "--rest-minutes" v } rest
    | "--continuous-minutes" :: v :: rest => do
      go { opts with continuousMinutes := ← parseNatArg "--continuous-minutes" v } rest
    | "--break-minutes" :: v :: rest => do go { opts with breakMinutes := ← parseNatArg "--break-minutes" v } rest
    | "--overtime" :: v :: rest => do go { opts with overtime := ← parseNatArg "--overtime" v } rest
    | "--spectacle" :: rest => go { opts with isSpectacle := true } rest
    | "--written-auth" :: rest => go { opts with hasWrittenAuth := true } rest
    | "--no-risk" :: rest =>
      if opts.risk == .confirmedRisk then .error "Conflicting options: --risk and --no-risk"
      else go { opts with risk := .confirmedNoRisk } rest
    | "--risk" :: rest =>
      if opts.risk == .confirmedNoRisk then .error "Conflicting options: --risk and --no-risk"
      else go { opts with risk := .confirmedRisk } rest
    | "--night" :: rest => go { opts with isNight := true } rest
    | "--collective-exemption" :: rest => go { opts with hasCollectiveExemption := true } rest
    | [k] =>
      if k == "--age" || k == "--annual-avg-weekly-minutes" || k == "--daily-minutes" ||
         k == "--rest-minutes" || k == "--continuous-minutes" || k == "--break-minutes" ||
         k == "--overtime" then
        .error s!"Missing value for {k}"
      else
        .error s!"Unknown option: '{k}'"
    | tok :: _ => .error s!"Unknown option or unexpected argument: '{tok}'"
  go {} args

private def usage : String :=
  "Usage:\n" ++
  "  legalize-et severance [--pre-months N] [--post-months N] [--daily-cents N]\n" ++
  "  legalize-et contract [--age N] [--annual-avg-weekly-minutes N] [--daily-minutes N] [--rest-minutes N] [--continuous-minutes N] [--break-minutes N] [--overtime N] [--spectacle] [--written-auth] [--no-risk | --risk] [--night] [--collective-exemption]\n" ++
  "  legalize-et audit"

def main (args : List String) : IO UInt32 := do
  match args with
  | "severance" :: rest =>
    match parseSeveranceArgs rest with
    | .ok o =>
      let twelfths := severanceDayTwelfths o.preMonths o.postMonths
      let cents := severanceCents o.dailyCents o.preMonths o.postMonths
      IO.println s!"ET Art. 56 + DT 11 (despido improcedente):"
      IO.println s!"  pre-12/02/2012 months:  {o.preMonths}"
      IO.println s!"  post-12/02/2012 months: {o.postMonths}"
      IO.println s!"  daily wage (cents):     {o.dailyCents}"
      IO.println s!"  day-twelfths:           {twelfths} ({twelfths / 12}.{twelfths % 12}/12 days)"
      IO.println s!"  severance (cents):      {cents} ({cents / 100}.{if cents % 100 < 10 then "0" else ""}{cents % 100} EUR)"
      return 0
    | .error e =>
      IO.eprintln e
      IO.eprintln usage
      return 2
  | "contract" :: rest =>
    match parseContractArgs rest with
    | .ok o =>
      let ag : WorkAgreement := {
        workerAge := o.age
        isPublicSpectacle := o.isSpectacle
        hasWrittenLaborAuth := o.hasWrittenAuth
        healthOrTrainingRisk := o.risk
        isNightWork := o.isNight
        overtimeHoursYear := o.overtime
        annualAvgWeeklyMinutes := o.annualAvgWeeklyMinutes
        dailyMinutes := o.dailyMinutes
        hasCollectiveDailyExemption := o.hasCollectiveExemption
        restBetweenShiftsMinutes := o.restMinutes
        continuousShiftMinutes := o.continuousMinutes
        breakMinutes := o.breakMinutes
      }
      let violations := agreementViolations ag
      if violations.isEmpty then
        IO.println "Checked ET Art. 6 and Art. 34 constraints passed."
        return 0
      else
        IO.println s!"Contract violates {violations.length} checked ET rule(s):"
        for v in violations do
          IO.println s!"  - {v}"
        return 1
    | .error e =>
      IO.eprintln e
      IO.eprintln usage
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
