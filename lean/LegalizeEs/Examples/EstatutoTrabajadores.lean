import LegalizeEs.Types
import LegalizeEs.Corpus
import LegalizeEs.Parser
import LegalizeEs.Checker
import LegalizeEs.Deontic
import LegalizeEs.Specs.BOE_A_2015_11430.Art6_34

namespace LegalizeEs.Examples

-- Minimal Estatuto de los Trabajadores excerpt parsed directly in Lean for kernel-checked tests.
private def miniEstatutoMd : String :=
"---
title: \"Real Decreto Legislativo 2/2015, de 23 de octubre, Estatuto de los Trabajadores\"
identifier: \"BOE-A-2015-11430\"
rank: \"real_decreto_legislativo\"
publication_date: \"2015-10-24\"
last_updated: \"2026-11-26\"
status: \"in_force\"
scope: \"Estatal\"
references_previous: \"DEROGA [210] BOE-A-1995-7730: Ley del Estatuto de los Trabajadores\"
---
###### Artículo 1. Ámbito de aplicación.

Texto vigente.

###### Artículo 48 bis.

Permiso parental, en relación con el artículo 1.

###### Disposición adicional decimosexta. Despido en el sector público.

**(Derogada)**
"

def miniOldEstatuto : Act := {
  identifier := "BOE-A-1995-7730"
  title := "Real Decreto Legislativo 1/1995, Estatuto de los Trabajadores (derogado)"
  scope := "Estatal"
  rank := .realDecretoLegislativo
  status := .repealed
  publicationDate := "1995-03-29"
  lastUpdated := "2017-01-01"
  repealDate := some "2015-11-13"
  articles := []
  references := []
}

-- Synthetic draft decree demonstrating all three referential integrity error detectors.
def draftBrokenReform : Act := {
  identifier := "BOE-A-2026-DRAFT"
  title := "Borrador de reforma con referencias rotas (ejemplo de prueba)"
  scope := "Estatal"
  rank := .ley
  status := .inForce
  publicationDate := "2026-12-10"
  lastUpdated := "2026-12-10"
  articles := [
    { id := "art-1"
      kind := .articulo
      number := "1"
      heading := "Artículo 1. Modificaciones."
      status := .inForce
      line := 1 }
  ]
  references := [
    { sourceArticle := "art-1"
      targetAct := "BOE-A-2015-11430"
      targetArticle := some "art-999"
      kind := .amends
      rawText := "artículo 999 del Estatuto de los Trabajadores" },
    { sourceArticle := "art-1"
      targetAct := "BOE-A-2015-11430"
      targetArticle := some "da-16"
      kind := .cites
      rawText := "disposición adicional decimosexta del Estatuto de los Trabajadores" },
    { sourceArticle := "art-1"
      targetAct := "BOE-A-1995-7730"
      targetArticle := none
      kind := .inAccordanceWith
      rawText := "Real Decreto Legislativo 1/1995 (derogado)" }
  ]
}

theorem miniEstatuto_parses_cleanly :
    (match Parser.parseMarkdown "BOE-A-2015-11430" miniEstatutoMd with
    | .ok act =>
      act.status == .inForce &&
      act.hasArticle "art-48-bis" &&
      (act.findArticle "da-16").map (·.status) == some .repealed &&
      checkCorpusErrors [act, miniOldEstatuto] == []
    | .error _ => false) = true := by
  native_decide

theorem draftBrokenReform_has_three_errors :
    (match Parser.parseMarkdown "BOE-A-2015-11430" miniEstatutoMd with
    | .ok act => (checkAct [act, miniOldEstatuto] draftBrokenReform).length == 3
    | .error _ => false) = true := by
  native_decide

theorem ordinals_up_to_99 :
    Parser.ordinalToId "cuadragésima séptima" == some "47" &&
    Parser.ordinalToId "quincuagésima" == some "50" &&
    Parser.ordinalToId "vigesimoctava" == some "28" &&
    Parser.ordinalToId "gozarán" == none := by
  native_decide

-- Regression for P2 #4: spaced décima primera..décima novena must not collapse to 10.
theorem spaced_decima_ordinals :
    Parser.ordinalToId "décima" == some "10" &&
    Parser.ordinalToId "décima primera" == some "11" &&
    Parser.ordinalToId "décima segunda" == some "12" &&
    Parser.ordinalToId "décima novena" == some "19" := by
  native_decide

-- Regression for P1 #1: external EU Treaty citations (even near "de la presente ley") must not check as internal.
private def boe20201566ExcerptMd : String :=
"---
title: \"Ley 19/2019, de 30 de diciembre\"
identifier: \"BOE-A-2020-1566\"
rank: \"ley\"
publication_date: \"2020-02-04\"
last_updated: \"2020-02-04\"
status: \"in_force\"
scope: \"Autonómico\"
---
###### Disposición adicional décima primera. Derechos.

Texto.

###### Disposición adicional décima segunda. Policía.

Texto.

###### Disposición adicional vigésima novena. Normas.

En atención al artículo 349 del Tratado de Funcionamiento de la Unión Europea, a partir de la entrada en vigor de la presente ley.
Con observancia de lo dispuesto en el artículo 106, apartado 2, del Tratado de Funcionamiento de la Unión Europea.
"

theorem external_treaty_ref_not_internal :
    (match Parser.parseMarkdown "BOE-A-2020-1566" boe20201566ExcerptMd with
    | .ok act =>
      act.hasArticle "da-11" &&
      act.hasArticle "da-12" &&
      act.references.isEmpty &&
      checkCorpusErrors [act] == []
    | .error _ => false) = true := by
  native_decide

-- Regression for P1 #2: single target article in references_previous is extracted and checked.
theorem frontmatter_target_article_checked :
    let targetMd :=
"---
identifier: \"BOE-A-2020-1\"
rank: \"ley\"
status: \"in_force\"
publication_date: \"2020-01-01\"
last_updated: \"2020-01-01\"
---
###### Artículo 1. Único.

Texto.
"
    let reformMd :=
"---
identifier: \"BOE-A-2021-2\"
rank: \"ley\"
status: \"in_force\"
publication_date: \"2021-01-01\"
last_updated: \"2021-01-01\"
references_previous: \"MODIFICA [270] BOE-A-2020-1: el artículo 99 de la Ley 1/2020\"
---
###### Artículo 1. Modificación.

Texto.
"
    (match Parser.parseMarkdown "BOE-A-2020-1" targetMd,
           Parser.parseMarkdown "BOE-A-2021-2" reformMd with
    | .ok target, .ok reform =>
      (reform.references.map (·.targetArticle)) == [some "art-99"] &&
      (checkCorpusErrors [target, reform]).any (fun e => e.code == "missing_article")
    | _, _ => false) = true := by
  native_decide

-- Regression for P2 #5: duplicate identifier flags both paths and checks both acts regardless of order.
theorem duplicate_act_id_order_independent :
    let actA : Act := {
      identifier := "BOE-A-2020-DUP", title := "", scope := "", rank := .ley,
      status := .inForce, publicationDate := "2020-01-01", lastUpdated := "2020-01-01",
      sourcePath := "a.md",
      articles := [{ id := "art-1", kind := .articulo, number := "1", heading := "Art 1", status := .inForce, line := 1 }],
      references := [{ sourceArticle := "art-1", targetAct := "BOE-A-2020-DUP", targetArticle := some "art-404", kind := .cites, rawText := "art. 404" }]
    }
    let actB : Act := {
      identifier := "BOE-A-2020-DUP", title := "", scope := "", rank := .ley,
      status := .inForce, publicationDate := "2020-01-01", lastUpdated := "2020-01-01",
      sourcePath := "b.md",
      articles := [{ id := "art-1", kind := .articulo, number := "1", heading := "Art 1", status := .inForce, line := 1 }],
      references := []
    }
    let errsAB := (checkIndexedCorpus (IndexedCorpus.ofActs [actA, actB])).filter LegalError.isError
    let errsBA := (checkIndexedCorpus (IndexedCorpus.ofActs [actB, actA])).filter LegalError.isError
    errsAB.any (·.code == "duplicate_act_id") &&
    errsBA.any (·.code == "duplicate_act_id") &&
    errsAB.any (·.code == "missing_article") &&
    errsBA.any (·.code == "missing_article") := by
  native_decide

-- Regression for BOE-A-1995-7730: repealed range "Artículos 93 a 97" must not duplicate Art. 94..97.
private def boe1995ExcerptMd : String :=
"---
identifier: \"BOE-A-1995-7730\"
rank: \"real_decreto_legislativo\"
status: \"repealed\"
publication_date: \"1995-03-29\"
last_updated: \"2017-01-01\"
repeal_date: \"2015-11-13\"
---
###### Artículos 93.

**(Derogado)**

###### Artículos 93 a 97.

**(Derogados)**

###### Artículo 94. Infracciones leves.

###### (Derogado)

###### Artículo 95. Infracciones graves.

###### (Derogado)
"

theorem overlapping_repealed_range_no_false_dup :
    (match Parser.parseMarkdown "BOE-A-1995-7730" boe1995ExcerptMd with
    | .ok act =>
      checkDuplicateArticles act == [] &&
      act.hasArticle "art-93" &&
      act.hasArticle "art-96" &&
      act.hasArticle "art-97" &&
      act.articles.all (·.status == .repealed)
    | .error _ => false) = true := by
  native_decide

private def amendingQuoteMd : String :=
"---
title: \"Ley de reforma\"
identifier: \"BOE-A-2021-TEST\"
rank: \"ley\"
publication_date: \"2021-02-23\"
last_updated: \"2021-02-23\"
status: \"in_force\"
scope: \"Autonómico\"
---
###### Artículo 1. Modificación de la Ley 10/2017.

Uno. Se da nueva redacción al artículo 41, que queda redactado en los siguientes términos:

###### «Artículo 41. Deducción.

De acuerdo con el artículo 22.
»
"

theorem guillemet_amending_ignored :
    (match Parser.parseMarkdown "BOE-A-2021-TEST" amendingQuoteMd with
    | .ok act => act.articles.length == 1 && act.references.isEmpty
    | .error _ => false) = true := by
  native_decide

theorem temporal_amends_check :
    let target : Act := {
      identifier := "BOE-A-1990-18911", title := "", scope := "", rank := .ley,
      status := .repealed, publicationDate := "1990-08-04", lastUpdated := "2023-08-08",
      repealDate := some "2023-08-08", articles := [], references := []
    }
    let reform2021 : Act := {
      identifier := "BOE-A-2021-2766", title := "", scope := "", rank := .ley,
      status := .inForce, publicationDate := "2021-02-23", lastUpdated := "2021-02-23",
      articles := [],
      references := [{
        sourceArticle := "frontmatter", targetAct := "BOE-A-1990-18911",
        targetArticle := none, kind := .amends, rawText := "MODIFICA"
      }]
    }
    let reform2024 : Act := { reform2021 with identifier := "BOE-A-2024-NEW", publicationDate := "2024-01-10" }
    checkCorpusErrors [target, reform2021] == [] &&
    (checkCorpusErrors [target, reform2024]).length == 1 := by
  native_decide

theorem hierarchy_violation_detected :
    let ley : Act := {
      identifier := "BOE-A-2020-1", title := "", scope := "", rank := .ley,
      status := .inForce, publicationDate := "2020-01-01", lastUpdated := "2020-01-01",
      articles := [], references := []
    }
    let badOrden : Act := {
      identifier := "BOE-A-2025-2", title := "", scope := "", rank := .orden,
      status := .inForce, publicationDate := "2025-01-01", lastUpdated := "2025-01-01",
      articles := [],
      references := [{
        sourceArticle := "frontmatter", targetAct := "BOE-A-2020-1",
        targetArticle := none, kind := .repeals, rawText := "DEROGA"
      }]
    }
    (match checkAct [ley, badOrden] badOrden with
    | [.hierarchyViolation _ _ .orden .ley] => true
    | _ => false) = true := by
  native_decide

-- Check equivalence between the reference list-based checker and the HashMap-indexed checker.
theorem list_and_indexed_checkers_equivalent :
    let fixture := [miniOldEstatuto, draftBrokenReform, draftBrokenReform]
    checkCorpus fixture == checkIndexedCorpus (IndexedCorpus.ofActs fixture) := by
  native_decide

-- Regression for Stage 1 cross-law catalog resolution: "artículo 139 de la Ley 36/2011".
theorem cross_law_catalog_resolution_checked :
    let callerMd :=
"---
identifier: \"BOE-A-2015-11430\"
rank: \"real_decreto_legislativo\"
status: \"in_force\"
official_number: \"2/2015\"
publication_date: \"2015-10-24\"
last_updated: \"2026-11-26\"
---
###### Artículo 34. Jornada.

El procedimiento establecido en el artículo 139 de la Ley 36/2011, de 10 de octubre.
"
    let lrjsOkMd :=
"---
identifier: \"BOE-A-2011-15936\"
rank: \"ley\"
status: \"in_force\"
official_number: \"36/2011\"
publication_date: \"2011-10-11\"
last_updated: \"2025-01-01\"
---
###### Artículo 139. Procedimiento.

Texto.
"
    let lrjsMissingMd :=
"---
identifier: \"BOE-A-2011-15936\"
rank: \"ley\"
status: \"in_force\"
official_number: \"36/2011\"
publication_date: \"2011-10-11\"
last_updated: \"2025-01-01\"
---
###### Artículo 1. Objeto.

Texto.
"
    (match Parser.parseMarkdown "BOE-A-2015-11430" callerMd,
           Parser.parseMarkdown "BOE-A-2011-15936" lrjsOkMd,
           Parser.parseMarkdown "BOE-A-2011-15936" lrjsMissingMd with
    | .ok caller, .ok okTarget, .ok missingTarget =>
      let okErrs := (checkIndexedCorpusFull (IndexedCorpus.ofActs [caller, okTarget])).filter LegalError.isError
      let badErrs := (checkIndexedCorpusFull (IndexedCorpus.ofActs [caller, missingTarget])).filter LegalError.isError
      okErrs.isEmpty && badErrs.any (·.code == "missing_article")
    | _, _, _ => false) = true := by
  native_decide

-- Regression for Deontic explainability: obligatory + permitted always cites the obligatory rule ID.
theorem deontic_obligatory_winner_order_independent :
    let permRule : Deontic.DeonticRule Unit Unit := {
      id := "R-PERM", sourceAct := "A", sourceArticle := "art-1", rank := .ley,
      scope := .stateExclusive, effectiveDate := "2020-01-01", specificity := 10,
      applies := fun _ => true, action := (), modality := .permitted
    }
    let obligRule : Deontic.DeonticRule Unit Unit := {
      id := "R-OBLIG", sourceAct := "A", sourceArticle := "art-2", rank := .ley,
      scope := .stateExclusive, effectiveDate := "2020-01-01", specificity := 10,
      applies := fun _ => true, action := (), modality := .obligatory
    }
    Deontic.resolveDeontic [permRule, obligRule] () () == .decided .obligatory "R-OBLIG" &&
    Deontic.resolveDeontic [obligRule, permRule] () () == .decided .obligatory "R-OBLIG" := by
  native_decide

-- Regression for Art. 34.1 annual averaging: 44h single week with 2400 min annual average passes; 2401 min fails.
theorem week44_within_annual_avg_passes :
    let ag := Specs.BOE_A_2015_11430.Art6_34.week44WithinAnnualAvgContract.agreement
    let over := { ag with annualAvgWeeklyMinutes := 2401 }
    Specs.BOE_A_2015_11430.Art6_34.isLawfulAgreement ag &&
    (Specs.BOE_A_2015_11430.Art6_34.agreementViolations ag).isEmpty &&
    !Specs.BOE_A_2015_11430.Art6_34.isLawfulAgreement over &&
    (Specs.BOE_A_2015_11430.Art6_34.agreementViolations over).length == 1 := by
  native_decide

-- Regression for Art. 6.4 risk assessment: under-16 spectacle requires explicit .confirmedNoRisk.
theorem under16_spectacle_requires_explicit_no_risk :
    let base : Specs.BOE_A_2015_11430.Art6_34.WorkAgreement := {
      workerAge := 14, isPublicSpectacle := true, hasWrittenLaborAuth := true,
      healthOrTrainingRisk := .unknown, isNightWork := false, overtimeHoursYear := 0,
      annualAvgWeeklyMinutes := 1800, dailyMinutes := 420, hasCollectiveDailyExemption := false,
      restBetweenShiftsMinutes := 720, continuousShiftMinutes := 240, breakMinutes := 30
    }
    let withRisk := { base with healthOrTrainingRisk := .confirmedRisk }
    let confirmedSafe := { base with healthOrTrainingRisk := .confirmedNoRisk }
    !Specs.BOE_A_2015_11430.Art6_34.isLawfulAgreement base &&
    !Specs.BOE_A_2015_11430.Art6_34.isLawfulAgreement withRisk &&
    Specs.BOE_A_2015_11430.Art6_34.isLawfulAgreement confirmedSafe &&
    !(Specs.BOE_A_2015_11430.Art6_34.agreementViolations base).isEmpty &&
    (Specs.BOE_A_2015_11430.Art6_34.agreementViolations confirmedSafe).isEmpty := by
  native_decide

end LegalizeEs.Examples
