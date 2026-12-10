import LegalizeEs.Types
import LegalizeEs.Corpus
import LegalizeEs.Parser
import LegalizeEs.Checker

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

end LegalizeEs.Examples
