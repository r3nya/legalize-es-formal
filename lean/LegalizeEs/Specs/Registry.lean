import LegalizeEs.Specs.BOE_A_2015_11430.Art6_34
import LegalizeEs.Specs.BOE_A_2015_11430.Art56_DT11
import LegalizeEs.Specs.BOE_A_2015_11430.LaborDeontics

namespace LegalizeEs.Specs

open LegalizeEs.SpecAnchor
open LegalizeEs.Specs.BOE_A_2015_11430

def allSpecAnchors : List SpecAnchor :=
  Art6_34.anchors ++ Art56_DT11.anchors ++ LaborDeontics.anchors

-- Enforce that every deontic rule's (sourceAct, sourceArticle) has a registered SpecAnchor.
theorem all_deontic_rule_sources_anchored :
    LaborDeontics.etLaborRules.all (fun r =>
      allSpecAnchors.any (fun a => a.actId == r.sourceAct && a.articleId == r.sourceArticle)) = true := by
  native_decide

end LegalizeEs.Specs
