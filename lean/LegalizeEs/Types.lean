namespace LegalizeEs

-- Normative rank in the Spanish legal hierarchy (art. 9.3 CE).
inductive NormRank where
  | constitucion
  | leyOrganica
  | ley
  | realDecretoLey
  | realDecretoLegislativo
  | realDecreto
  | orden
  | resolucion
  | other (raw : String)
  deriving Repr, BEq, DecidableEq

-- Lower numbers sit higher in the hierarchy to allow future rank checks.
def NormRank.hierarchyLevel : NormRank → Nat
  | .constitucion => 1
  | .leyOrganica => 2
  | .ley => 3
  | .realDecretoLey => 3
  | .realDecretoLegislativo => 3
  | .realDecreto => 4
  | .orden => 5
  | .resolucion => 6
  | .other _ => 7

instance : ToString NormRank where
  toString
    | .constitucion => "constitucion"
    | .leyOrganica => "ley_organica"
    | .ley => "ley"
    | .realDecretoLey => "real_decreto_ley"
    | .realDecretoLegislativo => "real_decreto_legislativo"
    | .realDecreto => "real_decreto"
    | .orden => "orden"
    | .resolucion => "resolucion"
    | .other raw => s!"other({raw})"

def NormRank.isStatutory : NormRank → Bool
  | .constitucion | .leyOrganica | .ley | .realDecretoLey | .realDecretoLegislativo => true
  | _ => false

def NormRank.isRegulatory : NormRank → Bool
  | .realDecreto | .orden => true
  | _ => false

-- Lifecycle status matching Legalize YAML frontmatter and inline repeal markers.
inductive Status where
  | inForce
  | repealed
  | expired
  | unknown (raw : String)
  deriving Repr, BEq, DecidableEq

instance : ToString Status where
  toString
    | .inForce => "in_force"
    | .repealed => "repealed"
    | .expired => "expired"
    | .unknown raw => s!"unknown({raw})"

def Status.isActive : Status → Bool
  | .inForce => true
  | _ => false

def Status.isRepealedOrExpired : Status → Bool
  | .repealed => true
  | .expired => true
  | _ => false

-- Structural unit kind found in BOE Markdown headings.
inductive ProvisionKind where
  | articulo
  | disposicionAdicional
  | disposicionTransitoria
  | disposicionDerogatoria
  | disposicionFinal
  deriving Repr, BEq, DecidableEq

-- Legal relation encoded by a cross-reference.
inductive RefKind where
  | cites
  | amends
  | repeals
  | inAccordanceWith
  deriving Repr, BEq, DecidableEq

instance : ToString RefKind where
  toString
    | .cites => "cites"
    | .amends => "amends"
    | .repeals => "repeals"
    | .inAccordanceWith => "in_accordance_with"

-- Directed link from an article (or frontmatter) to a target act and optional provision.
structure CrossReference where
  sourceArticle : String
  targetAct : String
  targetArticle : Option String
  kind : RefKind
  rawText : String
  line : Nat := 0
  deriving Repr, BEq, DecidableEq

-- Unresolved external citation (e.g. "artículo 139 de la Ley 36/2011") resolved via corpus catalog.
structure ExternalCitation where
  sourceArticle : String
  targetRank : NormRank
  targetOfficialNumber : String
  targetArticle : String
  rawText : String
  line : Nat := 0
  deriving Repr, BEq, DecidableEq

-- Single article or disposicion extracted from a Markdown statute.
structure Article where
  id : String
  kind : ProvisionKind
  number : String
  heading : String
  status : Status
  line : Nat
  deriving Repr, BEq, DecidableEq

-- Top-level representation of a BOE normative file.
structure Act where
  identifier : String
  title : String
  scope : String
  rank : NormRank
  status : Status
  publicationDate : String
  lastUpdated : String
  repealDate : Option String := none
  officialNumber : String := ""
  entryIntoForce : String := ""
  sourcePath : String := ""
  articles : List Article
  references : List CrossReference
  externalCitations : List ExternalCitation := []
  deriving Repr, BEq, DecidableEq

end LegalizeEs
