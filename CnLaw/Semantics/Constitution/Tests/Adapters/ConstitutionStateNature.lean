-- @audit-support
import CnLawNormVerify.CheckedSentence
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»

/-! Compare the four 2018 records using the compiled sentence, its own
modality and the typed roles. The independent extraction enters only at
the final comparison. Individual membership and sanctions remain outside it. -/
namespace CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionStateNature
open CnLawNormVerify

open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.TemporalValidity
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLawNormVerify.ArticleAlignment

def nature := stateNatureHistory.ruleAt ⟨.amended2018, by decide⟩
def system := fundamentalSystemHistory.ruleAt ⟨.amended2018, by decide⟩
def party := partyLeadershipHistory.ruleAt ⟨.amended2018, by decide⟩
def ban := prohibitUndermineHistory.ruleAt ⟨.amended2018, by decide⟩

private def natureRoles : Bool :=
  let m := nature.expected
  let (workers, action, regime) := stateNature.leadershipRef.project Day
  let (target, basis) := stateNature.foundationRef.project Day
  m.subject.id == ⟨"cn-prc"⟩ && m.category.id == ⟨"state"⟩ &&
    m.ideology.key == "cn.constitution.socialism" &&
    workers.id == m.workers.id && workers.id.key == "cn.constitution.workerClass" &&
    action.id == m.leading.id && action.id.key == "cn.constitution.art1.workerLeadership" &&
    regime.id == m.regime.id && regime.id.key == "cn.constitution.peoplesDemocraticDictatorship" &&
    target == regime.id && basis.id == m.alliance.id &&
    basis.id.key == "cn.constitution.workerPeasantAlliance" &&
    m.allianceComposition.subject == basis.id &&
    m.allianceComposition.previous.left == basis.id && m.allianceComposition.next.left == basis.id &&
    m.allianceComposition.previous.right.key == "cn.constitution.art1.worker" &&
    m.allianceComposition.next.right.key == "cn.constitution.art1.peasant"

private def systemRoles : Bool :=
  let m := system.expected
  m.owner.id == nature.expected.subject.id && m.owner.id == ⟨"cn-prc"⟩ &&
    m.role.key == "cn.constitution.fundamental" &&
    m.classification.1.key == "cn.constitution.socialistSystem" &&
    m.classification.2 == nature.expected.ideology &&
    m.classification.2.key == "cn.constitution.socialism"

private def partyRoles : Bool :=
  let m := party.expected
  let relation := m.feature dateClock
  let expected : List (ObjectId × ObjectId) := [
    (⟨"role.subject"⟩, ⟨"cn.constitution.socialismWithChineseCharacteristics"⟩),
    (⟨"role.actor"⟩, ⟨"cn-cpc"⟩),
    (⟨"role.action"⟩, ⟨"cn.constitution.art1.partyLeadership"⟩)]
  let supported : CnLaw.LegalModel.ConceptReading → Day → Bool := fun reading day =>
    reading.source == party.reading.source && day == 20180311
  m.party.id == ⟨"cn-cpc"⟩ && relation.matchesRoles expected &&
    relation.history.uniqueAttributeAt supported (⟨"property.feature-kind"⟩)
      20180311 == some ⟨"cn.constitution.art1.essentialFeature"⟩ &&
    partyLeadership.featureDegree Day dateClock expected supported 20180311 ==
      some ⟨"cn.constitution.art1.highestDegree"⟩

/-- Either positive observation suffices. A negative answer needs two
negative observations, leaving every other combination unresolved. -/
private theorem subjectTruth (a b : Option Bool) :
    prohibitUndermine.subjectDisjunction a b =
      (if a == some true || b == some true then some true
       else if a == some false && b == some false then some false else none) := by
  cases a with
  | none => cases b with
    | none => rfl
    | some y => cases y <;> rfl
  | some x => cases b with
    | none => cases x <;> rfl
    | some y => cases x <;> cases y <;> rfl

private def prohibition (s : SentenceProjection) (kind : NKind) : Option Norm := do
  let m := ban.expected
  guard (m.subjectQuantifier == .universal && m.modality == kind &&
    m.action.id.key == "cn.constitution.art1.damage" && systemRoles &&
    prohibitUndermine.organizationCategory == ⟨"category.organization"⟩ &&
    prohibitUndermine.personCategory == ⟨"category.person"⟩ &&
    prohibitUndermine.systemHead.key == "cn.constitution.art1.systemCategory" &&
    (prohibitUndermine.applicableSystemReading prohibitUndermine.systemHead none).isSome)
  let [verb, stop] := s.tree.children | none
  let [operator, clause] := verb.children | none
  let [subject, predicate] := clause.children | none
  let [quantifier, actors] := subject.children | none
  let [org, link, person] := actors.children | none
  let [act, object] := predicate.children | none
  guard (Tree.tokens stop == ["。"] && Tree.tokens quantifier == ["任何"] &&
    Tree.tokens org == ["组织"] && Tree.tokens link == ["或者"] && Tree.tokens person == ["个人"] &&
    Tree.tokens act == ["破坏"] && Tree.tokens object == ["社会主义","制度"])
  return { kind, quote := s.source.quotation, who := String.join (Tree.tokens subject),
           what := String.join (Tree.tokens operator ++ Tree.tokens predicate) }

private def project (name : Lean.Name) (s : SentenceProjection) (kind : NKind) : Option Norm := do
  let [original] := article1.reviewProjection.sentences.filter (·.source == s.source) | none
  guard (s.tree.shape == original.tree.shape && s.key == original.key &&
    name == (``article1.reviewProjection).getPrefix.getPrefix ++ original.legacyDeclarationKey)
  if s.source == ban.reading.source then return ← prohibition s kind
  guard ((s.source == nature.reading.source && natureRoles) ||
    (s.source == system.reading.source && systemRoles) ||
    (s.source == party.reading.source && partyRoles))
  simplePredication s kind

def compareArticle (snapshot : Snapshot) (articles : List CompiledArticle)
    (modalities : List CompiledModality) :=
  (comparePayloads snapshot articles modalities project).filter fun (source, _) =>
    source.provision.article == nature.provision.article

/-- The coverage driver calls the same comparison as the embedded regression.
A missing or duplicate match contributes no evidence, even on identical text. -/
def evidence (source : LawSource.SourceText) (snapshot : Snapshot) : List RecordEvidence := Id.run do
  let results := compareArticle snapshot normverify_compiled_articles normverify_modalities
  return CheckedSentence.evidence source snapshot results

def checkedEvidence {α : Type} (model reviewed : LegalModel α) (snapshot : Snapshot)
    (_same : model = reviewed := by rfl) : List RecordEvidence :=
  evidence model.reading.source snapshot

/-- The generated driver must provide the exact compiled edition model.
Equal quotations on different models cannot establish this equality. -/
def regressions {α : Type} (model reviewed : LegalModel α) (snapshot : Snapshot)
    (_same : model = reviewed := by rfl) : List Bool :=
  CheckedSentence.regressions model snapshot evidence

end CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionStateNature
