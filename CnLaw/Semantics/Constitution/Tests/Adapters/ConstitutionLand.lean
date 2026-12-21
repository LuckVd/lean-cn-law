-- @audit-support
import CnLawNormVerify.CheckedSentence
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«010-Land»

/-! 第十条第一款。城市土地归属由树中的主体、关系和证据查询确定。
其余句保留为尚未接入本比较的独立记录。 -/
namespace CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionLand
open CnLawNormVerify
open CnLaw CnLaw.Objects CnLaw.Organization
open CnLaw.Semantics.Constitution.Land
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLawNormVerify.ArticleAlignment

def projection := article10.reviewProjection
def current := urbanLandHistory.ruleAt ⟨.amended2018, by decide⟩
private def articles : List CompiledArticle := normverify_compiled_articles

abbrev OwnershipQuery :=
  FactStatus → (ObjectId → FactStatus) → FactStatus × Option ObjectId

-- The independent record describes ownership. The three-valued evidence
-- policy is a separate check of the executable model, including missing facts.
private def validOwnership (query : OwnershipQuery) : Bool :=
  let m := current.expected
  let holding := urbanLand.urbanHoldingCharacter
  let statuses : List FactStatus := [.established, .negated, .undetermined]
  m.city.key == "cn.constitution.art10.urbanArea" && m.land.key == "cn.constitution.art10.land" &&
  m.state == stateNature.subject.id && holding.subject == m.state &&
  holding.property == (m.holdingRelation, m.holdingMode) &&
  m.holdingRelation.key == "cn.constitution.art10.urbanLandHolding" &&
  m.holdingMode.key == "cn.constitution.art10.stateLandOwnership" &&
  statuses.all fun force => statuses.all fun land => statuses.all fun city =>
    let facts := fun key => if key == m.land then land else if key == m.city then city else .undetermined
    let status := FactStatus.all [force, land, city]
    m.applies force (land.and city) == status &&
    query force facts == (status, if status == .established then some stateNature.subject.id else none)

-- Select by the model's versioned source and discovered declaration. The
-- snapshot supplies no input to the model or the subject/predicate split.
def compareOwnership (base : Snapshot) (bindings : List CompiledRelation)
    (query : OwnershipQuery := urbanLand.ownershipFor) :=
  let results := comparePayloads base articles bindings fun name sentence effect => do
    let [declared] := bindings.filter (·.sentence == name) | none
    guard (declared.declaration == ``urbanLand.normEffect && sentence.source == current.reading.source &&
      name == (``urbanLand.ownershipFor).getPrefix && effect.distribution.isNone &&
      validOwnership query)
    simplePredication sentence effect.kind
  results.filter fun (source, _) => source.provision.article == current.provision.article

def results (snapshot : Snapshot) :=
  compareOwnership snapshot normverify_relational_effects

def evidence (source : LawSource.SourceText) (snapshot : Snapshot) :=
  CheckedSentence.evidence source snapshot (results snapshot)

def checkedEvidence {α : Type} (model reviewed : LegalModel α) (snapshot : Snapshot)
    (_same : model = reviewed := by rfl) :=
  evidence model.reading.source snapshot

def regressions {α : Type} (model reviewed : LegalModel α) (snapshot : Snapshot)
    (_same : model = reviewed := by rfl) :=
  CheckedSentence.regressions model snapshot evidence

end CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionLand
