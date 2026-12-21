-- @audit-support
import CnLawNormVerify.CheckedAspect
import CnLawNormVerify.ArticleAlignment
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»

/-! Article 3. Check the typed edges against their lexical roles before
rendering fields. This module has no dependency on the national Norm data. -/
namespace CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionOrganization

open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.Organization CnLaw.LegalModel
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLawNormVerify.ArticleAlignment

private def id3 (key : String) : ObjectId := ⟨"cn.constitution.art3." ++ key⟩

-- Independent expected identities. Reading the actual nodes here would let a changed ID pass.
private def npcOrgId : ObjectId := ⟨"cn-npc"⟩
private def localCongressType : OrgType := ⟨"prc.local_people_congress"⟩
private def stateAdministrativeType : OrgType := ⟨"prc.state_administrative_organ"⟩
private def supervisionType : OrgType := ⟨"prc.supervision_organ"⟩
private def peopleCourtType : OrgType := ⟨"prc.people_court"⟩
private def peopleProcuratorateType : OrgType := ⟨"prc.people_procuratorate"⟩


/-- A list of actors and a list of predicates checked separately would miss
a swapped endpoint or a missing edge for just one actor. -/
def covers [DecidableEq α] (edges : List (ObjectRelation Bool (α ⊕ ObjectId) ObjectId))
    (actors : List α) (roles : List (ObjectId × ObjectId)) : Bool :=
  !actors.isEmpty && !roles.isEmpty &&
  (edges.map fun edge => (edge.participants true, edge.participants false, edge.property)) ==
    actors.flatMap fun actor => roles.map fun (target, role) => (.inl actor, .inr target, role)

private def representatives : Bool :=
  representativeOrigin.representativeLocalLevels == powerOrgans.localLevels &&
  representativeOrigin.representativeLevelQuantifier == .universal &&
  covers representativeOrigin.representativeRelations powerOrgans.organs
    [(id3 "democraticElection", id3 "formedByDemocraticElection"),
     (popularSovereignty.holder, id3 "accountableToPeople"),
     (popularSovereignty.holder, id3 "supervisedByPeople")]

private def accountable (sentence : SentenceProjection) (subject : Tree) : Bool := Id.run do
  let [(edition, _)] := CnLaw.Semantics.Constitution.editionFamily.registered.filter
    (·.2.reference.key == sentence.source.provision.edition) | return false
  let some model := stateOrganAccountability.modelAt edition | return false
  let actors := if edition == .amended2018 then
      [stateAdministrativeType, supervisionType, peopleCourtType, peopleProcuratorateType]
    else [stateAdministrativeType, peopleCourtType, peopleProcuratorateType]
  let congress := id3 "peopleCongress"
  return model.reading.source == sentence.source &&
    (subject.tokens.contains "监察机关" == (edition == .amended2018)) &&
    covers model.expected actors
      [(congress, id3 "formedByCongress"), (congress, id3 "accountableToCongress"),
       (congress, id3 "supervisedByCongress")]

/- Leadership constrains the exercise of local initiative and enthusiasm.
The division itself is governed by a principle, not an individual permission. -/
open centralLocalDivision in
private def divisionRoles : Bool :=
  allocationRule.participants true == .inl (id3 "divisionOfFunctionsAndPowers") &&
  allocationRule.participants false == .inr (id3 "centralLocalDivisionPrinciple") &&
  allocationRule.property == id3 "governedByPrinciple" &&
  centralLocalOrgans == id3 "centralAndLocalStateOrgans" &&
  competence == id3 "institutionalCompetence" && organsInDivision == democraticCentralism.organs &&
  leadership.subject == centralTier && centralTier == id3 "centralTier" &&
  localQualities.subject == localTier && localTier == powerOrgans.localLevel &&
  leadership.subject != localQualities.subject &&
  leadershipScope.subject == localExercise && localExercise == id3 "givePlayToLocalInitiative" &&
  leadershipScope.property == leadership.property && leadership.property == id3 "centralUnifiedLeadership" &&
  exerciseExtent.subject == localExercise && exerciseExtent.property == id3 "fullExercise" &&
  localQualities.previous == id3 "localInitiative" && localQualities.next == id3 "localEnthusiasm"

inductive Fields where
  | syntax
  | extraction

/-- Keep the syntactic split available for diagnosis. The independent
extractor omits the distributive marker in §2 only. In §4 it puts the
competence division in the action and omits the topic comma. Neither
convention permits dropping the corresponding relation from the model. -/
def project (fields : Fields) (name : Lean.Name) (sentence : SentenceProjection)
    (effect : RelationalNormEffect) : Option Norm := do
  let source := sentence.source
  let [original] := article3.reviewProjection.sentences.filter (·.source == source) | none
  guard (name == (``article3.reviewProjection).getPrefix.getPrefix ++ original.legacyDeclarationKey)
  guard (sentence.key == original.key && sentence.tree.tokens == original.tree.tokens)
  let kind := effect.kind
  let quote := source.quotation
  if name == `CnLaw.Semantics.Constitution.GeneralPrinciple.centralLocalDivision then
    guard (effect.distribution.isNone && divisionRoles)
    let [topic, comma, predicate, stop] := sentence.tree.children | none
    guard (Tree.tokens comma == ["，"] && Tree.tokens stop == ["。"])
    let [modifier, division] := topic.children | none
    let [power, particle] := modifier.children | none
    let [organs, competence] := power.children | none
    let what := String.join (Tree.tokens predicate)
    match fields with
    | .syntax => return { kind, quote, who := String.join (Tree.tokens topic), what }
    | .extraction =>
      return { kind, quote, who := String.join (Tree.tokens organs),
               what := String.join (Tree.tokens competence ++ Tree.tokens particle ++ Tree.tokens division) ++ what }
  guard (effect.distribution == some .universal)
  let [subject, predicate, stop] := sentence.tree.children | none
  let [allMarker, formation, comma, responsible, comma', supervised] := predicate.children | none
  guard (Tree.tokens stop == ["。"] && Tree.tokens allMarker == ["都"] &&
    Tree.tokens comma == ["，"] && Tree.tokens comma' == ["，"])
  let who := String.join (Tree.tokens subject)
  if name == `CnLaw.Semantics.Constitution.GeneralPrinciple.representativeOrigin then
    guard representatives
    if let .extraction := fields then
      return { kind, quote, who,
               what := String.join ([formation, comma, responsible, comma', supervised].flatMap Tree.tokens) }
  else
    guard (name == `CnLaw.Semantics.Constitution.GeneralPrinciple.stateOrganAccountability &&
      accountable sentence subject)
  return { kind, quote, who, what := String.join (Tree.tokens predicate) }

/-- The first paragraph's simple shape also has an actual typed relation.
Check both endpoints and its predicate before comparing the surface fields. -/
def projectPrinciple (name : Lean.Name) (row : SentenceProjection) (effect : SimpleNormEffect) : Option Norm := do
  let [original] := article3.reviewProjection.sentences.filter (·.source == row.source) | none
  guard (name == `CnLaw.Semantics.Constitution.GeneralPrinciple.democraticCentralism &&
    row.source.provision.paragraph == "1" && row.key == original.key &&
    row.tree.tokens == original.tree.tokens && democraticCentralism.subject.id == stateNature.subject.id &&
    democraticCentralism.principleHead == democraticCentralism.principle)
  let link := democraticCentralism.principleRelation
  guard (link.participants true == .inl (id3 "stateOrgans") &&
    link.participants false == .inr (⟨"cn.constitution.democraticCentralism"⟩ : ObjectId) &&
    link.property == id3 "implementDemocraticCentralism")
  simplePredication row effect.kind

/-- The independent S001 extraction is for the 2018 edition only. Historical
model projections are available via project, without a historical verdict.
Resolve both effect types together so conflicting declarations cannot pass. -/
def compareArticle (snapshot : NormSemanticsPilot.Snapshot) (articles : List CompiledArticle)
    (simple : List CompiledEffect) (relations : List CompiledRelation)
    (fields : Fields := .extraction) : List (LawSource.SourceText × Result) :=
  let bindings : List (CompiledPayload (SimpleNormEffect ⊕ RelationalNormEffect)) :=
    (simple.map fun r => ⟨r.declaration, .inl r.effect⟩) ++
    (relations.map fun r => ⟨r.declaration, .inr r.effect⟩)
  let rows := comparePayloads snapshot articles bindings fun name row effect => do
    guard (snapshot.edition == "2018-03-11" && snapshot.law == "cn_01_001")
    match effect with
    | .inl e => projectPrinciple name row e
    | .inr e => project fields name row e
  rows.filter fun (source, _) => source.provision.article == .ordinary 3

open CnLawNormVerify CnLawNormVerify.CheckedAspect
export CnLawNormVerify.CheckedAspect (describe)

/-- The enumeration checks preserve their separate coverage contributions.
A field match alone cannot supply evidence for a missing or conflicting relation. -/
private def agrees (source : LawSource.SourceText) (snapshot : NormSemanticsPilot.Snapshot) : Bool :=
  let rows := compareArticle snapshot normverify_compiled_articles normverify_simple_effects
    normverify_relational_effects
  (rows.filter (·.1 == source)).map Prod.snd == [.agrees]

def checkedEvidence {α β : Type} [DecidableEq β] (model : LegalModel α)
    (aspect : Aspect model β) (snapshot : NormSemanticsPilot.Snapshot) : List CnLawNormVerify.RecordEvidence :=
  if agrees model.reading.source snapshot then CnLawNormVerify.CheckedAspect.checkedEvidence model aspect snapshot else []

def regressions {α β : Type} [DecidableEq β] (model : LegalModel α)
    (aspect : Aspect model β) (snapshot : NormSemanticsPilot.Snapshot) : List Bool :=
  agrees model.reading.source snapshot :: CnLawNormVerify.CheckedAspect.regressions model aspect snapshot

private def first := democraticCentralismHistory.ruleAt ⟨.amended2018, by decide⟩
private def second := representativeOriginHistory.ruleAt ⟨.amended2018, by decide⟩
private def fourth := centralLocalDivisionHistory.ruleAt ⟨.amended2018, by decide⟩

/-- Specialize the retained reader without rebuilding its source or its edges. -/
@[legal_model] def accountability := stateOrganAccountability.modelInEdition ⟨.amended2018, by decide⟩

def centralism : Aspect first ObjectId where
  select fields :=
    let link := democraticCentralism.principleRelation
    if democraticCentralism.normEffect.kind == .purpose &&
        fields.subject.id == stateNature.subject.id && democraticCentralism.principleHead == fields.principle &&
        link.participants true == .inl fields.organs &&
        link.participants false == .inr fields.principle &&
        link.property == fields.implementation && fields.implementation == id3 "implementDemocraticCentralism" &&
        fields.organs == id3 "stateOrgans" then [fields.principle] else []
  mapping :=
    { entries := [(String.join (democraticCentralism.components.dropLast.map (·.text)),
        [⟨"cn.constitution.democraticCentralism"⟩])]
      termsPresent := by simp; decide }
  compare mapping :=
    { relation := .purpose,actor := "中华人民共和国的国家机构",prerequisites := []
      decode := fun text => mapping.decode ("中华人民共和国的国家机构" ++ text) }

def actors : Aspect second ObjectRef where
  select fields :=
    if representatives && fields.quantifier == .universal &&
        representativeOrigin.normEffect.kind == .procedure then
      [representativeOrigin.npcOrgans, fields.localCongress]
    else []
  mapping :=
    { entries := [("全国人民代表大会", [.object npcOrgId]),
        ("地方各级人民代表大会", [.category ObjectRef.legacyOrganizationSystem ⟨localCongressType.key⟩])] }
  compare mapping :=
    { relation := .procedure,focus := .subject "由民主选举产生，对人民负责，受人民监督",prerequisites := []
      decode := decodeCoveredClauses "和" mapping.decode }

def modes : Aspect second ObjectId where
  select fields :=
    if representatives && fields.election == id3 "democraticElection" &&
        fields.people == popularSovereignty.holder && representativeOrigin.normEffect.kind == .procedure then
      [representativeOrigin.elected, fields.accountability, fields.supervision]
    else []
  mapping :=
    { entries := [(String.join (representativeOrigin.components.dropLast.map (·.text)),
        [id3 "formedByDemocraticElection", id3 "accountableToPeople", id3 "supervisedByPeople"])] }
  compare mapping :=
    { relation := .procedure,actor := "全国人民代表大会和地方各级人民代表大会",prerequisites := [],auditModelOmissions := true
      decode := fun text => mapping.decode ("全国人民代表大会和地方各级人民代表大会都" ++ text) }

private def currentEdges (edges : List (ObjectRelation Bool (OrgType ⊕ ObjectId) ObjectId)) : Bool :=
  let congress := id3 "peopleCongress"
  covers edges [stateAdministrativeType, supervisionType, peopleCourtType, peopleProcuratorateType]
    [(congress, id3 "formedByCongress"), (congress, id3 "accountableToCongress"),
     (congress, id3 "supervisedByCongress")]

set_option maxRecDepth 2048 in
def classes : Aspect accountability OrgType where
  select edges := if currentEdges edges then
    (edges.filterMap (fun rel => (rel.participants true).getLeft?)).eraseDups else []
  mapping :=
    { entries := [("国家行政机关", [stateAdministrativeType]), ("监察机关", [supervisionType]),
        ("审判机关", [peopleCourtType]), ("检察机关", [peopleProcuratorateType])] }
  compare mapping :=
    { relation := .procedure,focus := .subject "都由人民代表大会产生，对它负责，受它监督"
      prerequisites := [],decode := decodeCoveredClauses "、" mapping.decode,auditModelOmissions := true }

set_option maxRecDepth 2048 in
def duties : Aspect accountability ObjectId where
  select edges := if currentEdges edges then (edges.map (·.property)).eraseDups else []
  mapping :=
    { entries := [("都由人民代表大会产生，对它负责，受它监督",
        [id3 "formedByCongress", id3 "accountableToCongress", id3 "supervisedByCongress"])]
      complete := List.Perm.refl _ }
  compare mapping :=
    { relation := .procedure,actor := "国家行政机关、监察机关、审判机关、检察机关",prerequisites := []
      decode := mapping.decode,auditModelOmissions := true }

def division : Aspect fourth ObjectId where
  select fields :=
    let rule := centralLocalDivision.allocationRule
    let leadership := centralLocalDivision.leadership
    let localPair := centralLocalDivision.localQualities
    let scope := centralLocalDivision.leadershipScope
    if divisionRoles && centralLocalDivision.normEffect.kind == .purpose &&
        rule.participants true == .inl fields.division &&
        rule.participants false == .inr fields.divisionPrinciple &&
        rule.property == centralLocalDivision.compliance &&
        leadership.subject == centralLocalDivision.centralTier &&
        leadership.property == fields.centralLeadership &&
        scope.subject == fields.localExercise && scope.property == leadership.property &&
        localPair.subject == centralLocalDivision.localTier &&
        localPair.previous == fields.localInitiative && localPair.next == fields.localEnthusiasm then
      [leadership.property, localPair.previous, localPair.next]
    else []
  mapping :=
    { entries := [(String.join (centralLocalDivision.components.dropLast.map (·.text)),
        [id3 "centralUnifiedLeadership", id3 "localInitiative", id3 "localEnthusiasm"])]
      termsPresent := by simp; decide }
  compare mapping :=
    { relation := .purpose,actor := "中央和地方的国家机构",prerequisites := []
      decode := fun text => do
        let clause ← text.dropPrefix? "职权的划分"
        mapping.decode ("中央和地方的国家机构职权的划分，" ++ clause.toString) }

end CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionOrganization
