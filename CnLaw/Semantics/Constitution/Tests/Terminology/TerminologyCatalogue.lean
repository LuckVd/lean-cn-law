-- @audit-tag terminology
import CnLaw.Kernel.Interpretation.ParentTransport
import CnLaw.Semantics.Constitution.GeneralPrinciples.StateOrgans

/-! AI: Source-node discovery and occurrence-bound interpretation models. -/
namespace CnLaw.TerminologyCatalogueChecks
open CnLaw.Syntax
open CnLaw.LegalModel

private def source : ConceptReading :=
  { source := ⟨⟨.registered "fixture", "review", .ordinary 1, "1"⟩, "甲"⟩
    methods := [.literal], conclusion := "解释", scopeNote := "测试适用地" }

private def shared : Terminology.TermId := ⟨`fixtureTerm⟩
private def other : Terminology.TermId := ⟨`otherTerm⟩

private def accepted : Terminology.Candidate Nat := ⟨shared, `accepted, fun _ => 1⟩
private def omitted : Terminology.Candidate Nat := ⟨shared, `omitted, fun _ => 2⟩
private def localModel : Terminology.Candidate Nat := ⟨shared, `localModel, fun _ => 3⟩
private def otherModel : Terminology.Candidate Nat := ⟨other, `otherModel, fun _ => 4⟩

example : (Terminology.select shared source [accepted, localModel]).map (·.map (·.1)) =
    some [`accepted, `localModel] := by decide

example : (Terminology.select shared source [accepted, accepted]).isNone = true := by decide
example : (Terminology.select shared source [accepted, otherModel]).isNone = true := by decide

example : Terminology.querySelectedAt shared source [accepted, localModel]
    (fun _ (_ : Nat) => true) (fun _ _ _ => true) (fun n _ => if n == 1 then some true else none) 0 =
    some [(`accepted, some true), (`localModel, none)] := by decide

example : Terminology.querySelectedAt shared source [omitted]
    (fun _ (_ : Nat) => false) (fun _ _ _ => true) (fun n _ => some n) 0 = none := by decide

-- AI: Discover two distinct answers at the same facts and instant, without a separate model.
private def fixtureQuery : Terminology.QueryContext Nat Nat Nat Bool :=
  ⟨source, (fun _ _ facts => facts > 0), (fun candidate _ atTime _ => candidate.key != `localModel || atTime >= 20180311), fun threshold _ facts => some (decide (threshold ≤ facts))⟩

example : fixtureQuery.candidateApplies localModel source 20040314 2 = false := by decide

private def differingCase := fixtureQuery.distinguish accepted localModel 20180311 2 (by
  refine ⟨rfl, by decide, rfl, ?_⟩
  change true ≠ false
  decide)

private def differingFromOmitted := fixtureQuery.distinguish omitted localModel 20180311 2 (by
  refine ⟨rfl, by decide, rfl, ?_⟩
  change true ≠ false
  decide)

example : (Terminology.Offer.withDifferences "新模型" "门槛从一或二变为三"
    differingCase [differingFromOmitted]).comparedWith = [`accepted, `omitted] := rfl

private def phenomenon : ClauseTree Unit :=
  register_term_models shared models
    [Terminology.Offer.withDifferences "新模型" "门槛从一或二变为三"
      differingCase [differingFromOmitted]] =>
    .word { text := "甲", category := "term", explanation := "测试原文", value := () }

#guard ((phenomenon.termEntries source.source 0).2.flatMap
  (fun entry => entry.models.flatMap (fun offer => offer.evidence.map (·.baseline)))) ==
  [`accepted, `omitted]

#guard ((Terminology.lookup terminology_index "工农联盟").map fun (term, options) =>
  (term.tokenCount, options.length)) == [(3, 1)]

#guard ((Terminology.lookup terminology_index "社会主义").map fun (term, options) =>
  (term.tokenCount, options.length)) == [(1, 3)]

-- AI: The first-para reference is the sole unmarked reading at this node.
open CnLaw.Semantics.Constitution.GeneralPrinciple CnLaw.Semantics.Constitution.StateInstitutions in
#guard (fundamentalSystem.socialismInterpretations.selected? none).any
  (fun choice => choice.key == `article1SocialismFromFirst)

open CnLaw.Semantics.Constitution.GeneralPrinciple CnLaw.Semantics.Constitution.StateInstitutions in
#guard (fundamentalSystem.socialismInterpretations.selected? (some `article1SocialismGeneral)).any
  (fun choice => choice.key == `article1SocialismGeneral)

#guard ((NodeCompetition.Alternatives.named ("甲", 1) ("乙", 2)).selected? none).isNone

open CnLaw.Semantics.Constitution.GeneralPrinciple CnLaw.Semantics.Constitution.StateInstitutions in
#guard fundamentalSystem.socialismInterpretationsCompetition.problems.isEmpty
open CnLaw.Semantics.Constitution.GeneralPrinciple CnLaw.Semantics.Constitution.StateInstitutions in
#guard
  let sources := fundamentalSystem.socialismInterpretationsCompetition.sources
  sources.size == 3 && sources.all (·.fragment.isSome)


open CnLaw.Semantics.Constitution.GeneralPrinciple CnLaw.Semantics.Constitution.StateInstitutions in
#guard ((article1 .enacted1982).any fun row =>
  row.tree.tree.subtrees.any fun node =>
    String.join (Tree.tokens node) == "社会主义" &&
    (node.value.cat.review.bind (·.model)) == some fundamentalSystem.socialismInterpretationsCompetition.node &&
    (node.value.cat.review.map (·.description)) == some "本句对「社会主义」的竞争解释。")

open CnLaw.Semantics.Constitution.GeneralPrinciple CnLaw.Semantics.Constitution.StateInstitutions in
#guard (fundamentalSystem.socialismInterpretationsCompetition.sources.filter fun proof =>
  proof.right == `article1SocialismFromFirst).map (·.left) ==
  #[`article1SocialismGeneral, `article1SocialismAtDate]


open CnLaw.Semantics.Constitution.GeneralPrinciple CnLaw.Semantics.Constitution.StateInstitutions in
#guard (fundamentalSystem.syntax.components.find?
    (fun row => row.text == "社会主义")).any
  (fun row => row.category == "classificationCriterion")

-- AI: The authored first clause must retain a resolved review at each leaf.
open CnLaw.Semantics.Constitution.GeneralPrinciple CnLaw.Semantics.Constitution.StateInstitutions
#guard ((Terminology.lookup terminology_index "社会主义").flatMap fun (_, offers) =>
  offers.map (·.1.declaration)).contains `article1SocialismFromFirst

#guard ((Terminology.lookup terminology_index "社会主义制度").map fun (entry, offers) =>
  (entry.term, entry.interpretationSources, offers.length)) ==
    [(fundamentalSystem.socialistSystemTerm, [stateNature.socialismTerm], 0)]

#guard ((Terminology.lookup terminology_index "社会主义").flatMap fun (_, offers) =>
  offers.map (·.1.proposal)).all (fun proposal => !proposal.startsWith "非默认：")

-- The editor's actual terminology lookup must carry the exact required
-- sentence, not merely its edition, paragraph or date window.
private def datedSocialismOffers :=
  (Terminology.lookup terminology_index "社会主义").flatMap fun (_, offers) =>
    offers.filterMap fun (o, _) =>
      if o.declaration == `article1SocialismAtDate then some o else none
#guard datedSocialismOffers.length == 1
#guard datedSocialismOffers.all fun o => o.requiredContext.any fun context =>
  decide (context.source = (partyLeadership.model Unit).reading.source) &&
  !context.activeOn 20180310 && context.activeOn 20180311 &&
  let other := CnLaw.Semantics.Constitution.editionFamily.source .amended2018 1 "2" "禁止任何组织或者个人破坏社会主义制度。"
  let swapped := { context with source := other }
  decide (context.source.provision = swapped.source.provision) &&
  swapped.activeOn 20180311 && !swapped.admittedIn context.source [context.source]

-- The prohibition's object refers to the existing term and model owner,
-- without declaring new interpretations at the citing node.
#guard prohibitUndermine.termEntries.any (fun entry =>
  entry.term == fundamentalSystem.socialistSystemTerm &&
  !entry.declaresTerm && entry.models.isEmpty &&
  entry.interpretationSources.isEmpty)

#guard (fundamentalSystem.socialismInterpretations.selected? none).any
  (fun candidate => candidate.key == `article1SocialismFromFirst)

example : prohibitUndermine.systemReading none =
    (fundamentalSystem.socialismInterpretations.selected? none).map
      (fun candidate => candidate.interpret fundamentalSystem.model.reading) := rfl

example : prohibitUndermine.systemReading (some `article1SocialismGeneral) =
    some (fundamentalSystem.socialismInterpretations.first.interpret
      fundamentalSystem.model.reading) := rfl

example : prohibitUndermine.systemReading (some `article1SocialismAtDate) =
    some (fundamentalSystem.socialismInterpretations.second.interpret
      fundamentalSystem.model.reading) := rfl

#guard (prohibitUndermine.systemReading (some `notDeclared)).isNone

-- This file is an independent consumer of the Article 1 exports.
private def organizationReference (term : Terminology.TermId) (text : String) : ClauseTree Unit :=
  use_term term => .word { text, category := "", explanation := "", value := () }

private def referencesOrganization (term : Terminology.TermId) (spelling : String) : Bool :=
  (organizationReference term spelling |>.termEntries source.source 0).2.any fun row =>
    row.term == term && !row.declaresTerm

#guard referencesOrganization stateNature.prcTerm "中华人民共和国"
#guard referencesOrganization partyLeadership.cpcTerm "中国共产党"

#guard ((Terminology.lookup terminology_index "中华人民共和国").map (·.1.term)).eraseDups ==
  [stateNature.prcTerm]
#guard ((Terminology.lookup terminology_index "中国共产党").map (·.1.term)).eraseDups ==
  [partyLeadership.cpcTerm]

-- The term still has one declaration, tied to the actual organization key.
#guard (((Terminology.lookup terminology_index "中华人民共和国").head?.map
    fun (entry, _) => entry.organizationKey).join) == some "cn-prc"
#guard (((Terminology.lookup terminology_index "中国共产党").head?.map
    fun (entry, _) => entry.organizationKey).join) == some "cn-cpc"

-- The source-bound adapter is compiled from the same source and OrgId owner.
example : partyLeadership.party = ⟨partyLeadership.party.organizationId⟩ := rfl
#guard partyLeadership.party.organizationNames.sourceTermsPresent
#guard stateNature.subject.organizationNames.sourceTermsPresent

-- The state category is a source-bound OrgType, never an organization key.
example : stateNature.category.id =
    stateNature.category.organizationTypeId := rfl
#guard stateNature.category.organizationNames.sourceTermsPresent
#guard (Terminology.lookup terminology_index "国家").all
    (fun (entry, _) => entry.organizationKey.isNone)

example : fundamentalSystem.model.expected.owner =
    stateNature.subject := rfl

-- Review identifiers come from the source and sentence position, not a Lean name.
private def renamedArticle := fun edition =>
  (article1 edition).map fun sentence => { sentence with key := `renamedForTest }

private def actualSyntax := article1.reviewProjection.sentences
private def renamedSyntax := (Article.projectForReview renamedArticle
  CnLaw.Semantics.Constitution.editionFamily).sentences

#guard actualSyntax.length == 19
#guard (actualSyntax.map (·.key)) == (renamedSyntax.map (·.key))
#guard (actualSyntax.map (·.legacyDeclarationKey)) != (renamedSyntax.map (·.legacyDeclarationKey))
#guard (actualSyntax.map (·.key)).eraseDups.length == actualSyntax.length
#guard article1.readingProjection.all fun candidate =>
  actualSyntax.any fun row => row.key == candidate.key && row.source == candidate.source

example {Instant : Type} (clock : CnLaw.TemporalValidity.EditionClock Instant) :
    (partyLeadership.feature Instant clock).participants
      (⟨"role.actor"⟩) =
        some partyLeadership.party.id := rfl

example : stateNature.subject.id = ⟨"cn-prc"⟩ := rfl
example : partyLeadership.party.id = ⟨"cn-cpc"⟩ := rfl

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for name in [``CnLaw.Semantics.Constitution.GeneralPrinciple.stateNature.subject,
      ``CnLaw.Semantics.Constitution.GeneralPrinciple.partyLeadership.party] do
    if Lean.Linter.isDeprecated env name then
      throwError "canonical tree identity is deprecated: {name}"

private abbrev firstClauseWords := stateNature.components
#guard firstClauseWords.length == 20
#guard firstClauseWords.all fun word => !word.explanation.trimAscii.isEmpty
-- AI: The change in attachment does not change the lexicalized term span.
#guard ((Terminology.lookup terminology_index "社会主义国家").map fun (term, _) =>
  (term.firstToken, term.tokenCount)) == [(17, 2)]

-- The binding is local to each lexical head; it is not merely inferred from syntax.
#guard (firstClauseWords.filter fun word => match word.value with
  | .fromSyntax => true
  | _ => false).isEmpty
#guard ((firstClauseWords.filter fun word => ["阶级", "联盟"].contains word.text).filterMap
  fun word => match word.value with
  | .term _ => some word.text
  | _ => none) == ["阶级", "联盟"]
example : stateNature.workerClassHead.key = "category.social-class" := rfl
example : stateNature.allianceHead = (stateNature.alliance Unit).id := rfl
example : (stateNature.alliance Unit).id.key =
    "cn.constitution.workerPeasantAlliance" := rfl
#guard (Terminology.lookup terminology_index "工农联盟").any fun (entry, _) =>
  entry.term == stateNature.workerPeasantAllianceTerm &&
  entry.firstToken == 9 && entry.tokenCount == 3
-- A fixed layout supplies actual printed locations, including later editions.
#guard stateNature.termEntries.any fun entry =>
  entry.term == stateNature.workerPeasantAllianceTerm && entry.fixedSources.any fun sources =>
    sources.length == 6 && sources.map (·.provision.edition) == entry.recordedWindows.map Prod.fst &&
    sources.all fun source => source.quotation == entry.source.quotation &&
      source.provision == { entry.source.provision with edition := source.provision.edition }
example : (stateNature.workers Unit).id.key =
    "cn.constitution.workerClass" := rfl
example : (stateNature.workers Int).id =
    (stateNature.workers Unit).id := rfl

-- AI: The short names in this sentence resolve to the original typed bindings.
example : stateNature.workerClassKind =
    RelationClaims.classification stateNature.workers CnLaw.Objects.RelationClaims.identitySystem
      CnLaw.Objects.RelationClaims.Category.socialClass := rfl
example : stateNature.workerPersonKind.key = "category.person" := rfl
#guard (firstClauseWords.filter fun w => w.text == "的").length == 3
#guard ((firstClauseWords.filter fun w => w.text == "的").map (·.explanation)).eraseDups.length == 3
#guard (firstClauseWords.find? fun w => w.text == "。").any
  (fun w => w.explanation == "标点位于本句末尾。")

-- AI: The non-default attachments resolve to existing constituents and the actual separator.
private def firstClauseSyntaxCandidates : List (String × String) :=
  match (article1 .enacted1982).head? with
  | none => []
  | some row => row.tree.tree.subtrees.flatMap fun node =>
    node.value.cat.review.toList.flatMap fun note =>
      note.scope.filterMap fun (label, text) =>
        if label == "句法候选（非默认）" then some (String.join (CnLaw.Syntax.Tree.tokens node), text) else none

#guard firstClauseSyntaxCandidates ==
  [("工人阶级领导的、以工农联盟为基础的人民民主专政的",
    "「工人阶级领导的、以工农联盟为基础的人民民主专政的」也可直接修饰「国家」。本款采用与「的」相邻的「社会主义」为修饰对象。此候选不参与法律推理。"),
   ("工人阶级领导的、以工农联盟为基础的",
    "「工人阶级领导的」「以工农联盟为基础的」「人民民主专政的」并列修饰「国家」。" ++
    "前两项之间有「、」，第二、三项之间没有同样的分隔，故前两项成组更自然。" ++
    "这不是排除候选的规则；候选尚不参与法律推理。")]

#guard ((article1 .enacted1982).head?.toList.flatMap fun row =>
  row.tree.tree.subtrees.map fun t => String.join (CnLaw.Syntax.Tree.tokens t)).contains
  "工人阶级领导的、以工农联盟为基础的人民民主专政的社会主义"

-- AI: Resolve the three instances of 的 by their actual token positions, not
-- by a character offset or a guessed attachment to the sentence subject.

-- Article 1's public entry no longer loads the old political vocabulary.
open Lean Elab Command in
run_cmd do
  if (← getEnv).header.moduleNames.contains `CnLaw.Semantics.Shared.PoliticalConcepts then
    throwError "Article 1 imports the legacy political vocabulary"

#guard (Terminology.lookup terminology_index "社会主义").any fun (entry, _) =>
  entry.term == stateNature.socialismTerm && entry.spelling == "社会主义" &&
    entry.lexicalDefinition.isNone

-- The Article 1 action stays local to its actual source even when the shared
-- compatibility vocabulary is available to the other imported tests.
#guard (Terminology.lookup terminology_index "破坏").any fun (entry, _) =>
  entry.term == prohibitUndermine.damageTerm && entry.spelling == "破坏"

#guard CnLaw.Semantics.Shared.ActionVocabulary.leadingWords [("lead", ["lead"])] "lead this unit" ==
  some (["lead"], " this unit")

open CnLaw.Objects (ObjectId)

private def firstClauseProjection (edition : CnLaw.Semantics.Constitution.Edition) (slot : Lean.Name) :
    Option (String × GeneratedNodeModel) :=
  match (article1 edition).head? with
  | none => none
  | some row =>
    match (PhraseStructure.Tree.terminals row.tree.tree).zipIdx.find?
      (fun entry => entry.1.1.slot == some slot) with
    | none => none
    | some ((_, word), pos) =>
      ((row.generatedSyntaxModels Unit).find? (fun entry => entry.1 == pos)).map
        (fun (_, model) => (word, model))

private def firstClauseValueType (slot : Lean.Name) : Option Type :=
  (firstClauseProjection .enacted1982 slot).map (·.2.Value)

private def inheritedMarkerAgrees {Value : Type} (edition : CnLaw.Semantics.Constitution.Edition)
    (slot : Lean.Name) (word : String) (expected : Value) : Prop :=
  match firstClauseProjection edition slot with
  | some (text, model) =>
    text = word ∧ HEq model.model.expected expected ∧
      model.model.reading.source.provision.edition = edition.value
  | none => False

-- Compare the actual generated marker model, not just a type or the unchanged quotation.
-- In particular the punctuation keeps its own slot and its two different members, in order.
private def orderedCoordination :=
  CnLaw.Objects.PropertyCoordinationGroup.mk (Rest := [])
    (stateNature.model Unit).expected.subject.id
    (stateNature.leadershipRef.project Unit) (stateNature.foundationRef.project Unit) ()

example : inheritedMarkerAgrees .enacted1982 `leadership "的"
    (stateNature.leadershipRef.project Unit) := ⟨rfl, HEq.rfl, rfl⟩

example : inheritedMarkerAgrees .amended2018 `leadership "的"
    (stateNature.leadershipRef.project Unit) := ⟨rfl, HEq.rfl, rfl⟩

-- Both markers inherit the same concrete object in every printing.
private def foundationPair (edition : CnLaw.Semantics.Constitution.Edition) : Prop :=
  inheritedMarkerAgrees edition `foundationIntro "以" (stateNature.foundationRef.project Unit) ∧
  inheritedMarkerAgrees edition `foundationLink "为" (stateNature.foundationRef.project Unit)

example : foundationPair .enacted1982 :=
  ⟨⟨rfl, HEq.rfl, rfl⟩, ⟨rfl, HEq.rfl, rfl⟩⟩
example : foundationPair .amended1988 :=
  ⟨⟨rfl, HEq.rfl, rfl⟩, ⟨rfl, HEq.rfl, rfl⟩⟩
example : foundationPair .amended1993 :=
  ⟨⟨rfl, HEq.rfl, rfl⟩, ⟨rfl, HEq.rfl, rfl⟩⟩
example : foundationPair .amended1999 :=
  ⟨⟨rfl, HEq.rfl, rfl⟩, ⟨rfl, HEq.rfl, rfl⟩⟩
example : foundationPair .amended2004 :=
  ⟨⟨rfl, HEq.rfl, rfl⟩, ⟨rfl, HEq.rfl, rfl⟩⟩
example : foundationPair .amended2018 :=
  ⟨⟨rfl, HEq.rfl, rfl⟩, ⟨rfl, HEq.rfl, rfl⟩⟩

-- Same type, word, edition and alliance. Only the first object changes.
private def wrongFoundation := (stateNature.leading.id, (stateNature.foundationRef.project Unit).2)

private theorem differentFoundation :
    ¬ HEq (stateNature.foundationRef.project Unit) wrongFoundation := by
  intro h
  have wrong : stateNature.regime.id = stateNature.leading.id := congrArg Prod.fst (eq_of_heq h)
  exact (by decide : stateNature.regime.id ≠ stateNature.leading.id) wrong

example : ¬ inheritedMarkerAgrees .enacted1982 `foundationIntro "以" wrongFoundation :=
  fun h => differentFoundation h.2.1
example : ¬ inheritedMarkerAgrees .enacted1982 `foundationLink "为" wrongFoundation :=
  fun h => differentFoundation h.2.1
example : ¬ inheritedMarkerAgrees .amended2018 `foundationIntro "以" wrongFoundation :=
  fun h => differentFoundation h.2.1
example : ¬ inheritedMarkerAgrees .amended2018 `foundationLink "为" wrongFoundation :=
  fun h => differentFoundation h.2.1

example : inheritedMarkerAgrees .enacted1982 `coordination "、" orderedCoordination :=
  ⟨rfl, HEq.rfl, rfl⟩

example : inheritedMarkerAgrees .amended2018 `coordination "、" orderedCoordination :=
  ⟨rfl, HEq.rfl, rfl⟩

/-- error: an inherited relation requires one relation on the direct parent -/
#guard_msgs in
#check
  (| VERB
    | PART "的" [] , { explanation := "没有父关系。" })

/-- error: a paired parent requires exactly two direct named relations -/
#guard_msgs in
#check
  (| VERB
    | VERB [coordination]
      | PUNCT "、" [] , { explanation := "没有直接的并列成员。" })

-- A direct unnamed conjunct must not disappear when the two ends are named.
/-- error: a paired parent requires exactly two direct named relations -/
#guard_msgs in
#check
  (| VERB
    | VERB [coordination]
      | VERB .conj (first := ())
        | VERB "领导"
      | PUNCT "、" []
      | VERB .conj
        | VERB "未具名成员"
      | VERB .conj (last := ())
        | VERB "支持")

private def syntaxReferenceFixture (targets : List Lean.Name)
    (target : Lean.Name := `destination) (modifiers : List (List Lean.Name) := []) :
    ClauseTree ReviewTypeBinding :=
  PhraseStructure.Tree.node {} <|
    [PhraseStructure.Tree.node {
      note := some {
        description := "测试"
        syntaxRef := some `modifier
        syntaxCandidates := [{
          key := some `alternative, modifiers, fromTargets := [`baseline], target
          reason := "仅用于测试引用。" }] } } [ClauseTree.writtenToken .ADJ "限定"],
     PhraseStructure.Tree.node { note := some { description := "", syntaxRef := some `sameBaseline } }
      [ClauseTree.terminology (ClauseTree.writtenToken .NOUN "原项") ⟨`baseline⟩ true []]] ++
    (targets.map fun key =>
      ClauseTree.terminology (ClauseTree.writtenToken .NOUN "目标") ⟨key⟩ true [])

#guard (syntaxReferenceFixture [`destination]).syntaxReferenceProblems.isEmpty
#guard (syntaxReferenceFixture [`elsewhere]).syntaxReferenceProblems ==
  ["missing syntax candidate reference `destination`"]
#guard (syntaxReferenceFixture [`alpha.destination, `beta.destination]).syntaxReferenceProblems ==
  ["ambiguous syntax candidate reference `destination` (2 matching nodes)"]
#guard (syntaxReferenceFixture [`destination] `sameBaseline).syntaxReferenceProblems ==
  ["syntax candidate changes no attachment"]
#guard (syntaxReferenceFixture [`destination] `modifier).syntaxReferenceProblems ==
  ["syntax candidate attaches a source span to an overlapping target"]
#guard (syntaxReferenceFixture [`destination] (modifiers := [[]])).syntaxReferenceProblems ==
  ["syntax candidate has an empty source span"]
#guard (syntaxReferenceFixture [`destination]
    (modifiers := [[`modifier, `modifier]])).syntaxReferenceProblems ==
  ["syntax candidate modifier pieces must be disjoint and contiguous within each group"]

private def checkedChoice := syntaxReferenceFixture [`destination]
private def twenty (key : Lean.Name) :
    SyntaxModelAlternative 10 (fun (n : Nat) (_ : Unit) => n) :=
  ⟨key, 20, .different () (by decide)⟩
#guard (checkedChoice.selectSyntaxModel none 10 [twenty `alternative]).toOption == some 10
#guard (checkedChoice.selectSyntaxModel (some `alternative) 10 [twenty `alternative]).toOption == some 20
#guard match checkedChoice.selectSyntaxModel (some `alternative) 10
    (observe := fun (n : Nat) (_ : Unit) => n) [] with
  | .error .noRuleForCandidate => true
  | _ => false
#guard match checkedChoice.selectSyntaxModel (some `missing) 10 [twenty `missing] with
  | .error .unknownCandidate => true
  | _ => false
#guard match (syntaxReferenceFixture [`destination] `sameBaseline).selectSyntaxModel
    (some `alternative) 10 [twenty `alternative] with
  | .error .invalidCandidateTree => true
  | _ => false

#guard stateNature.syntax.checkedSyntaxCandidates.toOption.any fun candidates =>
  let keys := candidates.filterMap (·.key)
  keys.length == 2 && keys.contains `directStateQualifier && keys.contains `threeQualifiersOfState
#guard match stateNature.syntax.selectSyntaxModel (some `directStateQualifier) 10
    (observe := fun (n : Nat) (_ : Unit) => n) [] with
  | .error .noRuleForCandidate => true
  | _ => false

example : firstClauseValueType `leadership = some
    (TemporalConcept CnLaw.Objects.ObjectId × TemporalConcept CnLaw.Objects.ObjectId × TemporalConcept CnLaw.Objects.ObjectId) := rfl

example : firstClauseValueType `foundation = some
    (CnLaw.Objects.ObjectId × TemporalConcept CnLaw.Objects.ObjectId) := rfl

-- Article 1 owns these semantic identities at the exported term nodes; no
-- shared closed list chooses a regime or a classification for another law.
example : stateNature.regime.id =
    ⟨"cn.constitution.peoplesDemocraticDictatorship"⟩ := rfl

example : fundamentalSystem.classification.1 =
    ⟨"cn.constitution.socialistSystem"⟩ := rfl

example : fundamentalSystem.classification.2 =
    stateNature.ideology := rfl

#guard ((Terminology.lookup terminology_index "人民民主专政").map fun (entry, _) => entry.term).eraseDups ==
  [stateNature.peoplesDemocraticDictatorshipTerm]

#guard ((Terminology.lookup terminology_index "社会主义制度").map fun (entry, _) => entry.term).eraseDups ==
  [fundamentalSystem.socialistSystemTerm]

-- AI: The named node references still project the original typed relationships.
example (t : Type) : stateNature.leadershipRef.project t =
    ((stateNature.model t).expected.workers,
      (stateNature.model t).expected.leading,
      (stateNature.model t).expected.regime) := rfl

example (t : Type) : stateNature.foundationRef.project t =
    Prod.mk (stateNature.model t).expected.regime.id
      (stateNature.model t).expected.alliance := rfl

-- Identical source spelling does not establish an inter-provision reference.
example : (stateNature.model CnLaw.TemporalValidity.Day).expected.leading.id ≠
    partyLeadership.leading.id := by decide

example {Instant : Type} (clock : CnLaw.TemporalValidity.EditionClock Instant) :
    (partyLeadership.feature Instant clock).participants
      (⟨"role.action"⟩) = some partyLeadership.leading.id := rfl

-- The fact instant is not itself a calendar day; only the source window uses one.
#guard
  let clock : CnLaw.TemporalValidity.EditionClock Bool :=
    ⟨fun after => if after then 20180311 else 20180310⟩
  let degree := partyLeadership.featureDegree Bool clock
    [(⟨"role.actor"⟩, partyLeadership.party.id)] (fun _ _ => true)
  (degree false).isNone && degree true == some partyLeadership.degree

#guard ((Terminology.lookup terminology_index "领导").map fun (entry, _) => entry.term).eraseDups.length == 2

-- AI: The paired markers share the same value but retain separate source slots.
example : firstClauseValueType `foundationIntro = firstClauseValueType `foundation := rfl
example : firstClauseValueType `foundationLink = firstClauseValueType `foundation := rfl

example : firstClauseValueType `politicalSystem = some
    (CnLaw.Objects.PropertyAttribution ObjectId CnLaw.Objects.ObjectId) := rfl

-- AI: The real candidate judgments decide one object independently.
open CnLaw.Semantics.Constitution.GeneralPrinciple CnLaw.Semantics.Constitution.StateInstitutions in
example (q : ObjectClassificationQuery Int ObjectId ObjectId CnLaw.Organization.OrgId
    ObjectId (ContextualClassification ObjectId))
    (general : ((fundamentalSystem.socialismInterpretations.first.interpret
      fundamentalSystem.model.reading)).judgesObjectAt q true)
    (limited : ((fundamentalSystem.socialismInterpretations.second.interpret
      fundamentalSystem.model.reading)).judgesObjectAt q false) :
    ((fundamentalSystem.socialismInterpretations.first.interpret
      fundamentalSystem.model.reading)).judgesObjectAt q true ∧
      ¬ ((fundamentalSystem.socialismInterpretations.second.interpret
      fundamentalSystem.model.reading)).judgesObjectAt q true :=
  ⟨general, fun positive => Bool.noConfusion
    ((fundamentalSystem.socialismInterpretations.second.interpret
      fundamentalSystem.model.reading).judgesObjectAt_unique q limited positive)⟩

-- AI: These are the named, source-adjacent proofs, not separate definitions of the readings.
open CnLaw.Semantics.Constitution.GeneralPrinciple CnLaw.Semantics.Constitution.StateInstitutions in
#guard prohibitUndermine.organizationInterpretationsCompetition.problems.isEmpty
open CnLaw.Semantics.Constitution.GeneralPrinciple CnLaw.Semantics.Constitution.StateInstitutions in
#guard prohibitUndermine.personInterpretationsCompetition.problems.isEmpty

end CnLaw.TerminologyCatalogueChecks


-- A pre-2018 query cannot yield either verdict from the 2018 interpretation,
-- even if the supplied case otherwise has ample observation and source evidence.
open CnLaw.LegalModel CnLaw.Organization CnLaw.Objects
  CnLaw.Semantics.Constitution.GeneralPrinciple in
example (q : ObjectClassificationQuery Unit ObjectId ObjectId OrgId ObjectId
    (ContextualClassification ObjectId)) (answer : Bool) :
    Not ((fundamentalSystem.socialismInterpretations.second.interpret
      fundamentalSystem.model.reading).judgesObjectAt
        { q with clock := ⟨fun _ => 20040314⟩ } answer) := by
  intro applicable
  have inForce := applicable.1
  simp only [CnLaw.TemporalValidity.ProvisionWindow.inForceAt,
    CnLaw.TemporalValidity.ProvisionWindow.statusAtInstant] at inForce
  revert inForce
  decide

namespace CnLaw.TerminologyCatalogueChecks.ParentProof
open CnLaw.Organization CnLaw.Objects
open CnLaw.Interpretation.NodeObservation
open CnLaw.Semantics.Constitution.GeneralPrinciple CnLaw.Semantics.Constitution.StateInstitutions

open CnLaw.Semantics.Shared.LegalIdentityRelations

-- 合成回归数据，不断言任何现实身份或国籍。
example :
    let identityHistoryFixture : IdentityHistory CnLaw.TemporalValidity.Day Nat :=
      let older := CnLaw.LegalModel.PropertyPeriod.ofDays 20000101 (some 20010101)
      let newer := CnLaw.LegalModel.PropertyPeriod.ofDays 20010101 (some 20020101)
      { nationality := [
          ⟨⟨"person"⟩, (), ⟨"country"⟩, older, .recorded 1, true⟩,
          ⟨⟨"person"⟩, (), ⟨"country"⟩, newer, .recorded 2, false⟩]
        registration := [
          ⟨⟨"org"⟩, (), ⟨"country"⟩, older, .recorded 3, false⟩,
          ⟨⟨"org"⟩, (), ⟨"country"⟩, newer, .recorded 4, true⟩] }
    let nationalityAt := identityHistoryFixture.nationalityAt (fun _ _ => false) ⟨"person"⟩ ⟨"country"⟩
    let registrationAt := identityHistoryFixture.registrationAt (fun _ _ => false) ⟨"org"⟩
    let conflict := { identityHistoryFixture with nationality :=
      ⟨⟨"person"⟩, (), ⟨"country"⟩, CnLaw.LegalModel.PropertyPeriod.ofDays 20000101 none, .recorded 5, false⟩ ::
        identityHistoryFixture.nationality }
    nationalityAt 20000101 = .established ∧
    nationalityAt 20010101 = .negated ∧
    nationalityAt 20020101 = .undetermined ∧
    registrationAt ⟨"country"⟩ 20000101 = .negated ∧
    registrationAt ⟨"country"⟩ 20010101 = .established ∧
    registrationAt ⟨"country"⟩ 19991231 = .undetermined ∧
    registrationAt ⟨"other-jurisdiction"⟩ 20010101 = .undetermined ∧
    conflict.nationalityAt (fun _ _ => false) ⟨"person"⟩ ⟨"country"⟩ 20000101 = .undetermined :=
  by decide

private abbrev ActorCase :=
  ObjectId × IdentityHistory Bool CnLaw.LawSource.SourceText

private def organization : ObjectId := ⟨"synthetic-unregistered-organization"⟩

-- Both readings use the same actor, dated classification and registration facts.
private def organizationHistory (registered : Bool) : IdentityHistory Bool CnLaw.LawSource.SourceText :=
  let basis := CnLaw.LegalModel.PropertyBasis.recorded prohibitUndermine.model.reading.source
  let record := CnLaw.Objects.RelationClaims.classificationRecord
    (system := CnLaw.Objects.RelationClaims.identitySystem)
  ⟨[], [⟨organization, (), stateNature.subject.id, ⟨id⟩, basis, registered⟩],
    [CnLaw.Objects.RelationClaims.existenceRecord
       ⟨"fixture.catalogue.actor-life"⟩ organization ⟨id⟩ basis true,
     record ⟨"fixture.catalogue.organization-classification"⟩ organization
        prohibitUndermine.organizationCategory ⟨id⟩ basis true,
     record ⟨"fixture.catalogue.person-classification"⟩ organization
        prohibitUndermine.personCategory ⟨id⟩ basis false]⟩

private def witness : ActorCase := ⟨organization, organizationHistory false⟩

private def observe (category : ObjectId) (scope : ActorIdentityScope)
    (facts : ActorCase) (instant : Bool) : Option Bool :=
  match scope.conditionAtInstant facts.2 (fun _ _ => false) instant facts.1 category with
  | .established => some true
  | .excluded => some false
  | .requires _ => none

private def inScope (_ : ActorCase) (instant : Bool) : Prop :=
  article1.retainedWindow.inForceAt ⟨fun _ => 20180312⟩ instant

private def choices := prohibitUndermine.organizationInterpretations

-- Affirmative registration cannot witness an opposite answer.
private def registeredWitness : ActorCase := ⟨organization, organizationHistory true⟩

private def observed := choices.observedCandidates
#guard observed.map (·.key) == choices.keys

example : observed[0].known registeredWitness true true := by rfl
example : observed[1].known registeredWitness true true := by rfl
example : ¬ observed[1].known registeredWitness true false := by
  intro denied
  have accepted : observed[1].known registeredWitness true true := by rfl
  exact Bool.noConfusion (observed[1].knownUnique _ _ _ _ accepted denied)

private def child : ApplicableDifferenceAt inScope
    (observe prohibitUndermine.organizationCategory choices.first.2.scope)
    (observe prohibitUndermine.organizationCategory choices.second.2.scope) witness true :=
  ⟨rfl, ⟨true, false, rfl, rfl, by decide⟩⟩

private def parent (facts : ActorCase) (instant answer : Bool) : Option Bool :=
  prohibitUndermine.subjectDisjunction (some answer)
    (observe prohibitUndermine.personCategory prohibitUndermine.personInterpretations.first.2.scope facts instant)

-- The other branch has explicit negative classification evidence.
example : (child.compareThrough (parentScope := inScope) parent child.applicable).evidence.kind =
    .distinguished := rfl

end CnLaw.TerminologyCatalogueChecks.ParentProof

namespace CnLaw.TerminologyCatalogueChecks.ExplicitExternalReading
open CnLaw.Syntax CnLaw.LegalModel
open CnLaw.Semantics.Constitution.GeneralPrinciple CnLaw.Semantics.Constitution.StateInstitutions

private def term := stateNature.workerPeasantAllianceTerm

-- Synthetic, expressly non-authoritative commentary from a different source.
private def commentary : CnLaw.LawSource.SourceText :=
  ⟨⟨.pending "fixture-commentary" "Research note fixture", "v1", .ordinary 1, "1"⟩, "工农联盟"⟩

private def reading : Terminology.Candidate Bool :=
  ⟨term, `fixtureCommentaryReading, fun _ => true⟩

private def externalEntries : List Terminology.Entry :=
  (ClauseTree.termEntries commentary 0
    (ClauseTree.terminology
      (ClauseTree.word (⟨"工农联盟", "", "仅作测试的学理说明", .fromSyntax, [], []⟩ :
        SourceComponent ReviewTypeBinding)) term false
      [Terminology.Offer.simple reading.key "假设读法，不是有权解释"])).2

#guard (Terminology.candidates
    (stateNature.termEntries ++ externalEntries) term).any
  (fun (offer, entry) => offer.declaration == reading.key &&
    entry.source == commentary && !entry.declaresTerm)

private def evaluate (selected : List (Terminology.Candidate Bool)) (instant : Nat) :=
  Terminology.querySelectedAt term
    (stateNature.model CnLaw.TemporalValidity.Day).reading
    selected (fun _ _ => true) (fun _ _ t => decide (42 ≤ t)) (fun answer _ => some answer) instant

-- The index doesn't choose this interpretation, and selection doesn't waive applicability.
#guard evaluate [] 42 == some []
#guard evaluate [reading] 41 == some [(`fixtureCommentaryReading, none)]
#guard evaluate [reading] 42 == some [(`fixtureCommentaryReading, some true)]

end CnLaw.TerminologyCatalogueChecks.ExplicitExternalReading
