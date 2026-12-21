-- @audit-tag semantic-completeness
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«037-PersonalFreedom»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Syntax.SemanticCompleteness
open CnLaw.Semantics.Constitution.PersonalFreedom

/-- error: a material token cannot inherit a grammar-only relation as its model -/
#guard_msgs in
#check
  (| VERB
    | VERB
      | VERB "审查"
      | NOUN "单位" []
      | VERB "决定" .conj)

/-! Audited inputs: Article 2(3) shared conditions and Article 37(3) actions.
Unlisted provisions do not yet have semantic-completeness certification. -/
private def model := prohibitDetentionAndSearch.model.expected

#guard [`detentionAction, `deprivationAction, `restrictionAction, `searchAction].all
  (hasUniqueInputLeaf prohibitDetentionAndSearch.syntax)

-- A POS-only token has no source input anchor.
#guard !hasUniqueInputLeaf (ClauseTree.writtenToken .VERB "拘禁")
  `detentionAction

/-- error: condition_input requires a word model on this token -/
#guard_msgs in
#check
  (| VERB
    | VERB "决定" condition_input => ClauseTree.writtenToken .VERB "决定")

-- Both decisions have the same spelling, but each evidence key belongs to its own path.
private def decisionInputs (tree : ClauseTree LegalModel.ReviewTypeBinding) : Bool :=
  match tree.subtrees.filter (fun node =>
      node.value.terminal?.any (·.2.text == "决定")) with
  | [procuratorate, court] =>
    procuratorate.value.cat.note.bind (·.conditionInput) == some `procuratorateDecision &&
      court.value.cat.note.bind (·.conditionInput) == some `courtDecision
  | _ => false

#guard decisionInputs arrestProtection.syntax

private def swapDecisionInputs (tree : ClauseTree LegalModel.ReviewTypeBinding) :
    ClauseTree LegalModel.ReviewTypeBinding :=
  tree.fold fun label children =>
    let changed := match label with
      | .terminal category word =>
        let input := category.note.bind (·.conditionInput)
        let replacement :=
          if input == some `courtDecision then some `procuratorateDecision
          else if input == some `procuratorateDecision then some `courtDecision
          else input
        .terminal { category with note := (category.note.map fun note =>
          { note with conditionInput := replacement }) } word
      | _ => label
    RoseTree.node changed children

#guard
  let changed := swapDecisionInputs arrestProtection.syntax
  changed.components.map (·.text) == arrestProtection.syntax.components.map (·.text) &&
    hasUniqueInputLeaf changed `procuratorateDecision &&
    hasUniqueInputLeaf changed `courtDecision &&
    !decisionInputs changed

private def conductOutput (evidence : ObjectId → FactStatus) :
    Option (FactStatus × FactStatus) :=
  let context := [prohibitDetentionAndSearch.otherMeans, prohibitDetentionAndSearch.unlawfulDetention,
    prohibitDetentionAndSearch.unlawfulOther, prohibitDetentionAndSearch.unlawfulSearch]
  (prohibitDetentionAndSearch.article37ConductStatusForEvidence .established .established
    (fun key => if context.contains key then .established else evidence key) none).toOption

private def libertyProbe (action : ObjectId) :
    EvidenceProbe ObjectId (Option (FactStatus × FactStatus)) :=
  ⟨action, some (.established, .negated), some (.negated, .negated),
    some (.undetermined, .negated)⟩

private def conductProbes :=
  [model.detentionAction, model.deprivationAction, model.restrictionAction].map libertyProbe ++
  [⟨model.searchAction, some (.negated, .established), some (.negated, .negated),
    some (.negated, .undetermined)⟩]

#guard ignoredInputs conductOutput (fun _ => .negated) conductProbes == []
#guard ignoredInputs (fun evidence =>
    conductOutput (fun id => if id == model.searchAction then .negated else evidence id))
    (fun _ => .negated) conductProbes == [model.searchAction]

section InheritedProjection
open CnLaw.Semantics.Constitution.GeneralPrinciple

private def foundationParts := ["以", "工农联盟", "为", "基础", "的"]

private def directWords (tree : Tree) : List String :=
  tree.children.map (String.join ∘ Tree.tokens)

private def ownsFoundationMarkers (tree : Tree) : Bool :=
  match tree.subtrees.filter (fun node => directWords node == foundationParts) with
  | [parent] =>
    parent.children[0]?.any (·.value.cat.slot == some `foundationIntro) &&
      parent.children[2]?.any (·.value.cat.slot == some `foundationLink)
  | _ => false

private def moveFoundationIntroduction (tree : Tree) : Tree :=
  tree.fold fun label children =>
    match children with
    | [intro, alliance, link, base, marker] =>
      if children.map (String.join ∘ Tree.tokens) == foundationParts then
        RoseTree.node label
          [RoseTree.node alliance.value (intro :: alliance.children), link, base, marker]
      else RoseTree.node label children
    | _ => RoseTree.node label children

private def foundationResolves (edition : CnLaw.Semantics.Constitution.Edition) : Bool :=
  (article1 edition).head?.any fun row =>
    let original := row.tree.tree
    let moved := moveFoundationIntroduction original
    ownsFoundationMarkers original &&
    Tree.tokens moved == Tree.tokens original &&
    !ownsFoundationMarkers moved &&
    (resolvedProjection row Unit `foundationIntro "以").isSome &&
    (resolvedProjection row Unit `foundationIntro "为").isNone &&
    (resolvedProjection row Unit `foundationLink "以").isNone &&
    (resolvedProjection row Unit `foundationLink "为").isSome &&
    (resolvedProjection row Unit `foundationLink "的").isNone &&
    (resolvedProjection row Unit `missing "为").isNone

#guard foundationResolves .enacted1982
#guard foundationResolves .amended2018

#guard match (article1 .enacted1982).head?, (article1 .amended2018).head? with
  | some old, some new =>
    (resolvedProjection { new with generatedSyntaxModels := fun _ => [] } Unit
      `foundationLink "为").isNone &&
    (resolvedProjection { new with generatedSyntaxModels := old.generatedSyntaxModels } Unit
      `foundationLink "为").isNone
  | _, _ => false

end InheritedProjection

section Article2
open CnLaw.Semantics.Constitution.GeneralPrinciple

private def management := publicManagement.model.expected
#guard [`legalBasis, `channels].all (hasUniqueInputLeaf publicManagement.syntax)

-- Same checker; the source supplies the key and the legal observation.
private def managementProbes :
    List (EvidenceProbe ObjectId (Option FactStatus)) :=
  [management.legalBasis, management.channels].map fun input =>
    ⟨input, some .established, some .negated, some .undetermined⟩

private def queryManagement (matter : ObjectId) (evidence : ObjectId → FactStatus) :=
  publicManagement.managementInputsFor management.actor management.action matter
    (fun domain key => if domain == matter then evidence key else .undetermined)

#guard [management.stateAffairs, management.economyCulture, management.socialAffairs].all fun matter =>
  ignoredInputs (queryManagement matter)
    (fun _ => .established) managementProbes == []

#guard ignoredInputs (fun evidence =>
    queryManagement management.stateAffairs
      (fun id => if id == management.legalBasis then .established else evidence id))
    (fun _ => .established) managementProbes == [management.legalBasis]

end Article2
