-- @audit-support
import CnLawNormVerify.CheckedSentence
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«007-StateOwnershipEconomy»

/-! The guarantee is one state duty with two coordinated aspects. The
preceding apposition and leadership statement do not supply a typed
definition modality, so they remain visible without a verdict. -/
namespace CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionEconomy
open CnLawNormVerify
open CnLaw CnLaw.Syntax CnLaw.Objects
open CnLaw.Semantics.Constitution.StateOwnershipEconomy
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLawNormVerify.ArticleAlignment

def guarantee := protectEconomy.modelInEdition ⟨.amended2018, by decide⟩

private def project (owner : Lean.Name) (sentence : SentenceProjection) (kind : NKind) : Option Norm := do
  guard (owner == (``protectEconomy.guarantee).getPrefix && sentence.source == guarantee.reading.source)
  let [original] := article7.reviewProjection.sentences.filter (·.source == sentence.source) | none
  guard (original.tree.shape == sentence.tree.shape && original.key == sentence.key)
  let (actor, target, aspects, modality) := guarantee.expected
  guard (actor == stateNature.subject.id && target == economicRole.stateOwned &&
    target == ⟨"cn.constitution.art7.stateOwnedEconomy"⟩ && kind == modality &&
    aspects == [⟨"cn.constitution.art7.consolidation"⟩, ⟨"cn.constitution.art7.development"⟩])
  let [agent, predicate, _] := sentence.tree.children | none
  let [action, object] := predicate.children | none
  let [shared, pair] := object.children | none
  let [economy, link] := shared.children | none
  let [secure, conjunction, develop] := pair.children | none
  guard (agent.value.cat.slot == some `state && action.value.cat.slot == some `guarantee &&
    (Tree.anchors economy).map (·.slot) == [`stateOwned, `stateOwnedEconomyHead] &&
    link.value.cat.slot == some `protectedAspects && secure.value.cat.slot == some `secure &&
    conjunction.value.cat.slot == some `aspectPair && Tree.tokens conjunction == ["和"] && develop.value.cat.slot == some `develop &&
    develop.value.cat.dependency == some .conj)
  match shared.value, pair.value with
  | .phrase _ .adjunction, .phrase _ .projection => simplePredication sentence kind
  | _, _ => none

def compareArticle (snapshot : Snapshot) (articles : List CompiledArticle) (payloads : List CompiledModality) :=
  let effects := match payloads.filter (·.sentence == (``protectEconomy.guarantee).getPrefix) with
    | [row] => if row.declaration == ``protectEconomy.guarantee then [row] else []
    | _ => []
  let comparisons := comparePayloads snapshot articles effects project
  let expected := article7.reviewProjection.sentences.filter (·.source.provision.edition == snapshot.edition)
  expected.map fun sentence =>
    let answer := match comparisons.filter (·.1 == sentence.source) with
      | [(_, result)] => result
      | _ => .unavailable
    (sentence.source, answer)

def results (snapshot : Snapshot) :=
  compareArticle snapshot normverify_compiled_articles normverify_modalities

def evidence (source : LawSource.SourceText) (snapshot : Snapshot) :=
  CheckedSentence.evidence source snapshot (results snapshot)

def checkedEvidence {α : Type} (model reviewed : LegalModel α) (snapshot : Snapshot)
    (_same : model = reviewed := by rfl) :=
  evidence model.reading.source snapshot

def regressions {α : Type} (model reviewed : LegalModel α) (snapshot : Snapshot)
    (_same : model = reviewed := by rfl) :=
  CheckedSentence.regressions model snapshot evidence

end CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionEconomy
