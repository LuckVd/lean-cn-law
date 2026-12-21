import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»

/-!
# 国家立法权的行使机关

并列主语共用一个谓语。两机关都列名，未要求每一行为由二者联署，也未说明二者
可以在同一范围内互相替代。具体行为的适用依据、程序和发生事实分别核对。
-/

namespace CnLaw.Semantics.Constitution.LegislativePower

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)

formalized_article article58
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜全国人民代表大会和全国人民代表大会常务委员会行使国家立法权。
  | S legislation source 58 "1"
    -- AI 层级原文：名词短语｜全国人民代表大会和全国人民代表大会常务委员会
    | NOUN collect_selected actors
      | PROPN "全国人民代表大会" =>
          use_term powerOrgans.npcTerm =>
            model_word congress : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
              { explanation := "全国人大，不扩至地方各级人大。", value := .term congress }
      | CCONJ "和" =>
          ClauseTree.word { explanation := "两个并列主语共用行使国家立法权这一谓语。", value := .term legislation.actors }
      | PROPN "全国人民代表大会常务委员会" .conj =>
          use_term standing.npcscTerm =>
            model_word committee : CnLaw.Objects.ObjectRef := standing.committee =>
              { explanation := "沿用第五十七条的常设机关身份。", value := .term committee }
    -- AI 层级原文：动词短语｜行使国家立法权
    | VERB
      | VERB "行使" =>
          model_word exercise : ObjectId := ⟨"cn.constitution.art58.exerciseLegislativePower"⟩ =>
            { explanation := "按本句宾语限定为行使立法权，不断定某次立法已经发生。", value := .term exercise }
      -- AI 层级原文：名词短语｜国家立法权
      | NOUN export_term stateLegislationTerm
        | NOUN "国家" =>
            model_word country : ObjectId := stateNature.subject.id =>
              { explanation := "限定立法权的层级。", value := .term country }
        | NOUN "立法权" =>
            model_word legislative : ObjectId := ⟨"cn.constitution.art58.legislativePower"⟩ =>
              { explanation := "本句限定的权力，不泛指全部国家权力。", value := .term legislative }
      , { formalization := fun node =>
          model_phrase root_field authority :
            (CnLaw.RulePair.Rule (FactStatus × CnLaw.Objects.ObjectRef)
              (NKind × ObjectId × PropertyAttribution ObjectId ObjectId) FactStatus) :=
            { applies := fun (scope, actor) =>
                if actor == .unidentified then scope.and .undetermined
                else if legislation.actors.contains actor then scope else .negated
              blocked := fun _ => .negated
              effect := (.power, legislation.exercise, ⟨legislation.country, legislation.legislative⟩) } =>
          model_phrase exerciseAt :=
            (fun (scope : FactStatus) (actor : CnLaw.Objects.ObjectRef) (event provision : ObjectId)
                (applicable procedure observed : CnLaw.Objects.ObjectRef → ObjectId → ObjectId →
                  ObjectId → PropertyAttribution ObjectId ObjectId → FactStatus) =>
              let (kind, action, target) := authority.effect
              let listed := authority.activeStatus (scope, actor)
              let evidence (check : CnLaw.Objects.ObjectRef → ObjectId → ObjectId → ObjectId →
                  PropertyAttribution ObjectId ObjectId → FactStatus) :=
                check actor event provision action target
              let competent := listed.and (evidence applicable)
              let occurred := evidence observed
              (kind, listed, competent, occurred, (competent.and (evidence procedure)).and occurred)) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.LegislativePower

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«058-LegislativePower»
import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers
import CnLawNational.N.Constitution.S001.Part001

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.LegislativePower

private def rows58 := article58.reviewProjection.sentences
private def norms58 := CnLawNational.N.Constitution.S001.i_126.rules
#guard rows58.length == 6 && (rows58.map (·.source.provision.edition)).eraseDups.length == 6
#guard rows58.all fun row =>
  let src := row.source.provision
  let parts := row.tree.subtrees.map fun n => n.children.map (String.join ∘ Tree.tokens)
  src.paragraph == "1" &&
    parts.contains ["全国人民代表大会和全国人民代表大会常务委员会","行使国家立法权","。"] &&
    parts.contains ["全国人民代表大会","和","全国人民代表大会常务委员会"] &&
    parts.contains ["行使","国家立法权"] && parts.contains ["国家","立法权"]
private def offices58 : List CnLaw.Objects.ObjectRef := [.organization npcOrgId,.organization npcscOrgId]
private def action58 : ObjectId := ⟨"cn.constitution.art58.exerciseLegislativePower"⟩
private def target58 : PropertyAttribution OrgId ObjectId :=
  ⟨GeneralPrinciple.stateNature.subject.id, ⟨"cn.constitution.art58.legislativePower"⟩⟩
#guard legislation.actors == offices58
#guard (rows58.map (·.source.quotation)).eraseDups == norms58.map (·.quote)
#guard norms58.length == 1 && norms58.all fun r =>
  let (kind, action, target) := legislation.model.expected.authority.effect
  r.kind == kind && target == target58 &&
    (legislativePowerActorsProjection.decode r.who).map (·.map CnLaw.Objects.ObjectRef.object) ==
      some legislation.actors && legislativePowerActionProjection.decode r.what == some legislativePowerAction.expected &&
      action == action58 && r.what == "行使国家立法权"
#guard legislativePowerActors.expected.map CnLaw.Objects.ObjectRef.object == legislation.actors
#guard legislativePowerAction.expected.length == 1
private def event58 : ObjectId := ⟨"event"⟩
private def ref58 : ObjectId := ⟨"provision"⟩
private def other58 : ObjectId := ⟨"other"⟩
private def states58 : List FactStatus := [.established,.negated,.undetermined]
private def evidence58 (a : CnLaw.Objects.ObjectRef) (e r : ObjectId) (act : ObjectId)
    (t : PropertyAttribution OrgId ObjectId) (s : FactStatus)
    (actor : CnLaw.Objects.ObjectRef) (event ref : ObjectId) (step : ObjectId) (target : PropertyAttribution OrgId ObjectId) :=
  if (a,e,r,act,t) == (actor,event,ref,step,target) then s else .undetermined
private def right58 (a : CnLaw.Objects.ObjectRef) := evidence58 a event58 ref58 action58 target58

#guard offices58.all fun actor =>
  let query := legislation.exerciseAt .established actor event58 ref58
  let proof := right58 actor
  states58.all fun basis => states58.all fun procedure => states58.all fun actual =>
    query (proof basis) (proof procedure) (proof actual) ==
      (.power,.established,basis,actual,(basis.and procedure).and actual)
#guard offices58.all fun actor =>
  let query := legislation.exerciseAt .established actor event58 ref58
  let proof := evidence58 actor event58 ref58
  let right := right58 actor .established
  let wrongs := [right58 (if actor == .organization npcOrgId then .organization npcscOrgId
      else .organization npcOrgId), right58 GeneralPrinciple.powerOrgans.localCongress,
    evidence58 actor other58 ref58 action58 target58,
    evidence58 actor event58 other58 action58 target58,
    proof GeneralPrinciple.powerOrgans.action target58,
    proof action58 { target58 with subject := npcOrgId },
    proof action58 { target58 with property := GeneralPrinciple.powerOrgans.statePower }]
  wrongs.all fun bad =>
    let wrong := bad .established
    query wrong right right == (.power,.established,.undetermined,.established,.undetermined) &&
    query right wrong right == (.power,.established,.established,.established,.undetermined) &&
    query right right wrong == (.power,.established,.established,.undetermined,.undetermined)
#guard [GeneralPrinciple.powerOrgans.localCongress, .organization stateCouncilOrgId].all fun actor =>
  let claim := right58 actor .established
  legislation.exerciseAt .established actor event58 ref58 claim claim claim ==
    (.power,.negated,.negated,.established,.negated)
#guard offices58.all fun actor =>
  let claim := right58 actor .established
  legislation.exerciseAt .undetermined actor event58 ref58 claim claim claim ==
    (.power,.undetermined,.undetermined,.established,.undetermined)
#guard
  let claim := right58 .unidentified .established
  legislation.exerciseAt .established .unidentified event58 ref58 claim claim claim ==
    (.power,.undetermined,.undetermined,.established,.undetermined)
#guard legislativePowerActorsProjection.decode "全国人民代表大会和国务院" == none
#guard legislativePowerActionProjection.decode "行使国家权力" == none
example : ¬ exercisesStateLegislativePower stateCouncilOrgId := by
  rw [stateLegislativePower_iff]
  decide
CNLAW-END-TESTS -/
