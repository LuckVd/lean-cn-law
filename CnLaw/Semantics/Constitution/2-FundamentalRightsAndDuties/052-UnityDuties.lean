import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»

/-!
# 公民维护国家统一和全国各民族团结的义务

同一义务主体、同一维护行为，下接两种不同类型的对象。分别核对履行证据，
不从维护其中一项推出另一项成立，也不从义务本身推断国家或民族关系的现状。
-/

namespace CnLaw.Semantics.Constitution.UnityDuties

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.PrivateProperty (protectListedOwnership)
open CnLaw.Semantics.Constitution.EthnicRelations (ethnicEquality ethnicConductBans)

formalized_article article52
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜中华人民共和国公民有维护国家统一和全国各民族团结的义务。
  | S maintainUnity source 52 "1"
    -- AI 层级原文：名词短语｜中华人民共和国公民
    | NOUN
      | PROPN "中华人民共和国" =>
          use_term stateNature.prcTerm =>
            model_word country : ObjectId := stateNature.subject.id =>
              { explanation := "限定义务主体的国籍。", value := .term country }
      | NOUN "公民" =>
          use_term protectListedOwnership.citizenTerm =>
            model_word citizen : ObjectId := protectListedOwnership.citizen =>
              { explanation := "两项维护义务共用公民主体。", value := .term citizen }
    -- AI 层级原文：动词短语｜有维护国家统一和全国各民族团结的义务
    | VERB
      | VERB "有",
        { explanation := "将义务归于公民。", value := .term maintainUnity.obligation }
      -- AI 层级原文：名词短语｜维护国家统一和全国各民族团结的义务
      | NOUN
        -- AI 层级原文：动词短语·修饰｜维护国家统一和全国各民族团结的
        | VERB .adjunction
          -- AI 层级原文：动词短语｜维护国家统一和全国各民族团结
          | VERB
            | VERB "维护" =>
                model_word maintain : ObjectId := ⟨"cn.constitution.art52.maintain"⟩ =>
                  { explanation := "同时支配国家统一和全国各民族团结。", value := .term maintain }
            -- AI 层级原文：名词短语｜国家统一和全国各民族团结
            | NOUN
              -- AI 层级原文：名词短语｜国家统一
              | NOUN export_term nationalUnityTerm
                | NOUN "国家" =>
                    model_word state : ObjectId := stateNature.subject.id =>
                      { explanation := "统一所指的国家，沿用第一条的国家主体。", value := .term state }
                | NOUN "统一" =>
                    model_word unity : ObjectId := ⟨"cn.constitution.art52.unity"⟩ =>
                      { explanation := "指国家统一，不等同于法制统一或统一领导。", value := .term unity }
                , { formalization := fun node =>
                    model_phrase root_field nationalUnity : (PropertyAttribution ObjectId ObjectId) :=
                      ⟨maintainUnity.state, maintainUnity.unity⟩ => node }
              | CCONJ "和" =>
                  ClauseTree.word { explanation := "两个并列对象各有履行要求。", value := .term maintainUnity.maintain }
              -- AI 层级原文：名词短语｜全国各民族团结
              | NOUN .conj
                -- AI 层级原文：名词短语｜全国各民族
                | NOUN
                  | NOUN "全国" .nmod =>
                      model_word nationwide : ObjectId := maintainUnity.country =>
                        { explanation := "各民族的地域范围为全国。", value := .term nationwide }
                  -- AI 层级原文：名词短语｜各民族
                  | NOUN
                    | DET "各" =>
                        model_word everyCommunity : CnLaw.LegalModel.ScopeQuantifier := ethnicEquality.quantifier =>
                          { explanation := "沿用第四条各民族的全称范围，不限少数民族。", value := .term everyCommunity }
                    | NOUN "民族" =>
                        use_term ethnicEquality.communityTerm =>
                          model_word community : ObjectId := ethnicEquality.community =>
                            { explanation := "第四条各民族的同一群体概念。", value := .term community }
                | NOUN "团结" =>
                    model_word solidarity : ObjectId := ethnicConductBans.unityTarget =>
                      { explanation := "沿用第四条民族团结的关系，不把禁止破坏当作本条义务的全部内容。", value := .term solidarity }
                , { formalization := fun node =>
                    model_phrase root_field ethnicUnity :
                      (PropertyAttribution (ObjectId × CnLaw.LegalModel.ScopeQuantifier × ObjectId) ObjectId) :=
                      ⟨(maintainUnity.nationwide, maintainUnity.everyCommunity, maintainUnity.community),
                        maintainUnity.solidarity⟩ => node }
          | PART "的",
            { explanation := "维护及其全部并列对象限定义务内容。", value := .term maintainUnity.maintain }
        | NOUN "义务" =>
            model_word obligation : NKind := .duty =>
              { explanation := "规定公民的义务，不在本条增设处罚。", value := .term obligation }
      , { formalization := fun node =>
          model_phrase root_field maintenance :
            (CnLaw.RulePair.Rule (FactStatus × FactStatus)
              (NKind × ObjectId) FactStatus) :=
            { applies := fun (scope, member) => scope.and member
              blocked := fun _ => .negated
              effect := (maintainUnity.obligation, maintainUnity.maintain) } =>
          model_phrase maintenanceAt :=
            (fun (event person : ObjectId) (scope : FactStatus)
                (identity : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
                (national : ObjectId → ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId → FactStatus)
                (ethnic : ObjectId → ObjectId → ObjectId →
                  PropertyAttribution (ObjectId × CnLaw.LegalModel.ScopeQuantifier × ObjectId) ObjectId → FactStatus) =>
              let due := maintenance.activeStatus (scope, identity event person country citizen)
              let action := maintenance.effect.2
              (due, national event person action nationalUnity, ethnic event person action ethnicUnity)) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.UnityDuties

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«052-UnityDuties»
import CnLawNational.N.Constitution.S001.Part001

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.UnityDuties
private def sentences := article52.reviewProjection.sentences
#guard sentences.length == 6
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
open maintainUnity
open EthnicRelations
private def national52 := CnLawNational.N.Constitution.S001.i_119.rules
#guard national52.map (·.quote) == (sentences.map (·.source.quotation)).eraseDups
#guard national52.map (·.kind) == [maintainUnity.model.expected.maintenance.effect.1]
#guard sentences.all fun row =>
  let parts := row.tree.subtrees.map fun n => n.children.map (String.join ∘ Tree.tokens)
  parts.contains ["中华人民共和国公民","有维护国家统一和全国各民族团结的义务","。"] &&
  parts.contains ["维护","国家统一和全国各民族团结"] &&
  parts.contains ["国家统一","和","全国各民族团结"] &&
  parts.contains ["国家","统一"] && parts.contains ["全国各民族","团结"] &&
  parts.contains ["全国","各民族"] && parts.contains ["各","民族"]

private def country52 := GeneralPrinciple.stateNature.subject.id
private def stateGoal52 : PropertyAttribution OrgId ObjectId :=
  ⟨country52, ⟨"cn.constitution.art52.unity"⟩⟩
private def communityGoal52 :
    PropertyAttribution (OrgId × CnLaw.LegalModel.ScopeQuantifier × ObjectId) ObjectId :=
  ⟨(country52, .universal, ethnicEquality.community), protectionAndRelations.unity⟩
#guard maintainUnity.model.expected.nationalUnity == stateGoal52
#guard maintainUnity.model.expected.ethnicUnity == communityGoal52
#guard solidarity == ethnicConductBans.unityTarget && solidarity != unity
#guard citizen == PrivateProperty.protectListedOwnership.citizen

private def event52 : ObjectId := ⟨"event"⟩
private def person52 : ObjectId := ⟨"person"⟩
private def another52 : ObjectId := ⟨"other"⟩
private def statuses52 : List FactStatus := [.established,.negated,.undetermined]
private def test52 (member first second : FactStatus)
    (firstEvent firstPerson secondEvent secondPerson : ObjectId) :=
  maintenanceAt event52 person52 .established
    (fun e p org category =>
      if e == event52 && p == person52 && org == country52 &&
        category == PrivateProperty.protectListedOwnership.citizen then member else .undetermined)
    (fun e p step target =>
      if e == firstEvent && p == firstPerson && step == maintain && target == stateGoal52
      then first else .undetermined)
    (fun e p step target =>
      if e == secondEvent && p == secondPerson && step == maintain && target == communityGoal52
      then second else .undetermined)

-- 共同的适用条件不决定两项履行事实；欠缺一项证据不否定另一项。
#guard statuses52.all fun member => statuses52.all fun first => statuses52.all fun second =>
  test52 member first second event52 person52 event52 person52 == (member, first, second)
#guard [(another52, person52), (event52, another52)].all fun (e,p) =>
  test52 .established .established .established e p event52 person52 ==
    (.established, .undetermined, .established) &&
  test52 .established .established .established event52 person52 e p ==
    (.established, .established, .undetermined)
#guard maintenanceAt event52 person52 .negated (fun _ _ _ _ => .established)
    (fun _ _ _ _ => .undetermined) (fun _ _ _ _ => .undetermined) ==
  (.negated, .undetermined, .undetermined)
#guard maintenanceAt event52 person52 .established (fun _ _ _ _ => .established)
    (fun _ _ _ _ => .undetermined) (fun _ _ step _ =>
      if step == ethnicConductBans.undermining then .established else .undetermined) ==
  (.established, .undetermined, .undetermined)
CNLAW-END-TESTS -/
