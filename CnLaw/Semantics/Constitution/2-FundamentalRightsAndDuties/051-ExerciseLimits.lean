import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«044-RetirementAndSupport»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«050-OverseasChinese»

/-!
# 公民行使自由和权利的界限

行使行为是本条禁令的适用条件。分别返回禁令是否适用、各对象的损害是否
落入禁令。仅有权利不能证明发生了行使，未证明损害也不推出行使合法。
-/

namespace CnLaw.Semantics.Constitution.ExerciseLimits

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.PrivateProperty (protectListedOwnership)
open CnLaw.Semantics.Constitution.RetirementAndSupport (protectRetiredLife)
open CnLaw.Semantics.Constitution.OverseasChinese (protectOverseas)

formalized_article article51
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜中华人民共和国公民在行使自由和权利的时候，不得损害国家的、社会的、集体的利益和其他公民的合法的自由和权利。
  | S exerciseLimits source 51 "1"
    -- AI 层级原文：名词短语｜中华人民共和国公民
    | NOUN
      | PROPN "中华人民共和国" =>
          use_term stateNature.prcTerm =>
            model_word country : ObjectId := stateNature.subject.id =>
              { explanation := "限定行使者的公民身份。", value := .term country }
      | NOUN "公民" =>
          use_term protectListedOwnership.citizenTerm =>
            model_word citizen : ObjectId := protectListedOwnership.citizen =>
              { explanation := "本条禁令的主体。", value := .term citizen }
    -- AI 层级原文：介词短语·修饰｜在行使自由和权利的时候
    | ADP .adjunction .advmod
      | ADP "在",
        { explanation := "引入禁令适用的情境。", value := .term exerciseLimits.exercise }
      -- AI 层级原文：名词短语｜行使自由和权利的时候
      | NOUN
        -- AI 层级原文：动词短语·修饰｜行使自由和权利的
        | VERB .adjunction
          -- AI 层级原文：动词短语｜行使自由和权利
          | VERB
            | VERB "行使" =>
                model_word exercise : ObjectId := ⟨"cn.constitution.art51.exercise"⟩ =>
                  { explanation := "须有该公民在该事件中实际行使的证据。", value := .term exercise }
            -- AI 层级原文：名词短语｜自由和权利
            | NOUN collect_selected kinds
              | NOUN "自由" export_term freedomTerm =>
                  model_word freedom : ObjectId := ⟨"cn.constitution.art51.freedom"⟩ =>
                    { explanation := "可单独行使自由，不要求同时行使两类。", value := .term freedom }
              | CCONJ "和" =>
                  ClauseTree.word { explanation := "并列两类行使对象。", value := .term exerciseLimits.kinds }
              | NOUN "权利" .conj export_term rightTerm =>
                  model_word entitlement : ObjectId := protectOverseas.right =>
                    { explanation := "权利本身与行使权利的行为有别。", value := .term entitlement }
          | PART "的",
            { explanation := "以行使行为限定时候。", value := .term exerciseLimits.exercise }
        | NOUN "时候",
          { explanation := "以同一事件和行使者为限。", value := .term exerciseLimits.exercise }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜不得损害国家的、社会的、集体的利益和其他公民的合法的自由和权利
    | VERB
      | AUX "不得" =>
          model_word ban : NKind := .prohibition =>
            { explanation := "统摄损害行为及其两组对象。", value := .term ban }
      -- AI 层级原文：动词短语｜损害国家的、社会的、集体的利益和其他公民的合法的自由和权利
      | VERB
        | VERB "损害" =>
            model_word harm : ObjectId := ⟨"cn.constitution.art51.harm"⟩ =>
              { explanation := "须分别证明本次行使造成的损害。", value := .term harm }
        -- AI 层级原文：名词短语｜国家的、社会的、集体的利益和其他公民的合法的自由和权利
        | NOUN
          -- AI 层级原文：名词短语｜国家的、社会的、集体的利益
          | NOUN
            -- AI 层级原文：名词短语·修饰｜国家的、社会的、集体的
            | NOUN .adjunction collect_selected holders
              -- AI 层级原文：名词短语·修饰｜国家的
              | NOUN .adjunction
                | NOUN "国家" =>
                    model_word state : ObjectId := stateNature.subject.id =>
                      { explanation := "国家作为利益归属者，沿用国家主体标识。", value := .term state }
                | PART "的",
                  { explanation := "与其余归属者共用利益这一中心词。", value := .term exerciseLimits.state }
              | PUNCT "、"
              -- AI 层级原文：名词短语·修饰｜社会的
              | NOUN .adjunction .conj
                | NOUN "社会" =>
                    model_word society : ObjectId := protectRetiredLife.society =>
                      { explanation := "社会的利益不等同于国家的利益。", value := .term society }
                | PART "的",
                  { explanation := "与其余归属者共用利益这一中心词。", value := .term exerciseLimits.society }
              | PUNCT "、"
              -- AI 层级原文：名词短语·修饰｜集体的
              | NOUN .adjunction .conj
                | NOUN "集体" =>
                    model_word collective : ObjectId := ⟨"cn.constitution.art51.collective"⟩ =>
                      { explanation := "不限于特定所有制中的集体。", value := .term collective }
                | PART "的",
                  { explanation := "与其余归属者共用利益这一中心词。", value := .term exerciseLimits.collective }
            | NOUN "利益" =>
                model_word interest : ObjectId := protectOverseas.interest =>
                  { explanation := "三项归属均限定利益。", value := .term interest }
          | CCONJ "和" =>
              ClauseTree.word { explanation := "连接利益与其他公民的合法自由和权利。", value := .term exerciseLimits.harm }
          -- AI 层级原文：名词短语｜其他公民的合法的自由和权利
          | NOUN .conj
            -- AI 层级原文：名词短语·修饰｜其他公民的
            | NOUN .adjunction
              -- AI 层级原文：名词短语｜其他公民
              | NOUN
                | DET "其他" =>
                    model_word distinct : (ObjectId → ObjectId → Bool) := (fun a b => a != b) =>
                      { explanation := "受损公民须异于行使者。", value := .term distinct }
                | NOUN "公民" =>
                    use_term protectListedOwnership.citizenTerm =>
                      model_word otherCitizen : ObjectId := exerciseLimits.citizen =>
                        { explanation := "独立核对受损人的公民身份。", value := .term otherCitizen }
              | PART "的",
                { explanation := "限定受保护的自由和权利的归属。", value := .term exerciseLimits.otherCitizen }
            -- AI 层级原文：名词短语｜合法的自由和权利
            | NOUN
              -- AI 层级原文：形容词短语·修饰｜合法的
              | ADJ .adjunction
                | ADJ "合法" =>
                    model_word lawful : ObjectId := protectOverseas.lawful =>
                      { explanation := "同时限定其他公民的自由和权利，不扩及前组利益。", value := .term lawful }
                | PART "的",
                  { explanation := "修饰后接的并列短语。", value := .term exerciseLimits.lawful }
              -- AI 层级原文：名词短语｜自由和权利
              | NOUN collect_selected personalTargets
                | NOUN "自由" =>
                    use_term exerciseLimits.freedomTerm =>
                      model_word otherFreedom : ObjectId := exerciseLimits.freedom =>
                        { explanation := "他人的自由，独立于本次行使的对象。", value := .term otherFreedom }
                | CCONJ "和" =>
                    ClauseTree.word { explanation := "两类对象各自核对合法性。", value := .term exerciseLimits.personalTargets }
                | NOUN "权利" .conj =>
                    use_term exerciseLimits.rightTerm =>
                      model_word otherRight : ObjectId := exerciseLimits.entitlement =>
                        { explanation := "他人的权利亦受合法限定。", value := .term otherRight }
      , { formalization := fun node =>
          model_phrase root_field restriction :
            (CnLaw.RulePair.Rule (FactStatus × FactStatus × ObjectId × FactStatus)
              (NKind × ObjectId × List ObjectId × List ObjectId) FactStatus) :=
            { applies := fun (scope, citizenStatus, kind, exercised) =>
                if exerciseLimits.kinds.contains kind then scope.and (citizenStatus.and exercised) else .negated
              blocked := fun _ => .negated
              effect := (exerciseLimits.ban, exerciseLimits.harm, exerciseLimits.holders, exerciseLimits.personalTargets) } =>
          model_phrase limitAt :=
            (fun (event actor kind other : ObjectId) (scope : FactStatus)
                (identity : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
                (action : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
                (valid : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
                (damage : ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) =>
              let due := restriction.activeStatus
                (scope, identity event actor country citizen, kind, action event actor exercise kind)
              let (_, act, interests, personal) := restriction.effect
              let affected := if distinct actor other then identity event other country otherCitizen else FactStatus.negated
              let injury := damage event actor kind act
              (due, interests.map (fun owner => (owner, due.and (injury owner interest))),
                personal.map fun target =>
                  (target, due.and (affected.and ((valid event other lawful target).and (injury other target)))))) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.ExerciseLimits

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«051-ExerciseLimits»
import CnLawNational.N.Constitution.S001.Part001

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.ExerciseLimits
private def sentences := article51.reviewProjection.sentences
#guard sentences.length == 6
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
open exerciseLimits
private def national51 := CnLawNational.N.Constitution.S001.i_118.rules
#guard national51.map (·.quote) == (sentences.map (·.source.quotation)).eraseDups
#guard national51.map (·.kind) == [exerciseLimits.model.expected.restriction.effect.1]
#guard sentences.all fun row =>
  let parts := row.tree.subtrees.map fun n => n.children.map (String.join ∘ Tree.tokens)
  parts.contains ["中华人民共和国公民","在行使自由和权利的时候","，",
    "不得损害国家的、社会的、集体的利益和其他公民的合法的自由和权利","。"] &&
  parts.contains ["行使","自由和权利"] &&
  parts.contains ["国家的","、","社会的","、","集体的"] &&
  parts.contains ["国家的、社会的、集体的","利益"] &&
  parts.contains ["国家的、社会的、集体的利益","和","其他公民的合法的自由和权利"] &&
  parts.contains ["其他公民的","合法的自由和权利"] &&
  parts.contains ["合法的","自由和权利"] && parts.count ["自由","和","权利"] == 2

private def event51 : ObjectId := ⟨"event"⟩
private def actor51 : ObjectId := ⟨"actor"⟩
private def victim51 : ObjectId := ⟨"victim"⟩
private def missing51 : ObjectId := ⟨"unrelated"⟩
private def known51 (ok : Bool) : FactStatus := if ok then .established else .undetermined
private def statuses51 : List FactStatus := [.established,.negated,.undetermined]
private def owners51 : List ObjectId :=
  [⟨GeneralPrinciple.stateNature.subject.id.key⟩, RetirementAndSupport.protectRetiredLife.society, collective]
private def types51 := [freedom, OverseasChinese.protectOverseas.right]
#guard holders == owners51 && holders.eraseDups.length == 3
#guard kinds == types51 && personalTargets == types51 && freedom != entitlement
#guard citizen == PrivateProperty.protectListedOwnership.citizen && otherCitizen == citizen
#guard interest == OverseasChinese.protectOverseas.interest && lawful == OverseasChinese.protectOverseas.lawful
private def citizen51 (e person org category : ObjectId) :=
  known51 (e == event51 && [actor51,victim51].contains person &&
    org == GeneralPrinciple.stateNature.subject.id && category == citizen)
private def query51 (kind other owner target : ObjectId) (exercised valid injury : FactStatus) :=
  limitAt event51 actor51 kind other .established citizen51
    (fun e p step item => if e == event51 && p == actor51 && step == exercise && item == kind
      then exercised else .undetermined)
    (fun e p criterion item => if e == event51 && p == victim51 && criterion == lawful && item == target
      then valid else .undetermined)
    (fun e p item step who what =>
      if e == event51 && p == actor51 && item == kind && step == harm && who == owner && what == target
      then injury else .undetermined)

-- 合法性缺证或明确否定均不改变国家、社会、集体利益的判定。
#guard types51.all fun k => owners51.all fun owner => statuses51.all fun injury =>
  statuses51.all fun valid =>
    let (due, publicCases, _) := query51 k victim51 owner interest .established valid injury
    due == .established && publicCases == owners51.map fun x =>
      (x, if x == owner then injury else .undetermined)
#guard types51.all fun k => types51.all fun t => statuses51.all fun injury =>
  statuses51.all fun valid => statuses51.all fun exercised =>
    let (due, _, hits) := query51 k victim51 victim51 t exercised valid injury
    due == exercised && hits == types51.map fun x =>
      (x, exercised.and (if x == t then valid.and injury else .undetermined))
#guard (query51 freedom actor51 actor51 entitlement .established .established .established).2.2.all
  (·.2 == .negated)
#guard (query51 interest victim51 state interest .established .established .established).1 == .negated
#guard (limitAt event51 actor51 freedom victim51 .established (fun _ _ _ _ => .negated)
  (fun _ _ _ _ => .established) (fun _ _ _ _ => .established)
  (fun _ _ _ _ _ _ => .established)).1 == .negated

-- 对应的是权利存在、另一个人、另一次行使或另一类行使的事实，均不能拼入本案。
#guard (limitAt event51 actor51 entitlement victim51 .established citizen51
  (fun _ _ step _ => known51 (step == entitlement)) (fun _ _ _ _ => .established)
  (fun _ _ _ _ _ _ => .established)).1 == .undetermined
#guard [(missing51,actor51,freedom),(event51,missing51,freedom),(event51,actor51,entitlement)].all
  fun key =>
    let (due, pubHits, personalHits) := limitAt event51 actor51 freedom victim51 .established citizen51
      (fun _ _ _ _ => .established) (fun _ _ _ _ => .established)
      (fun e p item _ _ _ => known51 ((e,p,item) == key))
    due == .established && (pubHits ++ personalHits).all (·.2 == .undetermined)
#guard (limitAt event51 missing51 freedom victim51 .established citizen51
  (fun _ _ _ _ => .established) (fun _ _ _ _ => .established)
  (fun _ _ _ _ _ _ => .established)).1 == .undetermined
#guard (query51 freedom missing51 state interest .established .undetermined .established).1 == .established
#guard (limitAt event51 actor51 freedom missing51 .established citizen51
  (fun _ _ _ _ => .established) (fun _ _ _ _ => .established)
  (fun _ _ _ _ _ _ => .established)).2.2.all (·.2 == .undetermined)
CNLAW-END-TESTS -/
