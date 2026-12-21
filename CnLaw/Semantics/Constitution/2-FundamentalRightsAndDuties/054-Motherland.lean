import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«029-NationalDefense»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«050-OverseasChinese»

/-!
# 公民维护祖国安全、荣誉和利益的义务与禁令

两次「祖国的」分别统摄其后三项。维护的履行与危害行为各凭证据判断，
未履行不直接证明有危害行为，未查明危害行为也不证明已经履行。
本条没有给出具体处罚。第四十条的通信检查事由不能代替本条的行为事实。
-/

namespace CnLaw.Semantics.Constitution.Motherland

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.PrivateProperty (protectListedOwnership)
open CnLaw.Semantics.Constitution.NationalDefense (constitutionalMissions)
open CnLaw.Semantics.Constitution.OverseasChinese (protectOverseas)

formalized_article article54
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜中华人民共和国公民有维护祖国的安全、荣誉和利益的义务，不得有危害祖国的安全、荣誉和利益的行为。
  | S safeguardHomeland source 54 "1"
    -- AI 层级原文：名词短语｜中华人民共和国公民
    | NOUN
      | PROPN "中华人民共和国" =>
          use_term stateNature.prcTerm =>
            model_word country : ObjectId := stateNature.subject.id =>
              { explanation := "限定两分句共用的公民主体。", value := .term country }
      | NOUN "公民" =>
          use_term protectListedOwnership.citizenTerm =>
            model_word citizen : ObjectId := protectListedOwnership.citizen =>
              { explanation := "公民个人的义务，不引入武装力量的主体条件。", value := .term citizen }
    -- AI 层级原文：动词短语｜有维护祖国的安全、荣誉和利益的义务，不得有危害祖国的安全、荣誉和利益的行为
    | VERB
      -- AI 层级原文：动词短语｜有维护祖国的安全、荣誉和利益的义务
      | VERB
        | VERB "有",
          { explanation := "义务归于前述公民。", value := .term safeguardHomeland.obligation }
        -- AI 层级原文：名词短语｜维护祖国的安全、荣誉和利益的义务
        | NOUN
          -- AI 层级原文：动词短语·修饰｜维护祖国的安全、荣誉和利益的
          | VERB .adjunction
            -- AI 层级原文：动词短语｜维护祖国的安全、荣誉和利益
            | VERB
              | VERB "维护" =>
                  model_word maintain : ObjectId := ⟨"cn.constitution.art54.maintain"⟩ =>
                    { explanation := "对每个对象分别判断维护行为。", value := .term maintain }
              -- AI 层级原文：名词短语｜祖国的安全、荣誉和利益
              | NOUN
                -- AI 层级原文：名词短语·修饰｜祖国的
                | NOUN .adjunction
                  | NOUN "祖国" export_term homelandTerm =>
                      model_word homeland : ObjectId := constitutionalMissions.homeland =>
                        { explanation := "复用第二十九条保卫祖国的对象，不移入其行为或主体。", value := .term homeland }
                  | PART "的",
                    { explanation := "共同限定安全、荣誉和利益。", value := .term safeguardHomeland.homeland }
                -- AI 层级原文：名词短语｜安全、荣誉和利益
                | NOUN collect_selected maintainedAspects
                  | NOUN "安全" =>
                      model_word security : ObjectId := ⟨"cn.constitution.art54.security"⟩ =>
                        { explanation := "安全由祖国限定，不直接套用通信检查的国家安全事由。", value := .term security }
                  | PUNCT "、"
                  | NOUN "荣誉" .conj =>
                      model_word honor : ObjectId := ⟨"cn.constitution.art54.honor"⟩ =>
                        { explanation := "荣誉与安全、利益分别取证。", value := .term honor }
                  | CCONJ "和" =>
                      ClauseTree.word { explanation := "三项并列，连接后两项。", value := .term safeguardHomeland.maintainedAspects }
                  | NOUN "利益" .conj =>
                      model_word interest : ObjectId := protectOverseas.interest =>
                        { explanation := "利益归属祖国，不是公民的个人利益。", value := .term interest }
            | PART "的",
              { explanation := "整个动宾短语给出义务内容。", value := .term safeguardHomeland.maintain }
          | NOUN "义务" =>
              model_word obligation : NKind := .duty =>
                { explanation := "维护三方面是本条的肯定义务。", value := .term obligation }
        , { formalization := fun node =>
            model_phrase root_field positive :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus)
                (NKind × ObjectId × ObjectId × List ObjectId) FactStatus) :=
              { applies := fun (scope, member) => scope.and member
                blocked := fun _ => .negated
                effect := (safeguardHomeland.obligation, safeguardHomeland.maintain,
                  safeguardHomeland.homeland, safeguardHomeland.maintainedAspects) } => node }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜不得有危害祖国的安全、荣誉和利益的行为
      | VERB .conj
        | AUX "不得" =>
            model_word ban : NKind := .prohibition =>
              { explanation := "否定有危害行为，未限定为已经造成实际损失。", value := .term ban }
        | VERB "有",
          { explanation := "禁令指向有该类行为。", value := .term safeguardHomeland.endanger }
        -- AI 层级原文：名词短语｜危害祖国的安全、荣誉和利益的行为
        | NOUN
          -- AI 层级原文：动词短语·修饰｜危害祖国的安全、荣誉和利益的
          | VERB .adjunction
            -- AI 层级原文：动词短语｜危害祖国的安全、荣誉和利益
            | VERB
              | VERB "危害" =>
                  model_word endanger : ObjectId := ⟨"cn.constitution.art54.endanger"⟩ =>
                    { explanation := "对每个对象分别判断危害行为。", value := .term endanger }
              -- AI 层级原文：名词短语｜祖国的安全、荣誉和利益
              | NOUN
                -- AI 层级原文：名词短语·修饰｜祖国的
                | NOUN .adjunction
                  | NOUN "祖国" =>
                      use_term safeguardHomeland.homelandTerm =>
                        model_word endangered : ObjectId := safeguardHomeland.homeland =>
                          { explanation := "与前分句的归属者相同。", value := .term endangered }
                  | PART "的",
                    { explanation := "共同限定安全、荣誉和利益。", value := .term safeguardHomeland.endangered }
                -- AI 层级原文：名词短语｜安全、荣誉和利益
                | NOUN collect_selected endangeredAspects
                  | NOUN "安全" =>
                      model_word riskSecurity : ObjectId := safeguardHomeland.security =>
                        { explanation := "安全由祖国限定，不直接套用通信检查的国家安全事由。", value := .term riskSecurity }
                  | PUNCT "、"
                  | NOUN "荣誉" .conj =>
                      model_word riskHonor : ObjectId := safeguardHomeland.honor =>
                        { explanation := "荣誉与安全、利益分别取证。", value := .term riskHonor }
                  | CCONJ "和" =>
                      ClauseTree.word { explanation := "三项并列，连接后两项。", value := .term safeguardHomeland.endangeredAspects }
                  | NOUN "利益" .conj =>
                      model_word riskInterest : ObjectId := safeguardHomeland.interest =>
                        { explanation := "利益归属祖国，不是公民的个人利益。", value := .term riskInterest }
            | PART "的",
              { explanation := "整个动宾短语限定行为。", value := .term safeguardHomeland.endanger }
          | NOUN "行为",
            { explanation := "以危害行为本身为核对单位，不从义务未履行反推。", value := .term safeguardHomeland.endanger }
        , { formalization := fun node =>
            model_phrase root_field negative :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus)
                (NKind × ObjectId × ObjectId × List ObjectId) FactStatus) :=
              { safeguardHomeland.positive with
                effect := (safeguardHomeland.ban, safeguardHomeland.endanger,
                  safeguardHomeland.endangered, safeguardHomeland.endangeredAspects) } => node }
      , { formalization := fun node =>
          model_phrase assessAt :=
            (fun (event person : ObjectId) (scope : FactStatus)
                (identity : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
                (observed : ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) =>
              let facts := (scope, identity event person country citizen)
              [positive, negative].flatMap fun rule =>
                let (kind, action, owner, aspects) := rule.effect
                let applicable := rule.activeStatus facts
                aspects.map fun aspect =>
                  (kind, aspect, applicable, observed event person action owner aspect)) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.Motherland

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«054-Motherland»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«040-CommunicationsProtection»
import CnLawNational.N.Constitution.S001.Part001

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.Motherland
private def sentences := article54.reviewProjection.sentences
#guard sentences.length == 6
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
open safeguardHomeland

-- 独立记录按分句拆出两个模态，不给出六个对象分支各自的证据。
private def national54 := CnLawNational.N.Constitution.S001.i_121.rules
#guard (sentences.map (·.source.quotation)).eraseDups ==
  [String.intercalate "，" (national54.map (·.quote))]
#guard national54.map (·.kind) ==
  [safeguardHomeland.model.expected.positive.effect.1, safeguardHomeland.model.expected.negative.effect.1]
#guard sentences.all fun row =>
  let parts := row.tree.subtrees.map fun n => n.children.map (String.join ∘ Tree.tokens)
  parts.contains ["中华人民共和国公民","有维护祖国的安全、荣誉和利益的义务，不得有危害祖国的安全、荣誉和利益的行为","。"] &&
  parts.contains ["有维护祖国的安全、荣誉和利益的义务","，","不得有危害祖国的安全、荣誉和利益的行为"] &&
  parts.contains ["不得","有","危害祖国的安全、荣誉和利益的行为"] &&
  parts.contains ["维护","祖国的安全、荣誉和利益"] &&
  parts.contains ["危害","祖国的安全、荣誉和利益"] &&
  parts.count ["祖国的","安全、荣誉和利益"] == 2 && parts.count ["祖国","的"] == 2 &&
  parts.count ["安全","、","荣誉","和","利益"] == 2

private def event54 : ObjectId := ⟨"event"⟩
private def person54 : ObjectId := ⟨"person"⟩
private def other54 : ObjectId := ⟨"other"⟩
private def statuses54 : List FactStatus := [.established,.negated,.undetermined]
private def objects54 : List ObjectId :=
  [⟨"cn.constitution.art54.security"⟩,⟨"cn.constitution.art54.honor"⟩,OverseasChinese.protectOverseas.interest]
private def actions54 : List (NKind × ObjectId) :=
  [(.duty, ⟨"cn.constitution.art54.maintain"⟩), (.prohibition, ⟨"cn.constitution.art54.endanger"⟩)]
#guard maintainedAspects == objects54 && endangeredAspects == objects54
#guard homeland == NationalDefense.constitutionalMissions.homeland && endangered == homeland
private def member54 (s : FactStatus) (e p : ObjectId) (org : OrgId) (group : ObjectId) :=
  if e == event54 && p == person54 && org == GeneralPrinciple.stateNature.subject.id &&
    group == PrivateProperty.protectListedOwnership.citizen then s else .undetermined
private def evidence54 (e p step owner item : ObjectId) (s : FactStatus)
    (event actor action recipient target : ObjectId) :=
  if (event,actor,action,recipient,target) == (e,p,step,owner,item) then s else .undetermined

-- 一次只提供一项证据；缺证、否定以及义务与禁令两侧不能彼此替代。
#guard actions54.all fun (_, step) => objects54.all fun item =>
  statuses54.all fun member => statuses54.all fun status =>
    assessAt event54 person54 .established (member54 member)
      (evidence54 event54 person54 step homeland item status) ==
      actions54.flatMap fun (kind, action) => objects54.map fun target =>
        (kind, target, member, if step == action && item == target then status else .undetermined)
#guard actions54.all fun (_, step) => objects54.all fun item =>
  [(other54,person54,homeland),(event54,other54,homeland),(event54,person54,other54)].all fun (e,p,owner) =>
    (assessAt event54 person54 .established (member54 .established)
      (evidence54 e p step owner item .established)).all
        (fun (_, _, applies, actual) => applies == .established && actual == .undetermined)
#guard (assessAt event54 person54 .negated (member54 .established)
  (fun _ _ _ _ _ => .undetermined)).all (fun (_, _, applies, _) => applies == .negated)

-- 第四十条的国家安全是通信检查的事由，不能仅凭该事由替代本条任一项行为证据。
#guard actions54.all fun (_, step) =>
  (assessAt event54 person54 .established (member54 .established)
    (evidence54 event54 person54 step homeland
      CommunicationsProtection.noCommunicationInterference.nationalSecurity .established)).all
      (fun (_, _, _, actual) => actual == .undetermined)
CNLAW-END-TESTS -/
