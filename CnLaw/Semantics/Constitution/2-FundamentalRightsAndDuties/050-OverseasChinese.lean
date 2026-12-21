import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»

/-!
# 华侨、归侨和侨眷的权利与利益

「正当」与「合法」各限于所在的保护分句。按人、事项、身份和保护对象
分别取证，不在本条推定身份取得条件，也不把保护职责当作已经履行。
-/

namespace CnLaw.Semantics.Constitution.OverseasChinese

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)

formalized_article article50
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜中华人民共和国保护华侨的正当的权利和利益，保护归侨和侨眷的合法的权利和利益。
  | S protectOverseas source 50 "1"
    | PROPN "中华人民共和国" =>
        use_term stateNature.prcTerm =>
          model_word country : ObjectId := stateNature.subject.id =>
            { explanation := "两个保护分句共用的国家主体。", value := .term country }
    -- AI 层级原文：动词短语｜保护华侨的正当的权利和利益，保护归侨和侨眷的合法的权利和利益
    | VERB
      -- AI 层级原文：动词短语｜保护华侨的正当的权利和利益
      | VERB
        | VERB "保护" =>
            model_word abroadDuty : NKind := .duty =>
              { explanation := "保护华侨的正当权利与利益。", value := .term abroadDuty }
        -- AI 层级原文：名词短语｜华侨的正当的权利和利益
        | NOUN
          -- AI 层级原文：名词短语·修饰｜华侨的
          | NOUN .adjunction
            | NOUN "华侨" export_term overseasTerm =>
                model_word overseas : ObjectId := ⟨"cn.constitution.art50.overseas"⟩ =>
                  { explanation := "首个保护分句的权利和利益归属者。", value := .term overseas }
            | PART "的",
              { explanation := "限定两类保护对象的归属。", value := .term protectOverseas.overseas }
          -- AI 层级原文：名词短语｜正当的权利和利益
          | NOUN
            -- AI 层级原文：形容词短语·修饰｜正当的
            | ADJ .adjunction
              | ADJ "正当" =>
                  model_word legitimate : ObjectId := ⟨"cn.constitution.art50.legitimate"⟩ =>
                    { explanation := "华侨的权利和利益均受此限定。", value := .term legitimate }
              | PART "的",
                { explanation := "修饰整个并列短语。", value := .term protectOverseas.legitimate }
            -- AI 层级原文：名词短语｜权利和利益
            | NOUN collect_selected abroadObjects
              | NOUN "权利" =>
                  model_word right : ObjectId := ⟨"cn.constitution.art50.right"⟩ =>
                    { explanation := "权利存否不由利益推定。", value := .term right }
              | CCONJ "和" =>
                  ClauseTree.word { explanation := "并列两类保护对象。", value := .term protectOverseas.abroadObjects }
              | NOUN "利益" .conj =>
                  model_word interest : ObjectId := ⟨"cn.constitution.art50.interest"⟩ =>
                    { explanation := "利益与权利分别取证。", value := .term interest }
        , { formalization := fun node =>
            model_phrase root_field abroadRule :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus × FactStatus)
                (NKind × List ObjectId × ObjectId × List ObjectId) FactStatus) :=
              { applies := fun (scope, actor, member, qualified) =>
                  scope.and (actor.and (member.and qualified))
                blocked := fun _ => .negated
                effect := (protectOverseas.abroadDuty, [protectOverseas.overseas],
                  protectOverseas.legitimate, protectOverseas.abroadObjects) } => node }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜保护归侨和侨眷的合法的权利和利益
      | VERB .conj
        | VERB "保护" =>
            model_word domesticDuty : NKind := protectOverseas.abroadDuty =>
              { explanation := "保护归侨和侨眷的合法权利与利益。", value := .term domesticDuty }
        -- AI 层级原文：名词短语｜归侨和侨眷的合法的权利和利益
        | NOUN
          -- AI 层级原文：名词短语·修饰｜归侨和侨眷的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜归侨和侨眷
            | NOUN collect_selected groups
              | NOUN "归侨" export_term returneeTerm =>
                  model_word returnee : ObjectId := ⟨"cn.constitution.art50.returnee"⟩ =>
                    { explanation := "归侨身份须单独取证。", value := .term returnee }
              | CCONJ "和" =>
                  ClauseTree.word { explanation := "归侨与侨眷并列，不要求一人兼具两种身份。", value := .term protectOverseas.groups }
              | NOUN "侨眷" .conj export_term relativeTerm =>
                  model_word relative : ObjectId := ⟨"cn.constitution.art50.relative"⟩ =>
                    { explanation := "侨眷身份不能由归侨身份直接推出。", value := .term relative }
            | PART "的",
              { explanation := "限定两类保护对象的归属。", value := .term protectOverseas.groups }
          -- AI 层级原文：名词短语｜合法的权利和利益
          | NOUN
            -- AI 层级原文：形容词短语·修饰｜合法的
            | ADJ .adjunction
              | ADJ "合法" =>
                  model_word lawful : ObjectId := ⟨"cn.constitution.art50.lawful"⟩ =>
                    { explanation := "归侨和侨眷的权利和利益均受此限定。", value := .term lawful }
              | PART "的",
                { explanation := "修饰整个并列短语。", value := .term protectOverseas.lawful }
            -- AI 层级原文：名词短语｜权利和利益
            | NOUN collect_selected domesticObjects
              | NOUN "权利" =>
                  model_word localRight : ObjectId := protectOverseas.right =>
                    { explanation := "权利存否不由利益推定。", value := .term localRight }
              | CCONJ "和" =>
                  ClauseTree.word { explanation := "并列两类保护对象。", value := .term protectOverseas.domesticObjects }
              | NOUN "利益" .conj =>
                  model_word localInterest : ObjectId := protectOverseas.interest =>
                    { explanation := "利益与权利分别取证。", value := .term localInterest }
        , { formalization := fun node =>
            model_phrase root_field domesticRule :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus × FactStatus)
                (NKind × List ObjectId × ObjectId × List ObjectId) FactStatus) :=
              { protectOverseas.abroadRule with
                effect := (protectOverseas.domesticDuty, protectOverseas.groups,
                  protectOverseas.lawful, protectOverseas.domesticObjects) } => node }
      , { formalization := fun node =>
          model_phrase protectionAt :=
            (fun (event person : ObjectId) (scope : FactStatus) (actor : ObjectId → FactStatus)
                (member : ObjectId → ObjectId → ObjectId → FactStatus)
                (qualified : ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
                (observed : ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) =>
              [abroadRule, domesticRule].flatMap fun rule =>
                let (_, holders, criterion, targets) := rule.effect
                holders.flatMap fun group => targets.map fun target =>
                  let due := rule.activeStatus (scope, actor country, member event person group,
                    qualified event person group criterion target)
                  (group, target, due, observed event country person group target)) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.OverseasChinese

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«050-OverseasChinese»
import CnLawNational.N.Constitution.S001.Part001

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.OverseasChinese
private def sentences := article50.reviewProjection.sentences
#guard sentences.length == 6
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
open protectOverseas

-- i_117 只有一项合并义务。分支的受益人、限定和取证范围由下文分别核验。
private def national50 := CnLawNational.N.Constitution.S001.i_117.rules
#guard national50.map (·.quote) == (sentences.map (·.source.quotation)).eraseDups
#guard national50.map (·.kind) == [protectOverseas.model.expected.abroadRule.effect.1]
#guard protectOverseas.model.expected.domesticRule.effect.1 == .duty
#guard sentences.all fun row =>
  let parts := row.tree.subtrees.map fun n => n.children.map (String.join ∘ Tree.tokens)
  parts.contains ["保护","华侨的正当的权利和利益"] &&
    parts.contains ["华侨的","正当的权利和利益"] &&
    parts.contains ["正当的","权利和利益"] &&
    parts.contains ["保护","归侨和侨眷的合法的权利和利益"] &&
    parts.contains ["归侨和侨眷的","合法的权利和利益"] &&
    parts.contains ["归侨","和","侨眷"] && parts.contains ["合法的","权利和利益"] &&
    parts.count ["权利","和","利益"] == 2

private def event50 : ObjectId := ⟨"event"⟩
private def person50 : ObjectId := ⟨"claimant"⟩
private def actual50 (ok : Bool) : FactStatus := if ok then .established else .undetermined
private def state50 (actor : OrgId) := actual50 (actor == GeneralPrinciple.stateNature.subject.id)
private def statuses50 : List FactStatus := [.established,.negated,.undetermined]
private def cases50 := [(overseas, legitimate), (returnee, lawful), (relative, lawful)]
private def objects50 := [protectOverseas.right, interest]
#guard (cases50.map Prod.fst).eraseDups.length == 3 && legitimate != lawful &&
  protectOverseas.right != interest

-- 每次只给一个身份、一个限定下的一项权利或利益提供证据。
private def test50 (holder criterion item : ObjectId) (membership qualification performance : FactStatus) :=
  protectionAt event50 person50 .established state50
    (fun e p k => if e == event50 && p == person50 && k == holder then membership else .undetermined)
    (fun e p k q t => if e == event50 && p == person50 && k == holder && q == criterion &&
      t == item then qualification else .undetermined)
    (fun e a p k t => if e == event50 && state50 a == .established && p == person50 &&
      k == holder && t == item then performance else .undetermined)

#guard cases50.all fun (holder, criterion) => objects50.all fun item =>
  statuses50.all fun m => statuses50.all fun q => statuses50.all fun performed =>
    test50 holder criterion item m q performed ==
      cases50.flatMap fun (group, _) => objects50.map fun target =>
        let who := if holder == group then m else FactStatus.undetermined
        let here := holder == group && item == target
        (group, target, who.and (if here then q else .undetermined),
          if here then performed else .undetermined)

#guard cases50.all fun (holder, criterion) => objects50.all fun item =>
  let wrong := if criterion == lawful then legitimate else lawful
  (test50 holder wrong item .established .established .undetermined).all
    (fun (_, _, due, _) => due == .undetermined)

-- 两种身份都成立时，归侨的合法性和实际保护证据均不能转给侨眷。
#guard (protectionAt event50 person50 .established state50
    (fun _ _ _ => .established) (fun _ _ k _ _ => actual50 (k == returnee))
    (fun _ _ _ k _ => actual50 (k == returnee))).all
      (fun (k, _, due, doneStatus) => due == actual50 (k == returnee) && doneStatus == actual50 (k == returnee))
#guard (protectionAt event50 person50 .established (fun _ => .negated)
    (fun _ _ _ => .established) (fun _ _ _ _ _ => .established)
    (fun _ _ _ _ _ => .undetermined)).all (fun (_, _, due, _) => due == .negated)
#guard (protectionAt event50 person50 .established state50
    (fun _ _ _ => .established) (fun _ _ _ _ _ => .undetermined)
    (fun _ _ _ _ _ => .established)).all (fun (_, _, due, _) => due == .undetermined)
CNLAW-END-TESTS -/
