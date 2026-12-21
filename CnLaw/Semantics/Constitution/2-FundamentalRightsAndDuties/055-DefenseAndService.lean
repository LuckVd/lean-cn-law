import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«029-NationalDefense»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«054-Motherland»

/-!
# 保卫祖国、抵抗侵略的职责和依法服兵役、参加民兵组织的义务

沿用第二十九条的行为及对象，不移入武装力量这一主体。第二款按「依照法律」
共同限定两个并列行为读取。一般义务不确定个人役别、履行事实或处罚。
-/

namespace CnLaw.Semantics.Constitution.DefenseAndService

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.PrivateProperty (protectListedOwnership)
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.NationalDefense (constitutionalMissions)
open CnLaw.Semantics.Constitution.Motherland (safeguardHomeland)

formalized_article article55
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜保卫祖国、抵抗侵略是中华人民共和国每一个公民的神圣职责。
  | S defense source 55 "1"
    -- AI 层级原文：动词短语｜保卫祖国、抵抗侵略
    | VERB collect_selected actions
      -- AI 层级原文：动词短语｜保卫祖国
      | VERB
        | VERB "保卫" =>
            model_word protect : ObjectId := constitutionalMissions.protectCountry =>
              { explanation := "行为同第二十九条，在本款归于每一个公民。", value := .term protect }
        | NOUN "祖国" =>
            use_term safeguardHomeland.homelandTerm =>
              model_word homeland : ObjectId := safeguardHomeland.homeland =>
                { explanation := "沿用第五十四条的祖国，不移用其维护行为。", value := .term homeland }
      | PUNCT "、"
      -- AI 层级原文：动词短语｜抵抗侵略
      | VERB .conj
        | VERB "抵抗" =>
            model_word resist : ObjectId := constitutionalMissions.resistance =>
              { explanation := "抵抗针对侵略。", value := .term resist }
        | NOUN "侵略" =>
            model_word aggression : ObjectId := constitutionalMissions.resist =>
              { explanation := "不从职责断定侵略已经发生。", value := .term aggression }
    -- AI 层级原文：动词短语｜是中华人民共和国每一个公民的神圣职责
    | VERB
      | VERB "是" =>
          model_word kind : NKind := .duty =>
            { explanation := "将前述两项行为归为公民的规范责任。", value := .term kind }
      -- AI 层级原文：名词短语｜中华人民共和国每一个公民的神圣职责
      | NOUN
        -- AI 层级原文：名词短语·修饰｜中华人民共和国每一个公民的
        | NOUN .adjunction
          -- AI 层级原文：名词短语｜中华人民共和国每一个公民
          | NOUN
            | PROPN "中华人民共和国" =>
                use_term stateNature.prcTerm =>
                  model_word country : ObjectId := stateNature.subject.id =>
                    { explanation := "限定公民身份。", value := .term country }
            -- AI 层级原文：名词短语｜每一个公民
            | NOUN
              | DET "每一个" =>
                  model_word eachCitizen : CnLaw.LegalModel.ScopeQuantifier := .universal =>
                    { explanation := "逐一指向公民，不限于特定机构成员。", value := .term eachCitizen }
              | NOUN "公民" =>
                  use_term protectListedOwnership.citizenTerm =>
                    model_word citizen : ObjectId := protectListedOwnership.citizen =>
                      { explanation := "两项行为的共同主体。", value := .term citizen }
          | PART "的",
            { explanation := "标记规范责任的承担者。", value := .term defense.citizen }
        -- AI 层级原文：名词短语｜神圣职责
        | NOUN
          | ADJ "神圣" .amod =>
              model_word attributeOfDuty : ObjectId := ⟨"cn.constitution.art55.sacred"⟩ =>
                { explanation := "保留原文评价，不以评价确定个案法律后果。", value := .term attributeOfDuty }
          | NOUN "职责" =>
              model_word responsibility : ObjectId := ⟨"cn.constitution.art55.defenseDuty"⟩ =>
                { explanation := "保留本款规范名称。", value := .term responsibility }
      , { formalization := fun node =>
          model_phrase root_field defenseRule :
            (CnLaw.RulePair.Rule (FactStatus × FactStatus)
              (NKind × ObjectId × ObjectId × CnLaw.LegalModel.ScopeQuantifier ×
                List (ObjectId × ObjectId)) FactStatus) :=
            { applies := fun (scope, member) => scope.and member
              blocked := fun _ => .negated
              effect := (defense.kind, defense.attributeOfDuty, defense.responsibility,
                defense.eachCitizen, defense.actions) } =>
          model_phrase defenseAt :=
            (fun (event person : ObjectId) (scope : FactStatus)
                (identity : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
                (observed : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) =>
              let (mode, quality, duty, quantifier, pairs) := defenseRule.effect
              let applies := defenseRule.activeStatus (scope, identity event person country citizen)
              (mode, quality, duty, quantifier, pairs.map fun (act, target) =>
                (act, target, applies, observed event person act target))) => node }
    | PUNCT "。"
  -- AI 层级原文：句子｜依照法律服兵役和参加民兵组织是中华人民共和国公民的光荣义务。
  | S legalService source 55 "2"
    -- AI 层级原文：动词短语｜依照法律服兵役和参加民兵组织
    | VERB
      -- AI 层级原文：介词短语·修饰｜依照法律
      | ADP .adjunction
        | ADP "依照",
          { explanation := "法律依据覆盖服兵役与参加民兵组织。", value := .term legalService.law }
        | NOUN "法律" =>
            use_term constitutionalSupremacy.nationalLawTerm =>
              model_word law : ObjectId := constitutionalSupremacy.nationalLaw =>
                { explanation := "具体适用哪一规定须另行取证。", value := .term law }
      -- AI 层级原文：动词短语｜服兵役和参加民兵组织
      | VERB collect_selected actions
        -- AI 层级原文：动词短语｜服兵役
        | VERB
          | VERB "服" =>
              model_word serve : ObjectId := ⟨"cn.constitution.art55.serve"⟩ =>
                { explanation := "仅指服兵役这一行为。", value := .term serve }
          | NOUN "兵役" export_term serviceTerm =>
              model_word service : ObjectId := ⟨"cn.constitution.art55.service"⟩ =>
                { explanation := "不在此区分役种或确定服役条件。", value := .term service }
        | CCONJ "和" =>
            ClauseTree.word { explanation := "连接两个并列动宾短语。", value := .term legalService.actions }
        -- AI 层级原文：动词短语｜参加民兵组织
        | VERB .conj
          | VERB "参加" =>
              model_word join : ObjectId := ⟨"cn.constitution.art55.join"⟩ =>
                { explanation := "参加的对象为民兵组织。", value := .term join }
          | NOUN "民兵组织" export_term militiaTerm =>
              model_word militia : ObjectId := ⟨"cn.constitution.art55.militia"⟩ =>
                { explanation := "指所参加的组织，区别于兵役。", value := .term militia }
    -- AI 层级原文：动词短语｜是中华人民共和国公民的光荣义务
    | VERB
      | VERB "是" =>
          model_word kind : NKind := .duty =>
            { explanation := "将前述两项行为归为公民的规范责任。", value := .term kind }
      -- AI 层级原文：名词短语｜中华人民共和国公民的光荣义务
      | NOUN
        -- AI 层级原文：名词短语·修饰｜中华人民共和国公民的
        | NOUN .adjunction
          -- AI 层级原文：名词短语｜中华人民共和国公民
          | NOUN
            | PROPN "中华人民共和国" =>
                use_term stateNature.prcTerm =>
                  model_word country : ObjectId := stateNature.subject.id =>
                    { explanation := "限定公民身份。", value := .term country }
            | NOUN "公民" =>
                use_term protectListedOwnership.citizenTerm =>
                  model_word citizen : ObjectId := protectListedOwnership.citizen =>
                    { explanation := "两项行为的共同主体。", value := .term citizen }
          | PART "的",
            { explanation := "标记规范责任的承担者。", value := .term legalService.citizen }
        -- AI 层级原文：名词短语｜光荣义务
        | NOUN
          | ADJ "光荣" .amod =>
              model_word attributeOfDuty : ObjectId := ⟨"cn.constitution.art55.honorable"⟩ =>
                { explanation := "保留原文评价，不以评价确定个案法律后果。", value := .term attributeOfDuty }
          | NOUN "义务" =>
              model_word responsibility : ObjectId := ⟨"cn.constitution.art55.obligation"⟩ =>
                { explanation := "保留本款规范名称。", value := .term responsibility }
      , { formalization := fun node =>
          model_phrase root_field serviceRule :
            (CnLaw.RulePair.Rule (FactStatus × FactStatus)
              (NKind × ObjectId × ObjectId × ObjectId × List (ObjectId × ObjectId)) FactStatus) :=
            { applies := fun (scope, member) => scope.and member
              blocked := fun _ => .negated
              effect := (legalService.kind, legalService.attributeOfDuty, legalService.responsibility,
                legalService.law, legalService.actions) } =>
          model_phrase serviceAt :=
            (fun (event person provision : ObjectId) (scope : FactStatus)
                (identity : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
                (applicable observed : ObjectId → ObjectId → ObjectId → ObjectId →
                  ObjectId → ObjectId → FactStatus) =>
              let (mode, quality, duty, basis, pairs) := serviceRule.effect
              let general := serviceRule.activeStatus (scope, identity event person country citizen)
              (mode, quality, duty, general, pairs.map fun (act, target) =>
                let required := general.and (applicable event person basis provision act target)
                (act, target, required, required.and (observed event person basis provision act target)))) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.DefenseAndService

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«055-DefenseAndService»
import CnLawNational.N.Constitution.S001.Part001

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.DefenseAndService
private def sentences := article55.reviewProjection.sentences
#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
open Motherland (safeguardHomeland)
open NationalDefense (constitutionalMissions)

-- 独立快照各款只有一项义务。比对引文、主体、整体行为和模态，分支另验。
private def national55 := CnLawNational.N.Constitution.S001.i_122.rules ++
  CnLawNational.N.Constitution.S001.i_123.rules
#guard (sentences.map (·.source.quotation)).eraseDups == national55.map (·.quote)
#guard national55.map (fun r => (r.kind, r.who, r.what)) ==
  [(defense.model.expected.defenseRule.effect.1,"中华人民共和国每一个公民","保卫祖国、抵抗侵略"),
   (legalService.model.expected.serviceRule.effect.1,"中华人民共和国公民","依照法律服兵役和参加民兵组织")]
#guard sentences.all fun row =>
  let parts := row.tree.subtrees.map fun n => n.children.map (String.join ∘ Tree.tokens)
  if row.source.provision.paragraph == "1" then
    parts.contains ["保卫祖国、抵抗侵略","是中华人民共和国每一个公民的神圣职责","。"] &&
    parts.contains ["保卫祖国","、","抵抗侵略"] && parts.contains ["保卫","祖国"] &&
    parts.contains ["抵抗","侵略"] && parts.contains ["每一个","公民"] &&
    parts.contains ["中华人民共和国每一个公民的","神圣职责"]
  else
    parts.contains ["依照法律服兵役和参加民兵组织","是中华人民共和国公民的光荣义务","。"] &&
    parts.contains ["依照法律","服兵役和参加民兵组织"] &&
    parts.contains ["服兵役","和","参加民兵组织"] && parts.contains ["服","兵役"] &&
    parts.contains ["参加","民兵组织"] && parts.contains ["中华人民共和国公民的","光荣义务"]

private def event55 : ObjectId := ⟨"event"⟩
private def person55 : ObjectId := ⟨"person"⟩
private def other55 : ObjectId := ⟨"other"⟩
private def provision55 : ObjectId := ⟨"provision"⟩
private def states55 : List FactStatus := [.established,.negated,.undetermined]
private def member55 (s : FactStatus) (e p : ObjectId) (org : OrgId) (group : ObjectId) :=
  if e == event55 && p == person55 && org == GeneralPrinciple.stateNature.subject.id &&
    group == PrivateProperty.protectListedOwnership.citizen then s else .undetermined
private def defensePairs := [(constitutionalMissions.protectCountry,safeguardHomeland.homeland),
  (constitutionalMissions.resistance,constitutionalMissions.resist)]
#guard states55.all fun member => (defensePairs ++
    [(safeguardHomeland.maintain,safeguardHomeland.homeland)]).all fun pair =>
  defense.defenseAt event55 person55 .established (member55 member)
    (fun e p a t => if (e,p,a,t) == (event55,person55,pair) then .established else .undetermined) ==
    (.duty,⟨"cn.constitution.art55.sacred"⟩,⟨"cn.constitution.art55.defenseDuty"⟩,.universal,
      defensePairs.map fun (a,t) =>
        (a,t,member,if (a,t) == pair then .established else .undetermined))

private def servicePairs : List (ObjectId × ObjectId) :=
  [(⟨"cn.constitution.art55.serve"⟩,⟨"cn.constitution.art55.service"⟩),
   (⟨"cn.constitution.art55.join"⟩,⟨"cn.constitution.art55.militia"⟩)]
private def statute55 := RuleOfLaw.constitutionalSupremacy.nationalLaw
private def evidence55 (ev actor law ref : ObjectId) (pair : ObjectId × ObjectId)
    (s : FactStatus) (e p l r a t : ObjectId) :=
  if (e,p,l,r,a,t) == (ev,actor,law,ref,pair) then s else .undetermined

-- 有行为证据也不能跳过法律适用。每次只给一支证据，另一支保持未知。
#guard servicePairs.all fun pair => states55.all fun member =>
  states55.all fun basis => states55.all fun fact =>
    let proof := evidence55 event55 person55 statute55 provision55 pair
    legalService.serviceAt event55 person55 provision55 .established (member55 member)
        (proof basis) (proof fact) ==
      (.duty,⟨"cn.constitution.art55.honorable"⟩,⟨"cn.constitution.art55.obligation"⟩,member,
        servicePairs.map fun (a,t) =>
          let due := member.and (if (a,t) == pair then basis else .undetermined)
          (a,t,due,due.and (if (a,t) == pair then fact else .undetermined)))
#guard servicePairs.all fun pair =>
  [(other55,person55,statute55,provision55),(event55,other55,statute55,provision55),
   (event55,person55,other55,provision55),(event55,person55,statute55,other55)].all fun (e,p,l,r) =>
    let wrong := evidence55 e p l r pair .established
    let right := evidence55 event55 person55 statute55 provision55 pair .established
    let query := legalService.serviceAt event55 person55 provision55 .established (member55 .established)
    (query wrong right).2.2.2.2.all (fun (_,_,due,doneSo) =>
      due == .undetermined && doneSo == .undetermined) &&
    (query right wrong).2.2.2.2.all (fun (_,_,_,doneSo) => doneSo == .undetermined)
CNLAW-END-TESTS -/
