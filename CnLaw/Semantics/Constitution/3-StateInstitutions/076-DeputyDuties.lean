import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«059-CongressComposition»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«053-CivicDuties»

/-!
# 全国人大代表的履职义务

分别核验遵法、保密、协助实施、联系、听取、反映和服务。本人参与活动的限定只进入协助实施分句。
-/

namespace CnLaw.Semantics.Constitution.DeputyDuties
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution.CongressComposition
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.CivicDuties

formalized_article article76
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜全国人民代表大会代表必须模范地遵守宪法和法律，保守国家秘密，并且在自己参加的生产、工作和社会活动中，协助宪法和法律的实施。
  | S publicDuty source 76 "1"
    -- AI 层级原文：名词短语｜全国人民代表大会代表
    | NOUN
      | PROPN "全国人民代表大会" =>
          use_term powerOrgans.npcTerm =>
            model_word statusCongress : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
              { explanation := "沿用第二条的全国人民代表大会。", value := .term statusCongress }
      | NOUN "代表" =>
          use_term composition.deputyTerm =>
            model_word statusDeputy : ObjectId := composition.deputy =>
              { explanation := "沿用第五十九条的全国人大代表。", value := .term statusDeputy }
    -- AI 层级原文：动词短语｜必须模范地遵守宪法和法律，保守国家秘密，并且在自己参加的生产、工作和社会活动中，协助宪法和法律的实施
    | VERB
      | ADV "必须" =>
          model_word dutyKind : NKind := .duty =>
            { explanation := "引出法定义务。", value := .term dutyKind }
      -- AI 层级原文：动词短语｜模范地遵守宪法和法律
      | VERB
        | ADV "模范地" =>
            model_word exemplary : ObjectId := ⟨"cn.constitution.art76.exemplary"⟩ =>
              { explanation := "规定守法行为的程度。", value := .term exemplary }
        | VERB "遵守" =>
            model_word observe : ObjectId := ⟨"cn.constitution.art76.observe"⟩ =>
              { explanation := "宪法和法律都是遵守的对象。", value := .term observe }
        -- AI 层级原文：名词短语｜宪法和法律
        | NOUN collect_selected provisions
          | NOUN "宪法" =>
              use_term constitutionalSupremacy.constitutionTerm =>
                model_word constitution : ObjectId := constitutionalSupremacy.constitution =>
                  { explanation := "沿用第五条的宪法。", value := .term constitution }
          | CCONJ "和" =>
              ClauseTree.word { explanation := "共同限定遵守动作。", value := .term publicDuty.provisions }
          | NOUN "法律" .conj =>
              use_term constitutionalSupremacy.nationalLawTerm =>
                model_word statute : ObjectId := constitutionalSupremacy.nationalLaw =>
                  { explanation := "与宪法同受遵守义务支配。", value := .term statute }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜保守国家秘密
      | VERB .conj
        | VERB "保守" =>
            model_word keep : ObjectId := civicDuties.keep =>
              { explanation := "沿用第五十三条保守国家秘密的行为。", value := .term keep }
        | NOUN "国家秘密" =>
            use_term civicDuties.stateSecretTerm =>
              model_word secret : ObjectId := civicDuties.secret =>
                { explanation := "沿用第五十三条的国家秘密。", value := .term secret }
      | PUNCT "，"
      | CCONJ "并且",
          { explanation := "另起协助实施义务。", value := .term publicDuty.assist }
      -- AI 层级原文：动词短语｜在自己参加的生产、工作和社会活动中，协助宪法和法律的实施
      | VERB .conj
        -- AI 层级原文：介词短语·修饰｜在自己参加的生产、工作和社会活动中
        | ADP .adjunction
          | ADP "在",
              { explanation := "引出协助实施行为的活动范围。", value := .term publicDuty.participation }
          -- AI 层级原文：名词短语｜自己参加的生产、工作和社会活动中
          | NOUN
            -- AI 层级原文：动词短语·修饰｜自己参加的
            | VERB .adjunction
              | PRON "自己" =>
                  model_word self : ObjectId := ⟨"cn.constitution.art76.self"⟩ =>
                    { explanation := "活动须是该代表本人参加的。", value := .term self }
              | VERB "参加" =>
                  model_word participation : ObjectId := ⟨"cn.constitution.art76.participation"⟩ =>
                    { explanation := "针对本次活动核对代表自身的参与。", value := .term participation }
              | PART "的",
                  { explanation := "后列三类活动均限本人参加。", value := .term publicDuty.participation }
            -- AI 层级原文：名词短语｜生产、工作和社会活动
            | NOUN collect_selected activities
              | NOUN "生产" =>
                  model_word production : ObjectId := ⟨"cn.constitution.art76.production"⟩ =>
                    { explanation := "第一类活动。", value := .term production }
              | PUNCT "、" =>
                  ClauseTree.word { explanation := "并列生产与工作。", value := .term publicDuty.activities }
              | NOUN "工作" .conj =>
                  model_word work : ObjectId := ⟨"cn.constitution.art76.work"⟩ =>
                    { explanation := "第二类活动。", value := .term work }
              | CCONJ "和" =>
                  ClauseTree.word { explanation := "接入社会活动。", value := .term publicDuty.activities }
              | NOUN "社会活动" .conj =>
                  model_word socialActivity : ObjectId := ⟨"cn.constitution.art76.socialActivity"⟩ =>
                    { explanation := "第三类活动。", value := .term socialActivity }
            | ADP "中",
                { explanation := "限定协助实施的实际活动。", value := .term publicDuty.participation }
        | PUNCT "，"
        | VERB "协助" =>
            model_word assist : ObjectId := ⟨"cn.constitution.art76.assist"⟩ =>
              { explanation := "协助宪法和法律的实施。", value := .term assist }
        -- AI 层级原文：名词短语｜宪法和法律的实施
        | NOUN
          -- AI 层级原文：名词短语·修饰｜宪法和法律
          | NOUN .adjunction collect_selected implementationBasis
            | NOUN "宪法" =>
                use_term constitutionalSupremacy.constitutionTerm =>
                  model_word applicableConstitution : ObjectId := constitutionalSupremacy.constitution =>
                    { explanation := "沿用第五条的宪法。", value := .term applicableConstitution }
            | CCONJ "和" =>
                ClauseTree.word { explanation := "两类实施依据并列。", value := .term publicDuty.implementationBasis }
            | NOUN "法律" .conj =>
                use_term constitutionalSupremacy.nationalLawTerm =>
                  model_word applicableLaw : ObjectId := constitutionalSupremacy.nationalLaw =>
                    { explanation := "协助实施也包括法律。", value := .term applicableLaw }
          | PART "的",
              { explanation := "宪法和法律均限定实施。", value := .term publicDuty.implementationBasis }
          | NOUN "实施" =>
              model_word implementation : ObjectId := ⟨"cn.constitution.art76.implementation"⟩ =>
                { explanation := "须核对被协助的实施行为。", value := .term implementation }
      , { formalization := fun node =>
          model_phrase root_field duties :
            (List (ObjectId × List ObjectId × Option ObjectId × Bool)) :=
              [(publicDuty.observe, publicDuty.provisions, some publicDuty.exemplary, false),
                (publicDuty.keep, [publicDuty.secret], none, false),
                (publicDuty.assist, publicDuty.implementationBasis, some publicDuty.implementation, true)] =>
          model_phrase appliesAt :=
            (fun (person event action : ObjectId)
                (holds : ObjectId → CnLaw.Objects.ObjectRef → ObjectId → FactStatus)
                (participated : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) =>
              match duties.find? (fun rule => rule.1 == action) with
              | none => FactStatus.negated
              | some (_, _, _, hasActivity) =>
                let holder := holds person publicDuty.statusCongress publicDuty.statusDeputy
                if hasActivity then holder.and
                  (FactStatus.any (publicDuty.activities.map
                    (participated person event publicDuty.participation)))
                else holder) =>
          model_phrase fulfillmentAt :=
            (fun (person event action : ObjectId)
                (holds : ObjectId → CnLaw.Objects.ObjectRef → ObjectId → FactStatus)
                (participated : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
                (proof : ObjectId → ObjectId → ObjectId → ObjectId → Option ObjectId → FactStatus) =>
              match duties.find? (fun rule => rule.1 == action) with
              | none => FactStatus.negated
              | some (_, targets, quality, _) =>
                (appliesAt person event action holds participated).and
                  (FactStatus.all (targets.map fun target => proof person event action target quality))) => node }
    | PUNCT "。"
  -- AI 层级原文：句子｜全国人民代表大会代表应当同原选举单位和人民保持密切的联系，听取和反映人民的意见和要求，努力为人民服务。
  | S publicContact source 76 "2"
    -- AI 层级原文：名词短语｜全国人民代表大会代表
    | NOUN
      | PROPN "全国人民代表大会" =>
          use_term powerOrgans.npcTerm =>
            model_word contactCongress : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
              { explanation := "沿用第二条的全国人民代表大会。", value := .term contactCongress }
      | NOUN "代表" =>
          use_term composition.deputyTerm =>
            model_word contactDeputy : ObjectId := composition.deputy =>
              { explanation := "沿用第五十九条的全国人大代表。", value := .term contactDeputy }
    -- AI 层级原文：动词短语｜应当同原选举单位和人民保持密切的联系，听取和反映人民的意见和要求，努力为人民服务
    | VERB
      | ADV "应当" =>
          model_word dutyKind : NKind := .duty =>
            { explanation := "规定代表联系、听取、反映与服务义务。", value := .term dutyKind }
      -- AI 层级原文：动词短语｜同原选举单位和人民保持密切的联系
      | VERB
        -- AI 层级原文：介词短语·修饰｜同原选举单位和人民
        | ADP .adjunction
          | ADP "同",
              { explanation := "引出联系的两个对象。", value := .term publicContact.contacts }
          -- AI 层级原文：名词短语｜原选举单位和人民
          | NOUN collect_selected contacts
            | NOUN "原选举单位" export_term electingUnitTerm =>
                model_word electingUnit : ObjectId := ⟨"cn.constitution.art76.electingUnit"⟩ =>
                  { explanation := "指选出本代表的原单位，须查代表与单位的关系。", value := .term electingUnit }
            | CCONJ "和" =>
                ClauseTree.word { explanation := "代表还应联系人民。", value := .term publicContact.contacts }
            | NOUN "人民" .conj =>
                model_word peopleContact : ObjectId := ⟨"cn.constitution.art76.peopleContact"⟩ =>
                  { explanation := "另一类联系对象。", value := .term peopleContact }
        | VERB "保持" =>
            model_word maintain : ObjectId := ⟨"cn.constitution.art76.maintain"⟩ =>
              { explanation := "保持联系。", value := .term maintain }
        -- AI 层级原文：名词短语｜密切的联系
        | NOUN
          | ADJ "密切" .amod =>
              model_word close : ObjectId := ⟨"cn.constitution.art76.close"⟩ =>
                { explanation := "联系须达到密切的程度。", value := .term close }
          | PART "的",
              { explanation := "密切限定联系。", value := .term publicContact.close }
          | NOUN "联系" =>
              model_word contactRelation : ObjectId := ⟨"cn.constitution.art76.contactRelation"⟩ =>
                { explanation := "两类对象共用的联系义务。", value := .term contactRelation }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜听取和反映人民的意见和要求
      | VERB .conj
        -- AI 层级原文：动词短语｜听取和反映
        | VERB collect_selected responseActions
          | VERB "听取" =>
              model_word hear : ObjectId := ⟨"cn.constitution.art76.hear"⟩ =>
                { explanation := "听取人民的意见和要求。", value := .term hear }
          | CCONJ "和" =>
              ClauseTree.word { explanation := "听取与反映分别成立。", value := .term publicContact.responseActions }
          | VERB "反映" .conj =>
              model_word reflect : ObjectId := ⟨"cn.constitution.art76.reflect"⟩ =>
                { explanation := "反映人民的意见和要求。", value := .term reflect }
        -- AI 层级原文：名词短语｜人民的意见和要求
        | NOUN
          -- AI 层级原文：名词短语·修饰｜人民的
          | NOUN .adjunction
            | NOUN "人民" =>
                model_word sourcePeople : ObjectId := publicContact.peopleContact =>
                  { explanation := "意见和要求均来自人民。", value := .term sourcePeople }
            | PART "的",
                { explanation := "限定意见和要求的来源。", value := .term publicContact.sourcePeople }
          -- AI 层级原文：名词短语｜意见和要求
          | NOUN collect_selected feedback
            | NOUN "意见" =>
                model_word views : ObjectId := ⟨"cn.constitution.art76.views"⟩ =>
                  { explanation := "听取和反映的第一类内容。", value := .term views }
            | CCONJ "和" =>
                ClauseTree.word { explanation := "连接意见与要求。", value := .term publicContact.feedback }
            | NOUN "要求" .conj =>
                model_word requests : ObjectId := ⟨"cn.constitution.art76.requests"⟩ =>
                  { explanation := "听取和反映的第二类内容。", value := .term requests }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜努力为人民服务
      | VERB .conj
        | ADV "努力" =>
            model_word effort : ObjectId := ⟨"cn.constitution.art76.effort"⟩ =>
              { explanation := "规定努力的行为要求。", value := .term effort }
        -- AI 层级原文：介词短语·修饰｜为人民
        | ADP .adjunction
          | ADP "为",
              { explanation := "引出服务对象。", value := .term publicContact.beneficiaries }
          | NOUN "人民" =>
              model_word beneficiaries : ObjectId := publicContact.peopleContact =>
                { explanation := "人民是服务对象。", value := .term beneficiaries }
        | VERB "服务" =>
            model_word serve : ObjectId := ⟨"cn.constitution.art76.serve"⟩ =>
              { explanation := "应努力为人民服务。", value := .term serve }
      , { formalization := fun node =>
          model_phrase root_field duties :
            (List (ObjectId × List ObjectId × Option ObjectId × ObjectId)) :=
              ([(publicContact.maintain, publicContact.contacts, some publicContact.close, publicContact.contactRelation)] ++
              (publicContact.responseActions.map fun action =>
                (action, publicContact.feedback, none, publicContact.sourcePeople)) ++
              [(publicContact.serve, [publicContact.beneficiaries], some publicContact.effort, publicContact.beneficiaries)]) =>
          model_phrase fulfillmentAt :=
            (fun (person event action target : ObjectId)
                (holds : ObjectId → CnLaw.Objects.ObjectRef → ObjectId → FactStatus)
                (proof : ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → Option ObjectId → FactStatus) =>
              match duties.find? (fun duty => duty.1 == action && duty.2.1.contains target) with
              | none => FactStatus.negated
              | some (_, _, quality, context) =>
                (holds person publicContact.contactCongress publicContact.contactDeputy).and
                  (proof person event action target context quality)) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.DeputyDuties

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«076-DeputyDuties»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.DeputyDuties
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)

private def rows := article76.reviewProjection.sentences
private def reference := CnLawNational.N.Constitution.S001.i_160.rules ++ CnLawNational.N.Constitution.S001.i_161.rules
#guard rows.length == 12 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  reference.map (·.quote)
#guard reference.map (·.kind) == [.duty, .duty]
private def states : List FactStatus := [.established, .negated, .undetermined]

private def person : ObjectId := ⟨"person"⟩
private def event : ObjectId := ⟨"event"⟩
private def holds := fun (_ : ObjectId) (_ : CnLaw.Objects.ObjectRef) (_ : ObjectId) => FactStatus.established
#guard publicDuty.duties.map (fun (action, _, _, scope) => (action, scope)) ==
  [(⟨"cn.constitution.art76.observe"⟩, false), (⟨"cn.constitution.art53.keep"⟩, false),
    (⟨"cn.constitution.art76.assist"⟩, true)]
#guard states.all fun known =>
  let activity := fun _ _ _ _ => known
  publicDuty.appliesAt person event publicDuty.observe holds activity == .established &&
  publicDuty.appliesAt person event publicDuty.keep holds activity == .established &&
  publicDuty.appliesAt person event publicDuty.assist holds activity == known
#guard publicContact.duties.map (·.1) ==
  [⟨"cn.constitution.art76.maintain"⟩, ⟨"cn.constitution.art76.hear"⟩,
    ⟨"cn.constitution.art76.reflect"⟩, ⟨"cn.constitution.art76.serve"⟩]
#guard states.all fun heard =>
  let proof := fun who occasion action target source quality =>
    if (who, occasion, action, target, source, quality) ==
        (person, event, publicContact.hear, publicContact.views, publicContact.peopleContact, none)
    then heard else .undetermined
  publicContact.fulfillmentAt person event publicContact.hear publicContact.views holds proof == heard &&
  publicContact.fulfillmentAt person event publicContact.reflect publicContact.views holds proof == .undetermined &&
  publicContact.fulfillmentAt person event publicContact.hear publicContact.requests holds proof == .undetermined

CNLAW-END-TESTS -/
