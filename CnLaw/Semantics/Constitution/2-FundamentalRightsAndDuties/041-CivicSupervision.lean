import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«027-PublicService»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«038-PersonalityDignity»

/-!
# 宪法第二章：批评建议、申诉控告检举、处理与赔偿

批评建议不以证明违法为前提。申诉等指向所述违法失职行为，不要求
提交前取得实体裁判。捏造或歪曲事实进行诬告陷害是另行判断的禁止。
赔偿依赖侵权、损失和因果关系，不从投诉或机关处理义务直接推出。
-/
namespace CnLaw.Semantics.Constitution.CivicSupervision

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.PrivateProperty (protectListedOwnership)
open CnLaw.Semantics.Constitution.PersonalityDignity
open CnLaw.Semantics.Constitution.PublicService

formalized_article article41
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜中华人民共和国公民对于任何国家机关和国家工作人员，有提出批评和建议的权利；对于任何国家机关和国家工作人员的违法失职行为，有向有关国家机关提出申诉、控告或者检举的权利，但是不得捏造或者歪曲事实进行诬告陷害。
  | S oversight source 41 "1"
    -- AI 层级原文：名词短语｜中华人民共和国公民
    | NOUN
      | PROPN "中华人民共和国" =>
          use_term stateNature.prcTerm =>
            model country : ObjectId := stateNature.subject.id =>
              { explanation := "限定行使监督权的公民身份。", value := .term country }
      | NOUN "公民" =>
          use_term protectListedOwnership.citizenTerm =>
            model root_field holder : ObjectId := protectListedOwnership.citizen =>
              { explanation := "沿用公民身份术语。", value := .term holder }
    -- AI 层级原文：动词短语｜对于任何国家机关和国家工作人员，有提出批评和建议的权利
    | VERB
      -- AI 层级原文：介词短语·修饰｜对于任何国家机关和国家工作人员
      | ADP .adjunction
        | ADP "对于",
          { explanation := "批评和建议的对象。", value := .term oversight.targets }
        -- AI 层级原文：名词短语｜任何国家机关和国家工作人员
        | NOUN
          | DET "任何" =>
              model anyTarget : CnLaw.LegalModel.ScopeQuantifier := .universal =>
                { explanation := "统摄本短语所列范围。", value := .term anyTarget }
          -- AI 层级原文：名词短语｜国家机关和国家工作人员
          | NOUN collect_selected targets
            | NOUN "国家机关" =>
                model criticizedOrgan : ObjectId := ⟨"cn.constitution.art41.stateOrgan"⟩ =>
                  { explanation := "国家机关是这一短语所列的主体类别之一。", value := .term criticizedOrgan }
            | CCONJ "和" []
            | NOUN "国家工作人员" .conj =>
                model criticizedOfficial : ObjectId := ⟨"cn.constitution.art41.stateOfficial"⟩ =>
                  { explanation := "与国家机关并列，不等同于所有个人。", value := .term criticizedOfficial }
      | PUNCT "，"
      | VERB "有" =>
          model criticismRight : NKind := .right =>
            { explanation := "确认提出批评和建议的权利。", value := .term criticismRight }
      -- AI 层级原文：名词短语｜提出批评和建议的权利
      | NOUN
        -- AI 层级原文：动词短语｜提出批评和建议的
        | VERB .adjunction
          | VERB "提出" =>
              model offerCriticism : ObjectId := ⟨"cn.constitution.art41.offerCriticism"⟩ =>
                { explanation := "提出针对机关或工作人员的意见。", value := .term offerCriticism }
          -- AI 层级原文：名词短语｜批评和建议
          | NOUN collect_selected opinions
            | NOUN "批评" =>
                model criticism : ObjectId := ⟨"cn.constitution.art41.criticism"⟩ =>
                  { explanation := "批评不要求预先证明被批评者违法。", value := .term criticism }
            | CCONJ "和" []
            | NOUN "建议" .conj =>
                model suggestion : ObjectId := serveAndAnswer.suggestions =>
                  { explanation := "同一建议概念，本句确认公民提出权，第二十七条另规定机关听取义务。", value := .term suggestion }
          | PART "的",
            { explanation := "提出两类意见的权利。", value := .term oversight.criticismEntitlement }
        | NOUN "权利" =>
            model criticismEntitlement : ObjectId := ⟨"cn.constitution.art41.criticismEntitlement"⟩ =>
              { explanation := "批评或建议的权利。", value := .term criticismEntitlement }
      , { formalization := fun node =>
          model root_field criticismRule :
            (CnLaw.RulePair.Rule (FactStatus × FactStatus × (ObjectId → FactStatus)) (NKind × List ObjectId) FactStatus) :=
            { applies := fun (scope, citizen, target) =>
                if oversight.anyTarget == .universal then
                  scope.and (citizen.and (FactStatus.any (oversight.targets.map target)))
                else .undetermined
              blocked := fun _ => .negated
              effect := (oversight.criticismRight, oversight.opinions) } =>
          model opinionsFor :=
            (fun (person target : ObjectId) (scope : FactStatus)
                (citizen : ObjectId → ObjectId → ObjectId → FactStatus) (kind : ObjectId → ObjectId → FactStatus) =>
              let status := criticismRule.activeStatus
                (scope, citizen person oversight.country holder, kind target)
              criticismRule.effect.2.map fun action => (action, status)) => node }
    | PUNCT "；"
    -- AI 层级原文：动词短语｜对于任何国家机关和国家工作人员的违法失职行为，有向有关国家机关提出申诉、控告或者检举的权利
    | VERB
      -- AI 层级原文：介词短语·修饰｜对于任何国家机关和国家工作人员的违法失职行为
      | ADP .adjunction
        | ADP "对于",
          { explanation := "申诉等针对所述行为。", value := .term oversight.conduct }
        -- AI 层级原文：名词短语｜任何国家机关和国家工作人员的违法失职行为
        | NOUN
          -- AI 层级原文：名词短语·修饰｜任何国家机关和国家工作人员的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜任何国家机关和国家工作人员
            | NOUN
              | DET "任何" =>
                  model anyRespondent : CnLaw.LegalModel.ScopeQuantifier := .universal =>
                    { explanation := "统摄本短语所列范围。", value := .term anyRespondent }
              -- AI 层级原文：名词短语｜国家机关和国家工作人员
              | NOUN collect_selected respondents
                | NOUN "国家机关" =>
                    model reportedOrgan : ObjectId := oversight.criticizedOrgan =>
                      { explanation := "国家机关是这一短语所列的主体类别之一。", value := .term reportedOrgan }
                | CCONJ "和" []
                | NOUN "国家工作人员" .conj =>
                    model reportedOfficial : ObjectId := oversight.criticizedOfficial =>
                      { explanation := "与国家机关并列，不等同于所有个人。", value := .term reportedOfficial }
            | PART "的",
              { explanation := "行为归于所指机关或工作人员。", value := .term oversight.respondents }
          -- AI 层级原文：名词短语｜违法失职行为
          | NOUN
            | ADJ "违法" =>
                model unlawful : ObjectId := ⟨"cn.constitution.art41.unlawful"⟩ =>
                  { explanation := "指提出内容所述违法，不要求提交前已有定论。", value := .term unlawful }
            | VERB "失职" =>
                model dereliction : ObjectId := ⟨"cn.constitution.art41.dereliction"⟩ =>
                  { explanation := "包括所述失职，不要求同时证明违法与失职。", value := .term dereliction }
            | NOUN "行为" =>
                model conduct : ObjectId := ⟨"cn.constitution.art41.conduct"⟩ =>
                  { explanation := "违法失职行为是投诉所指事项。", value := .term conduct }
      | PUNCT "，"
      | VERB "有" =>
          model filingRight : NKind := .right =>
            { explanation := "确认通过有关机关提交三类请求的权利。", value := .term filingRight }
      -- AI 层级原文：名词短语｜向有关国家机关提出申诉、控告或者检举的权利
      | NOUN
        -- AI 层级原文：动词短语·修饰｜向有关国家机关提出申诉、控告或者检举的
        | VERB .adjunction
          -- AI 层级原文：介词短语·修饰｜向有关国家机关
          | ADP .adjunction
            | ADP "向",
              { explanation := "提出的接受方。", value := .term oversight.receivingOrgan }
            -- AI 层级原文：名词短语｜有关国家机关
            | NOUN
              | ADJ "有关" =>
                  model relevant : ObjectId := ⟨"cn.constitution.art41.relevant"⟩ =>
                    { explanation := "须核对是有关机关。", value := .term relevant }
              | NOUN "国家机关" =>
                  model receivingOrgan : ObjectId := oversight.criticizedOrgan =>
                    { explanation := "接受提交的是有关国家机关。", value := .term receivingOrgan }
          | VERB "提出" =>
              model file : ObjectId := ⟨"cn.constitution.art41.file"⟩ =>
                { explanation := "提出的行为本身不同于请求成立。", value := .term file }
          -- AI 层级原文：名词短语｜申诉、控告或者检举
          | NOUN collect_selected forms
            | NOUN "申诉" export_term appealTerm =>
                model appeal : ObjectId := ⟨"cn.constitution.art41.appeal"⟩ =>
                  { explanation := "所列提交方式之一，分别判断。", value := .term appeal }
            | PUNCT "、"
            | NOUN "控告" .conj export_term accusationTerm =>
                model accusation : ObjectId := ⟨"cn.constitution.art41.accusation"⟩ =>
                  { explanation := "所列提交方式之一，分别判断。", value := .term accusation }
            | CCONJ "或者" []
            | NOUN "检举" .conj export_term reportTerm =>
                model report : ObjectId := ⟨"cn.constitution.art41.report"⟩ =>
                  { explanation := "所列提交方式之一，分别判断。", value := .term report }
          | PART "的",
            { explanation := "三种提出方式均受保护。", value := .term oversight.filingEntitlement }
        | NOUN "权利" =>
            model filingEntitlement : ObjectId := ⟨"cn.constitution.art41.filingEntitlement"⟩ =>
              { explanation := "提出申诉、控告或检举的权利。", value := .term filingEntitlement }
      , { formalization := fun node =>
          model root_field filingRule :
            (CnLaw.RulePair.Rule (FactStatus × FactStatus × (ObjectId → FactStatus) × FactStatus × (ObjectId → FactStatus)) (NKind × List ObjectId) FactStatus) :=
            { applies := fun (scope, citizen, actor, receiver, alleged) =>
                let subject := if oversight.anyRespondent == .universal then
                    FactStatus.any (oversight.respondents.map actor) else .undetermined
                let allege := (alleged oversight.unlawful).or (alleged oversight.dereliction)
                scope.and (citizen.and (subject.and (receiver.and allege)))
              blocked := fun _ => .negated
              effect := (oversight.filingRight, oversight.forms) } =>
          model filingFor :=
            (fun (person respondent matter receiver : ObjectId) (scope : FactStatus)
                (classify : ObjectId → ObjectId → FactStatus)
                (related : ObjectId → ObjectId → ObjectId → FactStatus)
                (alleged : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) =>
              let eligible := (classify receiver receivingOrgan).and (related receiver matter relevant)
              let status := filingRule.activeStatus (scope, classify person holder,
                classify respondent, eligible, alleged respondent matter conduct)
              filingRule.effect.2.map fun form => (form, status)) => node }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜但是不得捏造或者歪曲事实进行诬告陷害
    | VERB
      | CCONJ "但是",
        { explanation := "行权不排除本项禁令。", value := .term oversight.abuseBan }
      | AUX "不得" =>
          model abuseBan : NKind := .prohibition =>
            { explanation := "禁止独立于有权提出批评或申诉，不能因证据不足自动推出违反。", value := .term abuseBan }
      -- AI 层级原文：动词短语｜捏造或者歪曲事实
      | VERB
        -- AI 层级原文：动词短语｜捏造或者歪曲
        | VERB collect_selected alterations
          | VERB "捏造" =>
              model fabricate : ObjectId := ⟨"cn.constitution.art41.fabricate"⟩ =>
                { explanation := "捏造事实，与歪曲是两个可独立满足的分支。", value := .term fabricate }
          | CCONJ "或者" []
          | VERB "歪曲" .conj =>
              model distort : ObjectId := ⟨"cn.constitution.art41.distort"⟩ =>
                { explanation := "歪曲事实，不等同于证据不足。", value := .term distort }
        | NOUN "事实" =>
            model factsItem : ObjectId := ⟨"cn.constitution.art41.factsItem"⟩ =>
              { explanation := "捏造或歪曲的对象，须与本次诬告陷害相连。", value := .term factsItem }
      | VERB "进行" =>
          model performsAbuse : (FactStatus → FactStatus → FactStatus) := FactStatus.and =>
            { explanation := "同一行为中以捏造或歪曲的事实进行诬告陷害。",
              value := .term performsAbuse }
      | VERB "诬告陷害" =>
          model maliciousAccusation : ObjectId := prohibitedDignityActs.falseAccusation =>
            { explanation := "承接第三十八条行为；本句另外写明使用捏造或歪曲的事实。", value := .term maliciousAccusation }
      , { formalization := fun node =>
          -- 底层输入限同一主体、同一事件、同一事实项，不能先逐行为跨项取或。
          model root_field abuseRule :
            (CnLaw.RulePair.Rule (FactStatus × FactStatus × (ObjectId → FactStatus)) NKind FactStatus) :=
            { applies := fun (scope, citizen, evidence) =>
                let falsehood := FactStatus.any (oversight.alterations.map evidence)
                scope.and (citizen.and (oversight.performsAbuse falsehood (evidence oversight.maliciousAccusation)))
              blocked := fun _ => .negated
              effect := oversight.abuseBan } =>
          model abuseAt :=
            (fun (person event item : ObjectId) (scope : FactStatus)
                (classify : ObjectId → ObjectId → FactStatus)
                (evidence : ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) =>
              abuseRule.activeStatus (scope, classify person holder, evidence person event item factsItem)) => node }
    | PUNCT "。"
  -- AI 层级原文：句子｜对于公民的申诉、控告或者检举，有关国家机关必须查清事实，负责处理。
  | S handlePetitions source 41 "2"
    -- AI 层级原文：介词短语·修饰｜对于公民的申诉、控告或者检举
    | ADP .adjunction
      | ADP "对于",
        { explanation := "查处义务的触发事项。", value := .term handlePetitions.petitions }
      -- AI 层级原文：名词短语｜公民的申诉、控告或者检举
      | NOUN
        -- AI 层级原文：名词短语｜公民的
        | NOUN .adjunction
          | NOUN "公民" =>
              use_term protectListedOwnership.citizenTerm =>
                model root_field applicant : ObjectId := protectListedOwnership.citizen =>
                  { explanation := "沿用公民身份术语。", value := .term applicant }
          | PART "的",
            { explanation := "公民是提出者。", value := .term handlePetitions.applicant }
        -- AI 层级原文：名词短语｜申诉、控告或者检举
        | NOUN collect_selected petitions
          | NOUN "申诉" =>
              use_term oversight.appealTerm =>
                model petitionAppeal : ObjectId := oversight.appeal =>
                  { explanation := "所列提交方式之一，分别判断。", value := .term petitionAppeal }
          | PUNCT "、"
          | NOUN "控告" .conj =>
              use_term oversight.accusationTerm =>
                model petitionAccusation : ObjectId := oversight.accusation =>
                  { explanation := "所列提交方式之一，分别判断。", value := .term petitionAccusation }
          | CCONJ "或者" []
          | NOUN "检举" .conj =>
              use_term oversight.reportTerm =>
                model petitionReport : ObjectId := oversight.report =>
                  { explanation := "所列提交方式之一，分别判断。", value := .term petitionReport }
    | PUNCT "，"
    -- AI 层级原文：名词短语｜有关国家机关
    | NOUN
      | ADJ "有关" =>
          model relevant : ObjectId := oversight.relevant =>
            { explanation := "负责机关须与该次提交有法定关联。", value := .term relevant }
      | NOUN "国家机关" =>
          model handlingOrgan : ObjectId := oversight.criticizedOrgan =>
            { explanation := "负责处理的机关。", value := .term handlingOrgan }
    -- AI 层级原文：动词短语｜必须查清事实，负责处理
    | VERB
      | AUX "必须" =>
          model dutyModality : NKind := .duty =>
            { explanation := "依法承担查清事实及负责处理两项义务。", value := .term dutyModality }
      -- AI 层级原文：动词短语｜查清事实，负责处理
      | VERB collect_selected predicates
        -- AI 层级原文：动词短语｜查清事实
        | VERB
          | VERB "查清" =>
              model investigate : ObjectId := ⟨"cn.constitution.art41.investigate"⟩ =>
                { explanation := "查清相应事项的事实。", value := .term investigate }
          | NOUN "事实" =>
              model submittedFacts : ObjectId := ⟨"cn.constitution.art41.submittedFacts"⟩ =>
                { explanation := "调查的标的是提出事项所涉及事实。", value := .term submittedFacts }
        | PUNCT "，" []
        -- AI 层级原文：动词短语｜负责处理
        | VERB .conj
          | VERB "负责" =>
              model responsibility : ObjectId := ⟨"cn.constitution.art41.responsibility"⟩ =>
                { explanation := "由相关机关对处理负责。", value := .term responsibility }
          | VERB "处理" .xcomp =>
              model handle : ObjectId := ⟨"cn.constitution.art41.handle"⟩ =>
                { explanation := "此处读作同一机关负责去处理，本身不认定投诉成立。", value := .term handle }
      , { formalization := fun node =>
          model root_field performanceKeys : List (ObjectId × ObjectId) :=
            (handlePetitions.predicates.map fun (head, relation, dependent) =>
              if relation == UD.DepRel.xcomp then (dependent, head) else (head, dependent)) =>
          model root_field handlingRule :
            (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus × (ObjectId → FactStatus)) (NKind × List ObjectId) FactStatus) :=
            { applies := fun (scope, citizen, responsible, submitted) =>
                let eligible := FactStatus.any (handlePetitions.petitions.map submitted)
                scope.and (citizen.and (responsible.and eligible))
              blocked := fun _ => .negated
              effect := (handlePetitions.dutyModality, handlePetitions.performanceKeys.map Prod.fst) } =>
          model dutiesAt :=
            (fun (who event organ : ObjectId) (scope : FactStatus)
                (classify : ObjectId → ObjectId → FactStatus)
                (related : ObjectId → ObjectId → ObjectId → FactStatus)
                (submitted : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
                (performed : ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) =>
              let responsible := (classify organ handlingOrgan).and (related organ event relevant)
              let duty := handlingRule.activeStatus (scope, classify who applicant, responsible,
                submitted who event organ)
              handlePetitions.performanceKeys.map fun (action, basis) =>
                (action, duty, performed organ event who action basis)) => node }
    | PUNCT "。"
  -- AI 层级原文：句子｜任何人不得压制和打击报复。
  | S prohibitRetaliation source 41 "2"
    -- AI 层级原文：名词短语｜任何人
    | NOUN
      | DET "任何" =>
          model anyPerson : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "统摄本短语所列范围。", value := .term anyPerson }
      | NOUN "人" =>
          model person : ObjectId := ⟨"cn.constitution.art41.person"⟩ =>
            { explanation := "禁止不只约束承担处理义务的机关。", value := .term person }
    -- AI 层级原文：动词短语｜不得压制和打击报复
    | VERB
      | AUX "不得" =>
          model ban : NKind := .prohibition =>
            { explanation := "独立禁止压制或打击报复。", value := .term ban }
      -- AI 层级原文：动词短语｜压制和打击报复
      | VERB collect_selected acts
        | VERB "压制" =>
            model suppress : ObjectId := ⟨"cn.constitution.art41.suppress"⟩ =>
              { explanation := "压制独立判断，不要求同时有报复。", value := .term suppress }
        | CCONJ "和" []
        | VERB "打击报复" .conj =>
            model retaliate : ObjectId := ⟨"cn.constitution.art41.retaliate"⟩ =>
              { explanation := "报复独立判断，不要求同时有压制。", value := .term retaliate }
      , { formalization := fun node =>
          model root_field retaliationRule :
            (CnLaw.RulePair.Rule (FactStatus × FactStatus × (ObjectId → FactStatus)) NKind FactStatus) :=
            { applies := fun (scope, person, evidence) =>
                if prohibitRetaliation.anyPerson == .universal then
                  scope.and (person.and (FactStatus.any (prohibitRetaliation.acts.map evidence)))
                else .undetermined
              blocked := fun _ => .negated
              effect := prohibitRetaliation.ban } =>
          model retaliationAt :=
            (fun (actor event target : ObjectId) (scope : FactStatus)
                (classify : ObjectId → ObjectId → FactStatus)
                (evidence : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) =>
              retaliationRule.activeStatus (scope, classify actor person, evidence actor event target)) => node }
    | PUNCT "。"
  -- AI 层级原文：句子｜由于国家机关和国家工作人员侵犯公民权利而受到损失的人，有依照法律规定取得赔偿的权利。
  | S seekCompensation source 41 "3"
    -- AI 层级原文：名词短语｜由于国家机关和国家工作人员侵犯公民权利而受到损失的人
    | NOUN
      -- AI 层级原文：动词短语·修饰｜由于国家机关和国家工作人员侵犯公民权利而受到损失的
      | VERB .adjunction
        -- AI 层级原文：介词短语·修饰｜由于国家机关和国家工作人员侵犯公民权利
        | ADP .adjunction
          | ADP "由于",
            { explanation := "受损必须可归因于该侵权。", value := .term seekCompensation.infringement }
          -- AI 层级原文：从句｜国家机关和国家工作人员侵犯公民权利
          | S
            -- AI 层级原文：名词短语｜国家机关和国家工作人员
            | NOUN collect_selected liableActors
              | NOUN "国家机关" =>
                  model responsibleOrgan : ObjectId := oversight.criticizedOrgan =>
                    { explanation := "国家机关是这一短语所列的主体类别之一。", value := .term responsibleOrgan }
              | CCONJ "和" []
              | NOUN "国家工作人员" .conj =>
                  model responsibleOfficial : ObjectId := oversight.criticizedOfficial =>
                    { explanation := "与国家机关并列，不等同于所有个人。", value := .term responsibleOfficial }
            | VERB "侵犯" =>
                model infringement : ObjectId := ⟨"cn.constitution.art41.infringement"⟩ =>
                  { explanation := "须核国家机关或国家工作人员侵犯公民权利。", value := .term infringement }
            -- AI 层级原文：名词短语｜公民权利
            | NOUN
              | NOUN "公民" =>
                  use_term protectListedOwnership.citizenTerm =>
                    model root_field protectedCitizen : ObjectId := protectListedOwnership.citizen =>
                      { explanation := "沿用公民身份术语。", value := .term protectedCitizen }
              | NOUN "权利" =>
                  model protectedRight : ObjectId := ⟨"cn.constitution.art41.protectedRight"⟩ =>
                    { explanation := "与受侵害事实对应的公民权利。", value := .term protectedRight }
        | CCONJ "而",
          { explanation := "损失与该侵害之间有因果关联。", value := .term seekCompensation.loss }
        | AUX "受到",
          { explanation := "损失由请求人承受。", value := .term seekCompensation.sufferer }
        | NOUN "损失" =>
            model loss : ObjectId := ⟨"cn.constitution.art41.loss"⟩ =>
              { explanation := "所主张损失必须由该侵害造成。", value := .term loss }
        | PART "的",
          { explanation := "限定请求人。", value := .term seekCompensation.sufferer }
      | NOUN "人" =>
          model sufferer : ObjectId := ⟨"cn.constitution.art41.sufferer"⟩ =>
            { explanation := "请求权主体是因此受到损失的人，不另加国籍条件。", value := .term sufferer }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜有依照法律规定取得赔偿的权利
    | VERB
      | VERB "有" =>
          model compensationModality : NKind := .right =>
            { explanation := "依法律规定取得赔偿的权利。", value := .term compensationModality }
      -- AI 层级原文：名词短语｜依照法律规定取得赔偿的权利
      | NOUN
        -- AI 层级原文：动词短语·修饰｜依照法律规定取得赔偿的
        | VERB .adjunction
          -- AI 层级原文：介词短语·修饰｜依照法律规定
          | ADP .adjunction
            | ADP "依照",
              { explanation := "赔偿须依照法律规定。", value := .term seekCompensation.rule }
            -- AI 层级原文：名词短语｜法律规定
            | NOUN
              | NOUN "法律" =>
                  use_term constitutionalSupremacy.nationalLawTerm =>
                    model law : ObjectId := constitutionalSupremacy.nationalLaw =>
                      { explanation := "适用法律另核。", value := .term law }
              | VERB "规定" =>
                  model rule : ObjectId := ⟨"cn.constitution.art41.rule"⟩ =>
                    { explanation := "核对赔偿适用的法律规定。", value := .term rule }
          | VERB "取得" =>
              model receive : ObjectId := ⟨"cn.constitution.art41.receive"⟩ =>
                { explanation := "确认可依法取得，不直接计算金额。", value := .term receive }
          | NOUN "赔偿" export_term compensationTerm =>
              model compensation : ObjectId := ⟨"cn.constitution.art41.compensation"⟩ =>
                { explanation := "侵权所致损失的赔偿，不同于第十三条征收征用的补偿。", value := .term compensation }
          | PART "的",
            { explanation := "取得赔偿是权利。", value := .term seekCompensation.entitlement }
        | NOUN "权利" =>
            model entitlement : ObjectId := ⟨"cn.constitution.art41.entitlement"⟩ =>
              { explanation := "返还或支付的具体请求另依法律。", value := .term entitlement }
      , { formalization := fun node =>
          model root_field compensationRule :
            (CnLaw.RulePair.Rule (FactStatus × (ObjectId → FactStatus) × FactStatus × FactStatus × FactStatus × FactStatus) (NKind × ObjectId) FactStatus) :=
            { applies := fun (scope, actor, infringed, harmed, caused, legalBasis) =>
                let official := FactStatus.any (seekCompensation.liableActors.map actor)
                scope.and (official.and (infringed.and (harmed.and (caused.and legalBasis))))
              blocked := fun _ => .negated
              effect := (seekCompensation.compensationModality, seekCompensation.compensation) } =>
          model compensationFor :
            ({Key : Type} → Key → (Key → FactStatus) →
              (Key → ObjectId → FactStatus) → (Key → FactStatus) →
              (Key → FactStatus) → (Key → FactStatus) →
              (Key → FactStatus) → FactStatus) :=
            (fun key scope actor infringement damage caused legalBasis =>
              compensationRule.activeStatus
                (scope key, actor key, infringement key, damage key, caused key, legalBasis key)) =>
          model claimAt :=
            (fun (event actor injured claimant harm : ObjectId) (scope : FactStatus)
                (classify : ObjectId → ObjectId → FactStatus)
                (violated : ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
                (suffered : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
                (cause : ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
                (basis : ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) =>
              compensationFor event (fun _ => scope) (fun _ => classify actor)
                (fun e => (classify injured protectedCitizen).and
                  (violated e actor injured infringement protectedRight))
                (fun _ => suffered claimant harm sufferer loss)
                (fun e => cause e actor injured claimant harm)
                (fun e => basis e claimant harm law rule)) =>
          model receivedAt :=
            (fun (event claimant harm : ObjectId)
                (evidence : ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) =>
              evidence event claimant harm receive compensation) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.CivicSupervision

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«041-CivicSupervision»
import CnLawNational.N.Constitution.S001.Part001

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.CivicSupervision

/-- A query identifies a particular infringement and the loss alleged by one claimant. -/
private structure CompensationKey where
  infringement : ObjectId
  injuredCitizen : ObjectId
  claimant : ObjectId
  loss : ObjectId
  deriving DecidableEq

private def earlier := CnLawNational.N.Constitution.S001.i_95.rules
private def response := CnLawNational.N.Constitution.S001.i_96.rules
private def recovery := CnLawNational.N.Constitution.S001.i_97.rules
private def independentWritten : List String :=
  [String.intercalate "，" (earlier.map (·.quote))] ++ response.map (·.quote) ++ recovery.map (·.quote)
private def sentences := article41.reviewProjection.sentences

#guard sentences.length == 24
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.map (·.source.quotation)).eraseDups == independentWritten
#guard independentWritten.all (fun q => (sentences.filter (·.source.quotation == q)).length == 6)
#guard (earlier ++ response ++ recovery).map (·.kind) ==
  [oversight.criticismRule.effect.1, oversight.abuseRule.effect, handlePetitions.handlingRule.effect.1,
    prohibitRetaliation.retaliationRule.effect, seekCompensation.compensationRule.effect.1]
#guard oversight.filingRule.effect.1 == oversight.criticismRule.effect.1

private def one (id : ObjectId) (status : FactStatus := .established) : ObjectId → FactStatus :=
  fun k => if k == id then status else .negated
#guard oversight.criticismRule.activeStatus
  (.established, .established, one oversight.criticizedOfficial) == .established
#guard oversight.criticismRule.activeStatus
  (.established, .undetermined, one oversight.criticizedOrgan) == .undetermined
#guard oversight.filingRule.activeStatus
  (.established, .established, one oversight.reportedOrgan, .established, one oversight.dereliction)
  == .established
#guard oversight.filingRule.activeStatus
  (.established, .established, one oversight.reportedOrgan, .negated, one oversight.dereliction)
  == .negated
#guard oversight.filingRule.activeStatus
  (.established, .established, one oversight.reportedOrgan, .established, fun _ => .undetermined)
  == .undetermined
#guard oversight.filingRule.activeStatus
  (.established, .established, one oversight.reportedOrgan, .established, fun _ => .negated)
  == .negated

#guard oversight.abuseRule.activeStatus (.established, .established, one oversight.fabricate) == .negated
#guard oversight.abuseRule.activeStatus (.established, .established, one oversight.maliciousAccusation) == .negated
#guard oversight.abuseRule.activeStatus (.established, .established, fun k =>
  if k == oversight.distort || k == oversight.maliciousAccusation then .established else .negated) == .established
#guard oversight.abuseRule.activeStatus (.established, .established, fun k =>
  if k == oversight.maliciousAccusation then .established else .undetermined) == .undetermined

#guard oversight.filingRule.effect.2.length == 3
#guard oversight.filingRule.effect.2.all (fun form =>
  handlePetitions.handlingRule.activeStatus (.established, .established, .established, one form)
    == .established &&
  handlePetitions.handlingRule.activeStatus (.established, .established, .undetermined, one form)
    == .undetermined)
#guard handlePetitions.handlingRule.activeStatus
  (.established, .established, .established, one oversight.criticism) == .negated
#guard prohibitRetaliation.retaliationRule.activeStatus
  (.established, .established, one prohibitRetaliation.suppress) == .established
#guard prohibitRetaliation.retaliationRule.activeStatus
  (.established, .established, one prohibitRetaliation.retaliate) == .established
#guard prohibitRetaliation.retaliationRule.activeStatus
  (.established, .established, one prohibitRetaliation.retaliate .undetermined) == .undetermined

private def key : CompensationKey := ⟨⟨"infringement"⟩, ⟨"citizen"⟩, ⟨"claimant"⟩, ⟨"loss"⟩⟩
private def claim (k : CompensationKey) (why : FactStatus := .established)
    (basis : FactStatus := .established) : FactStatus :=
  seekCompensation.compensationFor k (fun _ => .established)
    (fun _ kind => one seekCompensation.responsibleOfficial .established kind)
    (fun _ => .established) (fun _ => .established)
    (fun c => if c == key then why else .undetermined) (fun _ => basis)
#guard claim key == .established
#guard claim key .negated == .negated
#guard claim key .undetermined == .undetermined
#guard claim key .established .undetermined == .undetermined
#guard claim { key with infringement := ⟨"different-infringement"⟩ } == .undetermined
#guard claim { key with injuredCitizen := ⟨"different-citizen"⟩ } == .undetermined
#guard claim { key with claimant := ⟨"different-claimant"⟩ } == .undetermined
#guard claim { key with loss := ⟨"different-loss"⟩ } == .undetermined
private def otherCase : CompensationKey := {key with loss := ⟨"other-loss"⟩}
private def sameCase (witness : CompensationKey) (status : FactStatus := .established)
    (observed : CompensationKey) : FactStatus :=
  if observed == witness then status else .undetermined
private def splitClaim (actorCase infringementCase damageCase causeCase basisCase : CompensationKey) :=
  seekCompensation.compensationFor key (sameCase key)
    (fun observed kind => if kind == seekCompensation.responsibleOfficial
      then sameCase actorCase .established observed else .negated)
    (sameCase infringementCase) (sameCase damageCase) (sameCase causeCase) (sameCase basisCase)

#guard splitClaim key key key key key == .established
#guard splitClaim otherCase key key key key == .undetermined
#guard splitClaim key otherCase key key key == .undetermined
#guard splitClaim key key otherCase key key == .undetermined
#guard splitClaim key key key otherCase key == .undetermined
#guard splitClaim key key key key otherCase == .undetermined

#guard seekCompensation.termEntries.any (fun t => t.spelling == "赔偿" && t.declaresTerm)
#guard handlePetitions.termEntries.any (fun t => t.spelling == "申诉" && !t.declaresTerm)
#print axioms seekCompensation.compensationFor

#guard (sentences.filter (·.source.provision.paragraph == "1")).length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 12
#guard (sentences.filter (·.source.provision.paragraph == "3")).length == 6

private def spanText (row : SentenceProjection) (span : Nat × Nat) : String :=
  ((row.source.quotation.drop span.1).take (span.2 - span.1)).toString

#guard (sentences.filter (·.source.provision.paragraph == "1")).all fun row =>
  row.tree.constituentSpans.any fun critique =>
    (spanText row critique.span).endsWith "有提出批评和建议的权利" &&
    row.tree.constituentSpans.any (fun petition =>
      (spanText row petition.span).endsWith "有向有关国家机关提出申诉、控告或者检举的权利" &&
      petition.parent == critique.parent) &&
    row.tree.constituentSpans.any (fun limitation =>
      (spanText row limitation.span).startsWith "但是不得" && limitation.parent == critique.parent)
#guard (sentences.filter (·.source.provision.paragraph == "3")).all fun row =>
  row.tree.constituentSpans.any fun claimant =>
    (spanText row claimant.span).endsWith "受到损失的人" &&
    row.tree.constituentSpans.any (fun cause =>
      (spanText row cause.span).startsWith "由于" && (spanText row cause.span).endsWith "受到损失的")

open CnLaw.Semantics.Constitution
#guard sentences.all fun row =>
  let source := row.source.provision
  let groups := row.tree.subtrees.map fun n => n.children.map (String.join ∘ Tree.tokens)
  match source.paragraph with
  | "1" => groups.contains ["任何", "国家机关和国家工作人员"] &&
      groups.contains ["任何国家机关和国家工作人员", "的"] &&
      groups.contains ["任何国家机关和国家工作人员的", "违法失职行为"] &&
      groups.contains ["捏造或者歪曲", "事实"] && groups.contains ["批评", "和", "建议"] &&
      groups.contains ["申诉", "、", "控告", "或者", "检举"]
  | "2" => if row.source.quotation.startsWith "对于" then
      groups.contains ["公民的", "申诉、控告或者检举"] &&
      groups.contains ["必须", "查清事实，负责处理"] && groups.contains ["查清事实", "，", "负责处理"]
    else groups.contains ["压制", "和", "打击报复"]
  | "3" => groups.contains ["由于", "国家机关和国家工作人员侵犯公民权利"] &&
      groups.contains ["国家机关和国家工作人员", "侵犯", "公民权利"] &&
      groups.contains ["依照法律规定取得赔偿的", "权利"]
  | _ => false

private def author41 : ObjectId := ⟨"author"⟩
private def official41 : ObjectId := ⟨"official"⟩
private def organ41 : ObjectId := ⟨"organ"⟩
private def case41 : ObjectId := ⟨"case"⟩
private def factA : ObjectId := ⟨"A"⟩
private def factB : ObjectId := ⟨"B"⟩
private def states41 : List FactStatus := [.established, .negated, .undetermined]
private def classify41 (who kind : ObjectId) : FactStatus :=
  if (who == author41 && kind == oversight.holder) ||
     (who == official41 && (kind == oversight.criticizedOfficial || kind == prohibitRetaliation.person)) ||
     (who == organ41 && kind == oversight.criticizedOrgan) then .established else .undetermined
private def related41 (organ event kind : ObjectId) : FactStatus :=
  if organ == organ41 && event == case41 && kind == oversight.relevant then .established else .undetermined
open oversight in
#guard opinionsFor author41 official41 .established
    (fun who state kind => if state == GeneralPrinciple.stateNature.subject.id
      then classify41 who kind else .undetermined) classify41 ==
    [(criticism, .established), (suggestion, .established)]
#guard oversight.forms == [oversight.appeal, oversight.accusation, oversight.report] &&
  handlePetitions.petitions == oversight.forms
open oversight in
#guard [unlawful, dereliction].all fun ground =>
  let run := fun (target receiver : ObjectId) =>
    filingFor author41 target case41 receiver .established classify41 related41 fun who event object kind =>
      if who == official41 && event == case41 && object == conduct then one ground .established kind
      else .undetermined
  run official41 organ41 == forms.map (fun form => (form, .established)) &&
  run organ41 organ41 == forms.map (fun form => (form, .undetermined)) &&
  run official41 official41 == forms.map (fun form => (form, .undetermined))

-- 同主体、同事件，甲项只有捏造，乙项只有诬告。不能把两项合为一次违反。
open oversight in
private def abuse41 (who event item : ObjectId) (other : FactStatus) :=
  abuseAt who event item .established classify41 fun person incident fact object action =>
    if person != author41 || incident != case41 || object != factsItem then .undetermined
    else if action == maliciousAccusation then (if fact == factB then .established else other)
    else if action == fabricate && fact == factA then .established else .negated
#guard abuse41 author41 case41 factA .negated == .negated &&
  abuse41 author41 case41 factB .negated == .negated &&
  abuse41 author41 factB factA .established == .undetermined &&
  abuse41 official41 case41 factA .established == .undetermined &&
  states41.all fun status => abuse41 author41 case41 factA status == status

open handlePetitions in
#guard predicates == [(investigate, UD.DepRel.obj, submittedFacts),
    (responsibility, UD.DepRel.xcomp, handle)] &&
  handlingRule.effect.2 == [investigate, handle]

open handlePetitions in
#guard states41.all fun investigated => states41.all fun handled =>
  let run := fun record =>
    dutiesAt author41 case41 organ41 .established classify41 related41
      (fun _ _ _ _ => .established)
      (fun actor event who act basis =>
        if (actor, event, who) != (organ41, record, author41) then .undetermined
        else if (act, basis) == (investigate, submittedFacts) then investigated
        else if (act, basis) == (handle, responsibility) then handled
        else .undetermined)
  run case41 == [(investigate, .established, investigated), (handle, .established, handled)] &&
  run factB == [(investigate, .established, .undetermined), (handle, .established, .undetermined)]

open handlePetitions in
#guard petitions.all fun form =>
  let run := fun (record : ObjectId) =>
    dutiesAt author41 case41 organ41 .established classify41 related41
      (fun person event recipient kind =>
        if person == author41 && event == record && recipient == organ41 then one form .established kind
        else .undetermined)
      (fun actor event who action object =>
        if actor != organ41 || event != case41 || who != author41 then .undetermined
        else if action == investigate && object == submittedFacts then .established
        else if action == handle && object == responsibility then .negated else .undetermined)
  run case41 == [(investigate, .established, .established), (handle, .established, .negated)] &&
  run factB == [(investigate, .undetermined, .established), (handle, .undetermined, .negated)]
open prohibitRetaliation in
#guard [suppress, retaliate].all fun action =>
  let run := fun target => retaliationAt official41 case41 target .established classify41
    fun who event person kind => if who == official41 && event == case41 && person == author41
      then one action .established kind else .undetermined
  run author41 == .established && run organ41 == .undetermined

open seekCompensation in
private def compensation41 (who incident injured claimant harm : ObjectId) (cause : FactStatus) :=
  claimAt incident who injured claimant harm .established classify41
    (fun e actor citizen act right =>
      if e == case41 && actor == official41 && citizen == author41 &&
        act == infringement && right == protectedRight then .established else .undetermined)
    (fun person damage role kind =>
      if person == key.claimant && damage == factA && role == sufferer && kind == loss
      then .established else .undetermined)
    (fun e actor citizen person damage =>
      if e == case41 && actor == official41 && citizen == author41 &&
        person == key.claimant && damage == factA then cause else .undetermined)
    (fun e person damage source provision =>
      if e == case41 && person == key.claimant && damage == factA &&
        source == RuleOfLaw.constitutionalSupremacy.nationalLaw && provision == rule
      then .established else .undetermined)
#guard states41.all fun status =>
  compensation41 official41 case41 author41 key.claimant factA status == status &&
  seekCompensation.receivedAt case41 key.claimant factA (fun e person damage act obj =>
    if e == case41 && person == key.claimant && damage == factA &&
      act == seekCompensation.receive && obj == seekCompensation.compensation then status else .undetermined) == status
#guard [(organ41, case41, author41, key.claimant, factA), (official41, factB, author41, key.claimant, factA),
  (official41, case41, key.claimant, author41, factA), (official41, case41, author41, key.claimant, factB)].all
  fun (who, e, injured, claimant, harm) => compensation41 who e injured claimant harm .established == .undetermined
CNLAW-END-TESTS -/
