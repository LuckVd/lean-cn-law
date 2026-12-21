import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»

/-!
# 特定问题调查、决议和材料

组织调查委员会、依据其报告作出相应决议与调查中的材料义务，分别核验其事实条件。
-/

namespace CnLaw.Semantics.Constitution.InvestigationCommittees
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution.PrivateProperty (protectListedOwnership)
open CnLaw.Semantics.Constitution.RuleOfLaw

formalized_article article71
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜全国人民代表大会和全国人民代表大会常务委员会认为必要的时候，可以组织关于特定问题的调查委员会，并且根据调查委员会的报告，作出相应的决议。
  | S inquiry source 71 "1"
    -- AI 层级原文：名词短语｜全国人民代表大会和全国人民代表大会常务委员会
    | NOUN collect_selected authorities
      | PROPN "全国人民代表大会" =>
          use_term powerOrgans.npcTerm =>
            model_word congress : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
              { explanation := "沿用第二条的全国人民代表大会。", value := .term congress }
      | CCONJ "和" =>
          ClauseTree.word { explanation := "明列两个机关。", value := .term inquiry.authorities }
      | PROPN "全国人民代表大会常务委员会" .conj =>
          use_term standing.npcscTerm =>
            model_word standingCommittee : CnLaw.Objects.ObjectRef := standing.committee =>
              { explanation := "沿用第五十七条的全国人大常委会。", value := .term standingCommittee }
    -- AI 层级原文：动词短语｜认为必要的时候，可以组织关于特定问题的调查委员会，并且根据调查委员会的报告，作出相应的决议
    | VERB
      -- AI 层级原文：名词短语·修饰｜认为必要的时候
      | NOUN .adjunction
        -- AI 层级原文：动词短语·修饰｜认为必要的
        | VERB .adjunction
          | VERB "认为" =>
              model_word assessment : ObjectId := ⟨"cn.constitution.art71.assessment"⟩ =>
                { explanation := "必要性是该机关的判断。", value := .term assessment }
          | ADJ "必要" =>
              model_word organizationNecessity : ObjectId := ⟨"cn.constitution.art71.organizationNecessity"⟩ =>
                { explanation := "须就该问题核验必要性。", value := .term organizationNecessity }
          | PART "的",
              { explanation := "将判断作为行使权能的前提。", value := .term inquiry.assessment }
        | NOUN "时候",
            { explanation := "标记作出必要判断的情形。", value := .term inquiry.organizationNecessity }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜可以组织关于特定问题的调查委员会
      | VERB
        | AUX "可以" =>
            model_word authorization : NKind := .power =>
              { explanation := "规定组织调查的权限。", value := .term authorization }
        | VERB "组织" =>
            model_word organize : ObjectId := ⟨"cn.constitution.art71.organize"⟩ =>
              { explanation := "组织特定问题的调查委员会。", value := .term organize }
        -- AI 层级原文：名词短语｜关于特定问题的调查委员会
        | NOUN
          -- AI 层级原文：介词短语·修饰｜关于特定问题的
          | ADP .adjunction
            | ADP "关于",
                { explanation := "引入调查对象。", value := .term inquiry.question }
            -- AI 层级原文：名词短语｜特定问题
            | NOUN
              | ADJ "特定" .amod =>
                  model_word specific : ObjectId := ⟨"cn.constitution.art71.specific"⟩ =>
                    { explanation := "限定调查问题为特定问题。", value := .term specific }
              | NOUN "问题" =>
                  model_word question : ObjectId := ⟨"cn.constitution.art71.question"⟩ =>
                    { explanation := "具体问题由个案证据识别。", value := .term question }
            | PART "的",
                { explanation := "调查委员会针对所限定的问题。", value := .term inquiry.specific }
          | NOUN "调查委员会" export_term investigationCommitteeTerm =>
              model_word commission : OrgType := ⟨"prc.npc.investigation_committee"⟩ =>
                { explanation := "委员会类别，各次调查依具体机关识别。", value := .term commission }
      | PUNCT "，"
      | CCONJ "并且",
          { explanation := "连接组织和依报告作决议两个职权。", value := .term inquiry.decide }
      -- AI 层级原文：动词短语｜根据调查委员会的报告，作出相应的决议
      | VERB .conj
        -- AI 层级原文：介词短语·修饰｜根据调查委员会的报告
        | ADP .adjunction
          | ADP "根据",
              { explanation := "引入本项调查报告，限于决议分句。", value := .term inquiry.report }
          -- AI 层级原文：名词短语｜调查委员会的报告
          | NOUN
            -- AI 层级原文：名词短语·修饰｜调查委员会的
            | NOUN .adjunction
              | NOUN "调查委员会" =>
                  model_word reportOwner : OrgType := inquiry.commission =>
                    { explanation := "回指同一句前面的调查委员会。", value := .term reportOwner }
              | PART "的",
                  { explanation := "限定报告来源。", value := .term inquiry.reportOwner }
            | NOUN "报告" =>
                model_word report : ObjectId := ⟨"cn.constitution.art71.report"⟩ =>
                  { explanation := "报告必须来自本次调查委员会。", value := .term report }
        | PUNCT "，"
        | VERB "作出" =>
            model_word decide : ObjectId := ⟨"cn.constitution.art71.decide"⟩ =>
              { explanation := "依本次报告作出决议。", value := .term decide }
        -- AI 层级原文：名词短语｜相应的决议
        | NOUN
          | ADJ "相应" .amod =>
              model_word correspondence : ObjectId := ⟨"cn.constitution.art71.correspondence"⟩ =>
                { explanation := "要求决议与报告相应。", value := .term correspondence }
          | PART "的",
              { explanation := "相应性限定决议。", value := .term inquiry.correspondence }
          | NOUN "决议" =>
              model_word resolution : ObjectId := ⟨"cn.constitution.art71.resolution"⟩ =>
                { explanation := "决议与组织调查是不同动作。", value := .term resolution }
      , { formalization := fun node =>
          model_phrase organizeAt :=
            (fun (actor : CnLaw.Objects.ObjectRef) (issue caseId : ObjectId)
                (assessed : CnLaw.Objects.ObjectRef → ObjectId → ObjectId → ObjectId → FactStatus)
                (specific : ObjectId → ObjectId → ObjectId → FactStatus) =>
              FactStatus.all [.ofBool (inquiry.authorities.contains actor),
                assessed actor caseId issue inquiry.organizationNecessity,
                specific caseId issue inquiry.specific]) =>
          model_phrase resolutionAt :=
            (fun (actor commission : CnLaw.Objects.ObjectRef) (caseId report resolution : ObjectId)
                (received : CnLaw.Objects.ObjectRef → CnLaw.Objects.ObjectRef → OrgType → ObjectId → ObjectId → ObjectId → FactStatus)
                (corresponds : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) =>
              FactStatus.all [.ofBool (inquiry.authorities.contains actor),
                received actor commission inquiry.reportOwner caseId report inquiry.report,
                corresponds caseId report resolution inquiry.correspondence]) => node }
    | PUNCT "。"
  -- AI 层级原文：句子｜调查委员会进行调查的时候，一切有关的国家机关、社会团体和公民都有义务向它提供必要的材料。
  | S materials source 71 "2"
    -- AI 层级原文：名词短语·修饰｜调查委员会进行调查的时候
    | NOUN .adjunction
      -- AI 层级原文：动词短语·修饰｜调查委员会进行调查的
      | VERB .adjunction
        | NOUN "调查委员会" =>
            use_term inquiry.investigationCommitteeTerm =>
              model_word commission : OrgType := inquiry.commission =>
                { explanation := "承接第一款的调查委员会。", value := .term commission }
        | VERB "进行",
            { explanation := "时间条件为正在实施本项调查。", value := .term materials.investigate }
        | VERB "调查" =>
            model_word investigate : ObjectId := ⟨"cn.constitution.art71.investigate"⟩ =>
              { explanation := "调查事实应对应本委员会和本事项。", value := .term investigate }
        | PART "的",
            { explanation := "将调查作为时间条件。", value := .term materials.investigate }
      | NOUN "时候",
          { explanation := "调查进行期间适用。", value := .term materials.investigate }
    | PUNCT "，"
    -- AI 层级原文：名词短语｜一切有关的国家机关、社会团体和公民
    | NOUN
      | DET "一切" =>
          model_word allSuppliers : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "三类相关主体均在范围内。", value := .term allSuppliers }
      -- AI 层级原文：形容词短语·修饰｜有关的
      | ADJ .adjunction
        | ADJ "有关" =>
            model_word relation : ObjectId := ⟨"cn.constitution.art71.relation"⟩ =>
              { explanation := "须与本次调查有联系。", value := .term relation }
        | PART "的",
            { explanation := "相关性限定后列三类主体。", value := .term materials.relation }
      -- AI 层级原文：名词短语｜国家机关、社会团体和公民
      | NOUN collect_selected suppliers
        | NOUN "国家机关" =>
            use_term complianceDuty.stateAuthorityTerm =>
              model_word stateOrgan : ObjectId := complianceDuty.stateOrgans =>
                { explanation := "复用第五条的国家机关类别。", value := .term stateOrgan }
        | PUNCT "、" =>
            ClauseTree.word { explanation := "并列国家机关和社会团体。", value := .term materials.suppliers }
        | NOUN "社会团体" .conj =>
            use_term complianceDuty.socialAssociationsTerm =>
              model_word socialGroup : ObjectId := complianceDuty.associations =>
                { explanation := "复用第五条的社会团体类别。", value := .term socialGroup }
        | CCONJ "和" =>
            ClauseTree.word { explanation := "接入公民这一并列类别。", value := .term materials.suppliers }
        | NOUN "公民" .conj =>
            use_term protectListedOwnership.citizenTerm =>
              model_word citizen : ObjectId := protectListedOwnership.citizen =>
                { explanation := "第三类潜在材料提供者。", value := .term citizen }
    -- AI 层级原文：动词短语｜都有义务向它提供必要的材料
    | VERB
      | ADV "都",
          { explanation := "三类相关主体共同承担。", value := .term materials.allSuppliers }
      | VERB "有",
          { explanation := "表明存在法定义务。", value := .term materials.materialDuty }
      | NOUN "义务" =>
          model_word materialDuty : NKind := .duty =>
            { explanation := "提供材料是义务。", value := .term materialDuty }
      -- AI 层级原文：介词短语·修饰｜向它
      | ADP .adjunction
        | ADP "向",
            { explanation := "引出接收材料的机关。", value := .term materials.receiver }
        | PRON "它" =>
            model_word receiver : OrgType := materials.commission =>
              { explanation := "回指正在调查的委员会。", value := .term receiver }
      | VERB "提供" =>
          model_word provide : ObjectId := ⟨"cn.constitution.art71.provide"⟩ =>
            { explanation := "向本次调查委员会提供。", value := .term provide }
      -- AI 层级原文：名词短语｜必要的材料
      | NOUN
        | ADJ "必要" .amod =>
            model_word materialNecessity : ObjectId := ⟨"cn.constitution.art71.materialNecessity"⟩ =>
              { explanation := "材料须对本次调查必要。", value := .term materialNecessity }
        | PART "的",
            { explanation := "必要性限定材料。", value := .term materials.materialNecessity }
        | NOUN "材料" =>
            model_word material : ObjectId := ⟨"cn.constitution.art71.material"⟩ =>
              { explanation := "具体材料须按本次调查核验。", value := .term material }
      , { formalization := fun node =>
          model_phrase owesAt :=
            (fun (supplier : ObjectId) (commission recipient : CnLaw.Objects.ObjectRef) (caseId material : ObjectId)
                (category : ObjectId → ObjectId → FactStatus)
                (active : CnLaw.Objects.ObjectRef → OrgType → ObjectId → ObjectId → FactStatus)
                (related : ObjectId → CnLaw.Objects.ObjectRef → ObjectId → ObjectId → FactStatus)
                (necessary : ObjectId → CnLaw.Objects.ObjectRef → ObjectId → ObjectId → FactStatus) =>
              FactStatus.all [.ofBool (recipient == commission),
                FactStatus.any (materials.suppliers.map (category supplier)),
                active commission materials.receiver caseId materials.investigate,
                related supplier commission caseId materials.relation,
                necessary material commission caseId materials.materialNecessity]) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.InvestigationCommittees

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«071-InvestigationCommittees»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.InvestigationCommittees
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)

private def rows := article71.reviewProjection.sentences
private def reference := CnLawNational.N.Constitution.S001.i_154.rules ++ CnLawNational.N.Constitution.S001.i_155.rules
#guard rows.length == 12 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  reference.map (·.quote)
#guard reference.map (·.kind) == [.power, .duty]
private def states : List FactStatus := [.established, .negated, .undetermined]

private def issue : ObjectId := ⟨"issue"⟩
private def inquiryId : ObjectId := ⟨"inquiry"⟩
private def otherId : ObjectId := ⟨"other"⟩
private def board : CnLaw.Objects.ObjectRef := .organization ⟨"investigation-board"⟩
private def anotherBoard : CnLaw.Objects.ObjectRef := .organization ⟨"another-board"⟩
private def report : ObjectId := ⟨"report"⟩
private def resolution : ObjectId := ⟨"resolution"⟩
private def material : ObjectId := ⟨"record"⟩
#guard inquiry.authorities == [powerOrgans.npc, standing.committee]
#guard states.all fun necessity =>
  let assessed := fun body caseId question kind =>
    if body == powerOrgans.npc && caseId == inquiryId && question == issue &&
        kind == ⟨"cn.constitution.art71.organizationNecessity"⟩ then necessity else .undetermined
  let specific := fun _ _ _ => .established
  inquiry.organizeAt powerOrgans.npc issue inquiryId assessed specific == necessity &&
  inquiry.organizeAt powerOrgans.npc issue otherId assessed specific == .undetermined &&
  inquiry.organizeAt board issue inquiryId assessed specific == .negated
#guard states.all fun reportStatus =>
  let received := fun actor source kind caseId document property =>
    if actor == powerOrgans.npc && source == board && kind == ⟨"prc.npc.investigation_committee"⟩ &&
        caseId == inquiryId && document == report && property == ⟨"cn.constitution.art71.report"⟩
    then reportStatus else .undetermined
  let corresponds := fun _ _ _ _ => .established
  inquiry.resolutionAt powerOrgans.npc board inquiryId report resolution received corresponds == reportStatus &&
  inquiry.resolutionAt powerOrgans.npc anotherBoard inquiryId report resolution received corresponds == .undetermined &&
  inquiry.resolutionAt powerOrgans.npc board inquiryId otherId resolution received corresponds == .undetermined
#guard materials.suppliers.length == 3 && materials.suppliers.eraseDups.length == 3
#guard states.all fun activeStatus =>
  let category := fun actor kind => FactStatus.ofBool
    (actor == issue && kind == ⟨"cn.constitution.art5.stateOrgans"⟩)
  let active := fun source kind caseId operation =>
    if source == board && kind == ⟨"prc.npc.investigation_committee"⟩ &&
        caseId == inquiryId && operation == ⟨"cn.constitution.art71.investigate"⟩
    then activeStatus else .undetermined
  let related := fun _ _ _ _ => .established
  let necessary := fun record source caseId condition =>
    if (record, source, caseId, condition) ==
        (material, board, inquiryId, ⟨"cn.constitution.art71.materialNecessity"⟩)
    then .established else .undetermined
  materials.owesAt issue board board inquiryId material category active related necessary == activeStatus &&
  materials.owesAt issue board anotherBoard inquiryId material category active related necessary == .negated &&
  materials.owesAt issue board board otherId material category active related necessary == .undetermined

CNLAW-END-TESTS -/
