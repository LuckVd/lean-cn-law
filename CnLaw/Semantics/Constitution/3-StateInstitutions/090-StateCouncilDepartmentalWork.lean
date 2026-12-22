import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«085-StateCouncilIdentity»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«086-StateCouncilOrganization»

/-!
# 部委负责人及部门发文职权

第一款是负责人对本部门工作的职责。第二款的发文权由各部委在本部门权限内依法行使。
-/

namespace CnLaw.Semantics.Constitution.StateCouncilDepartmentalWork
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.StateCouncilIdentity (identity)
open CnLaw.Semantics.Constitution.StateCouncilOrganization (departmentResponsibility councilResponsibility)
open CnLaw.Semantics.Constitution.RuleOfLaw

formalized_article article90
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜国务院各部部长、各委员会主任负责本部门的工作；召集和主持部务会议或者委员会会议、委务会议，讨论决定本部门工作的重大问题。
  | S departments source 90 "1"
    -- AI 层级原文：名词短语｜国务院各部部长、各委员会主任
    | NOUN
      | PROPN "国务院" =>
          use_term identity.cabinetTerm =>
            model cabinet : ObjectId := identity.cabinet =>
              { explanation := "指第八十五条规定的国务院。", value := .term cabinet }
      -- AI 层级原文：名词短语｜各部部长、各委员会主任
      | NOUN collect_selected heads
        -- AI 层级原文：名词短语｜各部部长
        | NOUN
          | NOUN "各部" =>
              use_term departmentResponsibility.ministryTerm =>
                model ministry : OrgType := departmentResponsibility.ministry =>
                  { explanation := "国务院各部。", value := .term ministry }
          | NOUN "部长" =>
              model minister : (ClauseKey `office) := departmentResponsibility.ministerOffice =>
                { explanation := "负责本部工作的首长。", value := .term minister }
        | PUNCT "、",
          { explanation := "按部门类别配对各自负责人。", value := .term departments.heads }
        -- AI 层级原文：名词短语｜各委员会主任
        | NOUN .conj
          | NOUN "各委员会" =>
              use_term departmentResponsibility.commissionTerm =>
                model commission : OrgType := departmentResponsibility.commission =>
                  { explanation := "国务院各委员会。", value := .term commission }
          | NOUN "主任" =>
              model director : (ClauseKey `office) := departmentResponsibility.directorOffice =>
                { explanation := "负责本委员会工作的首长。", value := .term director }
    -- AI 层级原文：动词短语｜负责本部门的工作；召集和主持部务会议或者委员会会议、委务会议，讨论决定本部门工作的重大问题
    | VERB
      -- AI 层级原文：动词短语｜负责本部门的工作
      | VERB
        | VERB "负责" =>
            model direct : ObjectId := ⟨"cn.constitution.art90.direct"⟩ =>
              { explanation := "首长负责自己的部门。", value := .term direct }
        -- AI 层级原文：名词短语｜本部门的工作
        | NOUN
          -- AI 层级原文：名词短语·修饰｜本部门的
          | NOUN .adjunction
            | DET "本" =>
                model own : ObjectId := ⟨"cn.constitution.art90.own"⟩ =>
                  { explanation := "本部门与首长职务实际归属一致。", value := .term own }
            | NOUN "部门" =>
                model department : ObjectId := ⟨"cn.constitution.art90.department"⟩ =>
                  { explanation := "首长所属部门。", value := .term department }
            | PART "的",
                { explanation := "限定工作范围。", value := .term departments.department }
          | NOUN "工作" =>
              model work : ObjectId := ⟨"cn.constitution.art90.work"⟩ =>
                { explanation := "部门工作。", value := .term work }
      | PUNCT "；"
      -- AI 层级原文：动词短语｜召集和主持部务会议或者委员会会议、委务会议
      | VERB .conj
        -- AI 层级原文：动词短语｜召集和主持
        | VERB collect_selected meetingActions
          | VERB "召集" =>
              model convene : ObjectId := ⟨"cn.constitution.art90.convene"⟩ =>
                { explanation := "首长召集对应部门会议。", value := .term convene }
          | CCONJ "和",
            { explanation := "召集、主持都有相同的部门范围。", value := .term departments.meetingActions }
          | VERB "主持" .conj =>
              model chair : ObjectId := ⟨"cn.constitution.art90.chair"⟩ =>
                { explanation := "首长主持对应部门会议。", value := .term chair }
        -- AI 层级原文：名词短语｜部务会议或者
        | NOUN
          | NOUN "部务会议" =>
              model ministryMeeting : ObjectId := ⟨"cn.constitution.art90.ministryMeeting"⟩ =>
                { explanation := "各部首长对应的会议。", value := .term ministryMeeting }
          | CCONJ "或者",
            { explanation := "与各委员会采用的会议形式相区别。", value := .term departments.commission }
        -- AI 层级原文：名词短语｜委员会会议、委务会议
        | NOUN .conj collect_selected commissionMeetings
          | NOUN "委员会会议" =>
              model commissionMeeting : ObjectId := ⟨"cn.constitution.art90.commissionMeeting"⟩ =>
                { explanation := "委员会的会议。", value := .term commissionMeeting }
          | PUNCT "、",
            { explanation := "并列两种委员会会议称谓。", value := .term departments.commission }
          | NOUN "委务会议" .conj =>
              model commissionWorkMeeting : ObjectId := ⟨"cn.constitution.art90.commissionWorkMeeting"⟩ =>
                { explanation := "委员会工作会议。", value := .term commissionWorkMeeting }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜讨论决定本部门工作的重大问题
      | VERB .conj
        -- AI 层级原文：动词短语｜讨论决定
        | VERB collect_selected decisionActions
          | VERB "讨论" =>
              model discuss : ObjectId := ⟨"cn.constitution.art90.discuss"⟩ =>
                { explanation := "讨论本部门重大问题。", value := .term discuss }
          | VERB "决定" .conj =>
              model decide : ObjectId := ⟨"cn.constitution.art90.decide"⟩ =>
                { explanation := "决定该重大问题。", value := .term decide }
        -- AI 层级原文：名词短语｜本部门工作的重大问题
        | NOUN
          -- AI 层级原文：名词短语·修饰｜本部门工作的
          | NOUN .adjunction
            | DET "本",
                { explanation := "重大问题仍限本部门。", value := .term departments.own }
            | NOUN "部门",
                { explanation := "属于各自部门。", value := .term departments.department }
            | NOUN "工作",
                { explanation := "工作范围。", value := .term departments.work }
            | PART "的",
                { explanation := "把重大问题限定在本部门工作内。", value := .term departments.work }
          | ADJ "重大" .amod =>
              model major : ObjectId := ⟨"cn.constitution.art90.major"⟩ =>
                { explanation := "重大限定问题。", value := .term major }
          | NOUN "问题" =>
              model issue : ObjectId := ⟨"cn.constitution.art90.issue"⟩ =>
                { explanation := "讨论决定的对象。", value := .term issue }
      , { formalization := fun node =>
          model root_field rule :
            (List (OrgType × (ClauseKey `office)) × ObjectId × List ObjectId × List ObjectId) :=
            (departments.heads, departments.work, departments.meetingActions, departments.decisionActions) =>
          model canLeadMeeting :=
            (fun (kind : OrgType) (office : (ClauseKey `office)) (act meeting : ObjectId) =>
              departments.heads.contains (kind, office) && departments.meetingActions.contains act &&
                ((kind == departments.ministry && meeting == departments.ministryMeeting) ||
                  (kind == departments.commission &&
                    departments.commissionMeetings.contains meeting))) => node }
    | PUNCT "。"
  -- AI 层级原文：句子｜各部、各委员会根据法律和国务院的行政法规、决定、命令，在本部门的权限内，发布命令、指示和规章。
  | S publication source 90 "2"
    -- AI 层级原文：名词短语｜各部、各委员会
    | NOUN collect_selected publishers
      | NOUN "各部" =>
          use_term departmentResponsibility.ministryTerm =>
            model ministry : OrgType := departmentResponsibility.ministry =>
              { explanation := "国务院各部。", value := .term ministry }
      | PUNCT "、",
        { explanation := "发文主体为两个部门类别。", value := .term publication.publishers }
      -- AI 层级原文：名词短语｜各委员会
      | NOUN .conj
        | NOUN "各委员会" =>
            use_term departmentResponsibility.commissionTerm =>
              model commission : OrgType := departmentResponsibility.commission =>
                { explanation := "国务院各委员会。", value := .term commission }
    -- AI 层级原文：动词短语｜根据法律和国务院的行政法规、决定、命令，在本部门的权限内，发布命令、指示和规章
    | VERB
      -- AI 层级原文：介词短语·修饰｜根据法律和国务院的行政法规、决定、命令
      | ADP .adjunction
        | ADP "根据",
            { explanation := "引出制定依据。", value := .term publication.statute }
        -- AI 层级原文：名词短语｜法律和国务院的行政法规、决定、命令
        | NOUN
          | NOUN "法律" =>
              use_term constitutionalSupremacy.nationalLawTerm =>
                model statute : ObjectId := constitutionalSupremacy.nationalLaw =>
                  { explanation := "法律层级。", value := .term statute }
          | CCONJ "和",
            { explanation := "法律与国务院文书共同处于依据范围。", value := .term publication.statute }
          -- AI 层级原文：名词短语｜国务院的行政法规、决定、命令
          | NOUN .conj collect_selected cabinetActs
            -- AI 层级原文：名词短语·修饰｜国务院的
            | NOUN .adjunction
              | PROPN "国务院" =>
                  use_term identity.cabinetTerm =>
                    model cabinet : ObjectId := identity.cabinet =>
                      { explanation := "指第八十五条规定的国务院。", value := .term cabinet }
              | PART "的",
                  { explanation := "后三类文书由国务院制定或发布。", value := .term publication.cabinet }
            | NOUN "行政法规" =>
                model regulationBasis : ObjectId := ⟨"cn.constitution.art90.regulationBasis"⟩ =>
                  { explanation := "国务院行政法规作为发文依据。", value := .term regulationBasis }
            | PUNCT "、",
              { explanation := "区分三种依据文书。", value := .term publication.cabinet }
            | NOUN "决定" .conj =>
                model decisionBasis : ObjectId := ⟨"cn.constitution.art90.decisionBasis"⟩ =>
                  { explanation := "国务院决定作为发文依据。", value := .term decisionBasis }
            | PUNCT "、",
              { explanation := "列举第三种依据文书。", value := .term publication.cabinet }
            | NOUN "命令" .conj =>
                model orderBasis : ObjectId := ⟨"cn.constitution.art90.orderBasis"⟩ =>
                  { explanation := "国务院命令作为发文依据。", value := .term orderBasis }
      | PUNCT "，"
      -- AI 层级原文：介词短语·修饰｜在本部门的权限内
      | ADP .adjunction
        | ADP "在",
            { explanation := "适用范围限定为本部门权限。", value := .term publication.scope }
        -- AI 层级原文：名词短语｜本部门的权限内
        | NOUN
          -- AI 层级原文：名词短语·修饰｜本部门的
          | NOUN .adjunction
            | DET "本",
                { explanation := "只有当前发文主体。", value := .term publication.publishers }
            | NOUN "部门",
                { explanation := "当前发文部门。", value := .term publication.publishers }
            | PART "的",
                { explanation := "该权限属于发文部门。", value := .term publication.scope }
          | NOUN "权限" =>
              model scope : ObjectId := ⟨"cn.constitution.art90.scope"⟩ =>
                { explanation := "发文要在自身权限内。", value := .term scope }
          | ADP "内",
              { explanation := "限制权限范围。", value := .term publication.scope }
      | PUNCT "，"
      | VERB "发布" =>
          model issue : ObjectId := ⟨"cn.constitution.art90.issue"⟩ =>
            { explanation := "部门依法发布所列文书。", value := .term issue }
      -- AI 层级原文：名词短语｜命令、指示和规章
      | NOUN collect_selected instruments
        | NOUN "命令" =>
            model order : ObjectId := ⟨"cn.constitution.art90.order"⟩ =>
              { explanation := "部委发布的命令。", value := .term order }
        | PUNCT "、",
          { explanation := "列举三种发文类型。", value := .term publication.instruments }
        | NOUN "指示" .conj =>
            model instruction : ObjectId := ⟨"cn.constitution.art90.instruction"⟩ =>
              { explanation := "部委发布的指示。", value := .term instruction }
        | CCONJ "和",
          { explanation := "最后一项同属可发布的文种。", value := .term publication.instruments }
        | NOUN "规章" .conj =>
            model departmentalRule : ObjectId := ⟨"cn.constitution.art90.rule"⟩ =>
              { explanation := "部委发布的规章。", value := .term departmentalRule }
      , { formalization := fun node =>
          model root_field rule :
            (List OrgType × ObjectId × ObjectId × List ObjectId × ObjectId × List ObjectId) :=
            (publication.publishers, publication.cabinetActs.2, publication.statute,
              publication.cabinetActs.1,
              publication.scope, publication.instruments) =>
          model appliesAt :=
            (fun (publisher : CnLaw.Objects.ObjectRef) (kind : OrgType) (event form : ObjectId)
                (belongs : CnLaw.Objects.ObjectRef → ObjectId → OrgType → FactStatus)
                (within : CnLaw.Objects.ObjectRef → ObjectId → ObjectId → ObjectId → FactStatus)
                (basedOn : CnLaw.Objects.ObjectRef → ObjectId → ObjectId → ObjectId → List ObjectId → FactStatus) =>
              FactStatus.all [.ofBool (publication.publishers.contains kind && publication.instruments.contains form),
                belongs publisher publication.cabinetActs.2 kind,
                within publisher event publication.scope form,
                basedOn publisher event publication.statute publication.cabinetActs.2
                  publication.cabinetActs.1]) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StateCouncilDepartmentalWork

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«090-StateCouncilDepartmentalWork»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.StateCouncilDepartmentalWork
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)

private def rows := article90.reviewProjection.sentences
private def reference := CnLawNational.N.Constitution.S001.i_192.rules ++ CnLawNational.N.Constitution.S001.i_193.rules
#guard rows.length == 12 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  reference.map (·.quote)
#guard reference.map (·.kind) == [.duty, .power]
private def states : List FactStatus := [.established, .negated, .undetermined]

open CnLaw.Semantics.Constitution
private def ministry : OrgType := ⟨"prc.sc_ministry"⟩
private def commission : OrgType := ⟨"prc.sc_commission"⟩
private def body : CnLaw.Objects.ObjectRef := .organization ⟨"a-ministry"⟩
private def first : ObjectId := ⟨"publication-one"⟩
private def other : ObjectId := ⟨"publication-two"⟩
#guard departments.heads == [(ministry,⟨⟨"cn.office.minister"⟩⟩),(commission,⟨⟨"cn.office.commissionDirector"⟩⟩)]
#guard departments.canLeadMeeting ministry ⟨⟨"cn.office.minister"⟩⟩ departments.convene departments.ministryMeeting
#guard departments.commissionMeetings == [departments.commissionMeeting, departments.commissionWorkMeeting]
#guard departments.canLeadMeeting commission ⟨⟨"cn.office.commissionDirector"⟩⟩ departments.chair departments.commissionMeeting
#guard !departments.canLeadMeeting commission ⟨⟨"cn.office.commissionDirector"⟩⟩ departments.chair departments.ministryMeeting
#guard departments.canLeadMeeting commission ⟨⟨"cn.office.commissionDirector"⟩⟩ departments.chair departments.commissionWorkMeeting
#guard !departments.canLeadMeeting ministry ⟨⟨"cn.office.minister"⟩⟩ departments.convene departments.commissionMeeting
#guard !departments.canLeadMeeting ministry ⟨⟨"cn.office.commissionDirector"⟩⟩ departments.convene departments.ministryMeeting
#guard publication.cabinetActs ==
  ([publication.regulationBasis, publication.decisionBasis, publication.orderBasis], ⟨"cn-state-council"⟩) &&
  !publication.cabinetActs.1.contains publication.statute
#guard publication.instruments == [publication.order,publication.instruction,publication.departmentalRule] &&
  publication.order != publication.orderBasis
#guard states.all fun state =>
  let belongs := fun actor council kind =>
    FactStatus.ofBool ((actor,council,kind) == (body,⟨"cn-state-council"⟩,ministry))
  let within := fun actor event scope form =>
    if (actor,event,scope,form) == (body,first,publication.scope,publication.instruction) then state else .undetermined
  let basedOn := fun actor event statute council forms =>
    if (actor,event,statute,council,forms) ==
      (body,first,publication.statute,⟨"cn-state-council"⟩,
        [publication.regulationBasis,publication.decisionBasis,publication.orderBasis])
    then .established else .undetermined
  publication.appliesAt body ministry first publication.instruction belongs within basedOn == state &&
  publication.appliesAt body ministry other publication.instruction belongs within basedOn == .undetermined &&
  publication.appliesAt body commission first publication.instruction belongs within basedOn == .negated &&
  publication.appliesAt body ministry first publication.orderBasis belongs within basedOn == .negated

CNLAW-END-TESTS -/
