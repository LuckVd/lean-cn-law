import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«078-CongressLegislativeReservation»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«085-StateCouncilIdentity»

/-!
# 国务院组成及负责制

组成列举属于完整第一款。总理负责制适用于国务院；部长、主任负责制各自适用于所属部委。组织事项由法律规定。
-/

namespace CnLaw.Semantics.Constitution.StateCouncilOrganization
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.StateCouncilIdentity (identity)

formalized_article article86
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜国务院由下列人员组成：总理，副总理若干人，国务委员若干人，各部部长，各委员会主任，审计长，秘书长。
  | S composition source 86 "1"
    | PROPN "国务院" =>
        use_term identity.cabinetTerm =>
          model cabinet : ObjectId := identity.cabinet =>
            { explanation := "指第八十五条的国务院机关。", value := .term cabinet }
    -- AI 层级原文：动词短语｜由下列人员组成：总理，副总理若干人，国务委员若干人，各部部长，各委员会主任，审计长，秘书长
    | VERB
      -- AI 层级原文：介词短语·修饰｜由下列人员
      | ADP .adjunction
        | ADP "由",
            { explanation := "引出下列组成职务。", value := .term composition.slots }
        -- AI 层级原文：名词短语｜下列人员
        | NOUN
          | DET "下列" =>
              model listed : ObjectId := ⟨"cn.constitution.art86.listed"⟩ =>
                { explanation := "指向冒号后的整组成员。", value := .term listed }
          | NOUN "人员" =>
              model persons : ObjectId := ⟨"cn.constitution.art86.persons"⟩ =>
                { explanation := "实际人员与职务类别分开。", value := .term persons }
      | VERB "组成" =>
          model compose : ObjectId := ⟨"cn.constitution.art86.compose"⟩ =>
            { explanation := "列举国务院的组成。", value := .term compose }
      | PUNCT "："
      -- AI 层级原文：名词短语｜总理，副总理若干人，国务委员若干人，各部部长，各委员会主任，审计长，秘书长
      | NOUN collect_selected slots
        | NOUN "总理" =>
            model premierSeat : ((ClauseKey `office) × ObjectId) := (⟨⟨"cn.office.premier"⟩⟩, ⟨"scope.office.listed"⟩) =>
              { explanation := "此处列出国务院组成职务。", value := .term premierSeat }
        | PUNCT "，"
        -- AI 层级原文：名词短语｜副总理若干人
        | NOUN .conj
          | NOUN "副总理" =>
              model viceSeat : ((ClauseKey `office) × ObjectId) := (⟨⟨"cn.office.vicePremier"⟩⟩, ⟨"scope.office.unspecifiedNumber"⟩) =>
                { explanation := "此处列出国务院组成职务。", value := .term viceSeat }
          | NUM "若干",
              { explanation := "不规定明确人数。", value := .term composition.viceSeat.2 }
          | NOUN "人",
              { explanation := "计数单位为人。", value := .term composition.viceSeat.2 }
        | PUNCT "，"
        -- AI 层级原文：名词短语｜国务委员若干人
        | NOUN .conj
          | NOUN "国务委员" =>
              model councillorSeat : ((ClauseKey `office) × ObjectId) := (⟨⟨"cn.office.stateCouncillor"⟩⟩, ⟨"scope.office.unspecifiedNumber"⟩) =>
                { explanation := "此处列出国务院组成职务。", value := .term councillorSeat }
          | NUM "若干",
              { explanation := "不规定明确人数。", value := .term composition.councillorSeat.2 }
          | NOUN "人",
              { explanation := "计数单位为人。", value := .term composition.councillorSeat.2 }
        | PUNCT "，"
        -- AI 层级原文：名词短语｜各部部长
        | NOUN .conj
          | NOUN "各部",
              { explanation := "各部部长为该类机关首长。", value := .term (⟨"prc.sc_ministry"⟩ : OrgType) }
          | NOUN "部长" =>
              model ministerSeat : ((ClauseKey `office) × ObjectId) := (⟨⟨"cn.office.minister"⟩⟩, ⟨"scope.office.eachDepartment"⟩) =>
                { explanation := "此处列出国务院组成职务。", value := .term ministerSeat }
        | PUNCT "，"
        -- AI 层级原文：名词短语｜各委员会主任
        | NOUN .conj
          | NOUN "各委员会",
              { explanation := "限定为国务院各委员会的主任。", value := .term (⟨"prc.sc_commission"⟩ : OrgType) }
          | NOUN "主任" =>
              model directorSeat : ((ClauseKey `office) × ObjectId) := (⟨⟨"cn.office.commissionDirector"⟩⟩, ⟨"scope.office.eachDepartment"⟩) =>
                { explanation := "此处列出国务院组成职务。", value := .term directorSeat }
        | PUNCT "，"
        | NOUN "审计长" .conj =>
            model auditorSeat : ((ClauseKey `office) × ObjectId) := (⟨⟨"cn.office.auditorGeneral"⟩⟩, ⟨"scope.office.listed"⟩) =>
              { explanation := "此处列出国务院组成职务。", value := .term auditorSeat }
        | PUNCT "，"
        | NOUN "秘书长" .conj =>
            model secretarySeat : ((ClauseKey `office) × ObjectId) := (⟨⟨"cn.office.secretaryGeneral"⟩⟩, ⟨"scope.office.listed"⟩) =>
              { explanation := "此处列出国务院组成职务。", value := .term secretarySeat }
      , { formalization := fun node =>
          model root_field compositionRule : (ObjectId × List ((ClauseKey `office) × ObjectId)) :=
            (composition.cabinet, composition.slots) =>
          model seatScope :=
            (fun (office : (ClauseKey `office)) => (composition.slots.find? (fun row => row.1 == office)).map Prod.snd) =>
            node }
    | PUNCT "。"
  -- AI 层级原文：句子｜国务院实行总理负责制。
  | S councilResponsibility source 86 "2"
    | PROPN "国务院" =>
        use_term identity.cabinetTerm =>
          model council : ObjectId := identity.cabinet =>
            { explanation := "指第八十五条的国务院机关。", value := .term council }
    -- AI 层级原文：动词短语｜实行总理负责制
    | VERB
      | VERB "实行" =>
          model practice : ObjectId := ⟨"cn.constitution.art86.practice"⟩ =>
            { explanation := "在国务院实行负责制。", value := .term practice }
      -- AI 层级原文：名词短语｜总理负责制
      | NOUN
        | NOUN "总理" =>
            model head : (ClauseKey `office) := ⟨⟨"cn.office.premier"⟩⟩ =>
              { explanation := "国务院层级负责职务为总理。", value := .term head }
        | NOUN "负责制" =>
            model responsibility : ObjectId := ⟨"cn.constitution.art86.responsibility"⟩ =>
              { explanation := "国务院的总理负责制。", value := .term responsibility }
      , { formalization := fun node =>
          model root_field rule : (ObjectId × (ClauseKey `office) × ObjectId) :=
            (councilResponsibility.council, councilResponsibility.head, councilResponsibility.responsibility) =>
          model responsibleHere :=
            (fun (body : CnLaw.Objects.ObjectRef) (office : (ClauseKey `office)) =>
              body == .organization councilResponsibility.council && office == councilResponsibility.head) => node }
    | PUNCT "。"
  -- AI 层级原文：句子｜各部、各委员会实行部长、主任负责制。
  | S departmentResponsibility source 86 "2"
    -- AI 层级原文：名词短语｜各部、各委员会
    | NOUN collect_selected categories
      | NOUN "各部" export_term ministryTerm =>
          model ministry : OrgType := ⟨"prc.sc_ministry"⟩ =>
            { explanation := "国务院所属的部门类别。", value := .term ministry }
      | PUNCT "、",
        { explanation := "各部及各委员会分别对应各自首长。", value := .term departmentResponsibility.categories }
      | NOUN "各委员会" .conj export_term commissionTerm =>
          model commission : OrgType := ⟨"prc.sc_commission"⟩ =>
            { explanation := "国务院所属的部门类别。", value := .term commission }
    -- AI 层级原文：动词短语｜实行部长、主任负责制
    | VERB
      | VERB "实行" =>
          model practice : ObjectId := councilResponsibility.practice =>
            { explanation := "负责制的实施。", value := .term practice }
      -- AI 层级原文：名词短语｜部长、主任负责制
      | NOUN
        -- AI 层级原文：名词短语｜部长、主任
        | NOUN collect_selected heads
          | NOUN "部长" =>
              model ministerOffice : (ClauseKey `office) := ⟨⟨"cn.office.minister"⟩⟩ =>
                { explanation := "部长负责本部。", value := .term ministerOffice }
          | PUNCT "、",
            { explanation := "部长与主任分别对应各类部门。", value := .term departmentResponsibility.heads }
          | NOUN "主任" .conj =>
              model directorOffice : (ClauseKey `office) := ⟨⟨"cn.office.commissionDirector"⟩⟩ =>
                { explanation := "主任负责本委员会。", value := .term directorOffice }
        | NOUN "负责制" =>
            model responsibility : ObjectId := councilResponsibility.responsibility =>
              { explanation := "部委各自的负责制。", value := .term responsibility }
      , { formalization := fun node =>
          model root_field rules : (List (OrgType × (ClauseKey `office))) :=
            (List.zip departmentResponsibility.categories departmentResponsibility.heads) =>
          model responsibilityAt :=
            (fun (body : CnLaw.Objects.ObjectRef) (kind : OrgType) (office : (ClauseKey `office))
                (memberOf : CnLaw.Objects.ObjectRef → ObjectId → OrgType → FactStatus) =>
              FactStatus.all [.ofBool
                (body != .organization identity.cabinet && rules.contains (kind,office)),
                memberOf body identity.cabinet kind]) => node }
    | PUNCT "。"
  -- AI 层级原文：句子｜国务院的组织由法律规定。
  | S organizationReservation source 86 "3"
    -- AI 层级原文：名词短语｜国务院的组织
    | NOUN
      -- AI 层级原文：名词短语·修饰｜国务院的
      | NOUN .adjunction
        | PROPN "国务院" =>
            use_term identity.cabinetTerm =>
              model council : ObjectId := identity.cabinet =>
                { explanation := "指第八十五条的国务院机关。", value := .term council }
        | PART "的",
            { explanation := "保留事项属于国务院组织。", value := .term organizationReservation.council }
      | NOUN "组织" =>
          model subject : ObjectId := ⟨"cn.constitution.art86.subject"⟩ =>
            { explanation := "保留事项是组织。", value := .term subject }
    -- AI 层级原文：动词短语｜由法律规定
    | VERB
      -- AI 层级原文：介词短语·修饰｜由法律
      | ADP .adjunction
        | ADP "由",
            { explanation := "明确要求法律规定。", value := .term organizationReservation.statute }
        | NOUN "法律" =>
            use_term constitutionalSupremacy.nationalLawTerm =>
              model statute : ObjectId := constitutionalSupremacy.nationalLaw =>
                { explanation := "法律保留的规范层级。", value := .term statute }
      | VERB "规定" =>
          model prescribe : ObjectId := ⟨"cn.constitution.art86.prescribe"⟩ =>
            { explanation := "由法律规定国务院组织。", value := .term prescribe }
      , { formalization := fun node =>
          model root_field rule : (ObjectId × ObjectId × ObjectId × ObjectId) :=
            (organizationReservation.council, organizationReservation.subject,
              organizationReservation.statute, organizationReservation.prescribe) =>
          model regulatedAt :=
            (fun (body : ObjectId) (provision : ObjectId)
                (format : ObjectId → ObjectId → FactStatus)
                (governs : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) =>
              FactStatus.all [.ofBool (body == organizationReservation.council),
                format provision organizationReservation.statute,
                governs provision body organizationReservation.subject organizationReservation.prescribe]) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StateCouncilOrganization

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«086-StateCouncilOrganization»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.StateCouncilOrganization
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)

open CnLaw.Semantics.Constitution
private def rows := article86.reviewProjection.sentences
private def compositionLines := CnLawNational.N.Constitution.S001.i_176.rules ++ CnLawNational.N.Constitution.S001.i_177.rules ++ CnLawNational.N.Constitution.S001.i_178.rules ++ CnLawNational.N.Constitution.S001.i_179.rules ++ CnLawNational.N.Constitution.S001.i_180.rules ++ CnLawNational.N.Constitution.S001.i_181.rules ++ CnLawNational.N.Constitution.S001.i_182.rules ++ CnLawNational.N.Constitution.S001.i_183.rules
private def responsibility := CnLawNational.N.Constitution.S001.i_184.rules
private def organization := CnLawNational.N.Constitution.S001.i_185.rules
#guard rows.length == 24 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard (rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation) ==
  [String.join (compositionLines.map (·.quote))] ++ (responsibility.flatMap fun rule =>
    ((rule.quote.splitOn "。").filter (!·.isEmpty)).map (· ++ "。")) ++ organization.map (·.quote)
#guard composition.slots == [(⟨⟨"cn.office.premier"⟩⟩,⟨"scope.office.listed"⟩),(⟨⟨"cn.office.vicePremier"⟩⟩,⟨"scope.office.unspecifiedNumber"⟩),
  (⟨⟨"cn.office.stateCouncillor"⟩⟩,⟨"scope.office.unspecifiedNumber"⟩),(⟨⟨"cn.office.minister"⟩⟩,⟨"scope.office.eachDepartment"⟩),(⟨⟨"cn.office.commissionDirector"⟩⟩,⟨"scope.office.eachDepartment"⟩),
  (⟨⟨"cn.office.auditorGeneral"⟩⟩,⟨"scope.office.listed"⟩),(⟨⟨"cn.office.secretaryGeneral"⟩⟩,⟨"scope.office.listed"⟩)]
#guard composition.seatScope ⟨⟨"cn.office.president"⟩⟩ == none
private def council : CnLaw.Objects.ObjectRef := .organization ⟨"cn-state-council"⟩
private def department : CnLaw.Objects.ObjectRef := .organization ⟨"cabinet-department"⟩
private def ministry : OrgType := ⟨"prc.sc_ministry"⟩
private def commission : OrgType := ⟨"prc.sc_commission"⟩
#guard councilResponsibility.responsibleHere council ⟨⟨"cn.office.premier"⟩⟩ &&
  !councilResponsibility.responsibleHere council ⟨⟨"cn.office.minister"⟩⟩
#guard departmentResponsibility.rules == [(ministry,⟨⟨"cn.office.minister"⟩⟩),(commission,⟨⟨"cn.office.commissionDirector"⟩⟩)]
#guard ([.established,.negated,.undetermined] : List FactStatus).all fun belongs =>
  let memberOf := fun body owner kind =>
    if (body,owner,kind) == (department,⟨"cn-state-council"⟩,ministry) then belongs else .undetermined
  departmentResponsibility.responsibilityAt department ministry ⟨⟨"cn.office.minister"⟩⟩ memberOf == belongs &&
  departmentResponsibility.responsibilityAt department ministry ⟨⟨"cn.office.commissionDirector"⟩⟩ memberOf == .negated &&
  departmentResponsibility.responsibilityAt council ministry ⟨⟨"cn.office.minister"⟩⟩ memberOf == .negated

CNLAW-END-TESTS -/
