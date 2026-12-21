import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«085-StateCouncilIdentity»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«086-StateCouncilOrganization»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«087-StateCouncilTerm»

/-!
# 国务院领导、协助与会议

总理领导，副总理及国务委员协助。常务会议的组成和总理对两类会议的职权分别登记。
-/

namespace CnLaw.Semantics.Constitution.StateCouncilMeetings
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.StateCouncilIdentity (identity)
open CnLaw.Semantics.Constitution.StateCouncilOrganization (composition councilResponsibility)

formalized_article article88
  retained_from .enacted1982
  source 88
  where
  -- AI 层级原文：句子｜总理领导国务院的工作。
  | S leadership source "1"
    | NOUN "总理" =>
        model_word premier : Personnel.Office := councilResponsibility.head =>
          { explanation := "与国务院组成中的对应职务一致。", value := .term premier }
    -- AI 层级原文：动词短语｜领导国务院的工作
    | VERB
      | VERB "领导" =>
          model_word lead : ObjectId := ⟨"cn.constitution.art88.lead"⟩ =>
            { explanation := "由总理领导国务院工作。", value := .term lead }
      -- AI 层级原文：名词短语｜国务院的工作
      | NOUN
        -- AI 层级原文：名词短语·修饰｜国务院的
        | NOUN .adjunction
          | PROPN "国务院" =>
              use_term identity.cabinetTerm =>
                model_word cabinet : ObjectId := identity.cabinet =>
                  { explanation := "指第八十五条规定的国务院。", value := .term cabinet }
          | PART "的",
              { explanation := "工作属于国务院。", value := .term leadership.cabinet }
        | NOUN "工作" =>
            model_word work : ObjectId := ⟨"cn.constitution.art88.work"⟩ =>
              { explanation := "总理领导国务院的工作。", value := .term work }
      , { formalization := fun node =>
          model_phrase root_field rule : (Personnel.Office × ObjectId × ObjectId × ObjectId) :=
            (leadership.premier, leadership.lead, leadership.cabinet, leadership.work) => node }
    | PUNCT "。"
  -- AI 层级原文：句子｜副总理、国务委员协助总理工作。
  | S assistance source "1"
    -- AI 层级原文：名词短语｜副总理、国务委员
    | NOUN collect_selected assistants
      | NOUN "副总理" =>
          model_word vice : Personnel.Office := composition.viceSeat.1 =>
            { explanation := "与国务院组成中的对应职务一致。", value := .term vice }
      | PUNCT "、" =>
          ClauseTree.word { explanation := "连接同一谓语支配的职务。", value := .term assistants }
      | NOUN "国务委员" .conj =>
          model_word councillor : Personnel.Office := composition.councillorSeat.1 =>
            { explanation := "与国务院组成中的对应职务一致。", value := .term councillor }
    -- AI 层级原文：动词短语｜协助总理工作
    | VERB
      | VERB "协助" =>
          model_word assist : ObjectId := ⟨"cn.constitution.art88.assist"⟩ =>
            { explanation := "所列职务协助总理。", value := .term assist }
      -- AI 层级原文：动词短语｜总理工作
      | VERB
        | NOUN "总理" =>
            model_word recipient : Personnel.Office := leadership.premier =>
              { explanation := "与国务院组成中的对应职务一致。", value := .term recipient }
        | VERB "工作" =>
            model_word work : ObjectId := leadership.work =>
              { explanation := "协助总理的工作。", value := .term work }
      , { formalization := fun node =>
          model_phrase root_field rule : (List Personnel.Office × ObjectId × Personnel.Office × ObjectId) :=
            (assistance.assistants, assistance.assist, assistance.recipient, assistance.work) =>
          model_phrase appliesTo :=
            (fun (actor recipient : Personnel.Office) =>
              assistance.assistants.contains actor && recipient == assistance.recipient) => node }
    | PUNCT "。"
  -- AI 层级原文：句子｜总理、副总理、国务委员、秘书长组成国务院常务会议。
  | S standingMeeting source "2"
    -- AI 层级原文：名词短语｜总理、副总理、国务委员、秘书长
    | NOUN collect_selected members
      | NOUN "总理" =>
          model_word premier : Personnel.Office := councilResponsibility.head =>
            { explanation := "与国务院组成中的对应职务一致。", value := .term premier }
      | PUNCT "、" =>
          ClauseTree.word { explanation := "连接同一谓语支配的职务。", value := .term members }
      | NOUN "副总理" .conj =>
          model_word vice : Personnel.Office := composition.viceSeat.1 =>
            { explanation := "与国务院组成中的对应职务一致。", value := .term vice }
      | PUNCT "、" =>
          ClauseTree.word { explanation := "连接同一谓语支配的职务。", value := .term members }
      | NOUN "国务委员" .conj =>
          model_word councillor : Personnel.Office := composition.councillorSeat.1 =>
            { explanation := "与国务院组成中的对应职务一致。", value := .term councillor }
      | PUNCT "、" =>
          ClauseTree.word { explanation := "连接同一谓语支配的职务。", value := .term members }
      | NOUN "秘书长" .conj =>
          model_word secretary : Personnel.Office := composition.secretarySeat.1 =>
            { explanation := "与国务院组成中的对应职务一致。", value := .term secretary }
    -- AI 层级原文：动词短语｜组成国务院常务会议
    | VERB
      | VERB "组成" =>
          model_word compose : ObjectId := composition.compose =>
            { explanation := "用于本条常务会议成员范围。", value := .term compose }
      -- AI 层级原文：名词短语｜国务院常务会议
      | NOUN
        | PROPN "国务院" =>
            use_term identity.cabinetTerm =>
              model_word cabinet : ObjectId := identity.cabinet =>
                { explanation := "指第八十五条规定的国务院。", value := .term cabinet }
        | NOUN "常务会议" export_term standingMeetingTerm =>
            model_word meeting : ObjectId := ⟨"cn.constitution.art88.standingMeeting"⟩ =>
              { explanation := "国务院常务会议类别。", value := .term meeting }
      , { formalization := fun node =>
          model_phrase root_field rule : (List Personnel.Office × ObjectId × ObjectId × ObjectId) :=
            (standingMeeting.members, standingMeeting.compose, standingMeeting.cabinet, standingMeeting.meeting) =>
          model_phrase memberOf :=
            (fun (organ : ObjectId) (office : Personnel.Office) =>
              organ == standingMeeting.cabinet && standingMeeting.members.contains office) => node }
    | PUNCT "。"
  -- AI 层级原文：句子｜总理召集和主持国务院常务会议和国务院全体会议。
  | S proceedings source "3"
    | NOUN "总理" =>
        model_word premier : Personnel.Office := councilResponsibility.head =>
          { explanation := "与国务院组成中的对应职务一致。", value := .term premier }
    -- AI 层级原文：动词短语｜召集和主持国务院常务会议和国务院全体会议
    | VERB
      -- AI 层级原文：动词短语｜召集和主持
      | VERB collect_selected actions
        | VERB "召集" =>
            model_word convene : ObjectId := ⟨"cn.constitution.art88.convene"⟩ =>
              { explanation := "总理召集两类会议。", value := .term convene }
        | CCONJ "和" =>
            ClauseTree.word { explanation := "两种行动各自适用。", value := .term proceedings.actions }
        | VERB "主持" .conj =>
            model_word chair : ObjectId := ⟨"cn.constitution.art88.chair"⟩ =>
              { explanation := "总理主持两类会议。", value := .term chair }
      -- AI 层级原文：名词短语｜国务院常务会议和国务院全体会议
      | NOUN collect_selected meetings
        -- AI 层级原文：名词短语｜国务院常务会议
        | NOUN
          | PROPN "国务院" =>
              use_term identity.cabinetTerm =>
                model_word standingCouncil : ObjectId := identity.cabinet =>
                  { explanation := "指第八十五条规定的国务院。", value := .term standingCouncil }
          | NOUN "常务会议" =>
              use_term standingMeeting.standingMeetingTerm =>
                model_word standing : ObjectId := standingMeeting.meeting =>
                  { explanation := "指本条常务会议。", value := .term standing }
        | CCONJ "和" =>
            ClauseTree.word { explanation := "两类会议都是召集及主持的对象。", value := .term proceedings.meetings }
        -- AI 层级原文：名词短语｜国务院全体会议
        | NOUN .conj
          | PROPN "国务院" =>
              use_term identity.cabinetTerm =>
                model_word plenaryCouncil : ObjectId := identity.cabinet =>
                  { explanation := "指第八十五条规定的国务院。", value := .term plenaryCouncil }
          | NOUN "全体会议" =>
              model_word plenary : ObjectId := ⟨"cn.constitution.art88.plenary"⟩ =>
                { explanation := "国务院全体会议。", value := .term plenary }
      , { formalization := fun node =>
          model_phrase root_field rule : (Personnel.Office × List ObjectId × List (ObjectId × ObjectId)) :=
            (proceedings.premier, proceedings.actions, proceedings.meetings) =>
          model_phrase authorizes :=
            (fun (organ : ObjectId) (office : Personnel.Office) (act meeting : ObjectId) =>
              office == proceedings.premier && proceedings.actions.contains act &&
                proceedings.meetings.contains (organ, meeting)) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StateCouncilMeetings

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«088-StateCouncilMeetings»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«068-StandingCommitteeLeadership»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.StateCouncilMeetings
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)

private def rows := article88.reviewProjection.sentences
private def reference := CnLawNational.N.Constitution.S001.i_188.rules ++ CnLawNational.N.Constitution.S001.i_189.rules ++ CnLawNational.N.Constitution.S001.i_190.rules
#guard rows.length == 24 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  reference.map (·.quote)
#guard reference.map (·.kind) == [.power, .duty, .definition, .power]
private def states : List FactStatus := [.established, .negated, .undetermined]

open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.StateCouncilOrganization (composition)
open CnLaw.Semantics.Constitution.StateCouncilTerm (limit)
private def council : OrgId := ⟨"cn-state-council"⟩
#guard leadership.rule == (.premier, ⟨"cn.constitution.art88.lead"⟩, council, ⟨"cn.constitution.art88.work"⟩)
#guard assistance.assistants == [.vicePremier, .stateCouncillor]
#guard assistance.appliesTo .vicePremier .premier && assistance.appliesTo .stateCouncillor .premier
#guard !assistance.appliesTo .vicePremier .stateCouncillor &&
  !assistance.appliesTo .secretaryGeneral .premier
#guard standingMeeting.members == [.premier, .vicePremier, .stateCouncillor, .secretaryGeneral]
#guard standingMeeting.memberOf council .secretaryGeneral &&
  (composition.seatScope .secretaryGeneral).isSome && limit.exceedsLimit .secretaryGeneral 3 == none
private def npcSecretaryAssistance :=
  CnLaw.Semantics.Constitution.StandingCommitteeLeadership.assistance.obligation
#guard npcSecretaryAssistance.2.1 == standing.committee
#guard npcSecretaryAssistance.2.2.1.contains
  CnLaw.Semantics.Constitution.StandingCommitteeComposition.offices.secretary
#guard match standing.committee with
  | .organization employer => !standingMeeting.memberOf employer .secretaryGeneral
  | _ => false
#guard ([proceedings.convene, proceedings.chair].all fun act =>
  [proceedings.standing, proceedings.plenary].all fun meeting =>
    proceedings.authorizes council .premier act meeting &&
    !proceedings.authorizes council .secretaryGeneral act meeting &&
    !proceedings.authorizes ⟨"cn-npc-standing-committee"⟩ .premier act meeting)

CNLAW-END-TESTS -/
