import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«059-CongressComposition»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«061-CongressSessions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«072-ProposalRights»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»

/-!
# 质询权与受质询机关的答复义务

代表和常委会组成人员各有对应会期。核验提出权、实际质询的相对机关和该机关的答复义务，分别使用对应证据。
-/

namespace CnLaw.Semantics.Constitution.Interpellation
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution.CongressComposition
open CnLaw.Semantics.Constitution.CongressSessions (annual)
open CnLaw.Semantics.Constitution.ProposalRights (proposal)

formalized_article article73
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜全国人民代表大会代表在全国人民代表大会开会期间，全国人民代表大会常务委员会组成人员在常务委员会开会期间，有权依照法律规定的程序提出对国务院或者国务院各部、各委员会的质询案。
  | S interpellation source 73 "1"
    -- AI 层级原文：名词短语｜全国人民代表大会代表在全国人民代表大会开会期间，全国人民代表大会常务委员会组成人员在常务委员会开会期间
    | NOUN collect_selected routes
      -- AI 层级原文：名词短语｜全国人民代表大会代表在全国人民代表大会开会期间
      | NOUN
        -- AI 层级原文：名词短语｜全国人民代表大会代表
        | NOUN
          | PROPN "全国人民代表大会" =>
              use_term powerOrgans.npcTerm =>
                model_word deputyBody : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
                  { explanation := "沿用第二条的全国人民代表大会。", value := .term deputyBody }
          | NOUN "代表" =>
              use_term composition.deputyTerm =>
                model_word deputy : ObjectId := composition.deputy =>
                  { explanation := "沿用第五十九条的全国人大代表。", value := .term deputy }
        -- AI 层级原文：介词短语·修饰｜在全国人民代表大会开会期间
        | ADP .adjunction
          | ADP "在",
              { explanation := "引出全国人大代表所对应的会期。", value := .term interpellation.deputySession }
          -- AI 层级原文：名词短语｜全国人民代表大会开会期间
          | NOUN
            -- AI 层级原文：动词短语·修饰｜全国人民代表大会开会
            | VERB .adjunction
              | PROPN "全国人民代表大会" =>
                  use_term powerOrgans.npcTerm =>
                    model_word deputySession : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
                      { explanation := "沿用第二条的全国人民代表大会。", value := .term deputySession }
              | VERB "开会" =>
                  model_word deputySitting : ObjectId := annual.hold =>
                    { explanation := "事实是全国人大开会。", value := .term deputySitting }
            | NOUN "期间",
                { explanation := "期限限于该会议期间。", value := .term interpellation.deputySitting }
      | PUNCT "，"
      -- AI 层级原文：名词短语｜全国人民代表大会常务委员会组成人员在常务委员会开会期间
      | NOUN .conj
        -- AI 层级原文：名词短语｜全国人民代表大会常务委员会组成人员
        | NOUN
          | PROPN "全国人民代表大会常务委员会" =>
              use_term standing.npcscTerm =>
                model_word memberBody : CnLaw.Objects.ObjectRef := standing.committee =>
                  { explanation := "沿用第五十七条的全国人大常委会。", value := .term memberBody }
          | NOUN "组成人员" =>
              use_term proposal.committeeMemberTerm =>
                model_word member : ObjectId := proposal.member =>
                  { explanation := "承接第七十二条的常委会组成人员。", value := .term member }
        -- AI 层级原文：介词短语·修饰｜在常务委员会开会期间
        | ADP .adjunction
          | ADP "在",
              { explanation := "引出常委会组成人员所对应的会期。", value := .term interpellation.memberSession }
          -- AI 层级原文：名词短语｜常务委员会开会期间
          | NOUN
            -- AI 层级原文：动词短语·修饰｜常务委员会开会
            | VERB .adjunction
              | PROPN "常务委员会" =>
                  use_term standing.npcscTerm =>
                    model_word memberSession : CnLaw.Objects.ObjectRef := standing.committee =>
                      { explanation := "在本句回指全国人大常委会。", value := .term memberSession }
              | VERB "开会" =>
                  model_word memberSitting : ObjectId := annual.hold =>
                    { explanation := "事实是常委会开会。", value := .term memberSitting }
            | NOUN "期间",
                { explanation := "期限限于该会议期间。", value := .term interpellation.memberSitting }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜有权依照法律规定的程序提出对国务院或者国务院各部、各委员会的质询案
    | VERB
      | VERB "有",
          { explanation := "引出提出质询的权利。", value := .term interpellation.authorization }
      | NOUN "权" =>
          model_word authorization : NKind := .right =>
            { explanation := "本句赋予依法提出质询案的权利。", value := .term authorization }
      -- AI 层级原文：介词短语·修饰｜依照法律规定的程序
      | ADP .adjunction
        | ADP "依照",
            { explanation := "规范提出质询的法律依据。", value := .term interpellation.procedure }
        -- AI 层级原文：名词短语｜法律规定的程序
        | NOUN
          -- AI 层级原文：动词短语·修饰｜法律规定的
          | VERB .adjunction
            | NOUN "法律" =>
                model_word statute : ObjectId := proposal.statute =>
                  { explanation := "法律是程序依据。", value := .term statute }
            | VERB "规定" =>
                model_word prescribe : ObjectId := proposal.prescribe =>
                  { explanation := "用法律规定的程序。", value := .term prescribe }
            | PART "的",
                { explanation := "连接法律规定与程序。", value := .term interpellation.prescribe }
          | NOUN "程序" =>
              model_word procedure : ObjectId := proposal.procedure =>
                { explanation := "本次质询的程序须按适用法律查明。", value := .term procedure }
      | VERB "提出" =>
          model_word submit : ObjectId := ⟨"cn.constitution.art73.submit"⟩ =>
            { explanation := "提出的对象是质询案。", value := .term submit }
      -- AI 层级原文：名词短语｜对国务院或者国务院各部、各委员会的质询案
      | NOUN
        -- AI 层级原文：介词短语·修饰｜对国务院或者国务院各部、各委员会的
        | ADP .adjunction
          | ADP "对",
              { explanation := "引出本案相对机关的范围。", value := .term interpellation.cabinet }
          -- AI 层级原文：名词短语｜国务院或者国务院各部、各委员会
          | NOUN
            | PROPN "国务院" =>
                model_word cabinet : CnLaw.Objects.ObjectRef := (.organization CnLaw.Semantics.Constitution.StateInstitution.powers.premierInstitution) =>
                  { explanation := "复用第六十二条的国务院机关身份。", value := .term cabinet }
            | CCONJ "或者",
                { explanation := "列明国务院或其部门两类选择。", value := .term interpellation.cabinet }
            -- AI 层级原文：名词短语｜国务院各部、各委员会
            | NOUN .conj
              | PROPN "国务院" =>
                  model_word departmentOwner : CnLaw.Objects.ObjectRef := interpellation.cabinet =>
                    { explanation := "各部、各委员会隶属同一国务院。", value := .term departmentOwner }
              -- AI 层级原文：名词短语｜各部、各委员会
              | NOUN collect_selected departmentTypes
                | NOUN "各部" =>
                    model_word ministry : OrgType := ⟨"prc.sc_ministry"⟩ =>
                      { explanation := "国务院各部的类别。", value := .term ministry }
                | PUNCT "、" =>
                    ClauseTree.word { explanation := "并列国务院的部与委员会。", value := .term interpellation.departmentTypes }
                | NOUN "各委员会" .conj =>
                    model_word commission : OrgType := ⟨"prc.sc_commission"⟩ =>
                      { explanation := "国务院各委员会的类别。", value := .term commission }
          | PART "的",
              { explanation := "相对机关限定后接质询案。", value := .term interpellation.departmentOwner }
        | NOUN "质询案" =>
            model_word question : ObjectId := ⟨"cn.constitution.art73.question"⟩ =>
              { explanation := "区分本案、其他质询及其他事项。", value := .term question }
      , { formalization := fun node =>
          model_phrase root_field filing : (NKind × ObjectId × ObjectId × ObjectId × ObjectId) :=
            (interpellation.authorization, interpellation.submit, interpellation.question,
              interpellation.statute, interpellation.procedure) =>
          model_phrase targetEligible :=
            (fun (target : CnLaw.Objects.ObjectRef)
                (department : CnLaw.Objects.ObjectRef → CnLaw.Objects.ObjectRef → OrgType → FactStatus) =>
              if target == interpellation.cabinet then .established else
                FactStatus.any (interpellation.departmentTypes.map
                  (department target interpellation.departmentOwner))) =>
          model_phrase maySubmitAt :=
            (fun (person meeting motion : ObjectId) (capacity : CnLaw.Objects.ObjectRef × ObjectId)
                (assembly target : CnLaw.Objects.ObjectRef)
                (holdsRole : ObjectId → CnLaw.Objects.ObjectRef → ObjectId → FactStatus)
                (sitting : CnLaw.Objects.ObjectRef → ObjectId → ObjectId → ObjectId → FactStatus)
                (department : CnLaw.Objects.ObjectRef → CnLaw.Objects.ObjectRef → OrgType → FactStatus)
                (followed : ObjectId → CnLaw.Objects.ObjectRef → CnLaw.Objects.ObjectRef → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) =>
              match interpellation.routes.find? (fun (body, role, session, _) =>
                (body, role) == capacity && session == assembly) with
              | none => FactStatus.negated
              | some (_, _, body, openMeeting) =>
                FactStatus.all [holdsRole person capacity.1 capacity.2, sitting body meeting motion openMeeting,
                  targetEligible target department,
                  followed person body target motion interpellation.question interpellation.statute
                    interpellation.procedure]) => node }
    | PUNCT "。"
  -- AI 层级原文：句子｜受质询的机关必须负责答复。
  | S reply source 73 "1"
    -- AI 层级原文：名词短语｜受质询的机关
    | NOUN
      -- AI 层级原文：动词短语·修饰｜受质询的
      | VERB .adjunction
        | VERB "受" =>
            model_word receive : ObjectId := ⟨"cn.constitution.art73.receive"⟩ =>
              { explanation := "机关实际是本次质询相对者。", value := .term receive }
        | VERB "质询" =>
            model_word question : ObjectId := interpellation.filing.2.2.1 =>
              { explanation := "回指前一句所列范围内的质询案。", value := .term question }
        | PART "的",
            { explanation := "限定义务承担的机关。", value := .term reply.receive }
      | NOUN "机关" =>
          model_word agency : ObjectId := ⟨"cn.constitution.art73.agency"⟩ =>
            { explanation := "必须是本案的被质询机关。", value := .term agency }
    -- AI 层级原文：动词短语｜必须负责答复
    | VERB
      | ADV "必须" =>
          model_word answerDuty : NKind := .duty =>
            { explanation := "答复是受质询机关的法定义务。", value := .term answerDuty }
      | VERB "负责",
          { explanation := "义务由该机关承担。", value := .term reply.answerDuty }
      | VERB "答复" =>
          model_word answer : ObjectId := ⟨"cn.constitution.art73.answer"⟩ =>
            { explanation := "本项义务与实际答复分开。", value := .term answer }
      , { formalization := fun node =>
          model_phrase root_field obligation : (NKind × ObjectId × ObjectId × ObjectId) :=
            (reply.answerDuty, reply.question, reply.receive, reply.answer) =>
          model_phrase dutyAt :=
            (fun (target respondent : CnLaw.Objects.ObjectRef) (motion : ObjectId)
                (department : CnLaw.Objects.ObjectRef → CnLaw.Objects.ObjectRef → OrgType → FactStatus)
                (addressed : CnLaw.Objects.ObjectRef → ObjectId → ObjectId → ObjectId → FactStatus) =>
              FactStatus.all [.ofBool (target == respondent), interpellation.targetEligible target department,
                addressed target motion obligation.2.1 obligation.2.2.1]) =>
          model_phrase performanceAt :=
            (fun (target respondent : CnLaw.Objects.ObjectRef) (motion : ObjectId)
                (department : CnLaw.Objects.ObjectRef → CnLaw.Objects.ObjectRef → OrgType → FactStatus)
                (addressed answered : CnLaw.Objects.ObjectRef → ObjectId → ObjectId → ObjectId → FactStatus) =>
              (dutyAt target respondent motion department addressed).and
                (answered respondent motion obligation.2.1 obligation.2.2.2)) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.Interpellation

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«073-Interpellation»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.Interpellation
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)

private def rows := article73.reviewProjection.sentences
private def reference := CnLawNational.N.Constitution.S001.i_157.rules
#guard rows.length == 12 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  reference.map (·.quote)
#guard reference.map (·.kind) == [.right, .duty]
private def states : List FactStatus := [.established, .negated, .undetermined]

open CnLaw.Semantics.Constitution.CongressComposition
private def bill : ObjectId := ⟨"bill"⟩
private def otherBill : ObjectId := ⟨"other-bill"⟩
private def meeting : ObjectId := ⟨"meeting"⟩
private def proposer : ObjectId := ⟨"member"⟩
private def cabinet : CnLaw.Objects.ObjectRef := .organization ⟨"cn-state-council"⟩
private def ministry : CnLaw.Objects.ObjectRef := .organization ⟨"ministry"⟩
private def unrelated : CnLaw.Objects.ObjectRef := .organization ⟨"not-a-department"⟩
private def department (target owner : CnLaw.Objects.ObjectRef) (kind : OrgType) :=
  FactStatus.ofBool (target == ministry && owner == cabinet && kind == ⟨"prc.sc_ministry"⟩)
#guard interpellation.routes.map (fun (org, role, body, _) => ((org, role), body)) == [
  ((powerOrgans.npc, composition.deputy), powerOrgans.npc),
  ((standing.committee, ⟨"cn.constitution.art72.committeeMember"⟩), standing.committee)]
#guard interpellation.routes.all fun (org, role, body, _) =>
  let capacity := (org, role)
  states.all fun active =>
    let holding := fun who actor role => FactStatus.ofBool (who == proposer && (actor, role) == capacity)
    let sitting := fun actor actual motion operation =>
      if (actor, actual, motion, operation) == (body, meeting, bill, ⟨"cn.constitution.art61.hold"⟩)
      then active else .undetermined
    let followed := fun _ _ _ _ _ _ _ => .established
    let query := interpellation.maySubmitAt proposer meeting
    let wrong := if body == powerOrgans.npc then standing.committee else powerOrgans.npc
    query bill capacity body cabinet holding sitting department followed == active &&
    query bill capacity body ministry holding sitting department followed == active &&
    query bill capacity wrong cabinet holding sitting department followed == .negated &&
    query bill capacity body unrelated holding sitting department followed == .negated &&
    query otherBill capacity body cabinet holding sitting department followed == .undetermined
#guard states.all fun addressed => states.all fun answered =>
  let delivery := fun actor matter category action =>
    if (actor, matter, category, action) ==
      (ministry, bill, ⟨"cn.constitution.art73.question"⟩, ⟨"cn.constitution.art73.receive"⟩)
    then addressed else .undetermined
  let response := fun actor matter category action =>
    if (actor, matter, category, action) ==
      (ministry, bill, ⟨"cn.constitution.art73.question"⟩, ⟨"cn.constitution.art73.answer"⟩)
    then answered else .undetermined
  reply.dutyAt ministry ministry bill department delivery == addressed &&
  reply.dutyAt ministry cabinet bill department delivery == .negated &&
  reply.dutyAt ministry ministry otherBill department delivery == .undetermined &&
  reply.performanceAt ministry ministry bill department delivery response == addressed.and answered

CNLAW-END-TESTS -/
