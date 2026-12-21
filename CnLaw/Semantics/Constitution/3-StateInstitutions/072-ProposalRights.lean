import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«059-CongressComposition»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«070-SpecialCommittees»

/-!
# 全国人大代表和常委会组成人员的提案权

按「分别」配对两类提出者和各自的职权范围。法定程序及议案是否在该机关权限内须分别核实。
-/

namespace CnLaw.Semantics.Constitution.ProposalRights
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution.CongressComposition
open CnLaw.Semantics.Constitution.SpecialCommittees (billWork)

formalized_article article72
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜全国人民代表大会代表和全国人民代表大会常务委员会组成人员，有权依照法律规定的程序分别提出属于全国人民代表大会和全国人民代表大会常务委员会职权范围内的议案。
  | S proposal source 72 "1"
    -- AI 层级原文：名词短语｜全国人民代表大会代表和全国人民代表大会常务委员会组成人员
    | NOUN collect_selected capacities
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
      | CCONJ "和" =>
          ClauseTree.word { explanation := "并列两种提出者身份。", value := .term proposal.capacities }
      -- AI 层级原文：名词短语｜全国人民代表大会常务委员会组成人员
      | NOUN .conj
        | PROPN "全国人民代表大会常务委员会" =>
            use_term standing.npcscTerm =>
              model_word memberBody : CnLaw.Objects.ObjectRef := standing.committee =>
                { explanation := "沿用第五十七条的全国人大常委会。", value := .term memberBody }
        | NOUN "组成人员" export_term committeeMemberTerm =>
            model_word member : ObjectId := ⟨"cn.constitution.art72.committeeMember"⟩ =>
              { explanation := "包括常委会各组成职务，不仅指普通委员。", value := .term member }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜有权依照法律规定的程序分别提出属于全国人民代表大会和全国人民代表大会常务委员会职权范围内的议案
    | VERB
      | VERB "有",
          { explanation := "引出提出议案的权利。", value := .term proposal.authorization }
      | NOUN "权" =>
          model_word authorization : NKind := .right =>
            { explanation := "本条保障提出议案的权利。", value := .term authorization }
      -- AI 层级原文：介词短语·修饰｜依照法律规定的程序
      | ADP .adjunction
        | ADP "依照",
            { explanation := "引入提出本案的程序依据。", value := .term proposal.procedure }
        -- AI 层级原文：名词短语｜法律规定的程序
        | NOUN
          -- AI 层级原文：动词短语·修饰｜法律规定的
          | VERB .adjunction
            | NOUN "法律" =>
                model_word statute : ObjectId := ⟨"cn.constitution.art72.statute"⟩ =>
                  { explanation := "这里的程序应有法律依据。", value := .term statute }
            | VERB "规定" =>
                model_word prescribe : ObjectId := ⟨"cn.constitution.art72.prescribe"⟩ =>
                  { explanation := "限制程序的来源。", value := .term prescribe }
            | PART "的",
                { explanation := "连接法律规定及程序。", value := .term proposal.prescribe }
          | NOUN "程序" =>
              model_word procedure : ObjectId := ⟨"cn.constitution.art72.procedure"⟩ =>
                { explanation := "具体案件在相应机关遵守的法定程序。", value := .term procedure }
      | ADV "分别" =>
          model_word respectively :
            (List (CnLaw.Objects.ObjectRef × ObjectId) → List CnLaw.Objects.ObjectRef → List ((CnLaw.Objects.ObjectRef × ObjectId) × CnLaw.Objects.ObjectRef)) := List.zip =>
            { explanation := "按原文前后次序将提出身份与相应职权机关对应起来。", value := .term respectively }
      | VERB "提出" =>
          model_word submit : ObjectId := ⟨"cn.constitution.art72.submit"⟩ =>
            { explanation := "提出的对象是属于对应职权范围的议案。", value := .term submit }
      -- AI 层级原文：名词短语｜属于全国人民代表大会和全国人民代表大会常务委员会职权范围内的议案
      | NOUN
        -- AI 层级原文：动词短语·修饰｜属于全国人民代表大会和全国人民代表大会常务委员会职权范围内的
        | VERB .adjunction
          | VERB "属于" =>
              model_word belongs : ObjectId := ⟨"cn.constitution.art72.belongs"⟩ =>
                { explanation := "判断本议案是否在对应机关的职权范围。", value := .term belongs }
          -- AI 层级原文：名词短语｜全国人民代表大会和全国人民代表大会常务委员会职权范围
          | NOUN
            -- AI 层级原文：名词短语｜全国人民代表大会和全国人民代表大会常务委员会
            | NOUN collect_selected authorities
              | PROPN "全国人民代表大会" =>
                  use_term powerOrgans.npcTerm =>
                    model_word congress : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
                      { explanation := "沿用第二条的全国人民代表大会。", value := .term congress }
              | CCONJ "和" =>
                  ClauseTree.word { explanation := "并列两个职权机关。", value := .term proposal.authorities }
              | PROPN "全国人民代表大会常务委员会" .conj =>
                  use_term standing.npcscTerm =>
                    model_word standingCommittee : CnLaw.Objects.ObjectRef := standing.committee =>
                      { explanation := "沿用第五十七条的全国人大常委会。", value := .term standingCommittee }
            | NOUN "职权" =>
                model_word authority : ObjectId := ⟨"cn.constitution.art72.authority"⟩ =>
                  { explanation := "用机关的职权检验议案范围。", value := .term authority }
            | NOUN "范围" =>
                model_word scope : ObjectId := ⟨"cn.constitution.art72.scope"⟩ =>
                  { explanation := "本案必须落在对应机关职权内。", value := .term scope }
          | PART "内",
              { explanation := "属于职权范围的内部。", value := .term proposal.scope }
          | PART "的",
              { explanation := "前面整支限定议案。", value := .term proposal.belongs }
        | NOUN "议案" =>
            model_word bill : ObjectId := billWork.bill =>
              { explanation := "与第七十条同为议案。", value := .term bill }
      , { formalization := fun node =>
          model_phrase root_field routes : (List ((CnLaw.Objects.ObjectRef × ObjectId) × CnLaw.Objects.ObjectRef)) :=
            (proposal.respectively proposal.capacities proposal.authorities) =>
          model_phrase maySubmitAt :=
            (fun (person motion : ObjectId) (capacity : CnLaw.Objects.ObjectRef × ObjectId) (body : CnLaw.Objects.ObjectRef)
                (holdsRole : ObjectId → CnLaw.Objects.ObjectRef → ObjectId → FactStatus)
                (within : CnLaw.Objects.ObjectRef → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
                (procedure : ObjectId → CnLaw.Objects.ObjectRef → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) =>
              FactStatus.all [.ofBool (routes.contains (capacity, body)),
                holdsRole person capacity.1 capacity.2,
                within body motion proposal.bill proposal.authority proposal.scope,
                procedure person body motion proposal.submit proposal.statute proposal.procedure]) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.ProposalRights

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«072-ProposalRights»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.ProposalRights
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)

private def rows := article72.reviewProjection.sentences
private def reference := CnLawNational.N.Constitution.S001.i_156.rules
#guard rows.length == 6 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  reference.map (·.quote)
#guard reference.map (·.kind) == [.right]
private def states : List FactStatus := [.established, .negated, .undetermined]

open CnLaw.Semantics.Constitution.CongressComposition
#guard proposal.routes == [
  ((powerOrgans.npc, composition.deputy), powerOrgans.npc),
  ((standing.committee, ⟨"cn.constitution.art72.committeeMember"⟩), standing.committee)]
private def member : ObjectId := ⟨"member"⟩
private def bill : ObjectId := ⟨"bill"⟩
private def otherBill : ObjectId := ⟨"other-bill"⟩
#guard proposal.routes.all fun (capacity, body) =>
  states.all fun competent => states.all fun followed =>
    let holds := fun who org role => FactStatus.ofBool (who == member && (org, role) == capacity)
    let within := fun forBody matter _ _ _ =>
      if (forBody, matter) == (body, bill) then competent else .undetermined
    let procedure := fun forPerson inBody matter _ _ _ =>
      if (forPerson, inBody, matter) == (member, body, bill) then followed else .undetermined
    let other := if body == powerOrgans.npc then standing.committee else powerOrgans.npc
    proposal.maySubmitAt member bill capacity body holds within procedure == competent.and followed &&
    proposal.maySubmitAt member otherBill capacity body holds within procedure == .undetermined &&
    proposal.maySubmitAt member bill capacity other holds within procedure == .negated

CNLAW-END-TESTS -/
