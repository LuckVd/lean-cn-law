import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»

/-!
# 全国人大和常委会的组织、工作程序由法律规定

两机关共用组织和工作程序两类法律保留。核对法律依据是否确实规定所查询的机关与事项。
-/

namespace CnLaw.Semantics.Constitution.CongressLegislativeReservation
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution.RuleOfLaw

formalized_article article78
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜全国人民代表大会和全国人民代表大会常务委员会的组织和工作程序由法律规定。
  | S reservation source 78 "1"
    -- AI 层级原文：名词短语｜全国人民代表大会和全国人民代表大会常务委员会的组织和工作程序
    | NOUN
      -- AI 层级原文：名词短语·修饰｜全国人民代表大会和全国人民代表大会常务委员会的
      | NOUN .adjunction
        -- AI 层级原文：名词短语｜全国人民代表大会和全国人民代表大会常务委员会
        | NOUN collect_selected bodies
          | PROPN "全国人民代表大会" =>
              use_term powerOrgans.npcTerm =>
                model_word congress : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
                  { explanation := "沿用第二条的全国人民代表大会。", value := .term congress }
          | CCONJ "和" =>
              ClauseTree.word { explanation := "两个并列机关共用法律保留。", value := .term reservation.bodies }
          | PROPN "全国人民代表大会常务委员会" .conj =>
              use_term standing.npcscTerm =>
                model_word standingCommittee : CnLaw.Objects.ObjectRef := standing.committee =>
                  { explanation := "沿用第五十七条的全国人大常委会。", value := .term standingCommittee }
        | PART "的",
            { explanation := "确定组织和工作程序所归属的机关。", value := .term reservation.bodies }
      -- AI 层级原文：名词短语｜组织和工作程序
      | NOUN collect_selected subjects
        | NOUN "组织" =>
            model_word organization : ObjectId := ⟨"cn.constitution.art78.organization"⟩ =>
              { explanation := "机关的组织由法律规定。", value := .term organization }
        | CCONJ "和" =>
            ClauseTree.word { explanation := "组织和工作程序两类事项。", value := .term reservation.subjects }
        -- AI 层级原文：名词短语｜工作程序
        | NOUN .conj
          | NOUN "工作",
              { explanation := "限定为机关工作程序。", value := .term reservation.procedure }
          | NOUN "程序" =>
              model_word procedure : ObjectId := ⟨"cn.constitution.art78.procedure"⟩ =>
                { explanation := "机关工作程序由法律规定。", value := .term procedure }
    -- AI 层级原文：动词短语｜由法律规定
    | VERB
      -- AI 层级原文：介词短语·修饰｜由法律
      | ADP .adjunction
        | ADP "由",
            { explanation := "指明作出规定的规范形式。", value := .term reservation.statute }
        | NOUN "法律" =>
            use_term constitutionalSupremacy.nationalLawTerm =>
              model_word statute : ObjectId := constitutionalSupremacy.nationalLaw =>
                { explanation := "沿用第五条的法律类别。", value := .term statute }
      | VERB "规定" =>
          model_word prescribe : ObjectId := ⟨"cn.constitution.art78.prescribe"⟩ =>
            { explanation := "组织和工作程序的法律保留。", value := .term prescribe }
      , { formalization := fun node =>
          model_phrase root_field reserved : (List CnLaw.Objects.ObjectRef × List ObjectId × ObjectId × ObjectId) :=
            (reservation.bodies, reservation.subjects, reservation.statute, reservation.prescribe) =>
          model_phrase reservedFor :=
            (fun (body : CnLaw.Objects.ObjectRef) (subject : ObjectId) =>
              FactStatus.ofBool (reserved.1.contains body && reserved.2.1.contains subject)) =>
          model_phrase legalBasisAt :=
            (fun (body : CnLaw.Objects.ObjectRef) (subject actualSource : ObjectId)
                (sourceIs : ObjectId → ObjectId → FactStatus)
                (governs : ObjectId → CnLaw.Objects.ObjectRef → ObjectId → ObjectId → FactStatus) =>
              FactStatus.all [reservedFor body subject, sourceIs actualSource reservation.statute,
                governs actualSource body subject reservation.prescribe]) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.CongressLegislativeReservation

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«078-CongressLegislativeReservation»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.CongressLegislativeReservation
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)

private def rows := article78.reviewProjection.sentences
private def reference := CnLawNational.N.Constitution.S001.i_163.rules
#guard rows.length == 6 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  reference.map (·.quote)
#guard reference.map (·.kind) == [.other]
private def states : List FactStatus := [.established, .negated, .undetermined]

private def legalSource : ObjectId := ⟨"legal-source"⟩
#guard reservation.bodies == [powerOrgans.npc, standing.committee]
#guard reservation.subjects == [⟨"cn.constitution.art78.organization"⟩, ⟨"cn.constitution.art78.procedure"⟩]
#guard reservation.bodies.all fun body => reservation.subjects.all fun subject =>
  states.all fun result =>
    let source := fun ref kind => FactStatus.ofBool (ref == legalSource && kind == reservation.statute)
    let governs := fun ref actor matter action =>
      if (ref,actor,matter,action) == (legalSource,body,subject,reservation.prescribe)
      then result else .undetermined
    let other := if subject == reservation.organization then reservation.procedure else reservation.organization
    reservation.legalBasisAt body subject legalSource source governs == result &&
    reservation.legalBasisAt body other legalSource source governs == .undetermined &&
    reservation.legalBasisAt body subject ⟨"lower-level-source"⟩ source governs == .negated

CNLAW-END-TESTS -/
