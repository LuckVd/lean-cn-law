import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«068-StandingCommitteeLeadership»

/-!
# 全国人大常委会向全国人大负责并报告工作

两个谓语共用常委会主语和「对全国人民代表大会」介词短语。
是否履行分别按事项和证据判断。
-/

namespace CnLaw.Semantics.Constitution.StandingCommitteeAccountability
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution.StandingCommitteeLeadership (leadership)

formalized_article article69
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜全国人民代表大会常务委员会对全国人民代表大会负责并报告工作。
  | S accountability source 69 "1"
    | PROPN "全国人民代表大会常务委员会" =>
        use_term standing.npcscTerm =>
          model_word actor : CnLaw.Objects.ObjectRef := standing.committee =>
            { explanation := "沿用第五十七条的全国人大常委会。", value := .term actor }
    -- AI 层级原文：动词短语｜对全国人民代表大会负责并报告工作
    | VERB
      -- AI 层级原文：介词短语·修饰｜对全国人民代表大会
      | ADP .adjunction
        | ADP "对",
            { explanation := "引出负责和报告所指向的同一个机关。", value := .term accountability.recipient }
        | PROPN "全国人民代表大会" =>
            use_term powerOrgans.npcTerm =>
              model_word recipient : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
                { explanation := "沿用第二条的全国人民代表大会。", value := .term recipient }
      -- AI 层级原文：动词短语｜负责并报告工作
      | VERB
        | VERB "负责" =>
            model_word responsibility : ObjectId := ⟨"cn.constitution.art69.responsibility"⟩ =>
              { explanation := "负责义务与报告工作分别履行。", value := .term responsibility }
        | CCONJ "并" =>
            ClauseTree.word { explanation := "并列两项义务，共用主体和相对机关。", value := .term accountability.obligation }
        -- AI 层级原文：动词短语｜报告工作
        | VERB .conj
          | VERB "报告" =>
              model_word report : ObjectId := ⟨"cn.constitution.art69.report"⟩ =>
                { explanation := "向同一相对机关报告工作。", value := .term report }
          | NOUN "工作" =>
              model_word work : ObjectId := leadership.work =>
                { explanation := "限定报告的内容。", value := .term work }
      , { formalization := fun node =>
          model_phrase root_field obligation : (NKind × CnLaw.Objects.ObjectRef × CnLaw.Objects.ObjectRef × List ObjectId × ObjectId) :=
            (NKind.duty, accountability.actor, accountability.recipient,
              [accountability.responsibility, accountability.report], accountability.work) =>
          model_phrase performanceAt :=
            (fun (actor recipient : CnLaw.Objects.ObjectRef) (matter action : ObjectId)
                (observed : CnLaw.Objects.ObjectRef → CnLaw.Objects.ObjectRef → ObjectId → ObjectId → Option ObjectId → FactStatus) =>
              let (_, issuer, addressee, duties, work) := obligation
              (FactStatus.ofBool (actor == issuer && recipient == addressee && duties.contains action)).and
                (observed actor recipient matter action (if action == accountability.report then some work else none))) =>
            node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StandingCommitteeAccountability

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«069-StandingCommitteeAccountability»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.StandingCommitteeAccountability
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)

private def rows := article69.reviewProjection.sentences
private def reference := CnLawNational.N.Constitution.S001.i_151.rules
#guard rows.length == 6 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard (rows.map (·.source.quotation)).eraseDups == reference.map (·.quote)
#guard reference.map (·.kind) == [.duty]
#guard accountability.obligation == (.duty, standing.committee, powerOrgans.npc,
  [⟨"cn.constitution.art69.responsibility"⟩, ⟨"cn.constitution.art69.report"⟩],
  ⟨"cn.constitution.art68.committeeWork"⟩)

private def firstMatter : ObjectId := ⟨"first"⟩
private def secondMatter : ObjectId := ⟨"second"⟩
private def states : List FactStatus := [.established, .negated, .undetermined]
#guard states.all fun responsible => states.all fun reported =>
  let proof := fun a r matter act target =>
    if a != standing.committee || r != powerOrgans.npc || matter != firstMatter then .undetermined
    else if act == ⟨"cn.constitution.art69.responsibility"⟩ && target == none then responsible
    else if act == ⟨"cn.constitution.art69.report"⟩ &&
        target == some ⟨"cn.constitution.art68.committeeWork"⟩ then reported else .undetermined
  let query := accountability.performanceAt standing.committee powerOrgans.npc
  query firstMatter accountability.responsibility proof == responsible &&
  query firstMatter accountability.report proof == reported &&
  query secondMatter accountability.report proof == .undetermined &&
  accountability.performanceAt standing.committee standing.committee firstMatter accountability.report proof ==
    .negated
CNLAW-END-TESTS -/
