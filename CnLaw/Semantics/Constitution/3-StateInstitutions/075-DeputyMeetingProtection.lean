import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«059-CongressComposition»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«061-CongressSessions»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»

/-!
# 全国人大会议上的代表发言与表决保障

保护依赖代表身份、本次大会会议和该行为与会议的实际关联。一般发表及会外言行留待其他法源判断。
-/

namespace CnLaw.Semantics.Constitution.DeputyMeetingProtection
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution.CongressComposition
open CnLaw.Semantics.Constitution.CongressSessions (annual)
open CnLaw.Semantics.Constitution.RuleOfLaw

formalized_article article75
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜全国人民代表大会代表在全国人民代表大会各种会议上的发言和表决，不受法律追究。
  | S proceedings source 75 "1"
    -- AI 层级原文：名词短语｜全国人民代表大会代表在全国人民代表大会各种会议上的发言和表决
    | NOUN
      -- AI 层级原文：名词短语｜全国人民代表大会代表
      | NOUN
        | PROPN "全国人民代表大会" =>
            use_term powerOrgans.npcTerm =>
              model_word holderCongress : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
                { explanation := "沿用第二条的全国人民代表大会。", value := .term holderCongress }
        | NOUN "代表" =>
            use_term composition.deputyTerm =>
              model_word holderDeputy : ObjectId := composition.deputy =>
                { explanation := "沿用第五十九条的全国人大代表。", value := .term holderDeputy }
      -- AI 层级原文：名词短语｜在全国人民代表大会各种会议上的发言和表决
      | NOUN
        -- AI 层级原文：介词短语·修饰｜在全国人民代表大会各种会议上的
        | ADP .adjunction
          | ADP "在",
              { explanation := "限定后面两类受保障行为的地点和场合。", value := .term proceedings.meeting }
          -- AI 层级原文：名词短语｜全国人民代表大会各种会议
          | NOUN
            | PROPN "全国人民代表大会" =>
                use_term powerOrgans.npcTerm =>
                  model_word meetingBody : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
                    { explanation := "沿用第二条的全国人民代表大会。", value := .term meetingBody }
            | DET "各种" =>
                model_word allMeetings : CnLaw.LegalModel.ScopeQuantifier := .universal =>
                  { explanation := "覆盖全国人大的各类会议。", value := .term allMeetings }
            | NOUN "会议" =>
                use_term annual.meetingTerm =>
                  model_word meeting : ObjectId := annual.meeting =>
                    { explanation := "对应本案发生的全国人大会议。", value := .term meeting }
          | ADP "上",
              { explanation := "行为须发生在对应会议上。", value := .term proceedings.meeting }
          | PART "的",
              { explanation := "修饰发言和表决。", value := .term proceedings.meeting }
        -- AI 层级原文：动词短语｜发言和表决
        | VERB collect_selected conduct
          | VERB "发言" =>
              model_word speak : ObjectId := ⟨"cn.constitution.art75.speak"⟩ =>
                { explanation := "会议发言属于列明保障行为。", value := .term speak }
          | CCONJ "和" =>
              ClauseTree.word { explanation := "并列发言和表决。", value := .term proceedings.conduct }
          | VERB "表决" .conj =>
              model_word vote : ObjectId := ⟨"cn.constitution.art75.vote"⟩ =>
                { explanation := "会议表决属于列明保障行为。", value := .term vote }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜不受法律追究
    | VERB
      | ADV "不" =>
          model_word exemptionKind : NKind := .exemption =>
            { explanation := "本条效果是免于法律追究。", value := .term exemptionKind }
      | VERB "受",
          { explanation := "法律追究由该项保障排除。", value := .term proceedings.exemptionKind }
      -- AI 层级原文：动词短语｜法律追究
      | VERB
        | NOUN "法律" =>
            use_term constitutionalSupremacy.nationalLawTerm =>
              model_word legalBasis : ObjectId := constitutionalSupremacy.nationalLaw =>
                { explanation := "沿用第五条的法律类别。", value := .term legalBasis }
        | VERB "追究" =>
            model_word pursue : ObjectId := ⟨"cn.constitution.art75.pursue"⟩ =>
              { explanation := "指向对本次会议行为的法律追究。", value := .term pursue }
      , { formalization := fun node =>
          model_phrase root_field effect : (NKind × ObjectId × ObjectId) :=
            (proceedings.exemptionKind, proceedings.legalBasis, proceedings.pursue) =>
          model_phrase protectionAt :=
            (fun (holder meeting event action : ObjectId)
                (holds : ObjectId → CnLaw.Objects.ObjectRef → ObjectId → FactStatus)
                (meetingOf : ObjectId → CnLaw.Objects.ObjectRef → ObjectId → FactStatus)
                (during : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) =>
              FactStatus.all [.ofBool
                (proceedings.allMeetings == .universal && proceedings.conduct.contains action),
                holds holder proceedings.holderCongress proceedings.holderDeputy,
                meetingOf meeting proceedings.meetingBody proceedings.meeting,
                during holder meeting event action]) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.DeputyMeetingProtection

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«075-DeputyMeetingProtection»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.DeputyMeetingProtection
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)

private def rows := article75.reviewProjection.sentences
private def reference := CnLawNational.N.Constitution.S001.i_159.rules
#guard rows.length == 6 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  reference.map (·.quote)
#guard reference.map (·.kind) == [.exemption]
private def states : List FactStatus := [.established, .negated, .undetermined]

private def person : ObjectId := ⟨"person"⟩
private def meeting : ObjectId := ⟨"meeting"⟩
private def event : ObjectId := ⟨"event"⟩
#guard proceedings.conduct == [⟨"cn.constitution.art75.speak"⟩, ⟨"cn.constitution.art75.vote"⟩]
#guard proceedings.effect.1 == .exemption
#guard proceedings.conduct.all fun action =>
  states.all fun atMeeting =>
    let holds := fun who body _ => FactStatus.ofBool (who == person && body == powerOrgans.npc)
    let meetingOf := fun session body _ => FactStatus.ofBool (session == meeting && body == powerOrgans.npc)
    let during := fun who session act kind =>
      if (who, session, act, kind) == (person, meeting, event, action) then atMeeting else .undetermined
    proceedings.protectionAt person meeting event action holds meetingOf during == atMeeting &&
    proceedings.protectionAt person ⟨"outside"⟩ event action holds meetingOf during == .negated &&
    proceedings.protectionAt person meeting ⟨"other-event"⟩ action holds meetingOf during == .undetermined

CNLAW-END-TESTS -/
