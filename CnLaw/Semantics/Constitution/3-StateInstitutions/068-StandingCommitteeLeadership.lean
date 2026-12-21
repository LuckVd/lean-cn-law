import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«065-StandingCommitteeComposition»

/-!
# 全国人大常委会委员长与委员长会议

主持常委会工作和召集常委会会议由委员长负责。副委员长和秘书长是协助者。
委员长会议另有组成与事项范围。职务、事项资格与某次行为的证据分别核验。
-/

namespace CnLaw.Semantics.Constitution.StandingCommitteeLeadership
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution.StandingCommitteeComposition (offices)

formalized_article article68
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜全国人民代表大会常务委员会委员长主持全国人民代表大会常务委员会的工作，召集全国人民代表大会常务委员会会议。
  | S leadership source 68 "1"
    -- AI 层级原文：名词短语｜全国人民代表大会常务委员会委员长
    | NOUN
      | PROPN "全国人民代表大会常务委员会" .compound =>
          use_term standing.npcscTerm =>
            model_word employer : CnLaw.Objects.ObjectRef := standing.committee =>
              { explanation := "沿用第五十七条的全国人大常委会。", value := .term employer }
      | NOUN "委员长" =>
          use_term offices.chairTerm =>
            model_word chair : ObjectId := offices.chair =>
              { explanation := "沿用第六十五条的常委会职务。", value := .term chair }
    -- AI 层级原文：动词短语｜主持全国人民代表大会常务委员会的工作，召集全国人民代表大会常务委员会会议
    | VERB
      -- AI 层级原文：动词短语｜主持全国人民代表大会常务委员会的工作
      | VERB
        | VERB "主持" =>
            model_word preside : ObjectId := ⟨"cn.constitution.art68.preside"⟩ =>
              { explanation := "职务行为的对象是常委会工作。", value := .term preside }
        -- AI 层级原文：名词短语｜全国人民代表大会常务委员会的工作
        | NOUN
          -- AI 层级原文：专名短语·修饰｜全国人民代表大会常务委员会的
          | PROPN .adjunction
            | PROPN "全国人民代表大会常务委员会" =>
                use_term standing.npcscTerm =>
                  model_word workOwner : CnLaw.Objects.ObjectRef := standing.committee =>
                    { explanation := "沿用第五十七条的全国人大常委会。", value := .term workOwner }
            | PART "的",
                { explanation := "把工作归于全国人大常委会。", value := .term leadership.workOwner }
          | NOUN "工作" =>
              model_word work : ObjectId := ⟨"cn.constitution.art68.committeeWork"⟩ =>
                { explanation := "主持的对象是常委会工作。", value := .term work }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜召集全国人民代表大会常务委员会会议
      | VERB .conj
        | VERB "召集" =>
            model_word convene : ObjectId := ⟨"cn.constitution.art68.convene"⟩ =>
              { explanation := "与主持并列，共用委员长主语。", value := .term convene }
        -- AI 层级原文：名词短语｜全国人民代表大会常务委员会会议
        | NOUN
          | PROPN "全国人民代表大会常务委员会" .compound =>
              use_term standing.npcscTerm =>
                model_word meetingOwner : CnLaw.Objects.ObjectRef := standing.committee =>
                  { explanation := "沿用第五十七条的全国人大常委会。", value := .term meetingOwner }
          | NOUN "会议" =>
              model_word meeting : ObjectId := ⟨"cn.constitution.art68.committeeMeeting"⟩ =>
                { explanation := "召集的对象是常委会会议。", value := .term meeting }
      , { formalization := fun node =>
          model_phrase root_field mandates :
            (List ((CnLaw.Objects.ObjectRef × ObjectId) × ObjectId × CnLaw.Objects.ObjectRef × ObjectId)) :=
            [(⟨leadership.employer, leadership.chair⟩, leadership.preside,
                leadership.workOwner, leadership.work),
              (⟨leadership.employer, leadership.chair⟩, leadership.convene,
                leadership.meetingOwner, leadership.meeting)] =>
          model_phrase actionAt :=
            (fun (actor : CnLaw.Objects.ObjectRef × ObjectId) (event action : ObjectId) (owner : CnLaw.Objects.ObjectRef) (target : ObjectId)
                (observed : (CnLaw.Objects.ObjectRef × ObjectId) → ObjectId → ObjectId → CnLaw.Objects.ObjectRef → ObjectId → FactStatus) =>
              (FactStatus.ofBool (mandates.contains (actor, action, owner, target))).and
                (observed actor event action owner target)) => node }
    | PUNCT "。"
  -- AI 层级原文：句子｜副委员长、秘书长协助委员长工作。
  | S assistance source 68 "1"
    -- AI 层级原文：名词短语｜副委员长、秘书长
    | NOUN collect_selected helpers
      | NOUN "副委员长" =>
          use_term offices.viceChairTerm =>
            model_word vice : ObjectId := offices.viceChair =>
              { explanation := "沿用第六十五条的常委会职务。", value := .term vice }
      | PUNCT "、" =>
          ClauseTree.word { explanation := "两类协助职务的并列分隔。", value := .term assistance.helpers }
      | NOUN "秘书长" .conj =>
          use_term offices.secretaryTerm =>
            model_word secretary : ObjectId := offices.secretary =>
              { explanation := "沿用第六十五条的常委会职务。", value := .term secretary }
    -- AI 层级原文：动词短语｜协助委员长工作
    | VERB
      | VERB "协助" =>
          model_word assist : ObjectId := ⟨"cn.constitution.art68.assist"⟩ =>
            { explanation := "协助委员长履职，区别于主持或者召集。", value := .term assist }
      -- AI 层级原文：动词短语｜委员长工作
      | VERB .ccomp
        | NOUN "委员长" =>
            use_term offices.chairTerm =>
              model_word recipient : ObjectId := offices.chair =>
                { explanation := "沿用第六十五条的常委会职务。", value := .term recipient }
        | VERB "工作" =>
            model_word work : ObjectId := leadership.work =>
              { explanation := "限定协助委员长工作的内容。", value := .term work }
      , { formalization := fun node =>
          model_phrase root_field obligation :
            (NKind × CnLaw.Objects.ObjectRef × List ObjectId × ObjectId × ObjectId × ObjectId) :=
            (.duty, leadership.employer, assistance.helpers, assistance.assist,
              assistance.recipient, assistance.work) =>
          model_phrase assistanceAt :=
            (fun (body : CnLaw.Objects.ObjectRef) (helper recipient event : ObjectId)
                (observed : CnLaw.Objects.ObjectRef → ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) =>
              (FactStatus.ofBool
                (body == obligation.2.1 && obligation.2.2.1.contains helper &&
                  recipient == obligation.2.2.2.2.1)).and
                (observed body helper recipient event obligation.2.2.2.1 obligation.2.2.2.2.2)) => node }
    | PUNCT "。"
  -- AI 层级原文：句子｜委员长、副委员长、秘书长组成委员长会议，处理全国人民代表大会常务委员会的重要日常工作。
  | S chairsMeeting source 68 "2"
    -- AI 层级原文：名词短语｜委员长、副委员长、秘书长
    | NOUN collect_selected members
      | NOUN "委员长" =>
          use_term offices.chairTerm =>
            model_word chair : ObjectId := offices.chair =>
              { explanation := "沿用第六十五条的常委会职务。", value := .term chair }
      | PUNCT "、" =>
          ClauseTree.word { explanation := "组成职务的并列分隔。", value := .term chairsMeeting.members }
      | NOUN "副委员长" .conj =>
          use_term offices.viceChairTerm =>
            model_word vice : ObjectId := offices.viceChair =>
              { explanation := "沿用第六十五条的常委会职务。", value := .term vice }
      | PUNCT "、" =>
          ClauseTree.word { explanation := "组成职务的并列分隔。", value := .term chairsMeeting.members }
      | NOUN "秘书长" .conj =>
          use_term offices.secretaryTerm =>
            model_word secretary : ObjectId := offices.secretary =>
              { explanation := "沿用第六十五条的常委会职务。", value := .term secretary }
    -- AI 层级原文：动词短语｜组成委员长会议，处理全国人民代表大会常务委员会的重要日常工作
    | VERB
      -- AI 层级原文：动词短语｜组成委员长会议
      | VERB
        | VERB "组成" =>
            model_word compose : ObjectId := ⟨"cn.constitution.art68.compose"⟩ =>
              { explanation := "把所列职务编入委员长会议。", value := .term compose }
        | NOUN "委员长会议" export_term chairsMeetingTerm =>
            model_word body : OrgType := ⟨"prc.npcsc.chair_meeting"⟩ =>
              { explanation := "表示委员长会议这一组织类别。", value := .term body }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜处理全国人民代表大会常务委员会的重要日常工作
      | VERB .conj
        | VERB "处理" =>
            model_word handle : ObjectId := ⟨"cn.constitution.art68.handle"⟩ =>
              { explanation := "后分句以所组成的委员长会议为处理事务的机关。", value := .term handle }
        -- AI 层级原文：名词短语｜全国人民代表大会常务委员会的重要日常工作
        | NOUN
          -- AI 层级原文：专名短语·修饰｜全国人民代表大会常务委员会的
          | PROPN .adjunction
            | PROPN "全国人民代表大会常务委员会" =>
                use_term standing.npcscTerm =>
                  model_word workOwner : CnLaw.Objects.ObjectRef := standing.committee =>
                    { explanation := "沿用第五十七条的全国人大常委会。", value := .term workOwner }
            | PART "的",
                { explanation := "将事务限定为常委会工作。", value := .term chairsMeeting.workOwner }
          -- AI 层级原文：名词短语｜重要日常工作
          | NOUN
            | ADJ "重要" .amod =>
                model_word importance : ObjectId := ⟨"cn.constitution.art68.important"⟩ =>
                  { explanation := "重要性须针对同一事务判断。", value := .term importance }
            | ADJ "日常" .amod =>
                model_word routine : ObjectId := ⟨"cn.constitution.art68.routine"⟩ =>
                  { explanation := "须属于日常工作。", value := .term routine }
            | NOUN "工作" =>
                model_word work : ObjectId := leadership.work =>
                  { explanation := "与第一款常委会工作的对象一致。", value := .term work }
      , { formalization := fun node =>
          model_phrase root_field composition : (ObjectId × List ObjectId × OrgType) := (chairsMeeting.compose, chairsMeeting.members, chairsMeeting.body) =>
          model_phrase root_field jurisdiction : (OrgType × ObjectId × CnLaw.Objects.ObjectRef × ObjectId × ObjectId × ObjectId) :=
            (chairsMeeting.body, chairsMeeting.handle, chairsMeeting.workOwner, chairsMeeting.work,
              chairsMeeting.importance, chairsMeeting.routine) =>
          model_phrase matterAt :=
            (fun (forum : OrgType) (owner : CnLaw.Objects.ObjectRef) (matter : ObjectId)
                (classified : CnLaw.Objects.ObjectRef → ObjectId → ObjectId → ObjectId → FactStatus) =>
              let (forumKind, _, workOwner, work, importance, routine) := jurisdiction
              (FactStatus.ofBool (forum == forumKind && owner == workOwner)).and
                ((classified owner matter work importance).and (classified owner matter work routine))) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StandingCommitteeLeadership

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«068-StandingCommitteeLeadership»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.StandingCommitteeLeadership
open CnLaw.Semantics.Constitution.StandingCommitteeComposition (offices)
open CnLaw.Semantics.Constitution.CongressStatus (standing)

private def rows := article68.reviewProjection.sentences
private def reference := CnLawNational.N.Constitution.S001.i_149.rules ++ CnLawNational.N.Constitution.S001.i_150.rules
#guard rows.length == 18 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard (rows.map (·.source.quotation)).eraseDups == reference.map (·.quote)
#guard reference.map (·.kind) == [.power, .duty, .procedure]
#guard leadership.mandates == [
  ((standing.committee, offices.chair), ⟨"cn.constitution.art68.preside"⟩,
    standing.committee, ⟨"cn.constitution.art68.committeeWork"⟩),
  ((standing.committee, offices.chair), ⟨"cn.constitution.art68.convene"⟩,
    standing.committee, ⟨"cn.constitution.art68.committeeMeeting"⟩)]
#guard assistance.obligation ==
  (.duty, standing.committee, [offices.viceChair, offices.secretary], ⟨"cn.constitution.art68.assist"⟩,
    offices.chair, leadership.work)
#guard chairsMeeting.composition ==
  (⟨"cn.constitution.art68.compose"⟩, [offices.chair, offices.viceChair, offices.secretary],
    ⟨"prc.npcsc.chair_meeting"⟩)

private def firstEvent : ObjectId := ⟨"first"⟩
private def secondEvent : ObjectId := ⟨"second"⟩
private def states : List FactStatus := [.established, .negated, .undetermined]
#guard states.all fun state =>
  let proof := fun _ event _ _ _ => if event == firstEvent then state else .undetermined
  let chair := (standing.committee, offices.chair)
  leadership.actionAt chair firstEvent leadership.preside standing.committee leadership.work proof == state &&
  leadership.actionAt chair secondEvent leadership.preside standing.committee leadership.work proof == .undetermined &&
  leadership.actionAt chair firstEvent leadership.convene standing.committee leadership.work proof == .negated
#guard states.all fun state =>
  let proof := fun _ _ _ event _ _ => if event == firstEvent then state else .undetermined
  assistance.assistanceAt standing.committee offices.viceChair offices.chair firstEvent proof == state &&
  assistance.assistanceAt standing.committee offices.secretary offices.chair firstEvent proof == state &&
  assistance.assistanceAt standing.committee offices.chair offices.chair firstEvent proof == .negated &&
  assistance.assistanceAt standing.committee offices.viceChair offices.chair secondEvent proof == .undetermined
#guard states.all fun importance => states.all fun routine =>
  let proof := fun _ matter _ property =>
    if matter != firstEvent then .undetermined
    else if property == ⟨"cn.constitution.art68.important"⟩ then importance
    else if property == ⟨"cn.constitution.art68.routine"⟩ then routine else .undetermined
  chairsMeeting.matterAt chairsMeeting.body standing.committee firstEvent proof == importance.and routine &&
  chairsMeeting.matterAt chairsMeeting.body standing.committee secondEvent proof == .undetermined
CNLAW-END-TESTS -/
