import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«059-CongressComposition»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«061-CongressSessions»

/-!
# 全国人大代表的逮捕与刑事审判保障

闭会许可是会议主席团许可路径的特别情形。依法核验会期、代表、措施和本次许可，结果只表示本条保障是否成立。
-/

namespace CnLaw.Semantics.Constitution.DeputyProceduralProtection
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution.CongressComposition
open CnLaw.Semantics.Constitution.CongressSessions (chairing annual)

formalized_article article74
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜全国人民代表大会代表，非经全国人民代表大会会议主席团许可，在全国人民代表大会闭会期间非经全国人民代表大会常务委员会许可，不受逮捕或者刑事审判。
  | S protection source 74 "1"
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
    | PUNCT "，"
    -- AI 层级原文：介词短语·修饰｜非经全国人民代表大会会议主席团许可
    | ADP .adjunction
      | ADP "非经" =>
          model_word withoutPermission : (FactStatus → FactStatus) := FactStatus.not =>
            { explanation := "无适格许可时本条保障成立，许可缺证保持待定。", value := .term withoutPermission }
      -- AI 层级原文：动词短语｜全国人民代表大会会议主席团许可
      | VERB
        -- AI 层级原文：名词短语｜全国人民代表大会会议主席团
        | NOUN
          -- AI 层级原文：名词短语·修饰｜全国人民代表大会会议
          | NOUN .adjunction
            | PROPN "全国人民代表大会" =>
                use_term powerOrgans.npcTerm =>
                  model_word sittingBody : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
                    { explanation := "沿用第二条的全国人民代表大会。", value := .term sittingBody }
            | NOUN "会议" =>
                use_term annual.meetingTerm =>
                  model_word meeting : ObjectId := annual.meeting =>
                    { explanation := "指该次全国人大会议。", value := .term meeting }
          | NOUN "主席团" =>
              model_word presidium : OrgType := chairing.presidium =>
                { explanation := "沿用第六十一条该次会议选出的主席团类别。", value := .term presidium }
        | VERB "许可" =>
            model_word sittingPermission : ObjectId := ⟨"cn.constitution.art74.sittingPermission"⟩ =>
              { explanation := "必须是该次会议主席团对该代表本项措施的许可。", value := .term sittingPermission }
    | PUNCT "，"
    -- AI 层级原文：介词短语·修饰｜在全国人民代表大会闭会期间
    | ADP .adjunction
      | ADP "在",
          { explanation := "引出全国人大闭会特别情形。", value := .term protection.recess }
      -- AI 层级原文：名词短语｜全国人民代表大会闭会期间
      | NOUN
        -- AI 层级原文：动词短语·修饰｜全国人民代表大会闭会
        | VERB .adjunction
          | PROPN "全国人民代表大会" =>
              use_term powerOrgans.npcTerm =>
                model_word recessBody : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
                  { explanation := "沿用第二条的全国人民代表大会。", value := .term recessBody }
          | VERB "闭会" =>
              model_word recess : ObjectId := ⟨"cn.constitution.art74.recess"⟩ =>
                { explanation := "指全国人大闭会。", value := .term recess }
        | NOUN "期间",
            { explanation := "界定适用常委会许可的闭会期间。", value := .term protection.recess }
    -- AI 层级原文：介词短语·修饰｜非经全国人民代表大会常务委员会许可
    | ADP .adjunction
      | ADP "非经" =>
          model_word withoutRecessPermission : (FactStatus → FactStatus) := protection.withoutPermission =>
            { explanation := "闭会路径沿用同一许可取反关系。", value := .term withoutRecessPermission }
      -- AI 层级原文：动词短语｜全国人民代表大会常务委员会许可
      | VERB
        | PROPN "全国人民代表大会常务委员会" =>
            use_term standing.npcscTerm =>
              model_word standingCommittee : CnLaw.Objects.ObjectRef := standing.committee =>
                { explanation := "沿用第五十七条的全国人大常委会。", value := .term standingCommittee }
        | VERB "许可" =>
            model_word recessPermission : ObjectId := protection.sittingPermission =>
              { explanation := "本次措施的许可由常委会作出。", value := .term recessPermission }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜不受逮捕或者刑事审判
    | VERB
      | ADV "不" =>
          model_word exemptionKind : NKind := .exemption =>
            { explanation := "规定非经适格许可时的人身措施程序保障。", value := .term exemptionKind }
      | VERB "受",
          { explanation := "谓语所支配的是后列两类措施。", value := .term protection.exemptionKind }
      -- AI 层级原文：动词短语｜逮捕或者刑事审判
      | VERB collect_selected measures
        | VERB "逮捕" =>
            model_word arrest : ObjectId := ⟨"cn.constitution.art74.arrest"⟩ =>
              { explanation := "第一种明确列举的措施。", value := .term arrest }
        | CCONJ "或者" =>
            ClauseTree.word { explanation := "两项措施分别适用。", value := .term protection.measures }
        | NOUN "刑事审判" .conj =>
            model_word trial : ObjectId := ⟨"cn.constitution.art74.trial"⟩ =>
              { explanation := "第二种明确列举的措施。", value := .term trial }
      , { formalization := fun node =>
          model_phrase root_field authorities : (CnLaw.Objects.ObjectRef × CnLaw.Objects.ObjectRef) :=
            (.organizationType protection.presidium, protection.standingCommittee) =>
          model_phrase protectionAt :=
            (fun (person period event measure : ObjectId)
                (holdsRole : ObjectId → CnLaw.Objects.ObjectRef → ObjectId → FactStatus)
                (isRecess : CnLaw.Objects.ObjectRef → ObjectId → ObjectId → FactStatus)
                (permission : CnLaw.Objects.ObjectRef → ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) =>
              let status := match isRecess protection.recessBody period protection.recess with
                | .negated =>
                  protection.withoutPermission
                    (permission authorities.1 period person event measure protection.sittingPermission)
                | .established =>
                  protection.withoutRecessPermission
                    (permission authorities.2 period person event measure protection.recessPermission)
                | .undetermined => .undetermined
              FactStatus.all [.ofBool (protection.measures.contains measure),
                holdsRole person protection.deputyBody protection.deputy, status]) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.DeputyProceduralProtection

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«074-DeputyProceduralProtection»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.DeputyProceduralProtection
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)

private def rows := article74.reviewProjection.sentences
private def reference := CnLawNational.N.Constitution.S001.i_158.rules
#guard rows.length == 6 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  reference.map (·.quote)
#guard reference.map (·.kind) == [.exemption]
private def states : List FactStatus := [.established, .negated, .undetermined]

open CnLaw.Semantics.Constitution.CongressComposition
private def deputy : ObjectId := ⟨"deputy"⟩
private def period : ObjectId := ⟨"period"⟩
private def event : ObjectId := ⟨"event"⟩
private def another : ObjectId := ⟨"another"⟩
private def chamber : CnLaw.Objects.ObjectRef := .organizationType ⟨"prc.npc.session_presidium"⟩
#guard protection.authorities == (chamber, standing.committee)
#guard protection.measures == [⟨"cn.constitution.art74.arrest"⟩, ⟨"cn.constitution.art74.trial"⟩]
#guard protection.exemptionKind == .exemption
-- #2154 N1. i_158 preserves the quotation but its condition field has the opposite polarity.
#guard reference.map (·.cond) == [[
  "经全国人民代表大会会议主席团许可（开会期间）", "经全国人民代表大会常务委员会许可（闭会期间）"]]
#guard states.all fun sittingPermit => states.all fun recessPermit =>
  protection.measures.all fun measure =>
    let holding := fun who body role =>
      FactStatus.ofBool (who == deputy && body == powerOrgans.npc && role == composition.deputy)
    let phase := fun status body when key =>
      if (body, when, key) == (powerOrgans.npc, period, ⟨"cn.constitution.art74.recess"⟩)
      then status else .undetermined
    let permit := fun issuer when who actual action permission =>
      if (when, who, actual, action, permission) !=
          (period, deputy, event, measure, ⟨"cn.constitution.art74.sittingPermission"⟩)
      then .undetermined
      else if issuer == chamber then sittingPermit
      else if issuer == standing.committee then recessPermit else .undetermined
    let query := fun phaseStatus =>
      protection.protectionAt deputy period event measure holding (phase phaseStatus) permit
    let wrongMeasure := if measure == protection.arrest then protection.trial else protection.arrest
    query .negated == sittingPermit.not && query .established == recessPermit.not && query .undetermined == .undetermined &&
      protection.protectionAt deputy period event wrongMeasure holding (phase .negated) permit == .undetermined &&
      protection.protectionAt deputy period another measure holding (phase .negated) permit == .undetermined &&
      protection.protectionAt another period event measure holding (phase .negated) permit == .negated

CNLAW-END-TESTS -/
