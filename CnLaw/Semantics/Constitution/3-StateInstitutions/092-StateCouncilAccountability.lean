import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«085-StateCouncilIdentity»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«069-StandingCommitteeAccountability»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«070-SpecialCommittees»

/-!
# 国务院负责与报告工作

分号前指全国人大。分号后只有全国人大闭会期间适用，接收机关为全国人大常委会。
-/

namespace CnLaw.Semantics.Constitution.StateCouncilAccountability
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution.StateCouncilIdentity (identity)

formalized_article article92
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜国务院对全国人民代表大会负责并报告工作；在全国人民代表大会闭会期间，对全国人民代表大会常务委员会负责并报告工作。
  | S accountability source 92 "1"
    | PROPN "国务院" =>
        use_term identity.cabinetTerm =>
          model cabinet : ObjectId := identity.cabinet =>
            { explanation := "指第八十五条规定的国务院。", value := .term cabinet }
    -- AI 层级原文：动词短语｜对全国人民代表大会负责并报告工作；在全国人民代表大会闭会期间，对全国人民代表大会常务委员会负责并报告工作
    | VERB
      -- AI 层级原文：动词短语｜对全国人民代表大会负责并报告工作
      | VERB
        -- AI 层级原文：介词短语·修饰｜对全国人民代表大会
        | ADP .adjunction
          | ADP "对",
              { explanation := "负责与报告均面向这个机关。", value := .term accountability.recipient }
          | PROPN "全国人民代表大会" =>
              use_term powerOrgans.npcTerm =>
                model recipient : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
                  { explanation := "沿用第二条的全国人民代表大会。", value := .term recipient }
        | VERB "负责" =>
            model responsibility : ObjectId := CnLaw.Semantics.Constitution.StandingCommitteeAccountability.accountability.responsibility =>
              { explanation := "负责与实际报告是不同义务。", value := .term responsibility }
        | CCONJ "并",
          { explanation := "负责与报告两者并列。", value := .term accountability.report }
        -- AI 层级原文：动词短语｜报告工作
        | VERB .conj
          | VERB "报告" =>
              model report : ObjectId := CnLaw.Semantics.Constitution.StandingCommitteeAccountability.accountability.report =>
                { explanation := "报告指定机关。", value := .term report }
          | NOUN "工作" =>
              model work : ObjectId := ⟨"cn.constitution.art92.work"⟩ =>
                { explanation := "报告国务院的工作。", value := .term work }
        , { formalization := fun node =>
            model root_field regular : (CnLaw.Objects.ObjectRef × ObjectId × ObjectId × ObjectId × Option CnLaw.Objects.ObjectRef) :=
              (accountability.recipient,accountability.responsibility,accountability.report,accountability.work,none) => node }
      | PUNCT "；"
      -- AI 层级原文：动词短语｜在全国人民代表大会闭会期间，对全国人民代表大会常务委员会负责并报告工作
      | VERB .conj
        -- AI 层级原文：介词短语·修饰｜在全国人民代表大会闭会期间
        | ADP .adjunction
          | ADP "在",
              { explanation := "仅本分句有时间条件。", value := .term accountability.recessOf }
          -- AI 层级原文：名词短语｜全国人民代表大会闭会期间
          | NOUN
            | PROPN "全国人民代表大会" =>
                use_term powerOrgans.npcTerm =>
                  model recessOf : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
                    { explanation := "沿用第二条的全国人民代表大会。", value := .term recessOf }
            | VERB "闭会" =>
                model recess : ObjectId := ⟨"cn.constitution.art92.recess"⟩ =>
                  { explanation := "形成本分句的全国人大闭会条件。", value := .term recess }
            | NOUN "期间",
                { explanation := "当次事项处在该机关闭会期间。", value := .term accountability.recess }
        | PUNCT "，"
        -- AI 层级原文：动词短语｜对全国人民代表大会常务委员会负责并报告工作
        | VERB
          -- AI 层级原文：介词短语·修饰｜对全国人民代表大会常务委员会
          | ADP .adjunction
            | ADP "对",
                { explanation := "负责与报告均面向这个机关。", value := .term accountability.recipient2 }
            | PROPN "全国人民代表大会常务委员会" =>
                use_term standing.npcscTerm =>
                  model recipient2 : CnLaw.Objects.ObjectRef := standing.committee =>
                    { explanation := "沿用第五十七条的全国人大常委会。", value := .term recipient2 }
          | VERB "负责" =>
              model responsibility2 : ObjectId := CnLaw.Semantics.Constitution.StandingCommitteeAccountability.accountability.responsibility =>
                { explanation := "负责与实际报告是不同义务。", value := .term responsibility2 }
          | CCONJ "并",
            { explanation := "负责与报告两者并列。", value := .term accountability.report2 }
          -- AI 层级原文：动词短语｜报告工作
          | VERB .conj
            | VERB "报告" =>
                model report2 : ObjectId := CnLaw.Semantics.Constitution.StandingCommitteeAccountability.accountability.report =>
                  { explanation := "报告指定机关。", value := .term report2 }
            | NOUN "工作" =>
                model work2 : ObjectId := accountability.work =>
                  { explanation := "报告国务院的工作。", value := .term work2 }
          , { formalization := fun node =>
              model root_field inRecess : (CnLaw.Objects.ObjectRef × ObjectId × ObjectId × ObjectId × Option CnLaw.Objects.ObjectRef) :=
                (accountability.recipient2,accountability.responsibility2,accountability.report2,
                  accountability.work2,some accountability.recessOf) => node }
      , { formalization := fun node =>
          model root_field rule : (ObjectId × NKind × List (CnLaw.Objects.ObjectRef × ObjectId × ObjectId × ObjectId × Option CnLaw.Objects.ObjectRef)) :=
            (accountability.cabinet, .duty, [accountability.regular,accountability.inRecess]) =>
          model dutyAt :=
            (fun (actor : ObjectId) (recipient : CnLaw.Objects.ObjectRef) (event action : ObjectId)
                (isInRecess : CnLaw.Objects.ObjectRef → ObjectId → FactStatus) =>
              let applicable := rule.2.2.filter (fun (target, responsible, report, _, _) =>
                target == recipient && (action == responsible || action == report))
              match applicable with
              | [(_, _, _, _, recess)] =>
                (FactStatus.ofBool (actor == accountability.cabinet)).and
                  (recess.elim .established (fun organ => isInRecess organ event))
              | _ => .negated) =>
          model performanceAt :=
            (fun (actor : ObjectId) (recipient : CnLaw.Objects.ObjectRef) (event action : ObjectId)
                (isInRecess : CnLaw.Objects.ObjectRef → ObjectId → FactStatus)
                (observed : ObjectId → CnLaw.Objects.ObjectRef → ObjectId → ObjectId → Option ObjectId → FactStatus) =>
              let work := rule.2.2.findSome? fun (target, _, report, task, _) =>
                if target == recipient && action == report then some task else none
              (dutyAt actor recipient event action isInRecess).and (observed actor recipient event action work)) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StateCouncilAccountability

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«092-StateCouncilAccountability»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.StateCouncilAccountability
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)

private def rows := article92.reviewProjection.sentences
private def reference := CnLawNational.N.Constitution.S001.i_196.rules
#guard rows.length == 6 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  reference.map (·.quote)
#guard reference.map (·.kind) == [.duty]
private def states : List FactStatus := [.established, .negated, .undetermined]

private def council : OrgId := ⟨"cn-state-council"⟩
private def first : ObjectId := ⟨"session-one"⟩
private def other : ObjectId := ⟨"session-two"⟩
#guard accountability.regular.1 == powerOrgans.npc &&
  accountability.regular.2.2.2.2 == none &&
  accountability.inRecess.1 == standing.committee &&
  accountability.inRecess.2.2.2.2 == some powerOrgans.npc
#guard states.all fun state =>
  let recess := fun organ event =>
    if (organ,event) == (powerOrgans.npc,first) then state
    else if (organ,event) == (standing.committee,first) then .established else .undetermined
  [accountability.responsibility,accountability.report].all fun act =>
    accountability.dutyAt council powerOrgans.npc first act recess == .established &&
    accountability.dutyAt council standing.committee first act recess == state &&
    accountability.dutyAt council standing.committee other act recess == .undetermined &&
    accountability.dutyAt ⟨"another-organ"⟩ standing.committee first act recess == .negated

#guard states.all fun state =>
  let recess := fun organ event => FactStatus.ofBool ((organ,event) == (powerOrgans.npc,first))
  let observed := fun actor recipient event action scope =>
    if (actor,recipient,event,action,scope) ==
      (council,standing.committee,first,accountability.report2,some accountability.work2)
    then state else .undetermined
  accountability.performanceAt council standing.committee first accountability.report2 recess observed == state &&
  accountability.performanceAt council standing.committee first accountability.responsibility2 recess observed ==
    .undetermined &&
  accountability.performanceAt council powerOrgans.npc first accountability.report recess observed == .undetermined

CNLAW-END-TESTS -/
