import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«079-PresidentialElection»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»

/-!
# 主席、副主席继续行权的终点

按所查职位核对下一届大会选出及同一继任者已就职两个事实。仅有选举事实不使该继任事件成立。
-/

namespace CnLaw.Semantics.Constitution.PresidentialContinuance
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.PresidentialElection (election)

formalized_article article83
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜中华人民共和国主席、副主席行使职权到下届全国人民代表大会选出的主席、副主席就职为止。
  | S continuance source 83 "1"
    -- AI 层级原文：名词短语｜中华人民共和国主席、副主席
    | NOUN
      | PROPN "中华人民共和国" =>
          use_term stateNature.prcTerm =>
            model incumbentsState : ObjectId := stateNature.subject.id =>
              { explanation := "限定中华人民共和国。", value := .term incumbentsState }
      -- AI 层级原文：名词短语｜主席、副主席
      | NOUN collect_selected incumbents
        | NOUN "主席" =>
            model incumbentsPresident : (ClauseKey `office) := election.electPresident =>
              { explanation := "沿用第七十九条的国家职务。", value := .term incumbentsPresident }
        | PUNCT "、",
          { explanation := "主席、副主席并列。", value := .term continuance.incumbents }
        | NOUN "副主席" .conj =>
            model incumbentsVice : (ClauseKey `office) := election.electVicePresident =>
              { explanation := "沿用第七十九条的国家职务。", value := .term incumbentsVice }
    -- AI 层级原文：动词短语｜行使职权到下届全国人民代表大会选出的主席、副主席就职为止
    | VERB
      | VERB "行使" =>
          use_term CnLaw.Semantics.Constitution.StateInstitution.powers.exerciseAuthorityTerm =>
            model exercise : ObjectId := CnLaw.Semantics.Constitution.StateInstitution.powers.exerciseListed =>
              { explanation := "表示继续行使本职权能。", value := .term exercise }
      | NOUN "职权" =>
          model powers : ObjectId := ⟨"cn.constitution.art83.powers"⟩ =>
            { explanation := "指当前职务的权能。", value := .term powers }
      -- AI 层级原文：介词短语·修饰｜到下届全国人民代表大会选出的主席、副主席就职为止
      | ADP .adjunction
        | ADP "到",
            { explanation := "引入继续行权终点。", value := .term continuance.inaugurate }
        -- AI 层级原文：动词短语｜下届全国人民代表大会选出的主席、副主席就职
        | VERB
          -- AI 层级原文：名词短语｜下届全国人民代表大会选出的主席、副主席
          | NOUN
            -- AI 层级原文：动词短语·修饰｜下届全国人民代表大会选出的
            | VERB .adjunction
              -- AI 层级原文：名词短语｜下届全国人民代表大会
              | NOUN
                | DET "下届" =>
                    model nextTerm : ObjectId := ⟨"cn.constitution.art83.nextTerm"⟩ =>
                      { explanation := "选举机关须为下届全国人大。", value := .term nextTerm }
                | PROPN "全国人民代表大会" =>
                    use_term powerOrgans.npcTerm =>
                      model elector : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
                        { explanation := "沿用第二条的全国人民代表大会。", value := .term elector }
              | VERB "选出" =>
                  model elected : (ClauseKey `personnelAction) := ⟨⟨"cn.action.elect"⟩⟩ =>
                    { explanation := "须核下一届大会选出同一位继任者。", value := .term elected }
              | PART "的",
                  { explanation := "限定就职的继任者。", value := .term continuance.elected }
            -- AI 层级原文：名词短语｜主席、副主席
            | NOUN collect_selected successors
              | NOUN "主席" =>
                  model successorsPresident : (ClauseKey `office) := election.electPresident =>
                    { explanation := "沿用第七十九条的国家职务。", value := .term successorsPresident }
              | PUNCT "、",
                { explanation := "主席、副主席并列。", value := .term continuance.successors }
              | NOUN "副主席" .conj =>
                  model successorsVice : (ClauseKey `office) := election.electVicePresident =>
                    { explanation := "沿用第七十九条的国家职务。", value := .term successorsVice }
          | VERB "就职" =>
              model inaugurate : ObjectId := ⟨"cn.constitution.art83.inaugurate"⟩ =>
                { explanation := "实际就职为该职务此前继续行权的终点。", value := .term inaugurate }
        | ADP "为止",
            { explanation := "终点以实际就职为准。", value := .term continuance.inaugurate }
      , { formalization := fun node =>
          model root_field offices : (List (ClauseKey `office)) := continuance.incumbents =>
          model continuityAt :=
            (fun (office : (ClauseKey `office)) (outgoing transition : ObjectId) (asOf : Int)
                (holding : ObjectId → (ClauseKey `office) → Int → FactStatus)
                (candidates : List ObjectId) (complete : FactStatus)
                (chosen : CnLaw.Objects.ObjectRef → ObjectId → ObjectId → ObjectId → (ClauseKey `office) → (ClauseKey `personnelAction) → FactStatus)
                (entered : ObjectId → ObjectId → (ClauseKey `office) → Int → ObjectId → FactStatus) =>
              let qualifying := FactStatus.any (candidates.map fun person =>
                (chosen continuance.elector continuance.nextTerm transition person office continuance.elected).and
                  (entered transition person office asOf continuance.inaugurate))
              let ended := if qualifying == .negated && complete != .established then .undetermined else qualifying
              FactStatus.all [.ofBool (offices.contains office && continuance.successors.contains office),
                holding outgoing office asOf, ended.not]) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.PresidentialContinuance

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«083-PresidentialContinuance»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.PresidentialContinuance
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)

private def rows := article83.reviewProjection.sentences
private def reference := CnLawNational.N.Constitution.S001.i_171.rules
#guard rows.length == 6 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  reference.map (·.quote)
#guard reference.map (·.kind) == [.other]
private def states : List FactStatus := [.established, .negated, .undetermined]

open CnLaw.Semantics.Constitution
private def session : ObjectId := ⟨"transition"⟩
private def oldHolder : ObjectId := ⟨"outgoing"⟩
private def chosen : ObjectId := ⟨"chosen"⟩
private def other : ObjectId := ⟨"other"⟩
#guard continuance.offices == [⟨⟨"cn.office.president"⟩⟩, ⟨⟨"cn.office.vicePresident"⟩⟩]
#guard states.all fun result =>
  let holding := fun _ _ _ => .established
  let elected := fun body term event person office action => FactStatus.ofBool
    ((body,term,event,person,office,action) ==
      (powerOrgans.npc,⟨"cn.constitution.art83.nextTerm"⟩,session,chosen,⟨⟨"cn.office.vicePresident"⟩⟩,⟨⟨"cn.action.elect"⟩⟩))
  let entered := fun event person office day _ =>
    if (event,person,office,day) == (session,chosen,⟨⟨"cn.office.vicePresident"⟩⟩,1) then result
    else if person == other then .established else .negated
  let evaluate := fun day candidates complete =>
    continuance.continuityAt ⟨⟨"cn.office.vicePresident"⟩⟩ oldHolder session day holding candidates complete elected entered
  evaluate 1 [chosen,other] .established == result.not &&
  evaluate 0 [chosen,other] .established == .established &&
  evaluate 1 [other] .undetermined == .undetermined

CNLAW-END-TESTS -/
