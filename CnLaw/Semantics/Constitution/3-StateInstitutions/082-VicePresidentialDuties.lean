import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«079-PresidentialElection»

/-!
# 国家副主席协助工作与受委托代行

协助工作与代理执行部分职权分别取证。具体代行须有来自主席并及于该职权的委托。
-/

namespace CnLaw.Semantics.Constitution.VicePresidentialDuties
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.PresidentialElection (election)

formalized_article article82
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜中华人民共和国副主席协助主席工作。
  | S assistance source 82 "1"
    -- AI 层级原文：名词短语｜中华人民共和国副主席
    | NOUN
      | PROPN "中华人民共和国" =>
          use_term stateNature.prcTerm =>
            model viceState : ObjectId := stateNature.subject.id =>
              { explanation := "限定中华人民共和国。", value := .term viceState }
      | NOUN "副主席" =>
          model vice : (ClauseKey `office) := election.electVicePresident =>
            { explanation := "沿用第七十九条的国家职务。", value := .term vice }
    -- AI 层级原文：动词短语｜协助主席工作
    | VERB
      | VERB "协助" =>
          model assist : ObjectId := ⟨"cn.constitution.art82.assist"⟩ =>
            { explanation := "副主席具有协助主席工作的职责。", value := .term assist }
      -- AI 层级原文：动词短语｜主席工作
      | VERB .ccomp
        | NOUN "主席" =>
            model principal : (ClauseKey `office) := election.electPresident =>
              { explanation := "沿用第七十九条的国家职务。", value := .term principal }
        | VERB "工作" =>
            model work : ObjectId := ⟨"cn.constitution.art82.work"⟩ =>
              { explanation := "协助指向主席的工作。", value := .term work }
      , { formalization := fun node =>
          model root_field duty :
            (NKind × (ClauseKey `office) × (ClauseKey `office) × ObjectId × ObjectId) :=
            (.duty, assistance.vice, assistance.principal, assistance.assist, assistance.work) =>
          model assistanceAt :=
            (fun (holder principal : (ClauseKey `office)) (person occasion : ObjectId)
                (observed : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) =>
              (FactStatus.ofBool (holder == assistance.vice && principal == assistance.principal)).and
                (observed person occasion assistance.assist assistance.work)) => node }
    | PUNCT "。"
  -- AI 层级原文：句子｜中华人民共和国副主席受主席的委托，可以代行主席的部分职权。
  | S delegation source 82 "2"
    -- AI 层级原文：名词短语｜中华人民共和国副主席
    | NOUN
      | PROPN "中华人民共和国" =>
          use_term stateNature.prcTerm =>
            model viceState : ObjectId := stateNature.subject.id =>
              { explanation := "限定中华人民共和国。", value := .term viceState }
      | NOUN "副主席" =>
          model vice : (ClauseKey `office) := election.electVicePresident =>
            { explanation := "沿用第七十九条的国家职务。", value := .term vice }
    -- AI 层级原文：动词短语｜受主席的委托，可以代行主席的部分职权
    | VERB
      -- AI 层级原文：动词短语｜受主席的委托
      | VERB
        | VERB "受",
            { explanation := "主体须真实收到主席的授权。", value := .term delegation.entrust }
        -- AI 层级原文：名词短语｜主席的委托
        | NOUN
          -- AI 层级原文：名词短语·修饰｜主席的
          | NOUN .adjunction
            | NOUN "主席" =>
                model principal : (ClauseKey `office) := election.electPresident =>
                  { explanation := "沿用第七十九条的国家职务。", value := .term principal }
            | PART "的",
                { explanation := "限定委托者为主席。", value := .term delegation.principal }
          | NOUN "委托" =>
              model entrust : ObjectId := ⟨"cn.constitution.art82.entrust"⟩ =>
                { explanation := "须有针对本次代行的委托。", value := .term entrust }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜可以代行主席的部分职权
      | VERB .conj
        | AUX "可以" =>
            model permissionKind : NKind := .permission =>
              { explanation := "经委托才有本项代行许可。", value := .term permissionKind }
        | VERB "代行" =>
            model perform : ObjectId := ⟨"cn.constitution.art82.perform"⟩ =>
              { explanation := "代行不同于协助或承继职位。", value := .term perform }
        -- AI 层级原文：名词短语｜主席的部分职权
        | NOUN
          -- AI 层级原文：名词短语·修饰｜主席的
          | NOUN .adjunction
            | NOUN "主席" =>
                model powerOwner : (ClauseKey `office) := election.electPresident =>
                  { explanation := "沿用第七十九条的国家职务。", value := .term powerOwner }
            | PART "的",
                { explanation := "限定为主席的职权。", value := .term delegation.powerOwner }
          | DET "部分" =>
              model partialExtent : ObjectId := ⟨"cn.constitution.art82.partial"⟩ =>
                { explanation := "只允许代行委托覆盖的部分职权。", value := .term partialExtent }
          | NOUN "职权" =>
              model power : ObjectId := ⟨"cn.constitution.art82.power"⟩ =>
                { explanation := "须核具体职权在此次委托范围内。", value := .term power }
      , { formalization := fun node =>
          model root_field permission :
            (NKind × (ClauseKey `office) × (ClauseKey `office) × ObjectId × ObjectId × ObjectId) :=
            (delegation.permissionKind, delegation.vice, delegation.principal, delegation.entrust,
              delegation.perform, delegation.partialExtent) =>
          model delegationAt :=
            (fun (holder principal : (ClauseKey `office)) (person event r delegatedPower : ObjectId)
                (entrusted : (ClauseKey `office) → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
                (within : ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) =>
              FactStatus.all [.ofBool (holder == delegation.vice && principal == delegation.principal &&
                principal == delegation.powerOwner),
                entrusted principal person event r delegation.entrust,
                within r event delegatedPower delegation.power delegation.partialExtent]) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.VicePresidentialDuties

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«082-VicePresidentialDuties»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.VicePresidentialDuties
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)

private def rows := article82.reviewProjection.sentences
private def reference := CnLawNational.N.Constitution.S001.i_169.rules ++ CnLawNational.N.Constitution.S001.i_170.rules
#guard rows.length == 12 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  reference.map (·.quote)
#guard reference.map (·.kind) == [.duty, .permission]
private def states : List FactStatus := [.established, .negated, .undetermined]

private def who : ObjectId := ⟨"vice"⟩
private def caseId : ObjectId := ⟨"case"⟩
private def commission : ObjectId := ⟨"commission"⟩
private def power : ObjectId := ⟨"power"⟩
#guard assistance.assistanceAt ⟨⟨"cn.office.vicePresident"⟩⟩ ⟨⟨"cn.office.president"⟩⟩ who caseId (fun _ _ _ _ => .established) == .established
#guard states.all fun received => states.all fun covered =>
  let entrusted := fun issuer person event mandate _ =>
    if (issuer,person,event,mandate) == (⟨⟨"cn.office.president"⟩⟩,who,caseId,commission) then received else .undetermined
  let within := fun mandate event p _ _ =>
    if (mandate,event,p) == (commission,caseId,power) then covered else .undetermined
  delegation.delegationAt ⟨⟨"cn.office.vicePresident"⟩⟩ ⟨⟨"cn.office.president"⟩⟩ who caseId commission power entrusted within ==
    received.and covered &&
  delegation.delegationAt ⟨⟨"cn.office.vicePresident"⟩⟩ ⟨⟨"cn.office.vicePresident"⟩⟩ who caseId commission power entrusted within ==
    .negated &&
  delegation.delegationAt ⟨⟨"cn.office.vicePresident"⟩⟩ ⟨⟨"cn.office.president"⟩⟩ who caseId commission ⟨"other"⟩ entrusted within ==
    received.and .undetermined

CNLAW-END-TESTS -/
