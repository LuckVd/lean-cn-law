import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«060-CongressTerm»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«085-StateCouncilIdentity»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«086-StateCouncilOrganization»

/-!
# 国务院任期及连续任职上限

每届任期同全国人大。连续两届的限制只列总理、副总理、国务委员。
-/

namespace CnLaw.Semantics.Constitution.StateCouncilTerm
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.CongressTerm (termLength)
open CnLaw.Semantics.Constitution.StateCouncilIdentity (identity)
open CnLaw.Semantics.Constitution.StateCouncilOrganization (composition councilResponsibility)

formalized_article article87
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜国务院每届任期同全国人民代表大会每届任期相同。
  | S duration source 87 "1"
    -- AI 层级原文：名词短语｜国务院每届任期
    | NOUN
      | PROPN "国务院" =>
          use_term identity.cabinetTerm =>
            model cabinet : ObjectId := identity.cabinet =>
              { explanation := "指第八十五条规定的国务院。", value := .term cabinet }
      -- AI 层级原文：名词短语｜每届任期
      | NOUN
        | DET "每届" =>
            model everyCabinetTerm : CnLaw.LegalModel.ScopeQuantifier := termLength.eachTerm =>
              { explanation := "逐届适用。", value := .term everyCabinetTerm }
        | NOUN "任期" =>
            use_term termLength.tenureTerm =>
              model cabinetTerm : ObjectId := termLength.tenure =>
                { explanation := "同第六十条的任期概念。", value := .term cabinetTerm }
    -- AI 层级原文：动词短语｜同全国人民代表大会每届任期相同
    | VERB
      -- AI 层级原文：介词短语·修饰｜同全国人民代表大会每届任期
      | ADP .adjunction
        | ADP "同",
            { explanation := "引出任期比较的对象。", value := .term duration.legislature }
        -- AI 层级原文：名词短语｜全国人民代表大会每届任期
        | NOUN
          | PROPN "全国人民代表大会" =>
              use_term powerOrgans.npcTerm =>
                model legislature : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
                  { explanation := "沿用第二条的全国人民代表大会。", value := .term legislature }
          -- AI 层级原文：名词短语｜每届任期
          | NOUN
            | DET "每届" =>
                model everyLegislativeTerm : CnLaw.LegalModel.ScopeQuantifier := termLength.eachTerm =>
                  { explanation := "逐届适用。", value := .term everyLegislativeTerm }
            | NOUN "任期" =>
                use_term termLength.tenureTerm =>
                  model legislativeTerm : ObjectId := termLength.tenure =>
                    { explanation := "同第六十条的任期概念。", value := .term legislativeTerm }
      | ADJ "相同" =>
          model equality : (Nat → Nat → Bool) := (fun left right => left == right) =>
            { explanation := "两机关每届任期相同。", value := .term equality }
      , { formalization := fun node =>
          model root_field rule :
            ((ObjectId × CnLaw.LegalModel.ScopeQuantifier × ObjectId) ×
              (CnLaw.Objects.ObjectRef × CnLaw.LegalModel.ScopeQuantifier × ObjectId)) :=
            ((duration.cabinet, duration.everyCabinetTerm, duration.cabinetTerm),
              (duration.legislature, duration.everyLegislativeTerm, duration.legislativeTerm)) =>
          model sameDuration := duration.equality => node }
    | PUNCT "。"
  -- AI 层级原文：句子｜总理、副总理、国务委员连续任职不得超过两届。
  | S limit source 87 "2"
    -- AI 层级原文：名词短语｜总理、副总理、国务委员
    | NOUN collect_selected offices
      | NOUN "总理" =>
          model premier : (ClauseKey `office) := councilResponsibility.head =>
            { explanation := "与国务院组成中的对应职务一致。", value := .term premier }
      | PUNCT "、",
        { explanation := "连接同一谓语支配的职务。", value := .term offices }
      | NOUN "副总理" .conj =>
          model vice : (ClauseKey `office) := composition.viceSeat.1 =>
            { explanation := "与国务院组成中的对应职务一致。", value := .term vice }
      | PUNCT "、",
        { explanation := "连接同一谓语支配的职务。", value := .term offices }
      | NOUN "国务委员" .conj =>
          model councillor : (ClauseKey `office) := composition.councillorSeat.1 =>
            { explanation := "与国务院组成中的对应职务一致。", value := .term councillor }
    -- AI 层级原文：动词短语｜连续任职不得超过两届
    | VERB
      -- AI 层级原文：动词短语·修饰｜连续任职
      | VERB .adjunction
        | ADV "连续" .advmod =>
            model consecutive : ObjectId := ⟨"cn.constitution.art87.consecutive"⟩ =>
              { explanation := "限制的是连续任职。", value := .term consecutive }
        | VERB "任职" =>
            model holding : ObjectId := ⟨"cn.constitution.art87.holding"⟩ =>
              { explanation := "计数对象为连续任职的届数。", value := .term holding }
      -- AI 层级原文：动词短语｜不得超过两届
      | VERB
        | AUX "不得" =>
            model force : NKind := .prohibition =>
              { explanation := "禁止超出两届。", value := .term force }
        | VERB "超过" =>
            model exceed : ObjectId := ⟨"cn.constitution.art87.exceed"⟩ =>
              { explanation := "恰好两届在本上限以内。", value := .term exceed }
        -- AI 层级原文：名词短语｜两届
        | NOUN
          | NUM "两" =>
              model maximum : Nat := 2 =>
                { explanation := "连续届数的上限。", value := .term maximum }
          | NOUN "届",
              { explanation := "届数是任职期间的计数。", value := .term limit.holding }
      , { formalization := fun node =>
          model root_field rule : (List (ClauseKey `office) × ObjectId × Nat × NKind) :=
            (limit.offices, limit.consecutive, limit.maximum, limit.force) =>
          model exceedsLimit :=
            (fun (office : (ClauseKey `office)) (consecutiveTerms : Nat) =>
              if limit.offices.contains office then some (decide (consecutiveTerms > limit.maximum)) else none) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StateCouncilTerm

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«087-StateCouncilTerm»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.StateCouncilTerm
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)

private def rows := article87.reviewProjection.sentences
private def reference := CnLawNational.N.Constitution.S001.i_186.rules ++ CnLawNational.N.Constitution.S001.i_187.rules
#guard rows.length == 12 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  reference.map (·.quote)
#guard reference.map (·.kind) == [.other, .prohibition]
private def states : List FactStatus := [.established, .negated, .undetermined]

open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.StateCouncilOrganization (composition)
#guard duration.rule ==
  ((⟨"cn-state-council"⟩, .universal, ⟨"cn.constitution.art60.tenure"⟩),
    (powerOrgans.npc, .universal, ⟨"cn.constitution.art60.tenure"⟩))
#guard duration.sameDuration 5 5 && duration.sameDuration 6 6 && !duration.sameDuration 5 6
#guard limit.offices == [⟨⟨"cn.office.premier"⟩⟩, ⟨⟨"cn.office.vicePremier"⟩⟩, ⟨⟨"cn.office.stateCouncillor"⟩⟩]
#guard limit.force == .prohibition
#guard limit.exceedsLimit ⟨⟨"cn.office.premier"⟩⟩ 2 == some false && limit.exceedsLimit ⟨⟨"cn.office.premier"⟩⟩ 3 == some true
#guard limit.exceedsLimit ⟨⟨"cn.office.vicePremier"⟩⟩ 3 == some true &&
  limit.exceedsLimit ⟨⟨"cn.office.stateCouncillor"⟩⟩ 3 == some true
#guard (composition.seatScope ⟨⟨"cn.office.secretaryGeneral"⟩⟩).isSome &&
  limit.exceedsLimit ⟨⟨"cn.office.secretaryGeneral"⟩⟩ 3 == none
#guard limit.exceedsLimit ⟨⟨"cn.office.minister"⟩⟩ 3 == none

CNLAW-END-TESTS -/
