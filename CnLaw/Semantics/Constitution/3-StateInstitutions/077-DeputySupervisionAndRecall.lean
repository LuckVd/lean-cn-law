import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«059-CongressComposition»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«076-DeputyDuties»

/-!
# 原选举单位的监督和罢免

监督关系取决于选出该代表的单位。罢免还须依照法律程序，须单独核定本次事件。
-/

namespace CnLaw.Semantics.Constitution.DeputySupervisionAndRecall
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution.CongressComposition
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.DeputyDuties (publicContact)

formalized_article article77
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜全国人民代表大会代表受原选举单位的监督。
  | S supervision source 77 "1"
    -- AI 层级原文：名词短语｜全国人民代表大会代表
    | NOUN
      | PROPN "全国人民代表大会" =>
          use_term powerOrgans.npcTerm =>
            model_word statusCongress : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
              { explanation := "沿用第二条的全国人民代表大会。", value := .term statusCongress }
      | NOUN "代表" =>
          use_term composition.deputyTerm =>
            model_word statusDeputy : ObjectId := composition.deputy =>
              { explanation := "沿用第五十九条的全国人大代表。", value := .term statusDeputy }
    -- AI 层级原文：动词短语｜受原选举单位的监督
    | VERB
      | VERB "受",
          { explanation := "确立代表与原选举单位的监督关系。", value := .term supervision.inspect }
      -- AI 层级原文：名词短语｜原选举单位的监督
      | NOUN
        -- AI 层级原文：名词短语·修饰｜原选举单位的
        | NOUN .adjunction
          | NOUN "原选举单位" =>
              use_term publicContact.electingUnitTerm =>
                model_word originalUnit : ObjectId := publicContact.electingUnit =>
                  { explanation := "复用代表联系的原选举单位。", value := .term originalUnit }
          | PART "的",
              { explanation := "监督来自该代表的原选举单位。", value := .term supervision.originalUnit }
        | VERB "监督" =>
            model_word inspect : ObjectId := ⟨"cn.constitution.art77.inspect"⟩ =>
              { explanation := "监督为关系，须核本代表和原单位。", value := .term inspect }
      , { formalization := fun node =>
          model_phrase root_field relation : (NKind × CnLaw.Objects.ObjectRef × ObjectId × ObjectId × ObjectId) :=
            (.duty, supervision.statusCongress, supervision.statusDeputy, supervision.originalUnit, supervision.inspect) =>
          model_phrase appliesAt :=
            (fun (person mandate : ObjectId) (supervisor : CnLaw.Objects.ObjectRef)
                (holding : ObjectId → ObjectId → CnLaw.Objects.ObjectRef → ObjectId → FactStatus)
                (returned : ObjectId → ObjectId → CnLaw.Objects.ObjectRef → ObjectId → FactStatus) =>
              (holding person mandate supervision.statusCongress supervision.statusDeputy).and
                (returned person mandate supervisor supervision.originalUnit)) => node }
    | PUNCT "。"
  | S recallPower source 77 "1"
    | NOUN "原选举单位" =>
        use_term publicContact.electingUnitTerm =>
          model_word elector : ObjectId := publicContact.electingUnit =>
            { explanation := "同一选举单位关系。", value := .term elector }
    | VERB
      | VERB "有",
          { explanation := "引出有条件的法定权限。", value := .term recallPower.powerKind }
      | NOUN "权" =>
          model_word powerKind : NKind := .power =>
            { explanation := "法定罢免职权。", value := .term powerKind }
      | ADP .adjunction
        | ADP "依照",
            { explanation := "引出本次罢免程序的法律依据。", value := .term recallPower.procedure }
        | NOUN
          | VERB .adjunction
            | NOUN "法律" =>
                use_term constitutionalSupremacy.nationalLawTerm =>
                  model_word statute : ObjectId := constitutionalSupremacy.nationalLaw =>
                    { explanation := "沿用第五条的法律类别。", value := .term statute }
            | VERB "规定" =>
                model_word prescribe : ObjectId := ⟨"cn.constitution.art77.prescribe"⟩ =>
                  { explanation := "罢免程序由法律规定。", value := .term prescribe }
            | PART "的",
                { explanation := "限定程序的规范来源。", value := .term recallPower.prescribe }
          | NOUN "程序" =>
              model_word procedure : ObjectId := ⟨"cn.constitution.art77.procedure"⟩ =>
                { explanation := "针对本罢免事件核验程序。", value := .term procedure }
      | VERB "罢免" =>
          model_word remove : ObjectId := ⟨"cn.constitution.art77.remove"⟩ =>
            { explanation := "罢免行为独立于监督。", value := .term remove }
      | NOUN
        | VERB .adjunction
          | NOUN "本单位" =>
              model_word thisUnit : ObjectId := recallPower.elector =>
                { explanation := "回指提出罢免的原选举单位。", value := .term thisUnit }
          | VERB "选出" =>
              model_word elect : ObjectId := ⟨"cn.constitution.art77.elect"⟩ =>
                { explanation := "须为该单位选出的代表。", value := .term elect }
          | PART "的",
              { explanation := "限定罢免所针对的代表。", value := .term recallPower.elect }
        | NOUN "代表" =>
            use_term composition.deputyTerm =>
              model_word deputy : ObjectId := composition.deputy =>
                { explanation := "同一代表身份。", value := .term deputy }
      , { formalization := fun node =>
          model_phrase root_field authority : (NKind × ObjectId × ObjectId × ObjectId) :=
            (recallPower.powerKind, recallPower.remove, recallPower.statute, recallPower.procedure) =>
          model_phrase authorizedAt :=
            (fun (person mandate event : ObjectId) (unit : CnLaw.Objects.ObjectRef)
                (holding : ObjectId → ObjectId → CnLaw.Objects.ObjectRef → ObjectId → FactStatus)
                (returned : ObjectId → ObjectId → CnLaw.Objects.ObjectRef → ObjectId → FactStatus)
                (followed : ObjectId → ObjectId → CnLaw.Objects.ObjectRef → ObjectId → ObjectId → ObjectId → FactStatus) =>
              FactStatus.all [holding person mandate powerOrgans.npc recallPower.deputy,
                returned person mandate unit recallPower.thisUnit,
                followed person mandate unit event recallPower.statute recallPower.procedure]) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.DeputySupervisionAndRecall

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«077-DeputySupervisionAndRecall»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.DeputySupervisionAndRecall
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)

private def rows := article77.reviewProjection.sentences
private def reference := CnLawNational.N.Constitution.S001.i_162.rules
#guard rows.length == 12 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  reference.map (·.quote)
#guard reference.map (·.kind) == [.duty, .power]
private def states : List FactStatus := [.established, .negated, .undetermined]

private def member : ObjectId := ⟨"member"⟩
private def seat : ObjectId := ⟨"seat"⟩
private def ballot : ObjectId := ⟨"ballot"⟩
private def unit : CnLaw.Objects.ObjectRef := .organization ⟨"electing-unit"⟩
private def otherUnit : CnLaw.Objects.ObjectRef := .organization ⟨"other-unit"⟩
#guard states.all fun result =>
  let holding := fun p m body _ => FactStatus.ofBool (p == member && m == seat && body == powerOrgans.npc)
  let returned := fun p m u _ => FactStatus.ofBool ((p,m,u) == (member,seat,unit))
  let followed := fun p m u e _ _ => if (p,m,u,e) == (member,seat,unit,ballot) then result else .undetermined
  supervision.appliesAt member seat unit holding returned == .established &&
  supervision.appliesAt member seat otherUnit holding returned == .negated &&
  recallPower.authorizedAt member seat ballot unit holding returned followed == result &&
  recallPower.authorizedAt member seat ⟨"other-event"⟩ unit holding returned followed == .undetermined &&
  recallPower.authorizedAt member seat ballot otherUnit holding returned followed == .negated

CNLAW-END-TESTS -/
