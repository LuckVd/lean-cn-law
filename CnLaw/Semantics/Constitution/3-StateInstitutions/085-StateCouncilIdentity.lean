import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»

/-!
# 国务院身份、执行关系与行政地位

国务院即中央人民政府。其机关身份、对最高国家权力机关的执行关系、最高国家行政机关地位分别建模。
-/

namespace CnLaw.Semantics.Constitution.StateCouncilIdentity
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.CongressStatus (highest)

formalized_article article85
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜中华人民共和国国务院，即中央人民政府，是最高国家权力机关的执行机关，是最高国家行政机关。
  | S identity source 85 "1"
    -- AI 层级原文：名词短语｜中华人民共和国国务院
    | NOUN
      | PROPN "中华人民共和国" =>
          use_term stateNature.prcTerm =>
            model_word country : ObjectId := stateNature.subject.id =>
              { explanation := "限定中华人民共和国。", value := .term country }
      | PROPN "国务院" export_term cabinetTerm =>
          model_word cabinet : ObjectId := CnLaw.Semantics.Constitution.StateInstitution.powers.premierInstitution =>
            { explanation := "沿用第六十二条的国务院机关身份。", value := .term cabinet }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜即中央人民政府，是最高国家权力机关的执行机关，是最高国家行政机关
    | VERB
      -- AI 层级原文：动词短语｜即中央人民政府
      | VERB
        | ADV "即" =>
            model_word identityKind : NKind := .definition =>
              { explanation := "后接同一机关的法定名称。", value := .term identityKind }
        | PROPN "中央人民政府" export_term centralGovernmentTerm =>
            model_word centralGovernment : ObjectId := identity.cabinet =>
              { explanation := "国务院与中央人民政府同一。", value := .term centralGovernment }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜是最高国家权力机关的执行机关
      | VERB .conj
        | VERB "是",
            { explanation := "建立执行机关的关系。", value := .term identity.executive }
        -- AI 层级原文：名词短语｜最高国家权力机关的执行机关
        | NOUN
          -- AI 层级原文：名词短语·修饰｜最高国家权力机关的
          | NOUN .adjunction
            | ADJ "最高" .amod =>
                model_word rank : ObjectId := highest.rank =>
                  { explanation := "引用第五十七条的最高地位。", value := .term rank }
            | NOUN "国家权力机关" =>
                model_word principal : CnLaw.Objects.ObjectRef := highest.status.subject =>
                  { explanation := "第五十七条认定的全国人大。", value := .term principal }
            | PART "的",
                { explanation := "限定执行关系的相对机关。", value := .term identity.principal }
          | NOUN "执行机关" =>
              model_word executive : ObjectId := ⟨"cn.constitution.art85.executive"⟩ =>
                { explanation := "指出国务院是该机关的执行机关。", value := .term executive }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜是最高国家行政机关
      | VERB .conj
        | VERB "是",
            { explanation := "引出最高行政机关地位。", value := .term identity.administration }
        -- AI 层级原文：名词短语｜最高国家行政机关
        | NOUN
          | ADJ "最高" .amod =>
              model_word administrativeRank : ObjectId := ⟨"cn.constitution.art85.administrativeRank"⟩ =>
                { explanation := "这里的最高属于行政层级。", value := .term administrativeRank }
          | NOUN "国家行政机关" =>
              model_word administration : OrgType := ⟨"prc.state-administrative-organ"⟩ =>
                { explanation := "行政机关类别，与国务院的具体机关身份分别表示。", value := .term administration }
      , { formalization := fun node =>
          model_phrase root_field status :
            (ObjectId × ObjectId × CnLaw.Objects.ObjectRef × ObjectId × OrgType × ObjectId) :=
            (identity.cabinet, identity.centralGovernment, identity.principal, identity.executive,
              identity.administration, identity.administrativeRank) =>
          model_phrase hasStatus :=
            (fun (organ : CnLaw.Objects.ObjectRef) => if organ == .organization identity.cabinet then some status else none) =>
          model_phrase executesFor :=
            (fun (organ principal : CnLaw.Objects.ObjectRef) =>
              organ == .organization identity.cabinet && principal == identity.principal) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StateCouncilIdentity

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«085-StateCouncilIdentity»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.StateCouncilIdentity
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)

private def rows := article85.reviewProjection.sentences
private def reference := CnLawNational.N.Constitution.S001.i_175.rules
#guard rows.length == 6 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  reference.map (·.quote)
#guard reference.map (·.kind) == [.definition]
private def states : List FactStatus := [.established, .negated, .undetermined]

private def council : CnLaw.Objects.ObjectRef := .organization ⟨"cn-state-council"⟩
#guard identity.status ==
  (⟨"cn-state-council"⟩,⟨"cn-state-council"⟩,powerOrgans.npc,
    ⟨"cn.constitution.art85.executive"⟩,⟨"prc.state-administrative-organ"⟩,
    ⟨"cn.constitution.art85.administrativeRank"⟩)
#guard (identity.hasStatus council).isSome
#guard (identity.hasStatus (.organizationType ⟨"prc.state-administrative-organ"⟩)).isNone
#guard identity.executesFor council powerOrgans.npc && !identity.executesFor council standing.committee

CNLAW-END-TESTS -/
