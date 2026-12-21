import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»

/-!
# 宪法总纲：特别行政区的设立和制度

设立的必要性与区内制度依具体情况由全国人大以法律规定，是两个不同的问题。
本条不将普通地方区划规则直接套用至特别行政区，也不推定个案中的设立事实或制度内容。
-/
namespace CnLaw.Semantics.Constitution.GeneralPrinciple

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature powerOrgans)
open CnLaw.Semantics.Constitution.RuleOfLaw

formalized_article article31
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜国家在必要时得设立特别行政区。
  | S establishSpecialRegion source 31 "1"
    | NOUN "国家" =>
        model_word root_field state : ObjectId := stateNature.subject.id =>
          { explanation := "设立主体的国家层面表述；本句不直接指明具体作出设立决定的机关。" }
    -- AI 层级原文：动词短语｜在必要时得设立特别行政区
    | VERB
      -- AI 层级原文：介词短语·修饰｜在必要时
      | ADP .adjunction
        | ADP "在",
          { explanation := "引入设立的必要性条件。", value := .term establishSpecialRegion.requirement }
        -- AI 层级原文：名词短语｜必要时
        | NOUN
          | ADJ "必要" =>
              model_word requirement : ObjectId := ⟨"cn.constitution.art31.necessityToEstablish"⟩ =>
                { explanation := "是否必要须就拟设立事项提供证据。" }
          | NOUN "时" =>
              model_word necessity : (FactStatus → FactStatus) := id =>
                { explanation := "必要性须就具体设立事项核实，法条规定条件不等于该条件已满足。" }
      | AUX "得" =>
          model_word power : NKind := .power =>
            { explanation := "设立权力以必要为条件，不是必须设立或已经设立。" }
      | VERB "设立" =>
          model_word establish : ObjectId := ⟨"cn.constitution.art31.establishRegion"⟩ =>
            { explanation := "设立不同于规定区内制度。" }
      -- AI 层级原文：名词短语｜特别行政区
      | NOUN export_term specialRegionTerm
        | ADJ "特别" =>
            model_word root_field specialCategory : ObjectId := ⟨"cn.constitution.art31.specialCharacter"⟩ =>
              { explanation := "特区的类别性质，不适用一般行政分类的当然推定。" }
        | NOUN "行政区" =>
            model_word region : ObjectId := ⟨"cn.category.administrative-division.special-administrative-region"⟩ =>
              { explanation := "特别行政区类别，不是某个具体地区的设立决定。" }
      , { formalization := fun node =>
            model_phrase root_field modality : NKind := establishSpecialRegion.power =>
            model_phrase root_field establishment :
              (ObjectId → ObjectId → (ObjectId → FactStatus) → FactStatus) :=
              (fun who region evidence =>
                if who == establishSpecialRegion.state && region == establishSpecialRegion.region
                then establishSpecialRegion.necessity (evidence establishSpecialRegion.requirement) else .negated) =>
            model_phrase establishmentOn :
              (ObjectId → ObjectId → ObjectId → (ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → FactStatus) → FactStatus) :=
              (fun who category proposed qualify necessary =>
                (qualify proposed category establishSpecialRegion.specialCategory).and
                  (establishment who category (fun need => necessary proposed establishSpecialRegion.establish need))) =>
        model_phrase establishedOn :
            (ObjectId → (ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) → FactStatus) :=
          (fun regionId evidence =>
            evidence establishSpecialRegion.state establishSpecialRegion.establish
              establishSpecialRegion.region regionId) =>
              node }
    | PUNCT "。"

  -- AI 层级原文：句子｜在特别行政区内实行的制度按照具体情况由全国人民代表大会以法律规定。
  | S prescribeSpecialRegionSystem source 31 "1"
    -- AI 层级原文：名词短语｜在特别行政区内实行的制度
    | NOUN
      -- AI 层级原文：动词短语·修饰｜在特别行政区内实行的
      | VERB .adjunction
        -- AI 层级原文：介词短语·修饰｜在特别行政区内
        | ADP .adjunction
          | ADP "在",
            { explanation := "引出实行制度的地域。", value := .term prescribeSpecialRegionSystem.region }
          -- AI 层级原文：名词短语｜特别行政区
          | NOUN
            | ADJ "特别" =>
                model_word specialCategory : ObjectId := establishSpecialRegion.specialCategory =>
                  { explanation := "沿用首句的特区类别性质，不确认制度已经实施。" }
            | NOUN "行政区" =>
                model_word root_field region : ObjectId := establishSpecialRegion.region =>
                  { explanation := "复用首句类别；这里限定区内实行的制度。" }
            , { formalization := fun node => use_term establishSpecialRegion.specialRegionTerm => node }
          | ADP "内",
            { explanation := "范围限于该特别行政区内。", value := .term prescribeSpecialRegionSystem.region }
        | VERB "实行" =>
            model_word implementedRegime : ObjectId := ⟨"cn.constitution.art31.regionImplementation"⟩ =>
              { explanation := "制度在本区实行是客体限定，不表示立法已经完成。" }
        | PART "的",
          { explanation := "区内实行限定制度。", value := .term prescribeSpecialRegionSystem.implementedRegime }
      | NOUN "制度" =>
          model_word regime : ObjectId := ⟨"cn.constitution.art31.regionRegime"⟩ =>
            { explanation := "在特别行政区内实行的制度；本句不指定具体制度。" }
    -- AI 层级原文：动词短语｜按照具体情况由全国人民代表大会以法律规定
    | VERB
      -- AI 层级原文：介词短语·修饰｜按照具体情况
      | ADP .adjunction
        | ADP "按照" =>
            model_word accordingTo : ((ObjectId → FactStatus) → ObjectId → FactStatus) := (fun evidence condition => evidence condition) =>
              { explanation := "查询拟定该区制度的具体情况，不把设立必要性当作此项证据。" }
        -- AI 层级原文：名词短语｜具体情况
        | NOUN
          | ADJ "具体" =>
              model_word particular : ObjectId := ⟨"cn.constitution.art31.particularCircumstances"⟩ =>
                { explanation := "针对该特区及其制度方案的具体情况。" }
          | NOUN "情况" =>
              model_word circumstances : ObjectId := ⟨"cn.constitution.art31.specificCircumstances"⟩ =>
                { explanation := "只限定后句规定区内制度，不与前句必要性混同。" }
      -- AI 层级原文：介词短语·修饰｜由全国人民代表大会
      | ADP .adjunction
        | ADP "由" =>
            model_word legislatedBy : (CnLaw.Objects.ObjectRef → CnLaw.Objects.ObjectRef → FactStatus) := (fun actor authorized => .ofBool (actor == authorized)) =>
              { explanation := "对照原文明定的全国人大，而不是一切国家机关。" }
        | PROPN "全国人民代表大会" =>
            use_term powerOrgans.npcTerm =>
              model_word legislator : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
                { explanation := "全国人大是此句明文指定的立法主体；不扩为其他机关。" }
      -- AI 层级原文：介词短语·修饰｜以法律
      | ADP .adjunction
        | ADP "以" =>
            model_word inLegislativeForm : (ObjectId → ObjectId → FactStatus) := (fun instrument expected => .ofBool (instrument == expected)) =>
              { explanation := "分别核对立法形式，不以立法机关正确替代法律形式。" }
        | NOUN "法律" =>
            use_term constitutionalSupremacy.nationalLawTerm =>
              model_word law : ObjectId := constitutionalSupremacy.nationalLaw =>
                { explanation := "形式限于法律，不能以某机关的其他文件替代。" }
      | VERB "规定" =>
          model_word prescribe : ObjectId := ⟨"cn.constitution.art31.prescribeRegime"⟩ =>
            { explanation := "本句规定立法途径，既不设立具体特区，也不直接决定已制定的制度。" }
      , { description := "具体情况、立法主体及法律形式分别核证；不由本条直接确定某特别行政区应实行的具体制度。",
          formalization := fun node =>
            model_phrase root_field path :
              (FactStatus × FactStatus × FactStatus → FactStatus) :=
              (fun (npc, law, circumstances) => (npc.and law).and circumstances) =>
            model_phrase root_field legislativePath :
              (CnLaw.Objects.ObjectRef → ObjectId → ObjectId → (ObjectId → FactStatus) → FactStatus) :=
              (fun who region form evidence =>
                if region == prescribeSpecialRegionSystem.region then
                  prescribeSpecialRegionSystem.path
                    (prescribeSpecialRegionSystem.legislatedBy who prescribeSpecialRegionSystem.legislator,
                     prescribeSpecialRegionSystem.inLegislativeForm form prescribeSpecialRegionSystem.law,
                     prescribeSpecialRegionSystem.accordingTo evidence prescribeSpecialRegionSystem.circumstances)
                else .negated) =>
            model_phrase legislationOn :
              (CnLaw.Objects.ObjectRef → ObjectId → ObjectId → ObjectId → ObjectId →
               (ObjectId → ObjectId → ObjectId → FactStatus) →
               (ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
               FactStatus) :=
              (fun who region form regionId proposal classify context =>
                let target := classify regionId region prescribeSpecialRegionSystem.specialCategory
                let specific := fun circumstances => context regionId proposal circumstances
                  prescribeSpecialRegionSystem.particular
                target.and (legislativePath who region form specific)) =>
        model_phrase prescribedOn :
            (ObjectId → ObjectId →
              (CnLaw.Objects.ObjectRef → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) → FactStatus) :=
          (fun regionId proposal evidence =>
            evidence prescribeSpecialRegionSystem.legislator prescribeSpecialRegionSystem.prescribe
              prescribeSpecialRegionSystem.law regionId proposal) =>
            model_phrase actualImplementationOn :
              (ObjectId → ObjectId → (ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) → FactStatus) :=
              (fun regionId proposal evidence =>
                evidence regionId proposal prescribeSpecialRegionSystem.regime
                  prescribeSpecialRegionSystem.implementedRegime) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.GeneralPrinciple

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.GeneralPrinciples.AdministrativeDivisions
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«031-SpecialAdministrativeRegions»
import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers

open CnLaw CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.LocalOrgans
open CnLaw.Semantics.Constitution.GeneralPrinciple (article31 divisionOutline establishSpecialRegion prescribeSpecialRegionSystem)
open CnLaw.Semantics.OrganizationAuthority (npcOrgId)

private def sentences := article31.reviewProjection.sentences
#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard sentences.all (·.source.provision.paragraph == "1")

#guard establishSpecialRegion.model.expected.modality == .power
#guard establishSpecialRegion.region == ⟨"cn.category.administrative-division.special-administrative-region"⟩
#guard prescribeSpecialRegionSystem.model.expected.region == establishSpecialRegion.region
#guard prescribeSpecialRegionSystem.legislator == .organization npcOrgId

#guard specialRegionEstablishment .undetermined == .undetermined
#guard specialRegionEstablishment .negated == .negated
#guard specialRegionSystem npcOrgId .law .established == .established
#guard specialRegionSystem npcOrgId .law .undetermined == .undetermined
#guard specialRegionSystem ⟨"not-npc"⟩ .law .established == .negated
#guard prescribeSpecialRegionSystem.model.expected.path (.established, .negated, .established) == .negated
#guard directSubdivision .specialAdministrativeRegion .county .established == .undetermined

-- The Article 95/96 models cite Article 31's formal source.
private def related31 (sources : List LawSource.SourceText) :=
  (sources.filter (fun s => s.provision.article == .ordinary 31)).map
    (fun s => (s.provision.registeredKey?, s.quotation))

#guard related31 constitutionalLevelBinding.supporting == related31 [specialRegion.reading.source]
#guard related31 requiredLocalClassBinding.supporting == related31 [specialRegion.reading.source]
private def establishment := establishSpecialRegion.model.expected.establishment
#guard establishment establishSpecialRegion.state establishSpecialRegion.region
  (fun basis => if basis == establishSpecialRegion.requirement then .undetermined else .negated)
  == .undetermined
#guard establishment establishSpecialRegion.state divisionOutline.kindProvince (fun _ => .established) == .negated
#guard establishment ⟨"other"⟩ establishSpecialRegion.region (fun _ => .established) == .negated

private def regimePath := prescribeSpecialRegionSystem.model.expected.legislativePath
#guard regimePath (.organization npcOrgId) establishSpecialRegion.region prescribeSpecialRegionSystem.law
  (fun key => if key == prescribeSpecialRegionSystem.circumstances then .established else .negated)
  == .established
#guard regimePath (.organization npcOrgId) establishSpecialRegion.region prescribeSpecialRegionSystem.law
  (fun key => if key == establishSpecialRegion.requirement then .established else .undetermined)
  == .undetermined
#guard regimePath (.organization npcOrgId) divisionOutline.kindCounty prescribeSpecialRegionSystem.law (fun _ => .established)
  == .negated
#guard establishSpecialRegion.termEntries.any (fun e => e.declaresTerm && e.spelling == "特别行政区")
#guard prescribeSpecialRegionSystem.termEntries.any (fun e =>
  !e.declaresTerm && e.spelling == "特别行政区")

private def proposedRegion : ObjectId := ⟨"case.proposed-region"⟩
private def anotherRegion : ObjectId := ⟨"case.other-region"⟩
private def draftRegime : ObjectId := ⟨"case.proposed-regime"⟩

#guard establishSpecialRegion.establishmentOn establishSpecialRegion.state establishSpecialRegion.region proposedRegion
  (fun id category qualifier => if id == proposedRegion && category == establishSpecialRegion.region &&
    qualifier == establishSpecialRegion.specialCategory then .established else .negated)
  (fun id _ _ => if id == anotherRegion then .established else .undetermined) == .undetermined

private def proposedLaw (scope : ObjectId) :=
  prescribeSpecialRegionSystem.legislationOn prescribeSpecialRegionSystem.legislator establishSpecialRegion.region
    prescribeSpecialRegionSystem.law proposedRegion draftRegime
    (fun id category qualifier => if id == proposedRegion && category == establishSpecialRegion.region &&
      qualifier == establishSpecialRegion.specialCategory then .established else .negated)
    (fun id proposal condition kind => if id == scope && proposal == draftRegime &&
      condition == prescribeSpecialRegionSystem.circumstances && kind == prescribeSpecialRegionSystem.particular
      then .established else .negated)
#guard proposedLaw proposedRegion == .established
#guard proposedLaw anotherRegion == .negated

private def enactedIn (region proposal : ObjectId) (status : FactStatus) :=
  prescribeSpecialRegionSystem.actualImplementationOn region proposal (fun r p regime action =>
    if r == proposedRegion && p == draftRegime && regime == prescribeSpecialRegionSystem.regime &&
      action == prescribeSpecialRegionSystem.implementedRegime then status else .undetermined)

#guard [.established, .negated, .undetermined].all (fun status =>
  enactedIn proposedRegion draftRegime status == status &&
  proposedLaw proposedRegion == .established)
#guard enactedIn anotherRegion draftRegime .established == .undetermined
#guard enactedIn proposedRegion ⟨"case.other-regime"⟩ .established == .undetermined

#guard regimePath (.organization npcOrgId) establishSpecialRegion.region ⟨"not-a-law"⟩
  (fun _ => .established) == .negated

#guard sentences.all fun row =>
  let groups := row.tree.subtrees.map fun n => n.children.map (String.join ∘ CnLaw.Syntax.Tree.tokens)
  if row.source.quotation.startsWith "国家" then
    groups.contains ["在必要时", "得", "设立", "特别行政区"]
  else
    groups.contains ["在特别行政区内", "实行", "的"] &&
    groups.contains ["在特别行政区内实行的", "制度"] &&
    groups.contains ["按照具体情况", "由全国人民代表大会", "以法律", "规定"]

-- 必要性、制定路径均已核实，仍需各自行为的独立证据。
private def establishmentFact (region : ObjectId) (status : FactStatus) :=
  establishSpecialRegion.establishedOn region fun actor act kind target =>
    if actor == GeneralPrinciple.stateNature.subject.id && act == establishSpecialRegion.establish &&
       kind == establishSpecialRegion.region && target == proposedRegion then status else .undetermined

private def prescriptionFact (region : ObjectId) (status : FactStatus) :=
  prescribeSpecialRegionSystem.prescribedOn region draftRegime fun who act form target proposal =>
    if who == .organization npcOrgId && act == prescribeSpecialRegionSystem.prescribe &&
        form == RuleOfLaw.constitutionalSupremacy.nationalLaw && target == proposedRegion &&
        proposal == draftRegime then status else .undetermined

#guard establishSpecialRegion.establishmentOn GeneralPrinciple.stateNature.subject.id
  establishSpecialRegion.region proposedRegion (fun _ _ _ => .established)
  (fun id act need => .ofBool (id == proposedRegion && act == establishSpecialRegion.establish &&
    need == establishSpecialRegion.requirement)) == .established
#guard [.established, .negated, .undetermined].all fun status =>
  establishmentFact proposedRegion status == status && proposedLaw proposedRegion == .established &&
  prescriptionFact proposedRegion status == status
#guard establishmentFact anotherRegion .established == .undetermined
#guard prescriptionFact anotherRegion .established == .undetermined
#guard regimePath (.organization CnLaw.Semantics.OrganizationAuthority.stateCouncilOrgId)
  establishSpecialRegion.region prescribeSpecialRegionSystem.law (fun _ => .established) == .negated
CNLAW-END-TESTS -/
