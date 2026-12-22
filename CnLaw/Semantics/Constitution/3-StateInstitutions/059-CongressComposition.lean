import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«031-SpecialAdministrativeRegions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Kernel.QuantityCriteria

/-!
# 全国人大代表的选出、适当名额、选举主持和法律保留

2004 年修正案第二十五条在第一款增加特别行政区。选出单位的列名只说明本款
当版文字。区划类别、某次实际选出及其法律依据分别查证。军队不作为行政区划。
-/

namespace CnLaw.Semantics.Constitution.CongressComposition

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution.GeneralPrinciple (divisionOutline establishSpecialRegion)
open CnLaw.Semantics.Constitution.EthnicRelations
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.ComparisonConditions (QuantitySample QuantityFinding assessQuantity reportedQuantity)

formalized_article article59
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜全国人民代表大会由省、自治区、直辖市和军队选出的代表组成。
  | S composition source 59 "1"
      ({ conclusion := "全国人大由本版列明的各类单位选出的代表组成。",
         scopeNote := "本款列名不证明具体选举，也不排除其他法源的独立证据。",
         value := do
           guard (units.eraseDups.length == units.length)
           let electedAt := fun (event person : ObjectId) (unit : ObjectRef)
               (proof : ObjectId → ObjectId → ObjectRef → ObjectId →
                 ObjectId → CnLaw.Objects.ObjectRef → FactStatus) =>
             (units.contains unit, proof event person unit elect deputy congress)
           return (congress, units, compose, electedAt) })
    | PROPN "全国人民代表大会" =>
        use_term powerOrgans.npcTerm =>
          model congress : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
            { explanation := "复用第二条的全国人大。", value := .term congress }
    -- AI 层级原文：动词短语｜由省、自治区、直辖市和军队选出的代表组成
    | VERB
      -- AI 层级原文：介词短语·修饰｜由省、自治区、直辖市和军队选出的代表
      | ADP .adjunction
        | ADP "由",
          { explanation := "引出组成人员。", value := .term composition.compose }
        -- AI 层级原文：名词短语｜省、自治区、直辖市和军队选出的代表
        | NOUN
          -- AI 层级原文：动词短语·修饰｜省、自治区、直辖市和军队选出的
          | VERB .adjunction
            -- AI 层级原文：动词短语｜省、自治区、直辖市和军队选出
            | VERB
              -- AI 层级原文：名词短语｜省、自治区、直辖市和军队
              | NOUN collect_selected units
                | NOUN "省" =>
                    model province : (ObjectRef) := (.category divisionOutline.system divisionOutline.kindProvince) =>
                      { explanation := "列为代表选出单位，不在此分配名额。", value := .term province }
                | PUNCT "、"
                | NOUN "自治区" .conj =>
                    use_term divisionOutline.autonomousRegionTerm =>
                      model autonomousRegion : (ObjectRef) := (.category divisionOutline.system divisionOutline.kindAutonomousRegion) =>
                        { explanation := "列为代表选出单位，不在此分配名额。", value := .term autonomousRegion }
                | PUNCT "、"
                | NOUN "直辖市" .conj =>
                    use_term divisionOutline.municipalityTerm =>
                      model municipality : (ObjectRef) := (.category divisionOutline.system divisionOutline.kindMunicipality) =>
                        { explanation := "列为代表选出单位，不在此分配名额。", value := .term municipality }
                | PUNCT "、" retained_from .amended2004
                | NOUN "特别行政区" .conj retained_from .amended2004 =>
                    use_term establishSpecialRegion.specialRegionTerm =>
                      model region : (ObjectRef) := (.category divisionOutline.system establishSpecialRegion.region) =>
                        { explanation := "列为代表选出单位，不在此分配名额。", value := .term region }
                | CCONJ "和",
                  { explanation := "军队与之前各单位同为选出代表的主体。", value := .term composition.elect }
                | NOUN "军队" .conj =>
                    model forces : (ObjectRef) := (.object ⟨"cn.constitution.art59.armedForces"⟩) =>
                      { explanation := "列为代表选出单位，不在此分配名额。", value := .term forces }
              | VERB "选出" =>
                  model elect : ObjectId := ⟨"cn.constitution.art59.elect"⟩ =>
                    { explanation := "由各单位选出代表。", value := .term elect }
            | PART "的",
              { explanation := "整个选出关系修饰代表。", value := .term composition.elect }
          | NOUN "代表" export_term deputyTerm =>
              model deputy : ObjectId := ⟨"cn.constitution.art59.deputy"⟩ =>
                { explanation := "全国人大的组成人员。", value := .term deputy }
      | VERB "组成" =>
          model compose : ObjectId := ⟨"cn.constitution.art59.compose"⟩ =>
            { explanation := "代表组成全国人民代表大会。", value := .term compose }
    | PUNCT "。"
  -- AI 层级原文：句子｜各少数民族都应当有适当名额的代表。
  | S minoritySeats source 59 "1"
    -- AI 层级原文：名词短语｜各少数民族
    | NOUN
      | DET "各" =>
          model eachGroup : CnLaw.LegalModel.ScopeQuantifier := protectionAndRelations.minorityScope =>
            { explanation := "逐一涉及各少数民族。", value := .term eachGroup }
      | NOUN "少数民族" =>
          use_term protectionAndRelations.minorityTerm =>
            model minority : ObjectId := protectionAndRelations.minority =>
              { explanation := "名额保障的受益群体。", value := .term minority }
    -- AI 层级原文：动词短语｜都应当有适当名额的代表
    | VERB
      | ADV "都",
        { explanation := "全称范围覆盖每一个少数民族。", value := .term minoritySeats.eachGroup }
      | AUX "应当" =>
          model obligation : NKind := .duty =>
            { explanation := "要求保障代表名额，不向少数民族课以自行产生代表的义务。", value := .term obligation }
      | VERB "有",
        { explanation := "名额要求指向代表。", value := .term minoritySeats.seats }
      -- AI 层级原文：名词短语｜适当名额的代表
      | NOUN
        -- AI 层级原文：名词短语·修饰｜适当名额的
        | NOUN .adjunction
          -- AI 层级原文：名词短语｜适当名额
          | NOUN
            | ADJ "适当" .amod =>
                model appropriate : (QuantitySample → Option QuantityFinding → FactStatus) :=
                  (assessQuantity (some (.qualitative .count
                    ⟨"本民族全国人大代表名额", "按本条适用解释核定的代表人数"⟩ reportedQuantity))) =>
                  { explanation := "沿用名额认定标准，具体数量不能自行推定。", value := .term appropriate }
            | NOUN "名额" =>
                model seats : ObjectId := ⟨"cn.constitution.art59.seats"⟩ =>
                  { explanation := "各少数民族的代表名额。", value := .term seats }
          | PART "的",
            { explanation := "适当名额限定代表。", value := .term minoritySeats.seats }
        | NOUN "代表" =>
            use_term composition.deputyTerm =>
              model deputy : ObjectId := composition.deputy =>
                { explanation := "本条所称全国人大代表。", value := .term deputy }
      , { formalization := fun node =>
          model root_field standard :
            (NKind × CnLaw.LegalModel.ScopeQuantifier × ObjectId × ObjectId × ObjectId) :=
            (minoritySeats.obligation, minoritySeats.eachGroup, minoritySeats.minority,
              minoritySeats.seats, minoritySeats.deputy) =>
          model assessment :=
            (fun (group : String) (sample : QuantitySample) (finding : Option QuantityFinding) =>
              if group.isEmpty || sample.caseKey != group then FactStatus.undetermined
              else appropriate sample finding) => node }
    | PUNCT "。"
  -- AI 层级原文：句子｜全国人民代表大会代表的选举由全国人民代表大会常务委员会主持。
  | S presiding source 59 "2"
    -- AI 层级原文：名词短语｜全国人民代表大会代表的选举
    | NOUN
      -- AI 层级原文：名词短语·修饰｜全国人民代表大会代表的
      | NOUN .adjunction
        -- AI 层级原文：名词短语｜全国人民代表大会代表
        | NOUN
          | PROPN "全国人民代表大会" =>
              use_term powerOrgans.npcTerm =>
                model congress : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
                  { explanation := "复用第二条的全国人大。", value := .term congress }
          | NOUN "代表" =>
              use_term composition.deputyTerm =>
                model deputy : ObjectId := composition.deputy =>
                  { explanation := "本条所称全国人大代表。", value := .term deputy }
        | PART "的",
          { explanation := "全国人大代表限定选举。", value := .term presiding.deputy }
      | NOUN "选举" export_term electionTerm =>
          model election : ObjectId := ⟨"cn.constitution.art59.election"⟩ =>
            { explanation := "全国人大代表的选举。", value := .term election }
    -- AI 层级原文：动词短语｜由全国人民代表大会常务委员会主持
    | VERB
      -- AI 层级原文：介词短语·修饰｜由全国人民代表大会常务委员会
      | ADP .adjunction
        | ADP "由",
          { explanation := "引出主持机关。", value := .term presiding.committee }
        | PROPN "全国人民代表大会常务委员会" =>
            use_term standing.npcscTerm =>
              model committee : CnLaw.Objects.ObjectRef := standing.committee =>
                { explanation := "主持机关是常委会。", value := .term committee }
      | VERB "主持" =>
          model chair : ObjectId := ⟨"cn.constitution.art59.presideDeputyElection"⟩ =>
            { explanation := "主持选举不等于选出代表。", value := .term chair }
      , { formalization := fun node =>
          model root_field procedure : (CnLaw.Objects.ObjectRef × ObjectId × CnLaw.Objects.ObjectRef × ObjectId × ObjectId) :=
            (presiding.committee, presiding.chair, presiding.congress, presiding.deputy, presiding.election) =>
          model chairedAt :=
            (fun (event : ObjectId) (proof : ObjectId → CnLaw.Objects.ObjectRef → ObjectId → CnLaw.Objects.ObjectRef →
                ObjectId → ObjectId → FactStatus) =>
              let (actor, act, body, role, target) := procedure
              proof event actor act body role target) => node }
    | PUNCT "。"
  -- AI 层级原文：句子｜全国人民代表大会代表名额和代表产生办法由法律规定。
  | S reservation source 59 "3"
    -- AI 层级原文：名词短语｜全国人民代表大会代表名额和代表产生办法
    | NOUN
      | PROPN "全国人民代表大会" =>
          use_term powerOrgans.npcTerm =>
            model congress : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
              { explanation := "复用第二条的全国人大。", value := .term congress }
      -- AI 层级原文：名词短语｜代表名额和代表产生办法
      | NOUN collect_selected matters
        | NOUN "代表名额" =>
            model numbers : ObjectId := ⟨"cn.election.deputyQuota"⟩ =>
              { explanation := "法定名额事项，区别于个别群体名额是否适当。", value := .term numbers }
        | CCONJ "和",
          { explanation := "两项都由法律规定。", value := .term reservation.matters }
        | NOUN "代表产生办法" .conj =>
            model method : ObjectId := ⟨"cn.election.selectionMethod"⟩ =>
              { explanation := "代表产生办法单独核对法律规定。", value := .term method }
    -- AI 层级原文：动词短语｜由法律规定
    | VERB
      -- AI 层级原文：介词短语·修饰｜由法律
      | ADP .adjunction
        | ADP "由",
          { explanation := "法律保留同时适用于两项。", value := .term reservation.law }
        | NOUN "法律" =>
            use_term constitutionalSupremacy.nationalLawTerm =>
              model law : ObjectId := constitutionalSupremacy.nationalLaw =>
                { explanation := "沿用第五条法律概念。", value := .term law }
      | VERB "规定" =>
          model prescribe : ObjectId := ⟨"cn.constitution.art59.prescribe"⟩ =>
            { explanation := "不据本条推断实际名额和办法。", value := .term prescribe }
      , { formalization := fun node =>
          model root_field reserved : (CnLaw.Objects.ObjectRef × ObjectId × ObjectId × List ObjectId) :=
            (reservation.congress, reservation.law, reservation.prescribe, reservation.matters) =>
          model regulatedBy :=
            (fun (provision : ObjectId) (proof : ObjectId → CnLaw.Objects.ObjectRef → ObjectId → ObjectId →
                ObjectId → FactStatus) =>
              let (body, basis, act, items) := reserved
              items.map fun item => (item, proof provision body basis act item)) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.CongressComposition

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«059-CongressComposition»
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Congress
import CnLawNational.N.Constitution.S001.Part001
import CnLawNational.N.Constitution.S001.Part002

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.CongressComposition
open CnLaw.Semantics.Constitution.GeneralPrinciple (divisionOutline establishSpecialRegion)
private def sentences := article59.reviewProjection.sentences
#guard sentences.length == 24
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
open CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.ComparisonConditions (QuantitySample)
open CnLawNational.N.Constitution.S001
private def editions59 : List Edition :=
  [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018]
private def added59 (e : Edition) := e == .amended2004 || e == .amended2018
private def units59 (e : Edition) : List (ObjectRef) :=
  let system : ObjectId := ⟨"cn.classification.administrative-division"⟩
  [.category system ⟨"cn.category.administrative-division.province"⟩,
   .category system ⟨"cn.category.administrative-division.autonomous-region"⟩,
   .category system ⟨"cn.category.administrative-division.municipality"⟩] ++
    (if added59 e then [.category system ⟨"cn.category.administrative-division.special-administrative-region"⟩] else []) ++
    [.object ⟨"cn.constitution.art59.armedForces"⟩]
private def national59 := i_127.rules ++ i_128.rules ++ i_129.rules
#guard editions59.all fun e =>
  (editionFamily.reference? e).any fun ref =>
    let rows := sentences.filter (·.source.provision.edition == ref.key)
    let names := if added59 e then "省、自治区、直辖市、特别行政区和军队" else "省、自治区、直辖市和军队"
    let parts := rows.flatMap fun row => row.tree.subtrees.map fun n => n.children.map (String.join ∘ Tree.tokens)
    rows.map (·.source.provision.paragraph) == ["1","1","2","3"] &&
    (if added59 e then rows.map (·.source.quotation) == national59.map (·.quote)
      else (rows.drop 1).map (·.source.quotation) == (national59.drop 1).map (·.quote)) &&
    parts.contains [names,"选出"] && parts.contains [names ++ "选出的","代表"] &&
    parts.contains ["各少数民族","都应当有适当名额的代表","。"] &&
    parts.contains ["适当名额的","代表"] && parts.contains ["适当","名额"] &&
    parts.contains ["全国人民代表大会代表的选举","由全国人民代表大会常务委员会主持","。"] &&
    parts.contains ["全国人民代表大会","代表名额和代表产生办法"] &&
    parts.contains ["代表名额","和","代表产生办法"] && parts.contains ["由法律","规定"]
#guard editions59.all fun e => (composition.modelAt e).any fun model =>
  let (body,units,act,_) := model.expected
  body == .organization npcOrgId && units == units59 e && act == ⟨"cn.constitution.art59.compose"⟩
#guard editions59.all fun e => editions59.all fun supplied =>
  ((composition.retainedSyntax supplied).join).any fun t =>
    (composition.retainedSource.evaluate e t).isSome == (added59 e == added59 supplied)
#guard (composition.modelAt .amended1980).isNone

-- 假设有独立选举证据。即使获证，也不改变 1999 年本款的列名范围。
private def event59 : ObjectId := ⟨"election"⟩
private def person59 : ObjectId := ⟨"person"⟩
private def other59 : ObjectId := ⟨"other"⟩
#guard editions59.all fun e => (composition.modelAt e).any fun model =>
  let (_,_,_,query) := model.expected
  let unit := ObjectRef.category divisionOutline.system establishSpecialRegion.region
  let fact := fun ev person u act role body =>
    if ev == event59 && person == person59 && u == unit &&
      act == (⟨"cn.constitution.art59.elect"⟩ : ObjectId) &&
      role == (⟨"cn.constitution.art59.deputy"⟩ : ObjectId) &&
      body == CnLaw.Objects.ObjectRef.object npcOrgId then FactStatus.established else .undetermined
  query event59 person59 unit fact == (added59 e,.established) &&
  query other59 person59 unit fact == (added59 e,.undetermined) &&
  query event59 other59 unit fact == (added59 e,.undetermined) &&
  query event59 person59 (.category divisionOutline.system divisionOutline.kindProvince) fact == (true,.undetermined) &&
  query event59 person59 (.category ⟨"fixture.other-system"⟩ establishSpecialRegion.region)
    (fun _ _ _ _ _ _ => .established) == (false,.established) &&
  query event59 person59 (.object establishSpecialRegion.region)
    (fun _ _ _ _ _ _ => .established) == (false,.established)

#guard minoritySeats.model.expected.standard ==
  (.duty,.universal,EthnicRelations.protectionAndRelations.minority,⟨"cn.constitution.art59.seats"⟩,
    composition.deputy)
private def sample59 : QuantitySample :=
  ⟨1,.count,Congress.minoritySeatCriterion.expected.basis,"group-a"⟩
#guard minoritySeats.assessment "group-a" sample59 none == .undetermined
#guard minoritySeats.assessment "group-b" sample59 (some ⟨sample59,.established⟩) == .undetermined
#guard minoritySeats.assessment "group-a" sample59 (some ⟨{sample59 with amount := 2},.established⟩) ==
  .undetermined
#guard [FactStatus.established,.negated,.undetermined].all fun status =>
  minoritySeats.assessment "group-a" sample59 (some ⟨sample59,status⟩) == status
#guard presiding.model.expected.procedure ==
  (.organization npcscOrgId,⟨"cn.constitution.art59.presideDeputyElection"⟩,.organization npcOrgId,composition.deputy,
    ⟨"cn.constitution.art59.election"⟩)
#guard [npcOrgId,npcscOrgId,stateCouncilOrgId].all fun actor =>
  let result := presiding.chairedAt event59 fun ev who act body role target =>
    if ev == event59 && who == .organization actor && act == ⟨"cn.constitution.art59.presideDeputyElection"⟩ &&
      body == .organization npcOrgId && role == composition.deputy && target == presiding.election
    then .established else .undetermined
  result == (if actor == npcscOrgId then .established else .undetermined)
-- 两场选举仅事件标识不同，证据独立取值。
#guard [FactStatus.established, .negated, .undetermined].all fun first =>
  [FactStatus.established, .negated, .undetermined].all fun second =>
    let another : ObjectId := ⟨"another-election"⟩
    let query (key : ObjectId) := presiding.chairedAt key fun supplied who act body role target =>
      if who == .organization npcscOrgId && act == ⟨"cn.constitution.art59.presideDeputyElection"⟩ &&
          body == .organization npcOrgId && role == composition.deputy &&
          target == presiding.election then
        if supplied == event59 then first
        else if supplied == another then second else .undetermined
      else .undetermined
    query event59 == first && query another == second

private def matter59 : Congress.ReservedElectionMatter → ObjectId
  | .deputyNumbers => ⟨"cn.election.deputyQuota"⟩
  | .selectionMethod => ⟨"cn.election.selectionMethod"⟩

#guard reservation.matters == Congress.reservedElectionMatters.expected.map matter59
#guard reservation.matters.all fun item =>
  reservation.regulatedBy event59 (fun ref body law act matter =>
    if ref == event59 && body == .organization npcOrgId &&
      law == RuleOfLaw.constitutionalSupremacy.nationalLaw &&
      act == ⟨"cn.constitution.art59.prescribe"⟩ && item == matter then .established else .undetermined) ==
    (Congress.reservedElectionMatters.expected.map matter59).map fun x =>
      (x,if x == item then .established else .undetermined)

private def convert59 : Congress.ElectingUnit → ObjectRef
  | .province => .category divisionOutline.system divisionOutline.kindProvince
  | .autonomousRegion => .category divisionOutline.system divisionOutline.kindAutonomousRegion
  | .municipality => .category divisionOutline.system divisionOutline.kindMunicipality
  | .specialAdministrativeRegion => .category divisionOutline.system establishSpecialRegion.region
  | .armedForces => .object ⟨"cn.constitution.art59.armedForces"⟩
#guard (composition.modelAt .amended2018).any fun m =>
  i_127.rules.head?.any fun r =>
    (Congress.electingUnitsProjection.decode r.what).map (·.map convert59) == some m.expected.2.1
#guard i_128.rules.all fun r => Congress.deputyElectionPresiderProjection.decode r.what ==
  some Congress.deputyElectionPresider.expected
#guard i_129.rules.all fun r => (Congress.reservedElectionMattersProjection.decode r.what).map (List.map matter59) ==
  some reservation.matters
CNLAW-END-TESTS -/
