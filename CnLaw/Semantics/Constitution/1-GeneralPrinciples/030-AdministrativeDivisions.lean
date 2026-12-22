import CnLaw.Semantics.Constitution.EditionRegistry
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Kernel.Objects
import CnLaw.Kernel.Organization
import CnLaw.Kernel.Norm
import CnLaw.Syntax.Article

/-!
# 中华人民共和国宪法第30条及1975年第21条第二款：行政区划与特别行政区

行政区划的法定类别来自具体宪法正文，不在内核中列举。
第30条规定行政区划类型和若干直接划分关系，并不枚举实际的行政区划名称或证明现实隶属关系。
“市”保留原词，省、自治区及自治州的划分关系由各自的“分为”限定。
本条未写“县级市”或“地级市”。“较大的市”另需适用依据，不能凭级别或市名推定。
第31条另规定特别行政区制度的法律依据，不能推定适用第30条的每一普通地方规则。
-/
namespace CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLaw CnLaw.Organization CnLaw.Syntax CnLaw.Objects

/-! ## 第30条：在原文节点登记区划类别 -/

formalized_article article30
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜中华人民共和国的行政区域划分如下：（一）全国分为省、自治区、直辖市；（二）省、自治区分为自治州、县、自治县、市；（三）县、自治县分为乡、民族乡、镇。
  | S divisionOutline source 30 "1"
    -- AI 层级原文：从句｜中华人民共和国的行政区域划分如下：
    | S
      -- AI 层级原文：名词短语｜中华人民共和国的行政区域
      | NOUN
        -- AI 层级原文：名词短语·修饰｜中华人民共和国的
        | NOUN .adjunction
          | PROPN "中华人民共和国" =>
              use_term stateNature.prcTerm =>
                model state : ObjectId := stateNature.subject.id =>
                  { explanation := "复用第一条的国家身份；划分是对该国行政区域的类型关系。",
                    value := .term state }
          | PART "的",
            { explanation := "行政区域的所属国家。", value := .term divisionOutline.state }
        -- AI 层级原文：名词短语｜行政区域
        | NOUN
          | ADJ "行政" =>
              model administrative : ObjectId := ⟨"cn.constitution.art30.administrativeCharacter"⟩ =>
                { explanation := "区域的行政用途，不是任意地理区域。", value := .term administrative }
          | NOUN "区域" =>
              model territories : ObjectId := ⟨"cn.constitution.art30.administrativeTerritories"⟩ =>
                { explanation := "本款划分的客体，不证明现实隶属。", value := .term territories }
      -- AI 层级原文：动词短语｜划分如下
      | VERB
        | VERB "划分" =>
            model system : ObjectId := ⟨"cn.classification.administrative-division"⟩ =>
              { explanation := "登记本条的行政区划体系；各处分为引出该体系的具体规则。", value := .term system }
        | ADV "如下" =>
            model root_field heading : NKind := .definition =>
              { explanation := "引出本款三个印刷编号，不是另一个区划类别。", value := .term heading }
        , { formalization := fun node =>
              model classificationBasis :
                  (Edition → CnLaw.LegalModel.ConceptReading →
                    Option (CnLaw.LegalModel.ConceptReading × CnLaw.TemporalValidity.ProvisionWindow)) :=
                (fun edition original => do
                  let reference ← editionFamily.reference? edition
                  let window ← editionFamily.windowFor? articleEditionDefaults.windows reference
                  let source := CnLaw.LawSource.SourceText.inEdition reference original.source.provision.article
                    original.source.provision.paragraph original.source.quotation
                  return ({ original with source := source }, window)) =>
              model establishesSystem : (Instant : Type) → CnLaw.TemporalValidity.EditionClock Instant →
                  Edition → Option (RelationClaims.DatedClaim Instant CnLaw.LawSource.SourceText) :=
                (fun _ clock edition =>
                  (divisionOutline.classificationBasis edition divisionOutline.reading).map fun (reading, window) =>
                    RelationClaims.existenceRecord ⟨"cn.relation.administrative-division.establishment"⟩
                      divisionOutline.system
                      ⟨fun instant => window.statusAtInstant clock instant == .inForce &&
                        article30.retainedWindow.statusAtInstant clock instant == .inForce⟩
                      (.interpreted reading) true) =>
              model targetTerritories : (ObjectId × ObjectId × ObjectId × ObjectId) :=
                (divisionOutline.system, divisionOutline.state, divisionOutline.territories,
                  divisionOutline.administrative) => node }
      | PUNCT "："
    -- AI 层级原文：从句｜（一）全国分为省、自治区、直辖市；
    | S
      | PUNCT "（"
      | NUM "一" =>
          model firstPart : Nat := 1 =>
            { explanation := "印刷的条内序号。", value := .term firstPart }
      | PUNCT "）"
      | NOUN "全国" =>
          model wholeCountry : ObjectId := stateNature.subject.id =>
            { explanation := "全国在本项承接第一行中华人民共和国。", value := .term wholeCountry }
      -- AI 层级原文：动词短语｜分为省、自治区、直辖市
      | VERB
        | VERB "分为" =>
            model nationalDivision : ObjectId := ⟨"cn.constitution.art30.nationalDivision"⟩ =>
              { explanation := "明列全国直接划分的行政区类型。", value := .term nationalDivision }
        -- AI 层级原文：名词短语｜省、自治区、直辖市
        | NOUN collect_selected nationalUnits
          | NOUN "省" =>
              model kindProvince : ObjectId := ⟨"cn.category.administrative-division.province"⟩ =>
                { explanation := "原文所在层级的行政区划类别，不是具体地域隶属证明。", value := .term kindProvince }
          | PUNCT "、"
          | NOUN "自治区" .conj export_term autonomousRegionTerm =>
              model kindAutonomousRegion : ObjectId := ⟨"cn.category.administrative-division.autonomous-region"⟩ =>
                { explanation := "原文所在层级的行政区划类别，不是具体地域隶属证明。", value := .term kindAutonomousRegion }
          | PUNCT "、"
          | NOUN "直辖市" .conj export_term municipalityTerm =>
              model kindMunicipality : ObjectId := ⟨"cn.category.administrative-division.municipality"⟩ =>
                { explanation := "原文所在层级的行政区划类别，不是具体地域隶属证明。", value := .term kindMunicipality }
          , { description := "这里登记全国直接划分的普通行政区划类型；特别行政区由第31条另行规定。",
              formalization := fun node =>
                model nationalPartition :
                  (Nat × ObjectId × ObjectId × List ObjectId) :=
                  (divisionOutline.firstPart, divisionOutline.wholeCountry, divisionOutline.nationalDivision, divisionOutline.nationalUnits) => node }
      | PUNCT "；"
    -- AI 层级原文：从句｜（二）省、自治区分为自治州、县、自治县、市；
    | S
      | PUNCT "（"
      | NUM "二" =>
          model secondPart : Nat := 2 =>
            { explanation := "印刷的条内序号。", value := .term secondPart }
      | PUNCT "）"
      -- AI 层级原文：名词短语｜省、自治区
      | NOUN collect_selected provincialParents
        | NOUN "省" =>
            model kindProvince1 : ObjectId := divisionOutline.kindProvince =>
              { explanation := "原文所在层级的行政区划类别，不是具体地域隶属证明。", value := .term kindProvince1 }
        | PUNCT "、"
        | NOUN "自治区" .conj =>
            model kindAutonomousRegion1 : ObjectId := divisionOutline.kindAutonomousRegion =>
              { explanation := "原文所在层级的行政区划类别，不是具体地域隶属证明。", value := .term kindAutonomousRegion1 }
      -- AI 层级原文：动词短语｜分为自治州、县、自治县、市
      | VERB
        | VERB "分为" =>
            model provinceDivision : ObjectId := ⟨"cn.constitution.art30.provinceDivision"⟩ =>
              { explanation := "明列省、自治区的行政区类型关系。", value := .term provinceDivision }
        -- AI 层级原文：名词短语｜自治州、县、自治县、市
        | NOUN collect_selected provincialUnits
          | NOUN "自治州" export_term autonomousPrefectureTerm =>
              model kindAutonomousPrefecture : ObjectId := ⟨"cn.category.administrative-division.autonomous-prefecture"⟩ =>
                { explanation := "原文所在层级的行政区划类别，不是具体地域隶属证明。", value := .term kindAutonomousPrefecture }
          | PUNCT "、"
          | NOUN "县" .conj =>
              model kindCounty : ObjectId := ⟨"cn.category.administrative-division.county"⟩ =>
                { explanation := "原文所在层级的行政区划类别，不是具体地域隶属证明。", value := .term kindCounty }
          | PUNCT "、"
          | NOUN "自治县" .conj export_term autonomousCountyTerm =>
              model kindAutonomousCounty : ObjectId := ⟨"cn.category.administrative-division.autonomous-county"⟩ =>
                { explanation := "原文所在层级的行政区划类别，不是具体地域隶属证明。", value := .term kindAutonomousCounty }
          | PUNCT "、"
          | NOUN "市" .conj =>
              model kindCity : ObjectId := ⟨"cn.category.administrative-division.city"⟩ =>
                { explanation := "省或自治区划分出的市，未指定行政级别。", value := .term kindCity }
          , { description := "省和自治区分别可以划分为这四种类别，不证明某个具体市的上下级关系。",
              formalization := fun node =>
                model provincialPartition :
                  (Nat × ObjectId × List ObjectId × List ObjectId) :=
                  (divisionOutline.secondPart, divisionOutline.provinceDivision, divisionOutline.provincialParents, divisionOutline.provincialUnits) => node }
      | PUNCT "；"
    -- AI 层级原文：从句｜（三）县、自治县分为乡、民族乡、镇。
    | S
      | PUNCT "（"
      | NUM "三" =>
          model thirdPart : Nat := 3 =>
            { explanation := "印刷的条内序号。", value := .term thirdPart }
      | PUNCT "）"
      -- AI 层级原文：名词短语｜县、自治县
      | NOUN collect_selected countyParents
        | NOUN "县" =>
            model kindCounty1 : ObjectId := divisionOutline.kindCounty =>
              { explanation := "原文所在层级的行政区划类别，不是具体地域隶属证明。", value := .term kindCounty1 }
        | PUNCT "、"
        | NOUN "自治县" .conj =>
            model kindAutonomousCounty1 : ObjectId := divisionOutline.kindAutonomousCounty =>
              { explanation := "原文所在层级的行政区划类别，不是具体地域隶属证明。", value := .term kindAutonomousCounty1 }
      -- AI 层级原文：动词短语｜分为乡、民族乡、镇
      | VERB
        | VERB "分为" =>
            model countyDivision : ObjectId := ⟨"cn.constitution.art30.countyDivision"⟩ =>
              { explanation := "明列县和自治县的划分关系。", value := .term countyDivision }
        -- AI 层级原文：名词短语｜乡、民族乡、镇
        | NOUN collect_selected countyUnits
          | NOUN "乡" =>
              model kindTownship : ObjectId := ⟨"cn.category.administrative-division.township"⟩ =>
                { explanation := "原文所在层级的行政区划类别，不是具体地域隶属证明。", value := .term kindTownship }
          | PUNCT "、"
          | NOUN "民族乡" .conj export_term ethnicTownshipTerm =>
              model kindEthnicTownship : ObjectId := ⟨"cn.category.administrative-division.ethnic-township"⟩ =>
                { explanation := "原文所在层级的行政区划类别，不是具体地域隶属证明。", value := .term kindEthnicTownship }
          | PUNCT "、"
          | NOUN "镇" .conj =>
              model kindTown : ObjectId := ⟨"cn.category.administrative-division.town"⟩ =>
                { explanation := "原文所在层级的行政区划类别，不是具体地域隶属证明。", value := .term kindTown }
          , { formalization := fun node =>
                model countyPartition : (Nat × ObjectId × List ObjectId × List ObjectId) :=
                  (divisionOutline.thirdPart, divisionOutline.countyDivision, divisionOutline.countyParents, divisionOutline.countyUnits) => node }
      | PUNCT "。"

  -- AI 层级原文：句子｜直辖市和较大的市分为区、县。
  | S cityDivision source 30 "2"
    -- AI 层级原文：名词短语｜直辖市和较大的市
    | NOUN collect_selected parentScope
      | NOUN "直辖市" =>
          model municipalityKind : ObjectId := divisionOutline.kindMunicipality =>
            { explanation := "本句第一类市，复用同条首款的类型。", value := .term municipalityKind }
      | CCONJ "和",
        { explanation := "两类市均可划分区、县。", value := .term cityDivision.parents }
      -- AI 层级原文：名词短语｜较大的市
      | NOUN .conj
        -- AI 层级原文：形容词短语·修饰｜较大的
        | ADJ .adjunction
          | ADV "较",
            { explanation := "较大是需另行查明的资格。", value := .term cityDivision.qualifiedCity }
          | ADJ "大" =>
              model root_field qualifiedCity : ObjectId := ⟨"cn.constitution.art30.legallyLargerCity"⟩ =>
                { explanation := "法律上的较大的市须有依据，不由人口或一律由市名判定。"
                  value := .term qualifiedCity }
          | PART "的",
            { explanation := "只修饰第二类市。", value := .term cityDivision.cityKind }
        | NOUN "市" =>
            model cityKind : ObjectId := divisionOutline.kindCity =>
              { explanation := "须有「较大的市」的法定资格，不由同名推定。", value := .term cityKind }
      , { description := "「较大的」只限定后项「市」，其法律资格不能由市名或人口阈值自行确定。",
          formalization := fun node =>
            model root_field parents : List ObjectId := (cityDivision.parentScope.map Prod.fst) => node }
    -- AI 层级原文：动词短语｜分为区、县
    | VERB
      | VERB "分为" =>
          model divide : ObjectId := ⟨"cn.constitution.art30.citySubdivision"⟩ =>
            { explanation := "表达类型关系而非批准真实地区划分。", value := .term divide }
      -- AI 层级原文：名词短语｜区、县
      | NOUN collect_selected units
        | NOUN "区" =>
            model district : ObjectId := ⟨"cn.category.administrative-division.municipal-district"⟩ =>
              { explanation := "按本款语境解释为市辖区。", value := .term district }
        | PUNCT "、"
        | NOUN "县" .conj =>
            model countyKind : ObjectId := divisionOutline.kindCounty =>
              { explanation := "是本款明列的另一单位类型。", value := .term countyKind }
        , { description := "此句的「区」按市辖区理解，参照第95条；不把其他上下文的「区」一概认作市辖区。",
            formalization := fun node =>
              model municipalRule : (ObjectId × List ObjectId) := (cityDivision.divide, cityDivision.units) =>
              model jurisdictionFor :
                (ObjectId → ObjectId → ObjectId → ObjectId → (ObjectId → ObjectId → FactStatus) →
                  (ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) → FactStatus) :=
                (fun parent kind child category qualification belongs =>
                  if !cityDivision.parents.contains kind || !cityDivision.units.contains category then .undetermined
                  else
                    let eligible := match (cityDivision.parentScope.lookup kind).join with
                      | some facet => qualification parent facet
                      | none => .established
                    eligible.and (belongs parent kind cityDivision.divide child category)) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜自治州分为县、自治县、市。
  | S prefectureDivision source 30 "2"
    | NOUN "自治州" =>
        model prefectureKind : ObjectId := divisionOutline.kindAutonomousPrefecture =>
          { explanation := "本句限定被划分的地域类型。", value := .term prefectureKind }
    -- AI 层级原文：动词短语｜分为县、自治县、市
    | VERB
      | VERB "分为" =>
          model divide : ObjectId := ⟨"cn.constitution.art30.prefectureSubdivision"⟩ =>
            { explanation := "限定自治州可划分的下级地域类别。", value := .term divide }
      -- AI 层级原文：名词短语｜县、自治县、市
      | NOUN collect_selected units
        | NOUN "县" =>
            model countyKind : ObjectId := divisionOutline.kindCounty =>
              { explanation := "自治州可划分的类型之一。", value := .term countyKind }
        | PUNCT "、"
        | NOUN "自治县" .conj =>
            model autonomousCountyKind : ObjectId := divisionOutline.kindAutonomousCounty =>
              { explanation := "与县分开的自治类别。", value := .term autonomousCountyKind }
        | PUNCT "、"
        | NOUN "市" .conj =>
            model cityKind : ObjectId := divisionOutline.kindCity =>
              { explanation := "此处的市是自治州划分的对象，未指明级别或具体隶属事实。", value := .term cityKind }
        , { formalization := fun node =>
              model prefectureRule : (ObjectId × ObjectId × List ObjectId) :=
                (prefectureDivision.divide, prefectureDivision.prefectureKind, prefectureDivision.units) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜自治区、自治州、自治县都是民族自治地方。
  | S autonomousAreas source 30 "3"
    -- AI 层级原文：名词短语｜自治区、自治州、自治县
    | NOUN collect_selected units
      | NOUN "自治区" =>
          model regionKind : ObjectId := divisionOutline.kindAutonomousRegion =>
            { explanation := "本段民族自治地方之一。", value := .term regionKind }
      | PUNCT "、"
      | NOUN "自治州" .conj =>
          model prefectureKind : ObjectId := divisionOutline.kindAutonomousPrefecture =>
            { explanation := "本段单列自治州。", value := .term prefectureKind }
      | PUNCT "、"
      | NOUN "自治县" .conj =>
          model countyKind : ObjectId := divisionOutline.kindAutonomousCounty =>
            { explanation := "本段单列自治县。", value := .term countyKind }
      , { description := "本款列明三类民族自治地方，民族乡不属于此列举。" }
    -- AI 层级原文：动词短语｜都是民族自治地方
    | VERB
      | ADV "都",
        { explanation := "三类分别属于民族自治地方。", value := .term autonomousAreas.units }
      | AUX "是",
        { explanation := "表达归类，不是直接上下级划分。", value := .term autonomousAreas.place }
      -- AI 层级原文：名词短语｜民族自治地方
      | NOUN
        | NOUN "民族" =>
            model ethnic : ObjectId := ⟨"cn.constitution.art30.ethnicCharacter"⟩ =>
              { explanation := "限定地方自治的法定类别，与民族乡不能画等号。", value := .term ethnic }
        | ADJ "自治" =>
            model autonomy : ObjectId := ⟨"cn.constitution.art30.ethnicAutonomy"⟩ =>
              { explanation := "本款表达自治地方分类，不规定某项具体自治权。", value := .term autonomy }
        | NOUN "地方" =>
            model place : ObjectId := ⟨"cn.constitution.art30.ethnicAutonomousLocality"⟩ =>
              { explanation := "地方类别，不直接枚举个案或决定机关权力。", value := .term place }
        , { formalization := fun node =>
              model placeKind : (PropertyAttribution ObjectId (ObjectId × ObjectId)) :=
                ⟨autonomousAreas.place, (autonomousAreas.ethnic, autonomousAreas.autonomy)⟩ =>
              model classificationFor : (ObjectId → Option (PropertyAttribution ObjectId (ObjectId × ObjectId))) :=
                (fun kind => if autonomousAreas.units.contains kind then some placeKind else none) =>
              model hierarchy : (Instant : Type) → CnLaw.TemporalValidity.EditionClock Instant →
                  Edition → List (RelationClaims.DatedClaim Instant CnLaw.LawSource.SourceText) :=
                (fun instantType clock edition =>
                  (show Option (List (RelationClaims.DatedClaim instantType CnLaw.LawSource.SourceText)) from do
                  let (reading, window) ← divisionOutline.classificationBasis edition autonomousAreas.reading
                  return autonomousAreas.units.map fun (category : ObjectId) =>
                    RelationClaims.subcategoryRecord
                      (ObjectId.ofString ("cn.relation.ethnic-autonomous-locality." ++ category.key))
                      divisionOutline.system category autonomousAreas.place
                      ⟨fun instant => window.statusAtInstant clock instant == .inForce &&
                        article30.retainedWindow.statusAtInstant clock instant == .inForce⟩
                      (.interpreted reading) true).getD []) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.GeneralPrinciple

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.GeneralPrinciples.AdministrativeDivisions

open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLaw CnLaw.Organization CnLaw.Syntax CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.LocalOrgans

private def sentences := article30.reviewProjection.sentences
#guard cityDivision.parentScope ==
  [(divisionOutline.kindMunicipality, none),
   (divisionOutline.kindCity, some cityDivision.qualifiedCity)]
#guard sentences.length == 24
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "1")).length == 6
#guard (sentences.filter (·.source.provision.paragraph == "1.1")).length == 0
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 12
#guard divisionOutline.system.key == "cn.classification.administrative-division"
#guard divisionOutline.nationalUnits.map CnLaw.Objects.ObjectId.key ==
  ["cn.category.administrative-division.province", "cn.category.administrative-division.autonomous-region",
   "cn.category.administrative-division.municipality"]
#guard firstLevelUnits == [.province, .autonomousRegion, .municipality]
#guard firstParagraphEdges.length == 17
#guard secondParagraphEdges.expected.length == 7
#guard directSubdivision .city .county .undetermined == .undetermined
#guard directSubdivision .city .county .established == .established
#guard directSubdivision .city .county .negated == .negated
#guard directSubdivision .municipality .municipalDistrict .undetermined == .established
#guard directSubdivision .autonomousPrefecture .autonomousPrefecture .established == .negated
#guard !ethnicAutonomousAreas.contains .ethnicTownship

#guard printedDivisionParts ==
  ["中华人民共和国的行政区域划分如下：", "（一）全国分为省、自治区、直辖市；",
   "（二）省、自治区分为自治州、县、自治县、市；", "（三）县、自治县分为乡、民族乡、镇。"]
#guard String.join printedDivisionParts == divisionOutline.model.quotation
#guard (sentences.filter (·.source.provision.paragraph == "1")).all fun r =>
  r.tree.children.length == 4 && String.join r.tree.tokens == String.join printedDivisionParts
#guard ["自治区", "直辖市", "自治州", "自治县", "民族乡"].all fun term =>
  divisionOutline.termEntries.any (fun entry => entry.declaresTerm && entry.spelling == term)

#guard subdivisionFor .city .county (fun condition =>
  if condition == cityDivision.qualifiedCity then .undetermined else .established) == .undetermined
#guard subdivisionFor .city .county (fun condition =>
  if condition == cityDivision.qualifiedCity then .established else .negated) == .established
#guard subdivisionFor .municipality .county (fun _ => .negated) == .established

#guard divisionOutline.nationalPartition.1 == 1
#guard divisionOutline.nationalPartition.2.1 == divisionOutline.state
#guard divisionOutline.provincialPartition.1 == 2
#guard divisionOutline.countyPartition.1 == 3
#guard divisionOutline.targetTerritories.2.1 == divisionOutline.nationalPartition.2.1
#guard cityDivision.municipalRule.2 == [cityDivision.district, divisionOutline.kindCounty]
#guard prefectureDivision.prefectureRule.2.1 == divisionOutline.kindAutonomousPrefecture
#guard autonomousAreas.placeKind.property.1 == autonomousAreas.ethnic

#guard sentences.all fun row =>
  let groups := row.tree.subtrees.map fun node => node.children.map (String.join ∘ Tree.tokens)
  match row.source.provision.paragraph with
  | "1" => groups.contains ["（", "一", "）", "全国", "分为省、自治区、直辖市", "；"] &&
      groups.contains ["（", "二", "）", "省、自治区", "分为自治州、县、自治县、市", "；"] &&
      groups.contains ["（", "三", "）", "县、自治县", "分为乡、民族乡、镇", "。"]
  | "2" => if row.source.quotation.startsWith "直辖市" then
      groups.contains ["直辖市", "和", "较大的市"] && groups.contains ["较大的", "市"] &&
      groups.contains ["较", "大", "的"] && groups.contains ["分为", "区、县"]
    else groups.contains ["自治州", "分为县、自治县、市", "。"]
  | "3" => groups.contains ["自治区、自治州、自治县", "都是民族自治地方", "。"] &&
      groups.contains ["都", "是", "民族自治地方"]
  | _ => false

open divisionOutline in
#guard nationalPartition.2.2.2 == [divisionOutline.kindProvince, divisionOutline.kindAutonomousRegion, divisionOutline.kindMunicipality] &&
  provincialPartition.2.2 == ([divisionOutline.kindProvince, divisionOutline.kindAutonomousRegion], [divisionOutline.kindAutonomousPrefecture, divisionOutline.kindCounty, divisionOutline.kindAutonomousCounty, divisionOutline.kindCity]) &&
  countyPartition.2.2 == ([divisionOutline.kindCounty, divisionOutline.kindAutonomousCounty], [divisionOutline.kindTownship, divisionOutline.kindEthnicTownship, divisionOutline.kindTown]) &&
  provincialPartition.2.1 != countyPartition.2.1 &&
  prefectureDivision.prefectureRule.2.2 == [divisionOutline.kindCounty, divisionOutline.kindAutonomousCounty, divisionOutline.kindCity] &&
  cityDivision.parents == [divisionOutline.kindMunicipality, divisionOutline.kindCity] &&
  ethnicAutonomousAreas == [.autonomousRegion, .autonomousPrefecture, .autonomousCounty]

#guard firstParagraphEdges.eraseDups.length == 17 && firstParagraphEdges.all fun (parent, child) =>
  match parent with
  | none => firstLevelUnits.contains child
  | some above => directSubdivision above child .undetermined == .established

#guard [divisionOutline.kindAutonomousRegion, divisionOutline.kindAutonomousPrefecture, divisionOutline.kindAutonomousCounty].all fun kind =>
  (autonomousAreas.classificationFor kind).any fun relation =>
    relation.subject == autonomousAreas.place &&
      relation.property == (autonomousAreas.ethnic, autonomousAreas.autonomy)
#guard [divisionOutline.kindEthnicTownship, ⟨"cn.category.administrative-division.special-administrative-region"⟩, divisionOutline.kindMunicipality, divisionOutline.kindCounty].all fun kind =>
  (autonomousAreas.classificationFor kind).isNone

open cityDivision in
#guard
  let city : CnLaw.Objects.ObjectId := ⟨"case.city"⟩
  let county : CnLaw.Objects.ObjectId := ⟨"case.county"⟩
  let other : CnLaw.Objects.ObjectId := ⟨"case.other"⟩
  let query := fun parent kind child category status =>
    jurisdictionFor parent kind child category
      (fun who key => if who == city && key == qualifiedCity then status else .undetermined)
      (fun who level op what unit =>
        if who == city && level == divisionOutline.kindCity && op == divide && what == county && unit == divisionOutline.kindCounty then .established
        else if who == other && level == divisionOutline.kindMunicipality && op == divide && what == county && unit == divisionOutline.kindCounty then .established
        else .undetermined)
  query city divisionOutline.kindCity county divisionOutline.kindCounty .established == .established &&
    query city divisionOutline.kindCity county divisionOutline.kindCounty .negated == .negated &&
    query city divisionOutline.kindCity county divisionOutline.kindCounty .undetermined == .undetermined &&
    query other divisionOutline.kindCity county divisionOutline.kindCounty .established == .undetermined &&
    query city divisionOutline.kindCity other divisionOutline.kindCounty .established == .undetermined &&
    query city divisionOutline.kindCity county divisionOutline.kindAutonomousCounty .established == .undetermined &&
    query other divisionOutline.kindMunicipality county divisionOutline.kindCounty .negated == .established &&
    query city divisionOutline.kindMunicipality county divisionOutline.kindCounty .established == .undetermined &&
    query city divisionOutline.kindCity county cityDivision.district .established == .undetermined &&
    query city divisionOutline.kindAutonomousPrefecture county divisionOutline.kindCounty .established == .undetermined

-- 只给出级别证据或另一个“分为”的证据，都不能证明本句的区县划分。
open cityDivision in
#guard
  let city : CnLaw.Objects.ObjectId := ⟨"case.city"⟩
  let county : CnLaw.Objects.ObjectId := ⟨"case.county"⟩
  let check := fun evidence operation =>
    jurisdictionFor city divisionOutline.kindCity county divisionOutline.kindCounty
      (fun who key => if who == city && key == evidence then .established else .undetermined)
      (fun _ _ op _ _ => if op == operation then .established else .undetermined)
  check ⟨"fixture.rank.countyLevelCity"⟩ divide == .undetermined &&
  check ⟨"fixture.rank.prefectureLevelCity"⟩ divide == .undetermined &&
  check qualifiedCity divisionOutline.provinceDivision == .undetermined &&
  check qualifiedCity prefectureDivision.divide == .undetermined &&
  check qualifiedCity divide == .established

open CnLaw.Objects CnLaw.Objects.RelationClaims in
#guard
  let clock : CnLaw.TemporalValidity.EditionClock Bool := ⟨fun after => if after then 19821204 else 19821203⟩
  let source := autonomousAreas.model.reading.source
  let system := divisionOutline.system
  let area : ObjectId := ⟨"fixture.area"⟩
  let period : CnLaw.LegalModel.PropertyPeriod Bool := ⟨fun _ => true⟩
  let existence := existenceRecord ⟨"fixture.exists"⟩ area period (.recorded source) true
  let apply := fun (reading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText) (_ : Bool) =>
    reading.source.provision.edition == "1982-12-04"
  let query := fun edition kind after =>
    let membership := classificationRecord ⟨"fixture.membership"⟩ system area kind
      period (.recorded source) true
    classificationAt (existence :: membership :: autonomousAreas.hierarchy Bool clock edition)
      apply system area autonomousAreas.place after
  query .enacted1982 divisionOutline.kindAutonomousRegion true == some true &&
    query .amended2018 divisionOutline.kindAutonomousRegion true == none &&
    query .enacted1982 divisionOutline.kindAutonomousCounty true == some true &&
    query .enacted1982 divisionOutline.kindEthnicTownship true == none &&
    query .enacted1982 divisionOutline.kindAutonomousRegion false == none &&
    classificationAt (existence :: autonomousAreas.hierarchy Bool clock .enacted1982) apply
      system area autonomousAreas.place true == none &&
    classificationAt
      (existence :: classificationRecord ⟨"fixture.other-membership"⟩ ⟨"fixture.other-system"⟩
        area divisionOutline.kindAutonomousRegion period (.recorded source) true ::
        autonomousAreas.hierarchy Bool clock .enacted1982)
      apply ⟨"fixture.other-system"⟩ area autonomousAreas.place true == none &&
    query .enacted1982 cityDivision.divide true == none &&
    query .enacted1982 ⟨"fixture.concrete-county"⟩ true == none &&
    source.provision.article == 30 && source.provision.paragraph == "3"

open CnLaw.Objects CnLaw.Objects.RelationClaims in
#guard
  let clock : CnLaw.TemporalValidity.EditionClock Bool := ⟨fun after => if after then 19821204 else 19821203⟩
  let accepts := fun (reading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText) (_ : Bool) =>
    reading.source.provision.article == 30 && reading.source.provision.paragraph == "1" &&
      reading.source.provision.edition == "1982-12-04"
  (divisionOutline.establishesSystem Bool clock .enacted1982).any fun declaration =>
    let system := divisionOutline.system
    let metaSystem : ObjectId := ⟨"fixture.classification-of-systems"⟩
    let admin : ObjectId := ⟨"fixture.administrative-classification"⟩
    let metaMembership := classificationRecord ⟨"fixture.system-membership"⟩ metaSystem system admin
      ⟨fun _ => true⟩ (.recorded divisionOutline.model.reading.source) true
    existenceAt [declaration] accepts system true == some true &&
      existenceAt [declaration] accepts system false == none &&
      classificationAt [declaration] accepts metaSystem system admin true == none &&
      classificationAt [declaration, metaMembership] accepts metaSystem system admin true == some true &&
      ((divisionOutline.establishesSystem Bool clock .amended2018).any fun other =>
        (existenceAt [other] accepts system true).isSome) == false

section AdministrativeDivisionExamples
open CnLaw.Organization CnLaw.Semantics.Constitution.LocalOrgans

example (larger : FactStatus) : directSubdivision .city .county larger = larger := by
  cases larger <;> decide

/-- 同为市，若未证实为较大的市，则本条的区县划分判断待定。 -/
example : directSubdivision .city .municipalDistrict .undetermined = .undetermined := by decide
example : directSubdivision .city .municipalDistrict .established = .established := by decide
example : directSubdivision .autonomousPrefecture .autonomousPrefecture .established = .negated := by decide
example : ethnicAutonomousAreas.contains .ethnicTownship = false := by decide

end AdministrativeDivisionExamples

CNLAW-END-TESTS -/
