import CnLaw.Semantics.Constitution.Shared.AdministrativeDivisionTypes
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
“较大的市”的身份另需适用法律和外部证据；同一个“市”字不能自动推出层级。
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
                model_word state : ObjectId := stateNature.subject.id =>
                  { explanation := "复用第一条的国家身份；划分是对该国行政区域的类型关系。",
                    value := .term state }
          | PART "的",
            { explanation := "行政区域的所属国家。", value := .term divisionOutline.state }
        -- AI 层级原文：名词短语｜行政区域
        | NOUN
          | ADJ "行政" =>
              model_word administrative : ObjectId := ⟨"cn.constitution.art30.administrativeCharacter"⟩ =>
                { explanation := "区域的行政用途，不是任意地理区域。", value := .term administrative }
          | NOUN "区域" =>
              model_word territories : ObjectId := ⟨"cn.constitution.art30.administrativeTerritories"⟩ =>
                { explanation := "本款划分的客体，不证明现实隶属。", value := .term territories }
      -- AI 层级原文：动词短语｜划分如下
      | VERB
        | VERB "划分" =>
            model_word categorization : ObjectId := ⟨"cn.constitution.art30.statutoryDivision"⟩ =>
              { explanation := "引出下列明文分类，不执行某个具体变更。", value := .term categorization }
        | ADV "如下" =>
            model_word root_field heading : NKind := .definition =>
              { explanation := "引出本款三个印刷编号，不是另一个区划类别。", value := .term heading }
        , { formalization := fun node =>
              model_phrase targetTerritories : (ObjectId × ObjectId × ObjectId × ObjectId) :=
                (divisionOutline.categorization, divisionOutline.state, divisionOutline.territories,
                  divisionOutline.administrative) => node }
      | PUNCT "："
    -- AI 层级原文：从句｜（一）全国分为省、自治区、直辖市；
    | S
      | PUNCT "（"
      | NUM "一" =>
          model_word firstPart : Nat := 1 =>
            { explanation := "印刷的条内序号。", value := .term firstPart }
      | PUNCT "）"
      | NOUN "全国" =>
          model_word wholeCountry : ObjectId := stateNature.subject.id =>
            { explanation := "全国在本项承接第一行中华人民共和国。", value := .term wholeCountry }
      -- AI 层级原文：动词短语｜分为省、自治区、直辖市
      | VERB
        | VERB "分为" =>
            model_word nationalDivision : ObjectId := ⟨"cn.constitution.art30.nationalDivision"⟩ =>
              { explanation := "明列全国直接划分的行政区类型。", value := .term nationalDivision }
        -- AI 层级原文：名词短语｜省、自治区、直辖市
        | NOUN collect_selected nationalUnits
          | NOUN "省" =>
              model_word kindProvince : LocalOrgans.Unit := .province =>
                { explanation := "原文所在层级的行政区划类别，不是具体地域隶属证明。", value := .term kindProvince }
          | PUNCT "、"
          | NOUN "自治区" .conj export_term autonomousRegionTerm =>
              model_word kindAutonomousRegion : LocalOrgans.Unit := .autonomousRegion =>
                { explanation := "原文所在层级的行政区划类别，不是具体地域隶属证明。", value := .term kindAutonomousRegion }
          | PUNCT "、"
          | NOUN "直辖市" .conj export_term municipalityTerm =>
              model_word kindMunicipality : LocalOrgans.Unit := .municipality =>
                { explanation := "原文所在层级的行政区划类别，不是具体地域隶属证明。", value := .term kindMunicipality }
          , { description := "这里登记全国直接划分的普通行政区划类型；特别行政区由第31条另行规定。",
              formalization := fun node =>
                model_phrase nationalPartition :
                  (Nat × ObjectId × ObjectId × List LocalOrgans.Unit) :=
                  (divisionOutline.firstPart, divisionOutline.wholeCountry, divisionOutline.nationalDivision, divisionOutline.nationalUnits) =>
                node }
      | PUNCT "；"
    -- AI 层级原文：从句｜（二）省、自治区分为自治州、县、自治县、市；
    | S
      | PUNCT "（"
      | NUM "二" =>
          model_word secondPart : Nat := 2 =>
            { explanation := "印刷的条内序号。", value := .term secondPart }
      | PUNCT "）"
      -- AI 层级原文：名词短语｜省、自治区
      | NOUN collect_selected provincialParents
        | NOUN "省" =>
            model_word kindProvince1 : LocalOrgans.Unit := divisionOutline.kindProvince =>
              { explanation := "原文所在层级的行政区划类别，不是具体地域隶属证明。", value := .term kindProvince1 }
        | PUNCT "、"
        | NOUN "自治区" .conj =>
            model_word kindAutonomousRegion1 : LocalOrgans.Unit := divisionOutline.kindAutonomousRegion =>
              { explanation := "原文所在层级的行政区划类别，不是具体地域隶属证明。", value := .term kindAutonomousRegion1 }
      -- AI 层级原文：动词短语｜分为自治州、县、自治县、市
      | VERB
        | VERB "分为" =>
            model_word provinceDivision : ObjectId := ⟨"cn.constitution.art30.provinceDivision"⟩ =>
              { explanation := "明列省、自治区的行政区类型关系。", value := .term provinceDivision }
        -- AI 层级原文：名词短语｜自治州、县、自治县、市
        | NOUN collect_selected provincialUnits
          | NOUN "自治州" export_term autonomousPrefectureTerm =>
              model_word kindAutonomousPrefecture : LocalOrgans.Unit := .autonomousPrefecture =>
                { explanation := "原文所在层级的行政区划类别，不是具体地域隶属证明。", value := .term kindAutonomousPrefecture }
          | PUNCT "、"
          | NOUN "县" .conj =>
              model_word kindCounty : LocalOrgans.Unit := .county =>
                { explanation := "原文所在层级的行政区划类别，不是具体地域隶属证明。", value := .term kindCounty }
          | PUNCT "、"
          | NOUN "自治县" .conj export_term autonomousCountyTerm =>
              model_word kindAutonomousCounty : LocalOrgans.Unit := .autonomousCounty =>
                { explanation := "原文所在层级的行政区划类别，不是具体地域隶属证明。", value := .term kindAutonomousCounty }
          | PUNCT "、"
          | NOUN "市" .conj =>
              model_word kindCity : LocalOrgans.Unit := .city =>
                { explanation := "原文所在层级的行政区划类别，不是具体地域隶属证明。", value := .term kindCity }
          , { description := "省和自治区分别可以划分为这四种类别，不证明某个具体市的上下级关系。",
              formalization := fun node =>
                model_phrase provincialPartition :
                  (Nat × ObjectId × List LocalOrgans.Unit × List LocalOrgans.Unit) :=
                  (divisionOutline.secondPart, divisionOutline.provinceDivision, divisionOutline.provincialParents, divisionOutline.provincialUnits) => node }
      | PUNCT "；"
    -- AI 层级原文：从句｜（三）县、自治县分为乡、民族乡、镇。
    | S
      | PUNCT "（"
      | NUM "三" =>
          model_word thirdPart : Nat := 3 =>
            { explanation := "印刷的条内序号。", value := .term thirdPart }
      | PUNCT "）"
      -- AI 层级原文：名词短语｜县、自治县
      | NOUN collect_selected countyParents
        | NOUN "县" =>
            model_word kindCounty1 : LocalOrgans.Unit := divisionOutline.kindCounty =>
              { explanation := "原文所在层级的行政区划类别，不是具体地域隶属证明。", value := .term kindCounty1 }
        | PUNCT "、"
        | NOUN "自治县" .conj =>
            model_word kindAutonomousCounty1 : LocalOrgans.Unit := divisionOutline.kindAutonomousCounty =>
              { explanation := "原文所在层级的行政区划类别，不是具体地域隶属证明。", value := .term kindAutonomousCounty1 }
      -- AI 层级原文：动词短语｜分为乡、民族乡、镇
      | VERB
        | VERB "分为" =>
            model_word countyDivision : ObjectId := ⟨"cn.constitution.art30.countyDivision"⟩ =>
              { explanation := "明列县和自治县的划分关系。", value := .term countyDivision }
        -- AI 层级原文：名词短语｜乡、民族乡、镇
        | NOUN collect_selected countyUnits
          | NOUN "乡" =>
              model_word kindTownship : LocalOrgans.Unit := .township =>
                { explanation := "原文所在层级的行政区划类别，不是具体地域隶属证明。", value := .term kindTownship }
          | PUNCT "、"
          | NOUN "民族乡" .conj export_term ethnicTownshipTerm =>
              model_word kindEthnicTownship : LocalOrgans.Unit := .ethnicTownship =>
                { explanation := "原文所在层级的行政区划类别，不是具体地域隶属证明。", value := .term kindEthnicTownship }
          | PUNCT "、"
          | NOUN "镇" .conj =>
              model_word kindTown : LocalOrgans.Unit := .town =>
                { explanation := "原文所在层级的行政区划类别，不是具体地域隶属证明。", value := .term kindTown }
          , { formalization := fun node =>
                model_phrase countyPartition : (Nat × ObjectId × List LocalOrgans.Unit × List LocalOrgans.Unit) :=
                  (divisionOutline.thirdPart, divisionOutline.countyDivision, divisionOutline.countyParents, divisionOutline.countyUnits) => node }
      | PUNCT "。"

  -- AI 层级原文：句子｜直辖市和较大的市分为区、县。
  | S cityDivision source 30 "2"
    -- AI 层级原文：名词短语｜直辖市和较大的市
    | NOUN
      | NOUN "直辖市" =>
          model_word municipalityKind : LocalOrgans.Unit := divisionOutline.kindMunicipality =>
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
              model_word root_field qualifiedCity : ObjectId := ⟨"cn.constitution.art30.legallyLargerCity"⟩ =>
                { explanation := "法律上的较大的市须有依据，不由人口或一律由市名判定。"
                  value := .term qualifiedCity }
          | PART "的",
            { explanation := "只修饰第二类市。", value := .term cityDivision.cityKind }
        | NOUN "市" =>
            model_word cityKind : LocalOrgans.Unit := divisionOutline.kindCity =>
              { explanation := "须有「较大的市」的法定资格，不由同名推定。", value := .term cityKind }
      , { description := "「较大的」只限定后项「市」，其法律资格不能由市名或人口阈值自行确定。",
          formalization := fun node =>
            model_phrase root_field parents : List LocalOrgans.Unit := [cityDivision.municipalityKind, cityDivision.cityKind] => node }
    -- AI 层级原文：动词短语｜分为区、县
    | VERB
      | VERB "分为" =>
          model_word divide : ObjectId := ⟨"cn.constitution.art30.citySubdivision"⟩ =>
            { explanation := "表达类型关系而非批准真实地区划分。", value := .term divide }
      -- AI 层级原文：名词短语｜区、县
      | NOUN collect_selected units
        | NOUN "区" =>
            model_word district : LocalOrgans.Unit := .municipalDistrict =>
              { explanation := "按本款语境解释为市辖区。", value := .term district }
        | PUNCT "、"
        | NOUN "县" .conj =>
            model_word countyKind : LocalOrgans.Unit := divisionOutline.kindCounty =>
              { explanation := "是本款明列的另一单位类型。", value := .term countyKind }
        , { description := "此句的「区」按市辖区理解，参照第95条；不把其他上下文的「区」一概认作市辖区。",
            formalization := fun node =>
              model_phrase municipalRule : (ObjectId × List LocalOrgans.Unit) := (cityDivision.divide, cityDivision.units) =>
              model_phrase jurisdictionFor :
                (ObjectId → LocalOrgans.Unit → ObjectId → LocalOrgans.Unit → (ObjectId → ObjectId → FactStatus) →
                  (ObjectId → LocalOrgans.Unit → ObjectId → ObjectId → LocalOrgans.Unit → FactStatus) → FactStatus) :=
                (fun parent kind child category qualification belongs =>
                  if !cityDivision.parents.contains kind || !cityDivision.units.contains category then .undetermined
                  else
                    let eligible := if kind == cityDivision.cityKind then
                      qualification parent cityDivision.qualifiedCity else .established
                    eligible.and (belongs parent kind cityDivision.divide child category)) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜自治州分为县、自治县、市。
  | S prefectureDivision source 30 "2"
    | NOUN "自治州" =>
        model_word prefectureKind : LocalOrgans.Unit := divisionOutline.kindAutonomousPrefecture =>
          { explanation := "本句设定的唯一上位类别。", value := .term prefectureKind }
    -- AI 层级原文：动词短语｜分为县、自治县、市
    | VERB
      | VERB "分为" =>
          model_word divide : ObjectId := ⟨"cn.constitution.art30.prefectureSubdivision"⟩ =>
            { explanation := "按本项明文建立类型层级。", value := .term divide }
      -- AI 层级原文：名词短语｜县、自治县、市
      | NOUN collect_selected units
        | NOUN "县" =>
            model_word countyKind : LocalOrgans.Unit := divisionOutline.kindCounty =>
              { explanation := "自治州可划分的类型之一。", value := .term countyKind }
        | PUNCT "、"
        | NOUN "自治县" .conj =>
            model_word autonomousCountyKind : LocalOrgans.Unit := divisionOutline.kindAutonomousCounty =>
              { explanation := "与县分开的自治类别。", value := .term autonomousCountyKind }
        | PUNCT "、"
        | NOUN "市" .conj =>
            model_word cityKind : LocalOrgans.Unit := divisionOutline.kindCity =>
              { explanation := "另列市，不说明某个具体城市已隶属某州。", value := .term cityKind }
        , { formalization := fun node =>
              model_phrase prefectureRule : (ObjectId × LocalOrgans.Unit × List LocalOrgans.Unit) :=
                (prefectureDivision.divide, prefectureDivision.prefectureKind, prefectureDivision.units) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜自治区、自治州、自治县都是民族自治地方。
  | S autonomousAreas source 30 "3"
    -- AI 层级原文：名词短语｜自治区、自治州、自治县
    | NOUN collect_selected units
      | NOUN "自治区" =>
          model_word regionKind : LocalOrgans.Unit := divisionOutline.kindAutonomousRegion =>
            { explanation := "本段民族自治地方之一。", value := .term regionKind }
      | PUNCT "、"
      | NOUN "自治州" .conj =>
          model_word prefectureKind : LocalOrgans.Unit := divisionOutline.kindAutonomousPrefecture =>
            { explanation := "本段单列自治州。", value := .term prefectureKind }
      | PUNCT "、"
      | NOUN "自治县" .conj =>
          model_word countyKind : LocalOrgans.Unit := divisionOutline.kindAutonomousCounty =>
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
            model_word ethnic : ObjectId := ⟨"cn.constitution.art30.ethnicCharacter"⟩ =>
              { explanation := "限定地方自治的法定类别，与民族乡不能画等号。", value := .term ethnic }
        | ADJ "自治" =>
            model_word autonomy : ObjectId := ⟨"cn.constitution.art30.ethnicAutonomy"⟩ =>
              { explanation := "本款表达自治地方分类，不规定某项具体自治权。", value := .term autonomy }
        | NOUN "地方" =>
            model_word place : ObjectId := ⟨"cn.constitution.art30.ethnicAutonomousLocality"⟩ =>
              { explanation := "地方类别，不直接枚举个案或决定机关权力。", value := .term place }
        , { formalization := fun node =>
              model_phrase placeKind : (PropertyAttribution ObjectId (ObjectId × ObjectId)) :=
                ⟨autonomousAreas.place, (autonomousAreas.ethnic, autonomousAreas.autonomy)⟩ =>
              model_phrase classificationFor : (LocalOrgans.Unit → Option (PropertyAttribution ObjectId (ObjectId × ObjectId))) :=
                (fun kind => if autonomousAreas.units.contains kind then some placeKind else none) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.GeneralPrinciple

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.GeneralPrinciples.AdministrativeDivisions

open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLaw CnLaw.Organization CnLaw.Syntax CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.LocalOrgans

private def sentences := article30.reviewProjection.sentences
#guard sentences.length == 24
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "1")).length == 6
#guard (sentences.filter (·.source.provision.paragraph == "1.1")).length == 0
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 12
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
#guard cityDivision.municipalRule.2 == [.municipalDistrict, .county]
#guard prefectureDivision.prefectureRule.2.1 == .autonomousPrefecture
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
#guard nationalPartition.2.2.2 == [.province, .autonomousRegion, .municipality] &&
  provincialPartition.2.2 == ([.province, .autonomousRegion], [.autonomousPrefecture, .county, .autonomousCounty, .city]) &&
  countyPartition.2.2 == ([.county, .autonomousCounty], [.township, .ethnicTownship, .town]) &&
  provincialPartition.2.1 != countyPartition.2.1 &&
  prefectureDivision.prefectureRule.2.2 == [.county, .autonomousCounty, .city] &&
  cityDivision.parents == [.municipality, .city] &&
  ethnicAutonomousAreas == [.autonomousRegion, .autonomousPrefecture, .autonomousCounty]

#guard firstParagraphEdges.eraseDups.length == 17 && firstParagraphEdges.all fun (parent, child) =>
  match parent with
  | none => firstLevelUnits.contains child
  | some above => directSubdivision above child .undetermined == .established

#guard [Unit.autonomousRegion, .autonomousPrefecture, .autonomousCounty].all fun kind =>
  (autonomousAreas.classificationFor kind).any fun relation =>
    relation.subject == autonomousAreas.place &&
      relation.property == (autonomousAreas.ethnic, autonomousAreas.autonomy)
#guard [Unit.ethnicTownship, .specialAdministrativeRegion, .municipality, .county].all fun kind =>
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
        if who == city && level == .city && op == divide && what == county && unit == .county then .established
        else if who == other && level == .municipality && op == divide && what == county && unit == .county then .established
        else .undetermined)
  query city .city county .county .established == .established &&
    query city .city county .county .negated == .negated &&
    query city .city county .county .undetermined == .undetermined &&
    query other .city county .county .established == .undetermined &&
    query city .city other .county .established == .undetermined &&
    query city .city county .autonomousCounty .established == .undetermined &&
    query other .municipality county .county .negated == .established &&
    query city .municipality county .county .established == .undetermined &&
    query city .city county .municipalDistrict .established == .undetermined &&
    query city .autonomousPrefecture county .county .established == .undetermined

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
