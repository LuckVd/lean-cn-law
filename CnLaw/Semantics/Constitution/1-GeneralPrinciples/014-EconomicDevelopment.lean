import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«006-EconomicSystem»

/-!
# 宪法总纲：发展生产力、民生与社会保障

「通过」统领发展生产力的措施；改善民生须区分发展生产的基础与其他政策安排。
2004 年单独新增社会保障第四款，不把制度层面的职责当作已成立的个案待遇。
-/
namespace CnLaw.Semantics.Constitution.EconomicDevelopment

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature popularSovereignty)
open CnLaw.Semantics.Constitution.EconomicSystem (publicOwnershipFoundation)

formalized_article article14
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜国家通过提高劳动者的积极性和技术水平，推广先进的科学技术，完善经济管理体制和企业经营管理制度，实行各种形式的社会主义责任制，改进劳动组织，以不断提高劳动生产率和经济效益，发展社会生产力。
  | S developProductivity source 14 "1"
    -- AI 层级原文：名词短语｜国家
    | NOUN
      | NOUN "国家" =>
          model root_field state : ObjectId := stateNature.subject.id =>
            { explanation := "措施、目标及发展生产力的共同主体。", value := .term state }
      , { description := "默认读法的主语。"
          syntaxRef := some `productivityMainSubject }
    -- AI 层级原文：介词短语·修饰｜通过提高劳动者的积极性和技术水平，推广先进的科学技术，完善经济管理体制和企业经营管理制度，实行各种形式的社会主义责任制，改进劳动组织
    | ADP .adjunction
      | ADP "通过" =>
          model throughMeasures :
            (FactStatus → FactStatus → FactStatus → FactStatus) :=
            (fun scope evidence details => scope.and (evidence.and details)) =>
            { explanation := "把实际措施和该措施的限定证据一起纳入；不能用政策目标代替措施。",
              value := .term throughMeasures }
      -- AI 层级原文：动词短语｜提高劳动者的积极性和技术水平，推广先进的科学技术，完善经济管理体制和企业经营管理制度，实行各种形式的社会主义责任制，改进劳动组织
      | VERB
        -- AI 层级原文：动词短语｜提高劳动者的积极性和技术水平
        | VERB
          | VERB "提高" =>
              model developWorkers : ObjectId := ⟨"cn.constitution.art14.developWorkers"⟩ =>
                { explanation := "措施作用于劳动者积极性和技术水平两方面。", value := .term developWorkers }
          -- AI 层级原文：名词短语｜劳动者的积极性和技术水平
          | NOUN
            -- AI 层级原文：名词短语·修饰｜劳动者的
            | NOUN .adjunction
              | NOUN "劳动者" =>
                  model workers : ObjectId := ⟨"cn.constitution.art14.productivityWorkers"⟩ =>
                    { explanation := "同时限定积极性和技术水平，以劳动者为归属者。", value := .term workers }
              | PART "的" =>
                  model workerFacet : (ObjectId → List ObjectId → List ObjectId) :=
                    List.cons =>
                      { explanation := "劳动者同时限定积极性与技术水平。", value := .term workerFacet }
            -- AI 层级原文：名词短语｜积极性和技术水平
            | NOUN
              | NOUN "积极性" =>
                  model workerInitiative : ObjectId := ⟨"cn.constitution.art14.workerInitiative"⟩ =>
                    { explanation := "劳动者的积极性，不等于第三条地方积极性。", value := .term workerInitiative }
              | CCONJ "和" =>
                  model jointTargets : (ObjectId → ObjectId → ObjectId → List (ObjectId × ObjectId)) :=
                    (fun verb a b => [(verb, a), (verb, b)]) =>
                      { explanation := "提高支配两个独立对象。", value := .term jointTargets }
              -- AI 层级原文：名词短语｜技术水平
              | NOUN .conj
                | NOUN "技术" =>
                    model skillDomain : ObjectId := ⟨"cn.constitution.art14.workerSkills"⟩ =>
                      { explanation := "技术方面是本项水平的对象，而非任意水平。", value := .term skillDomain }
                | NOUN "水平" =>
                    model skills : ObjectId := ⟨"cn.constitution.art14.skills"⟩ =>
                      { explanation := "同由提高所支配的劳动者技术水平。", value := .term skills }
        | PUNCT "，"
        -- AI 层级原文：动词短语｜推广先进的科学技术
        | VERB .conj
          | VERB "推广" =>
              model diffuseScience : ObjectId := ⟨"cn.constitution.art14.diffuseScience"⟩ =>
                { explanation := "推广先进科学技术是一项措施。", value := .term diffuseScience }
          -- AI 层级原文：名词短语｜先进的科学技术
          | NOUN
            -- AI 层级原文：形容词短语·修饰｜先进的
            | ADJ .adjunction
              | ADJ "先进" =>
                  model advanced : ObjectId := ⟨"cn.constitution.art14.advancedCharacter"⟩ =>
                    { explanation := "限制推广对象，不能用任意科学技术代替。", value := .term advanced }
              | PART "的" =>
                  model advancedDomain : (ObjectId → ObjectId → List ObjectId) :=
                    (fun quality domain => [quality, domain]) =>
                      { explanation := "先进修饰科学技术整体。", value := .term advancedDomain }
            | NOUN "科学" =>
                model science : ObjectId := ⟨"cn.constitution.art14.scienceAndTechnologyDomain"⟩ =>
                  { explanation := "与技术共同形成被先进所限定的推广对象。", value := .term science }
            | NOUN "技术" =>
                model advancedScience : ObjectId := ⟨"cn.constitution.art14.advancedScience"⟩ =>
                  { explanation := "推广的客体是整个经「先进」限定的科学技术。", value := .term advancedScience }
        | PUNCT "，"
        -- AI 层级原文：动词短语｜完善经济管理体制和企业经营管理制度
        | VERB .conj
          | VERB "完善" =>
              model improveManagement : ObjectId := ⟨"cn.constitution.art14.improveManagement"⟩ =>
                { explanation := "同时面向经济管理体制与企业经营管理制度。", value := .term improveManagement }
          -- AI 层级原文：名词短语｜经济管理体制和企业经营管理制度
          | NOUN
            -- AI 层级原文：名词短语｜经济管理体制
            | NOUN
              | NOUN "经济" =>
                  model managementEconomicDomain : ObjectId := publicOwnershipFoundation.economicDomain =>
                    { explanation := "限定第一种管理体制属于经济管理。", value := .term managementEconomicDomain }
              | NOUN "管理" =>
                  model economicManagementAction : ObjectId := ⟨"cn.constitution.art14.economicManagementAction"⟩ =>
                    { explanation := "管理是第一种体制的内容，不等同于经营活动。", value := .term economicManagementAction }
              | NOUN "体制" =>
                  model economicManagement : ObjectId := ⟨"cn.constitution.art14.economicManagement"⟩ =>
                    { explanation := "完善的第一个制度对象。", value := .term economicManagement }
            | CCONJ "和",
                { explanation := "完善统领两个对象，分别核证。", value := .term developProductivity.jointTargets }
            -- AI 层级原文：名词短语｜企业经营管理制度
            | NOUN .conj
              | NOUN "企业" =>
                  model enterprise : ObjectId := ⟨"cn.constitution.art14.enterprise"⟩ =>
                    { explanation := "统领经营与管理的机构类别，不是具体公司。", value := .term enterprise }
              | VERB "经营" =>
                  model enterpriseOperations : ObjectId := ⟨"cn.constitution.art14.enterpriseOperations"⟩ =>
                    { explanation := "限制第二种制度的经营方面。", value := .term enterpriseOperations }
              | NOUN "管理" =>
                  model enterpriseAdministration : ObjectId := ⟨"cn.constitution.art14.enterpriseAdministration"⟩ =>
                    { explanation := "第二种制度中企业经营管理，与经济管理体制分别处理。", value := .term enterpriseAdministration }
              | NOUN "制度" =>
                  model enterpriseManagement : ObjectId := ⟨"cn.constitution.art14.enterpriseManagement"⟩ =>
                    { explanation := "完善的另一对象，不能由经济管理体制直接替代。", value := .term enterpriseManagement }
        | PUNCT "，"
        -- AI 层级原文：动词短语｜实行各种形式的社会主义责任制
        | VERB .conj
          | VERB "实行" =>
              model useAccountability : ObjectId := ⟨"cn.constitution.art14.useAccountability"⟩ =>
                { explanation := "实行各种形式的社会主义责任制，不列封闭形式清单。",
                  value := .term useAccountability }
          -- AI 层级原文：名词短语｜各种形式的社会主义责任制
          | NOUN
            -- AI 层级原文：名词短语·修饰｜各种形式的
            | NOUN .adjunction
              | DET "各种" =>
                  model variedForms : ObjectId :=
                    ⟨"cn.constitution.art14.diversityOfForms"⟩ =>
                      { explanation := "各种限定责任制的形式，不指定种类或数量。", value := .term variedForms }
              | NOUN "形式" =>
                  model responsibilityForm : ObjectId := ⟨"cn.constitution.art14.responsibilityForm"⟩ =>
                    { explanation := "形式不封闭枚举，但不能与另一制度的形式混用。", value := .term responsibilityForm }
              | PART "的" =>
                  model formScope : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) :=
                    PropertyAttribution.mk =>
                      { explanation := "形式的多样性只修饰社会主义责任制。", value := .term formScope }
            -- AI 层级原文：名词短语｜社会主义责任制
            | NOUN
              | NOUN "社会主义" =>
                  model responsibilitySocialism : ObjectId := stateNature.ideology =>
                    { explanation := "修饰责任制，不认定任意责任制均符合本项。", value := .term responsibilitySocialism }
              | NOUN "责任制" =>
                  model socialistResponsibility : ObjectId := ⟨"cn.constitution.art14.socialistResponsibility"⟩ =>
                    { explanation := "实行的对象；「各种形式」不构成封闭清单。", value := .term socialistResponsibility }
        | PUNCT "，"
        -- AI 层级原文：动词短语｜改进劳动组织
        | VERB .conj
          | VERB "改进" =>
              model improveWork : ObjectId := ⟨"cn.constitution.art14.improveWork"⟩ =>
                { explanation := "作用于劳动组织安排，不把这里的「组织」认作具体法人。",
                  value := .term improveWork }
          -- AI 层级原文：名词短语｜劳动组织
          | NOUN
            | NOUN "劳动" =>
                model workOrganized : ObjectId := ⟨"cn.constitution.art14.workOrganized"⟩ =>
                  { explanation := "被组织的是劳动，不把组织读成一个法律主体。", value := .term workOrganized }
            | NOUN "组织" =>
                model laborOrganization : ObjectId := ⟨"cn.constitution.art14.laborOrganization"⟩ =>
                  { explanation := "这里指劳动的组织安排，不代表一个具体法人。", value := .term laborOrganization }
      , { description := "五个谓语并列，全部受「通过」统领；不是五个相互排斥的行为选项。"
          formalization := fun node =>
            model root_field actionTargets : (List (ObjectId × ObjectId)) :=
              (developProductivity.jointTargets developProductivity.developWorkers
                 developProductivity.workerInitiative developProductivity.skills ++
               [(developProductivity.diffuseScience, developProductivity.advancedScience)] ++
               developProductivity.jointTargets developProductivity.improveManagement
                 developProductivity.economicManagement developProductivity.enterpriseManagement ++
               [(developProductivity.useAccountability, developProductivity.socialistResponsibility),
                (developProductivity.improveWork, developProductivity.laborOrganization)]) =>
            model responsibilityForms : (PropertyAttribution ObjectId ObjectId) :=
              (developProductivity.formScope developProductivity.responsibilityForm developProductivity.variedForms) =>
            model measureFacets :
              (ObjectId → ObjectId → List ObjectId) :=
              (fun act target =>
                if act == developProductivity.developWorkers then
                  if target == developProductivity.workerInitiative then developProductivity.workerFacet developProductivity.workers []
                  else if target == developProductivity.skills then
                    developProductivity.workerFacet developProductivity.workers [developProductivity.skillDomain] else []
                else if act == developProductivity.diffuseScience && target == developProductivity.advancedScience then
                  developProductivity.advancedDomain developProductivity.advanced developProductivity.science
                else if act == developProductivity.improveManagement then
                  if target == developProductivity.economicManagement then
                    [developProductivity.managementEconomicDomain, developProductivity.economicManagementAction]
                  else if target == developProductivity.enterpriseManagement then
                    [developProductivity.enterprise, developProductivity.enterpriseOperations,
                     developProductivity.enterpriseAdministration] else []
                else if act == developProductivity.useAccountability && target == developProductivity.socialistResponsibility then
                  [(responsibilityForms).subject, developProductivity.responsibilitySocialism]
                else if act == developProductivity.improveWork && target == developProductivity.laborOrganization then
                  [developProductivity.workOrganized]
                else []) =>
            model assessMeasures :
              (FactStatus → ObjectId → (ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → FactStatus) → List (ObjectId × ObjectId × FactStatus)) :=
              (fun inScope actor evidence facet =>
                let active := if actor == developProductivity.state then inScope else .negated
                actionTargets.map fun (verb, target) =>
                  let details := (measureFacets verb target).foldl
                    (fun status key => status.and (facet verb target key)) .established
                  (verb, target, developProductivity.throughMeasures active (evidence verb target) details)) => node }
    | PUNCT "，"
    -- AI 层级原文：介词短语·修饰｜以不断提高劳动生产率和经济效益
    | ADP .adjunction
      | ADP "以" =>
          model forPurpose :
            (List ObjectId → Option ObjectId → (List ObjectId × Option ObjectId)) :=
            (fun aims main => (aims, main)) =>
            { explanation := "保留「以」引出的目的与主谓语的区别；只有显式竞争读法才可把末项纳入目的。",
              value := .term forPurpose }
      -- AI 层级原文：动词短语｜不断提高劳动生产率和经济效益
      | VERB
        | ADV "不断" =>
            model continuously : ObjectId :=
              ⟨"cn.constitution.art14.continuously"⟩ =>
                { explanation := "不断限定提高两个指标，不另设时间阈值。", value := .term continuously }
        | VERB "提高" =>
            model increaseResults : ObjectId := ⟨"cn.constitution.art14.increaseProductivityResults"⟩ =>
              { explanation := "用于目的从句，支配生产率和经济效益，不是第一项手段中的提高。", value := .term increaseResults }
        -- AI 层级原文：名词短语｜劳动生产率和经济效益
        | NOUN
          -- AI 层级原文：名词短语｜劳动生产率
          | NOUN export_term laborProductivityTerm
            | NOUN "劳动" =>
                model workProductivity : ObjectId := developProductivity.workOrganized =>
                  { explanation := "限定生产率具体量度劳动。", value := .term workProductivity }
            | NOUN "生产率" =>
                model root_field productivity : ObjectId := ⟨"cn.constitution.art14.productivity"⟩ =>
                  { explanation := "目的之一，劳动生产率与后项经济效益不等同。", value := .term productivity }
          | CCONJ "和" =>
              model jointAims : (ObjectId → ObjectId → List ObjectId) :=
                (fun a b => [a, b]) =>
                  { explanation := "提高同时指向两个指标。", value := .term jointAims }
          -- AI 层级原文：名词短语｜经济效益
          | NOUN .conj export_term economicBenefitTerm
            | NOUN "经济" =>
                model benefitEconomicDomain : ObjectId := publicOwnershipFoundation.economicDomain =>
                  { explanation := "限定效益的领域，不推定其他效益。", value := .term benefitEconomicDomain }
            | NOUN "效益" =>
                model root_field economicBenefit : ObjectId := ⟨"cn.constitution.art14.economicBenefit"⟩ =>
                  { explanation := "目的之二；并列不代表一个指标同时证明两个目标。",
                    value := .term economicBenefit }
      , { description := "「以」引出前述措施的目的；默认不覆盖最后一个谓语。"
          syntaxRef := some `productivityPurposes
          formalization := fun node =>
            model purposeFacets : (List (ObjectId × ObjectId × ObjectId)) :=
              [(developProductivity.increaseResults, developProductivity.productivity, developProductivity.workProductivity),
               (developProductivity.increaseResults, developProductivity.economicBenefit,
                developProductivity.benefitEconomicDomain)] => node }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜发展社会生产力
    | VERB
      | VERB "发展" =>
          model developMain : ObjectId := ⟨"cn.constitution.art14.developProductiveForces"⟩ =>
            { explanation := "默认主谓语；不同于目的从句中的提高。", value := .term developMain }
      -- AI 层级原文：名词短语｜社会生产力
      | NOUN export_term productiveForcesTerm
        | NOUN "社会" =>
            model socialScope : ObjectId := ⟨"cn.constitution.art14.socialProductionScope"⟩ =>
              { explanation := "限定生产力的层面，不把个人产量直接当成社会生产力。", value := .term socialScope }
        | NOUN "生产力" =>
            model productiveForces : ObjectId := ⟨"cn.constitution.art14.productiveForces"⟩ =>
              { explanation := "主干所指的发展目标；与用来评价措施的生产率和效益分别记录。",
                value := .term productiveForces }
      , { description := "默认是「国家通过……发展社会生产力」的主谓语；不证明目标已经实现。"
          syntaxCandidates := [{
            key := some `sharedProductivityPurpose
            fromTargets := [`productivityMainSubject]
            target := `productivityPurposes
            reason := "末项也可与「不断提高……」并列而共用「以」；默认保留「国家通过……发展社会生产力」这一完整主干。" }]
          formalization := fun node =>
            model root_field modality : NKind := .purpose =>
            model root_field aims : (List ObjectId) :=
              (developProductivity.jointAims developProductivity.productivity developProductivity.economicBenefit) =>
            model continuingAims : (PropertyAttribution ObjectId (List ObjectId)) :=
              ⟨developProductivity.continuously, aims⟩ =>
            model root_field purposeAndMain : (List ObjectId × Option ObjectId) :=
              (developProductivity.forPurpose developProductivity.aims
                (some developProductivity.productiveForces)) =>
            model root_field sharedPurpose :
              (SyntaxModelAlternative developProductivity.purposeAndMain
                (fun (reading : List ObjectId × Option ObjectId) (_ : Unit) => reading)) :=
              { key := `sharedProductivityPurpose
                model := developProductivity.forPurpose (developProductivity.aims ++ [developProductivity.productiveForces]) none
                evidence := .different () (by decide) } =>
            model purposeForTree :
              (ClauseTree CnLaw.LegalModel.ReviewTypeBinding → Option Lean.Name →
                Except SyntaxSelectionError (List ObjectId × Option ObjectId)) :=
              (fun tree choice => do
                let alternate := developProductivity.sharedPurpose
                if choice == some alternate.key &&
                    !tree.matchesSyntaxAttachment alternate.key [] ["国家"] "以不断提高劳动生产率和经济效益" then
                  throw .invalidCandidateTree
                tree.selectSyntaxModel choice developProductivity.purposeAndMain [alternate]) =>
            model mainPredicate : (ObjectId × ObjectId × ObjectId) :=
              (developProductivity.developMain, developProductivity.productiveForces, developProductivity.socialScope) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家厉行节约，反对浪费。
  | S economize source 14 "2"
    | NOUN "国家" =>
        model state : ObjectId := stateNature.subject.id =>
          { explanation := "政策主体，不是个案处罚机关。", value := .term state }
    -- AI 层级原文：动词短语｜厉行节约，反对浪费
    | VERB
      -- AI 层级原文：动词短语｜厉行节约
      | VERB
        | VERB "厉行" =>
            model practiceThrift : ObjectId := ⟨"cn.constitution.art14.practiceThrift"⟩ =>
              { explanation := "支配节约，表积极采取措施而不是单纯反对浪费。", value := .term practiceThrift }
        | NOUN "节约" =>
            model root_field thrift : ObjectId := ⟨"cn.constitution.art14.thrift"⟩ =>
              { explanation := "国家厉行的政策目的；未指明具体限额或处罚。", value := .term thrift }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜反对浪费
      | VERB .conj
        | VERB "反对" =>
            model opposeWaste : ObjectId := ⟨"cn.constitution.art14.opposeWaste"⟩ =>
              { explanation := "对象是浪费，不推出有权处罚。", value := .term opposeWaste }
        | NOUN "浪费" =>
            model root_field waste : ObjectId := ⟨"cn.constitution.art14.waste"⟩ =>
              { explanation := "与节约相配合，不从反对推得任何机关享有处罚权。", value := .term waste }
      , { formalization := fun node =>
            model root_field modality : NKind := .purpose =>
            model policyActions :
              (FactStatus → ObjectId → (ObjectId → ObjectId → FactStatus) → List (ObjectId × FactStatus)) :=
                (fun applies who evidence =>
                  let scope := if who == economize.state then applies else .negated
                  [(economize.practiceThrift, scope.and (evidence economize.practiceThrift economize.thrift)),
                   (economize.opposeWaste, scope.and (evidence economize.opposeWaste economize.waste))]) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家合理安排积累和消费，兼顾国家、集体和个人的利益，在发展生产的基础上，逐步改善人民的物质生活和文化生活。
  | S improveLiving source 14 "3"
    | NOUN "国家" =>
        model state : ObjectId := stateNature.subject.id =>
          { explanation := "三个政策分支的共同主体。", value := .term state }
    -- AI 层级原文：动词短语｜合理安排积累和消费，兼顾国家、集体和个人的利益，在发展生产的基础上，逐步改善人民的物质生活和文化生活
    | VERB
      -- AI 层级原文：动词短语｜合理安排积累和消费
      | VERB
        | ADV "合理" =>
            model reasonable : ObjectId :=
              ⟨"cn.constitution.art14.reasonable"⟩ =>
                { explanation := "合理限定安排，未指定固定比例。", value := .term reasonable }
        | VERB "安排" =>
            model arrange : ObjectId := ⟨"cn.constitution.art14.arrange"⟩ =>
              { explanation := "合理安排积累和消费，不预定固定比例。", value := .term arrange }
        -- AI 层级原文：名词短语｜积累和消费
        | NOUN
          | NOUN "积累" =>
              model root_field accumulation : ObjectId := ⟨"cn.constitution.art14.accumulation"⟩ =>
                { explanation := "安排的一个对象，与消费并列，不预定配比。", value := .term accumulation }
          | CCONJ "和",
              { explanation := "安排的两个对象分别评价。", value := .term developProductivity.jointTargets }
          | NOUN "消费" .conj =>
              model root_field consumption : ObjectId := ⟨"cn.constitution.art14.consumption"⟩ =>
                { explanation := "安排的另一个对象。", value := .term consumption }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜兼顾国家、集体和个人的利益
      | VERB .conj
        | VERB "兼顾" =>
            model balance : ObjectId := ⟨"cn.constitution.art14.balance"⟩ =>
              { explanation := "三个利益主体都纳入考量，不预定优先次序。", value := .term balance }
        -- AI 层级原文：名词短语｜国家、集体和个人的利益
        | NOUN
          -- AI 层级原文：名词短语·修饰｜国家、集体和个人的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜国家、集体和个人
            | NOUN
              | NOUN "国家" =>
                  model nationalInterestHolder : ObjectId := stateNature.subject.id =>
                    { explanation := "在本短语里是利益主体，而不是独立出现的执行机关。", value := .term nationalInterestHolder }
              | PUNCT "、"
              | NOUN "集体" .conj =>
                  model collectiveInterestHolder : ObjectId := ⟨"cn.constitution.art14.collectiveInterestHolder"⟩ =>
                    { explanation := "独立核对集体一类人的利益。", value := .term collectiveInterestHolder }
              | CCONJ "和" =>
                  model interestHolders : (ObjectId → ObjectId → ObjectId → List (Sum ObjectId ObjectId)) :=
                    (fun a b c => [.inl a, .inr b, .inr c]) =>
                      { explanation := "国家、集体、个人并列，不引入优先次序。", value := .term interestHolders }
              | NOUN "个人" .conj =>
                  model personalInterestHolder : ObjectId := ⟨"cn.constitution.art14.personalInterestHolder"⟩ =>
                    { explanation := "按个人一类利益核对，不依列表次序设优先权。", value := .term personalInterestHolder }
            | PART "的" =>
                model interestsOf : (ObjectId → List (Sum ObjectId ObjectId) → PropertyAttribution ObjectId (List (Sum ObjectId ObjectId))) :=
                  PropertyAttribution.mk =>
                    { explanation := "三类主体共享利益中心词。", value := .term interestsOf }
          | NOUN "利益" =>
              model interest : ObjectId := ⟨"cn.constitution.art14.interestsForBalance"⟩ =>
                { explanation := "兼顾的是三类主体利益，不是给三类主体分别下命令。", value := .term interest }
        , { description := "三类利益都纳入兼顾，不得仅凭并列顺序推出优先级。"
            formalization := fun node =>
              model interests :
                (PropertyAttribution ObjectId (List (Sum ObjectId ObjectId))) :=
                (improveLiving.interestsOf improveLiving.interest (improveLiving.interestHolders
                  improveLiving.nationalInterestHolder improveLiving.collectiveInterestHolder
                  improveLiving.personalInterestHolder)) =>
              model balanceByHolder :
                (FactStatus → ObjectId → (ObjectId → ObjectId → Sum ObjectId ObjectId → FactStatus) →
                  List (Sum ObjectId ObjectId × FactStatus)) :=
                (fun inScope who considered =>
                  let status := if who == improveLiving.state then inScope else .negated
                  (interests).property.map
                    (fun holder => (holder, status.and (considered improveLiving.balance (interests).subject holder)))) =>
                  node }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜在发展生产的基础上，逐步改善人民的物质生活和文化生活
      | VERB .conj
        -- AI 层级原文：介词短语·修饰｜在发展生产的基础上
        | ADP .adjunction
          | ADP "在",
              { explanation := "与上共同标出只限定改善生活的生产基础。", value := .term improveLiving.onProductionBasis }
          -- AI 层级原文：名词短语｜发展生产的基础
          | NOUN
            -- AI 层级原文：动词短语·修饰｜发展生产的
            | VERB .adjunction
              | VERB "发展" =>
                  model developProduction : ObjectId := ⟨"cn.constitution.art14.developProduction"⟩ =>
                    { explanation := "使生产发展，形成改善生活的共同基础。", value := .term developProduction }
              | NOUN "生产" =>
                  model production : ObjectId := ⟨"cn.constitution.art14.production"⟩ =>
                    { explanation := "发展生产事实不能用经济增长这一单一表述或消费代替。", value := .term production }
              | PART "的" =>
                  model basisOf : (ObjectId → ObjectId → ObjectId × ObjectId) :=
                    Prod.mk =>
                      { explanation := "发展生产整体作为改善生活的基础。", value := .term basisOf }
            | NOUN "基础" =>
                model productionBasis : ObjectId := ⟨"cn.constitution.art14.productionBasis"⟩ =>
                  { explanation := "本分支共同的生产发展基础，不前移到另两项政策。", value := .term productionBasis }
          | ADP "上" =>
              model onProductionBasis : (FactStatus → FactStatus → FactStatus) := FactStatus.and =>
                { explanation := "生产发展是物质与文化生活两项改善的共同基础，不是安排积累消费或兼顾利益的前提。",
                  value := .term onProductionBasis }
        | PUNCT "，"
        | ADV "逐步" =>
            model progressively : ObjectId := ⟨"cn.constitution.art14.progressively"⟩ =>
              { explanation := "说明发展的过程性，不给出自定期限。", value := .term progressively }
        | VERB "改善" =>
            model improve : ObjectId := ⟨"cn.constitution.art14.improvePeopleLife"⟩ =>
              { explanation := "改善统领两种生活；不是独立的资格或待遇。", value := .term improve }
        -- AI 层级原文：名词短语｜人民的物质生活和文化生活
        | NOUN
          -- AI 层级原文：名词短语·修饰｜人民的
          | NOUN .adjunction
            | NOUN "人民" =>
                use_term popularSovereignty.peopleTerm =>
                  model people : ObjectId := popularSovereignty.holder =>
                    { explanation := "两类生活均属人民，复用第二条的主体概念。", value := .term people }
            | PART "的" =>
                model livesOf : (ObjectId → List (ObjectId × ObjectId) → PropertyAttribution ObjectId (List (ObjectId × ObjectId))) :=
                  PropertyAttribution.mk =>
                    { explanation := "人民同时限定物质生活和文化生活。", value := .term livesOf }
          -- AI 层级原文：名词短语｜物质生活和文化生活
          | NOUN
            -- AI 层级原文：名词短语｜物质生活
            | NOUN
              | ADJ "物质" =>
                  model materialAspect : ObjectId := ⟨"cn.constitution.art14.materialAspect"⟩ =>
                    { explanation := "此处限定生活的物质方面。", value := .term materialAspect }
              | NOUN "生活" =>
                  model materialLife : ObjectId := ⟨"cn.constitution.art14.materialLife"⟩ =>
                    { explanation := "改善的独立方面，事实不能由另一方面代替。"
                      value := .term materialLife }
            | CCONJ "和" =>
                model jointLives : (ObjectId → ObjectId → ObjectId → ObjectId → List (ObjectId × ObjectId)) :=
                  (fun a x b y => [(a, x), (b, y)]) =>
                    { explanation := "物质生活与文化生活分开取证。", value := .term jointLives }
            -- AI 层级原文：名词短语｜文化生活
            | NOUN .conj
              | ADJ "文化" =>
                  model culturalAspect : ObjectId := ⟨"cn.constitution.art14.culturalAspect"⟩ =>
                    { explanation := "此处限定生活的文化方面。", value := .term culturalAspect }
              | NOUN "生活" =>
                  model culturalLife : ObjectId := ⟨"cn.constitution.art14.culturalLife"⟩ =>
                    { explanation := "改善的独立方面，事实不能由另一方面代替。"
                      value := .term culturalLife }
        , { description := "发展生产是改善两类生活的基础；不作为安排积累消费或兼顾利益的前置条件。",
            formalization := fun node =>
              model root_field improvement :
                (FactStatus × FactStatus × FactStatus → FactStatus × FactStatus) :=
                (fun (productionBasis, material, cultural) =>
                  (improveLiving.onProductionBasis productionBasis material,
                    improveLiving.onProductionBasis productionBasis cultural)) =>
              model beneficiary :
                (PropertyAttribution ObjectId (List (ObjectId × ObjectId))) :=
                (improveLiving.livesOf improveLiving.people (improveLiving.jointLives
                  improveLiving.materialLife improveLiving.materialAspect
                  improveLiving.culturalLife improveLiving.culturalAspect)) =>
              model lifeAspects :
                (FactStatus → ObjectId → (ObjectId → ObjectId → ObjectId → FactStatus) →
                  (ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) → List (ObjectId × FactStatus)) :=
                (fun inScope who basis evidence =>
                  let status := if who == improveLiving.state then inScope else .negated
                  let (act, target) := improveLiving.basisOf improveLiving.developProduction improveLiving.production
                  let ready := status.and (basis improveLiving.productionBasis act target)
                  (beneficiary).property.map fun (life, kind) =>
                      (life, improveLiving.onProductionBasis ready
                        (evidence improveLiving.improve improveLiving.progressively life kind))) => node }
      , { description := "生产基础只进入末支；证据不足不抹去合理安排、兼顾利益两个独立判断。"
          formalization := fun node =>
            model arrangement :
              (FactStatus → ObjectId → (ObjectId → ObjectId → ObjectId → FactStatus) →
                List (ObjectId × FactStatus)) :=
              (fun force actor evidence =>
                let scope := if actor == improveLiving.state then force else .negated
                (developProductivity.jointTargets improveLiving.arrange
                  improveLiving.accumulation improveLiving.consumption).map fun (act, target) =>
                    (target, scope.and (evidence act improveLiving.reasonable target))) =>
            model root_field policies :
              (FactStatus → ObjectId → (ObjectId → FactStatus) → (ObjectId → ObjectId → FactStatus) →
                List (ObjectId × FactStatus)) :=
              (fun inScope who basis evidence =>
                let scope := if who == improveLiving.state then inScope else .negated
                let develop := (basis improveLiving.productionBasis).and scope
                let detail := evidence improveLiving.progressively
                [(improveLiving.arrange, scope.and (basis improveLiving.arrange)),
                 (improveLiving.balance, scope.and (basis improveLiving.balance)),
                 (improveLiving.materialLife, improveLiving.onProductionBasis develop (detail improveLiving.materialLife)),
                 (improveLiving.culturalLife, improveLiving.onProductionBasis develop (detail improveLiving.culturalLife))]) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家建立健全同经济发展水平相适应的社会保障制度。
  | S establishSocialSecurity source 14 "4" retained_from .amended2004
    | NOUN "国家" =>
        model state : ObjectId := stateNature.subject.id =>
          { explanation := "制度建设义务的主体，并不直接决定个人待遇。", value := .term state }
    -- AI 层级原文：动词短语｜建立健全同经济发展水平相适应的社会保障制度
    | VERB
      -- AI 层级原文：动词短语｜建立健全
      | VERB collect_selected systemActions
        | VERB "建立" =>
            model establish : ObjectId := ⟨"cn.constitution.art14.establishSocialSecurity"⟩ =>
              { explanation := "建立制度是本款建设职责的内容之一。", value := .term establish }
        | VERB "健全" .conj =>
            model improveSystem : ObjectId := ⟨"cn.constitution.art14.completeSocialSecurity"⟩ =>
              { explanation := "健全针对同一制度，建立了不等于健全。", value := .term improveSystem }
      -- AI 层级原文：名词短语｜同经济发展水平相适应的社会保障制度
      | NOUN
        -- AI 层级原文：动词短语·修饰｜同经济发展水平相适应的
        | VERB .adjunction
          -- AI 层级原文：介词短语·修饰｜同经济发展水平
          | ADP .adjunction
            | ADP "同" =>
                model compareLevel :
                  ((ObjectId → ObjectId → FactStatus) → ObjectId → ObjectId → FactStatus) :=
                  (fun compare system level => compare system level) =>
                  { explanation := "以经济发展水平为社会保障制度的适配参照，不以适配事实决定建制义务。",
                    value := .term compareLevel }
            -- AI 层级原文：名词短语｜经济发展水平
            | NOUN
              | NOUN "经济" =>
                  model economicDomain : ObjectId := publicOwnershipFoundation.economicDomain =>
                    { explanation := "制度所参照的是经济方面的水平。", value := .term economicDomain }
              | VERB "发展" =>
                  model development : ObjectId := ⟨"cn.constitution.art14.economicDevelopment"⟩ =>
                    { explanation := "衡量的是经济发展水平，不是该制度设立程度。", value := .term development }
              | NOUN "水平" =>
                model level : ObjectId := ⟨"cn.constitution.art14.economicDevelopmentLevel"⟩ =>
                  { explanation := "是制度适配所参照的经济发展水平，不是义务产生的门槛。"
                    value := .term level }
          | ADV "相",
              { explanation := "与同构成相适应关系，参照经济发展水平。", value := .term establishSocialSecurity.compareLevel }
          | VERB "适应" =>
              model fitRelation : ObjectId := ⟨"cn.constitution.art14.adequacyToEconomicLevel"⟩ =>
                { explanation := "连接制度和经济发展水平，不是义务生效前提。", value := .term fitRelation }
          | PART "的" =>
              model fitOf : (ObjectId → (ObjectId × ObjectId × ObjectId) → PropertyAttribution ObjectId (ObjectId × ObjectId × ObjectId)) :=
                PropertyAttribution.mk =>
                  { explanation := "适应要求修饰制度，不是建制职责产生的前置事实。", value := .term fitOf }
        -- AI 层级原文：名词短语｜社会保障制度
        | NOUN export_term socialSecurityTerm
          | NOUN "社会" =>
              model socialScope : ObjectId := ⟨"cn.constitution.art14.socialSecurityScope"⟩ =>
                { explanation := "制度定位于社会层面，不指定个案。", value := .term socialScope }
          | NOUN "保障" =>
              model securityPurpose : ObjectId := ⟨"cn.constitution.art14.socialSecurityPurpose"⟩ =>
                { explanation := "制度用于保障，不能因此假定某一给付已经成立。", value := .term securityPurpose }
          | NOUN "制度" =>
              model system : ObjectId := ⟨"cn.constitution.art14.socialSecuritySystem"⟩ =>
                { explanation := "一个制度，不是某种个案社会保障待遇。", value := .term system }
      , { description := "适应经济发展水平是制度所应达到的标准，不是国家职责产生的前提；未指定待遇或个人资格。",
          formalization := fun node =>
            model root_field duty :
              (CnLaw.RulePair.Rule FactStatus NKind FactStatus) :=
              { applies := id, blocked := fun _ => .negated, effect := .duty } =>
            model root_field suitability : (FactStatus → FactStatus → FactStatus) :=
              FactStatus.and =>
            model root_field evaluate :
              (FactStatus → ObjectId → (ObjectId → FactStatus) → (ObjectId → ObjectId → FactStatus) →
                FactStatus × FactStatus × NKind) :=
              (fun inScope who present fits =>
                let scope := if who == establishSocialSecurity.state then inScope else .negated
                (establishSocialSecurity.duty.activeStatus scope,
                  scope.and (establishSocialSecurity.suitability (present establishSocialSecurity.system)
                    (establishSocialSecurity.compareLevel fits
                      establishSocialSecurity.system establishSocialSecurity.level)),
                  establishSocialSecurity.duty.effect)) =>
            model adequacy :
              (PropertyAttribution ObjectId (ObjectId × ObjectId × ObjectId)) :=
              (establishSocialSecurity.fitOf establishSocialSecurity.system (establishSocialSecurity.fitRelation,
                establishSocialSecurity.level, establishSocialSecurity.economicDomain)) =>
            model systemAxes :
              (PropertyAttribution ObjectId (ObjectId × ObjectId × ObjectId)) :=
              ⟨establishSocialSecurity.system, (establishSocialSecurity.socialScope,
                establishSocialSecurity.securityPurpose, establishSocialSecurity.development)⟩ =>
            model actionsForSystem :
              (FactStatus → ObjectId → (ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → FactStatus) →
                FactStatus × List (ObjectId × FactStatus) × FactStatus) :=
              (fun inScope actor evidence fits =>
                let status := if actor == establishSocialSecurity.state then inScope else .negated
                (status, establishSocialSecurity.systemActions.map
                    (fun action => (action, status.and (evidence action establishSocialSecurity.system))),
                 status.and (establishSocialSecurity.compareLevel
                   (fun system level => fits system establishSocialSecurity.fitRelation level)
                   establishSocialSecurity.system establishSocialSecurity.level))) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.EconomicDevelopment

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«014-EconomicDevelopment»

open CnLaw CnLaw.Organization CnLaw.Syntax CnLaw.Semantics.Constitution CnLaw.LegalModel
open CnLaw.Semantics.Constitution.EconomicDevelopment

private def sentences := article14.reviewProjection.sentences
#guard sentences.length == 20
#guard (sentences.filter (·.source.provision.paragraph == "4")).map (·.source.provision.edition)
  == ["2004-03-14", "2018-03-11"]
#guard (sentences.filter (·.legacyDeclarationKey == `developProductivity)).length == 6

private def means := developProductivity.model.expected
#guard means.modality == .purpose
#guard (means.actionTargets.map (·.1)).eraseDups.length == 5
#guard means.actionTargets.length == 7
#guard (means.actionTargets.filterMap fun (action, target) =>
  if action == developProductivity.developWorkers then some target else none)
  == [developProductivity.workerInitiative, developProductivity.skills]
#guard (means.actionTargets.filterMap fun (action, target) =>
  if action == developProductivity.improveManagement then some target else none)
  == [developProductivity.economicManagement, developProductivity.enterpriseManagement]
#guard [means.productivity, means.economicBenefit, developProductivity.productiveForces].eraseDups.length == 3
#guard economize.model.expected.modality == .purpose

private def improvement := improveLiving.model.expected.improvement
#guard improvement (.established, .established, .negated) == (.established, .negated)
#guard improvement (.established, .negated, .established) == (.negated, .established)
#guard improvement (.undetermined, .established, .established) == (.undetermined, .undetermined)

private def security := establishSocialSecurity.model.expected
#guard security.duty.effect == .duty
#guard security.duty.activeStatus .established == .established
#guard security.suitability .established .negated == .negated
#guard security.suitability .established .undetermined == .undetermined

private def policyResults (production : FactStatus) :=
  improveLiving.model.expected.policies .established improveLiving.state (fun id =>
    if id == improveLiving.productionBasis then production
    else if id == improveLiving.arrange || id == improveLiving.balance then .established else .negated)
    (fun relation destination => if relation != improveLiving.progressively then .negated else
      if destination == improveLiving.materialLife then .established else .undetermined)

#guard policyResults .undetermined ==
  [(improveLiving.arrange, .established), (improveLiving.balance, .established),
   (improveLiving.materialLife, .undetermined), (improveLiving.culturalLife, .undetermined)]
#guard policyResults .established ==
  [(improveLiving.arrange, .established), (improveLiving.balance, .established),
   (improveLiving.materialLife, .established), (improveLiving.culturalLife, .undetermined)]
#guard policyResults .negated ==
  [(improveLiving.arrange, .established), (improveLiving.balance, .established),
   (improveLiving.materialLife, .negated), (improveLiving.culturalLife, .negated)]

private def securityWithFit (fit : FactStatus) :=
  security.evaluate .established establishSocialSecurity.state
    (fun system => if system == establishSocialSecurity.system then .established else .negated)
    (fun system level => if system == establishSocialSecurity.system &&
       level == establishSocialSecurity.level then fit else .negated)

#guard securityWithFit .undetermined == (.established, .undetermined, .duty)
#guard securityWithFit .negated == (.established, .negated, .duty)
#guard securityWithFit .established == (.established, .established, .duty)
#guard establishSocialSecurity.termEntries.any
  (fun occ => occ.declaresTerm && occ.spelling == "社会保障制度" &&
    occ.source.provision.edition == "2004-03-14" &&
    !(occ.recordedWindows.any (fun w => w.1 == "1999-03-15")))

#guard developProductivity.syntax.matchesSyntaxAttachment `sharedProductivityPurpose
  [] ["国家"] "以不断提高劳动生产率和经济效益"
#guard (developProductivity.purposeForTree developProductivity.syntax none).toOption ==
  some ([developProductivity.productivity, developProductivity.economicBenefit],
        some developProductivity.productiveForces)
#guard (developProductivity.purposeForTree developProductivity.syntax (some `sharedProductivityPurpose)).toOption ==
  some ([developProductivity.productivity, developProductivity.economicBenefit,
         developProductivity.productiveForces], none)
#guard (developProductivity.purposeForTree developProductivity.syntax (some `notAnArticle14Reading)).toOption.isNone

private def movePurposeTarget (tree : ClauseTree ReviewTypeBinding) : ClauseTree ReviewTypeBinding :=
  tree.fold fun label children =>
    let leaves := label.terminal?.toList.map (fun (_, word) => word.text) ++
      children.flatMap (fun (node : ClauseTree ReviewTypeBinding) => node.components.map (·.text))
    let text := String.join leaves
    let note := label.cat.note.getD { description := "" }
    let newNote :=
      if note.syntaxRef == some `productivityPurposes then some { note with syntaxRef := none }
      else if text == "不断提高劳动生产率和经济效益" then
        some { note with syntaxRef := some `productivityPurposes }
      else label.cat.note
    let result := match label with
      | .phrase cat kind => .phrase { cat with note := newNote } kind
      | other => other
    RoseTree.node result children

#guard
  let input := developProductivity.syntax
  let moved := movePurposeTarget input
  (input.components.map (·.text)) == (moved.components.map (·.text)) &&
  moved.syntaxReferenceProblems.isEmpty &&
  match developProductivity.purposeForTree moved (some `sharedProductivityPurpose) with
  | .error .invalidCandidateTree => true
  | _ => false

private def measuresWithSkills (skillEvidence : FactStatus) :=
  developProductivity.assessMeasures .established developProductivity.state (fun _ _ => .established)
    (fun action target feature =>
      if action == developProductivity.developWorkers && target == developProductivity.skills &&
        feature == developProductivity.skillDomain then skillEvidence else .established)
#guard (measuresWithSkills .undetermined).filter (fun x => x.2.2 == .undetermined) ==
  [(developProductivity.developWorkers, developProductivity.skills, .undetermined)]
#guard (measuresWithSkills .negated).filter (fun x => x.2.2 == .negated) ==
  [(developProductivity.developWorkers, developProductivity.skills, .negated)]
#guard (measuresWithSkills .established).length == 7

#guard (developProductivity.assessMeasures .established developProductivity.state
    (fun _ _ => .negated) (fun _ _ _ => .established)).all (fun row => row.2.2 == .negated)
#guard developProductivity.mainPredicate.2.1 == developProductivity.productiveForces
#guard (developProductivity.purposeFacets.map (·.2.1)) ==
  [developProductivity.productivity, developProductivity.economicBenefit]

#guard economize.policyActions .established economize.state
  (fun action target => if action == economize.practiceThrift && target == economize.thrift
    then .established else .undetermined) ==
    [(economize.practiceThrift, .established), (economize.opposeWaste, .undetermined)]

#guard improveLiving.balanceByHolder .established improveLiving.state
  (fun act kind holder => if act == improveLiving.balance && kind == improveLiving.interest
    then if holder == Sum.inr improveLiving.collectiveInterestHolder then .undetermined else .established
    else .negated) ==
  [(Sum.inl improveLiving.nationalInterestHolder, .established),
   (Sum.inr improveLiving.collectiveInterestHolder, .undetermined),
   (Sum.inr improveLiving.personalInterestHolder, .established)]
#guard improveLiving.lifeAspects .established improveLiving.state
  (fun foundation develop production => if foundation == improveLiving.productionBasis &&
    develop == improveLiving.developProduction && production == improveLiving.production then .established else .negated)
  (fun act manner life kind =>
    if act != improveLiving.improve || manner != improveLiving.progressively then .negated
    else if life == improveLiving.materialLife && kind == improveLiving.materialAspect then .established
    else .undetermined) == [(improveLiving.materialLife, .established), (improveLiving.culturalLife, .undetermined)]

#guard establishSocialSecurity.actionsForSystem .established establishSocialSecurity.state
  (fun act sys => if act == establishSocialSecurity.establish && sys == establishSocialSecurity.system
    then .established else .negated)
  (fun _ _ _ => .undetermined) == (.established,
    [(establishSocialSecurity.establish, .established), (establishSocialSecurity.improveSystem, .negated)],
    .undetermined)

private def group14 (row : SentenceProjection) (whole : String) (parts : List String)
    (modifiers conjuncts : List Nat) : Bool :=
  row.tree.subtrees.any fun t =>
    String.join (Tree.tokens t) == whole && t.children.map (String.join ∘ Tree.tokens) == parts &&
    t.children.zipIdx.all fun (child, i) =>
      ((match child.value with | .phrase _ .adjunction => true | _ => false) == modifiers.contains i) &&
      ((child.value.cat.dependency == some .conj) == conjuncts.contains i)

#guard sentences.all fun row =>
  match row.legacyDeclarationKey with
  | `developProductivity =>
    let phrases := ["提高劳动者的积极性和技术水平", "推广先进的科学技术",
      "完善经济管理体制和企业经营管理制度", "实行各种形式的社会主义责任制", "改进劳动组织"]
    let measures := String.intercalate "，" phrases
    group14 row ("通过" ++ measures) ["通过", measures] [] [] &&
    group14 row measures (phrases.intersperse "，") [] [2, 4, 6, 8] &&
    group14 row "劳动者的积极性和技术水平" ["劳动者的", "积极性和技术水平"] [0] [] &&
    group14 row "积极性和技术水平" ["积极性", "和", "技术水平"] [] [2] &&
    group14 row "各种形式的社会主义责任制" ["各种形式的", "社会主义责任制"] [0] [] &&
    group14 row "经济管理体制和企业经营管理制度" ["经济管理体制", "和", "企业经营管理制度"] [] [2] &&
    group14 row "不断提高劳动生产率和经济效益" ["不断", "提高", "劳动生产率和经济效益"] [] [] &&
    group14 row "劳动生产率和经济效益" ["劳动生产率", "和", "经济效益"] [] [2]
  | `economize => group14 row "厉行节约，反对浪费" ["厉行节约", "，", "反对浪费"] [] [2]
  | `improveLiving =>
    group14 row "积累和消费" ["积累", "和", "消费"] [] [2] &&
    group14 row "国家、集体和个人的利益" ["国家、集体和个人的", "利益"] [0] [] &&
    group14 row "国家、集体和个人" ["国家", "、", "集体", "和", "个人"] [] [2, 4] &&
    group14 row "人民的物质生活和文化生活" ["人民的", "物质生活和文化生活"] [0] [] &&
    group14 row "物质生活和文化生活" ["物质生活", "和", "文化生活"] [] [2] &&
    group14 row "在发展生产的基础上，逐步改善人民的物质生活和文化生活"
      ["在发展生产的基础上", "，", "逐步", "改善", "人民的物质生活和文化生活"] [0] []
  | `establishSocialSecurity =>
    group14 row "建立健全" ["建立", "健全"] [] [1] &&
    group14 row "同经济发展水平相适应的社会保障制度" ["同经济发展水平相适应的", "社会保障制度"] [0] []
  | _ => false

#guard developProductivity.continuingAims.property ==
  [developProductivity.productivity, developProductivity.economicBenefit]
#guard developProductivity.responsibilityForms.property == developProductivity.variedForms
#guard improveLiving.beneficiary.subject == CnLaw.Semantics.Constitution.GeneralPrinciple.popularSovereignty.holder
#guard improveLiving.beneficiary.property.map (·.1) == [improveLiving.materialLife, improveLiving.culturalLife]

private def states14 := [FactStatus.established, .negated, .undetermined]
open improveLiving in
#guard states14.all fun a => states14.all fun b =>
  let evidence := fun act manner target =>
    if act != arrange || manner != reasonable then FactStatus.negated
    else if target == accumulation then a else if target == consumption then b else .negated
  arrangement .established state evidence == [(accumulation, a), (consumption, b)] &&
  arrangement .established ⟨"wrong"⟩ evidence == [(accumulation, .negated), (consumption, .negated)]

open establishSocialSecurity in
#guard states14.all fun existsStatus => states14.all fun fit =>
  evaluate .established state (fun target => if target == system then existsStatus else .negated)
    (fun target ref => if target == system && ref == level then fit else .negated) ==
      (.established, existsStatus.and fit, .duty) &&
  evaluate .established ⟨"wrong"⟩ (fun _ => existsStatus) (fun _ _ => fit) ==
      (.negated, .negated, .duty)
open establishSocialSecurity in
#guard states14.all fun a => states14.all fun b =>
  let proof := fun action target =>
    if target != system then FactStatus.undetermined
    else if action == establish then a else if action == improveSystem then b else .undetermined
  (actionsForSystem .established state proof (fun _ _ _ => .undetermined)).2.1 ==
    [(establish, a), (improveSystem, b)]
CNLAW-END-TESTS -/
