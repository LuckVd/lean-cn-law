import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«006-EconomicSystem»

/-!
# 宪法总纲：集体经济与农村劳动者的经营权

农村经济的分类及经营体制有沿革；有权经营和饲养的句子在 1999 年顺移，
正文不变。区分权利资格、依法限定的活动、具体权属、组织成员身份和国家
对集体经济的保障与促进；不由本条直接认定登记或个案审批。
-/

namespace CnLaw.Semantics.Constitution.CollectiveEconomy

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.EconomicSystem (publicOwnershipFoundation)

formalized_article article8
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜农村集体经济组织实行家庭承包经营为基础、统分结合的双层经营体制。
  | S ruralOperatingSystem source 8 "1" retained_from .amended1999
    -- AI 层级原文：名词短语｜农村集体经济组织
    | NOUN
      | NOUN "农村" =>
          model root_field ruralScope : ObjectId := ⟨"cn.constitution.art8.ruralScope"⟩ =>
            { explanation := "限定组织位于农村经济语境，并非以居住事实代替参加关系。", value := .term ruralScope }
      | NOUN "集体" =>
          model collectiveScope : ObjectId := publicOwnershipFoundation.collectiveOwnership =>
            { explanation := "沿用第六条的集体所有制概念，不把家庭承包解释成家庭所有。", value := .term collectiveScope }
      | NOUN "经济" =>
          model economicScope : ObjectId := publicOwnershipFoundation.economicDomain =>
            { explanation := "限定组织的活动领域。", value := .term economicScope }
      | NOUN "组织" =>
          model actorHead : ObjectId := ⟨"cn.constitution.art8.ruralCollectiveEconomicOrganization"⟩ =>
            { explanation := "中心词指组织类别，不认定具体成员或法人登记。", value := .term actorHead }
      , { description := "整个农村集体经济组织是本句主体，不推定其成员身份或法人登记。"
          formalization := fun node =>
            model root_field actor : ObjectId := ruralOperatingSystem.actorHead =>
            model organizationCharacter :
              (PropertyAttribution ObjectId (ObjectId × ObjectId × ObjectId)) :=
              ⟨actor, (ruralOperatingSystem.ruralScope, ruralOperatingSystem.collectiveScope,
                ruralOperatingSystem.economicScope)⟩ => node }
    -- AI 层级原文：动词短语｜实行家庭承包经营为基础、统分结合的双层经营体制
    | VERB
      | VERB "实行" =>
          model root_field implement : ObjectId := ⟨"cn.constitution.art8.implementsRuralOperatingSystem"⟩ =>
            { explanation := "农村集体经济组织实行后接的双层经营体制，不推定某项合同已成立。"
              value := .term implement }
      -- AI 层级原文：名词短语｜家庭承包经营为基础、统分结合的双层经营体制
      | NOUN
        -- AI 层级原文：动词短语·修饰｜家庭承包经营为基础、统分结合的
        | VERB .adjunction
          -- AI 层级原文：从句｜家庭承包经营为基础
          | S
            -- AI 层级原文：名词短语｜家庭承包经营
            | NOUN export_term householdOperationTerm
              | NOUN "家庭" =>
                  model root_field operationHousehold : ObjectId := ⟨"cn.constitution.art8.householdOperationUnit"⟩ =>
                    { explanation := "以家庭为经营层面的单位，不直接写定土地所有人。", value := .term operationHousehold }
              | VERB "承包" =>
                  model root_field contracting : ObjectId := ⟨"cn.constitution.art8.householdContracting"⟩ =>
                    { explanation := "家庭经营的承包环节，不等同于已经有效订约。", value := .term contracting }
              | NOUN "经营" =>
                  model householdOperationHead : ObjectId := ⟨"cn.constitution.art8.householdContractOperation"⟩ =>
                    { explanation := "这里的经营是制度的基础，不等同于国家保护义务。", value := .term householdOperationHead }
              , { description := "家庭承包经营是双层体制的基础，不把集体所有变为家庭所有。"
                  formalization := fun node =>
                    model root_field householdOperation : ObjectId := ruralOperatingSystem.householdOperationHead =>
                    model householdContractParts : (PropertyAttribution ObjectId (ObjectId × ObjectId)) :=
                      ⟨householdOperation, (ruralOperatingSystem.operationHousehold, ruralOperatingSystem.contracting)⟩ =>
                      node }
            | AUX "为" =>
                model asBasis : (ObjectId → ObjectId → ObjectId × ObjectId) :=
                  (fun activity role => (activity, role)) =>
                    { explanation := "经营方式承担基础角色。", value := .term asBasis }
            | NOUN "基础" =>
                model root_field basis : ObjectId := ⟨"cn.constitution.art8.householdOperationBasis"⟩ =>
                  { explanation := "把家庭承包经营放在双层经营体制的基础位置，不等同于体制的两项特征。"
                    value := .term basis }
          | PUNCT "、" []
          -- AI 层级原文：动词短语｜统分结合
          | VERB .conj
            -- AI 层级原文：动词短语｜统分
            | VERB collect operationModes
              | VERB "统" =>
                  model unifiedOperation : ObjectId := ⟨"cn.constitution.art8.unifiedOperation"⟩ =>
                    { explanation := "指体制中的统一经营一侧，不预设具体经营范围。", value := .term unifiedOperation }
              | VERB "分" .conj =>
                  model separateOperation : ObjectId := ⟨"cn.constitution.art8.separateOperation"⟩ =>
                    { explanation := "指体制中的分散经营一侧，不从这一字推定合同条款。", value := .term separateOperation }
            | VERB "结合" =>
                model root_field integration : ObjectId := ⟨"cn.constitution.art8.integratedCollectiveAndSeparateOperation"⟩ =>
                  { explanation := "统与分结合是同一双层体制的另一特征，不另建第三层。",
                    value := .term integration }
          | PART "的" =>
              model systemFeatures : (ObjectId × ObjectId → ObjectId → (ObjectId × ObjectId) × ObjectId) :=
                (fun foundation integration => (foundation, integration)) =>
                  { explanation := "基础和统分结合共同限定双层经营体制。", value := .term systemFeatures }
        -- AI 层级原文：名词短语｜双层经营体制
        | NOUN export_term twoTierOperationTerm
          | ADJ "双层" =>
              model levelCount : Nat := 2 =>
                { explanation := "体制是双层，不把「统分结合」另外计作第三层。", value := .term levelCount }
          | NOUN "经营" =>
              model operationDomain : ObjectId := ⟨"cn.constitution.art8.operationDomain"⟩ =>
                { explanation := "层次划分属于经营体制，不规定两个所有权层级。", value := .term operationDomain }
          | NOUN "体制" =>
              model systemHead : ObjectId := ⟨"cn.constitution.art8.twoTierOperation"⟩ =>
                { explanation := "整个体制承接基础与统分结合，不把两个特征当成两个独立体制。", value := .term systemHead }
          , { description := "中心词共同承接前面两项规定，不直接决定某项承包合同。"
              formalization := fun node =>
                model root_field system : ObjectId := ruralOperatingSystem.systemHead =>
                model operationTiers :
                  (PropertyAttribution ObjectId (ObjectId × Nat × List ObjectId)) :=
                  ⟨system, (ruralOperatingSystem.operationDomain, ruralOperatingSystem.levelCount,
                    ruralOperatingSystem.operationModes)⟩ => node }
      , { description := "区分实施主体、所实行的体制、体制基础和统分结合特征。"
          formalization := fun node =>
            model operatingSystem :
              (ObjectRelation Bool (ObjectId ⊕ ObjectId) (ObjectId × (ObjectId × ObjectId) × ObjectId)) :=
              ⟨fun isActor => if isActor then .inl ruralOperatingSystem.actor else .inr ruralOperatingSystem.system,
                (ruralOperatingSystem.implement, ruralOperatingSystem.systemFeatures
                  (ruralOperatingSystem.asBasis ruralOperatingSystem.householdOperation ruralOperatingSystem.basis)
                  ruralOperatingSystem.integration)⟩ => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜农村人民公社、农业生产合作社和其他生产、供销、信用、消费等各种形式的合作经济，是社会主义劳动群众集体所有制经济。
  | S ruralCooperatives source 8 "1"
      ({ conclusion := "按版列举的农村合作经济属于社会主义劳动群众集体所有制经济。",
         scopeNote := "1993 年改写前置对象，1999 年分设经营体制条句；「等」不封闭合作形式。",
         value := do
           let (named, coordinate) ← match earlyForms, householdForm, ruralRange.isSome with
             | some (scope, listed, joinForms), none, false => do
               guard (scope == ruralOperatingSystem.ruralScope)
               pure (listed, joinForms)
             | none, some (priorityOfContract, responsibility, joinForms), true => do
               guard (priorityOfContract.subject ==
                 (ruralOperatingSystem.operationHousehold, ruralCooperatives.outputLink,
                   ruralOperatingSystem.contracting) &&
                 priorityOfContract.property == ruralCooperatives.priority)
               pure ([responsibility], joinForms)
             | none, none, true => pure ([], List.concat)
             | _, _, _ => none
           guard (socialistCharacter == stateNature.ideology &&
             ownersAsGroup == publicOwnershipFoundation.workersAsGroup &&
             collectiveCharacter == publicOwnershipFoundation.collectiveOwner &&
             economicCategoryHead == publicOwnershipFoundation.economicDomain &&
             ways == ruralCooperatives.ways && cooperationCharacter == ruralCooperatives.cooperationCharacter)
           let qualified := formQualifier ways forms
           let ownership := classifiedAs qualified.subject category
           let subjects := coordinate named ownership.subject
           guard (subjects == named ++ [ownership.subject])
           guard (otherCooperatives.isSome == !ruralRange.isSome &&
             otherCooperatives.all fun other => other named ownership.subject)
           let qualifiedRows := ruralRange.map (fun distribute => distribute subjects)
           guard (allForms == .universal && qualified.property == ways &&
             qualifiedRows.all fun rows => rows.map (·.subject) == named ++ [forms] &&
               rows.all (·.property == ruralCooperatives.ruralContext))
           return (named, [production, supply, credit, consumption], ownership.subject,
             ownership.property, openExamples, qualifiedRows.bind fun rows => rows.head?.map (·.property)) })
    -- AI 层级原文：名词短语｜农村人民公社、农业生产合作社和其他生产、供销、信用、消费等各种形式的合作经济
    | NOUN
      -- AI 层级原文：介词短语｜农村中的
      | ADP .adjunction retained_from .amended1993 bind_selected ruralRange := (qualifyRange (withinArea ruralContext))
        | NOUN "农村" =>
            model ruralContext : ObjectId := ⟨"cn.constitution.art8.ruralContext"⟩ =>
                { explanation := "改文后前置的农村范围；1993 年默认覆盖两个并列成分。"
                  value := .term ruralContext }
        | ADP "中" =>
            model withinArea : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) :=
              (fun aspect head => ⟨head, aspect⟩) =>
                { explanation := "把范围附着到所列分类对象。", value := .term withinArea }
        | PART "的" =>
            model qualifyRange : ((ObjectId → PropertyAttribution ObjectId ObjectId) → List ObjectId → List (PropertyAttribution ObjectId ObjectId)) :=
              (fun withinArea subjects => subjects.map withinArea) =>
                { explanation := "农村中共同限定同一版的各并列项。", value := .term qualifyRange }
      -- AI 层级原文：名词短语｜农村人民公社、农业生产合作社和
      | NOUN through .amended1988
        bind_selected earlyForms := (communeScope, [communes, cooperatives], earlyCoordination)
        -- AI 层级原文：名词短语｜农村人民公社
        | NOUN export_term ruralCommunesTerm
          | NOUN "农村" =>
              model communeScope : ObjectId := ruralOperatingSystem.ruralScope =>
                  { explanation := "早期农村修饰人民公社；不把农村人民公社回填到其他版次。", value := .term communeScope }
          | NOUN "人民公社" =>
              model communes : ObjectId := ⟨"cn.constitution.art8.ruralPeopleCommunes"⟩ =>
                { explanation := "只在早期原文列入；不把它回填到改文后的经营体制。"
                  value := .term communes }
        | PUNCT "、"
        | NOUN "农业生产合作社" export_term agriculturalCooperativeTerm =>
            model cooperatives : ObjectId := ⟨"cn.constitution.art8.agriculturalProductionCooperatives"⟩ =>
              { explanation := "早期原文明确列举的组织形态。", value := .term cooperatives }
        | CCONJ "和" =>
            model earlyCoordination : (List ObjectId → ObjectId → List ObjectId) :=
              List.concat =>
                { explanation := "连接人民公社、农业生产合作社与其后的合作经济。", value := .term earlyCoordination }
      -- AI 层级原文：名词短语｜家庭联产承包为主的责任制和
      | NOUN retained_from .amended1993 through .amended1993
        bind_selected householdForm :=
          (madePrimary (historicHousehold, outputLink, historicContracting) priority,
            responsibility, historicCoordination)
        -- AI 层级原文：名词短语｜家庭联产承包为主的责任制
        | NOUN export_term contractedResponsibilityTerm
          -- AI 层级原文：动词短语·修饰｜家庭联产承包为主的
          | VERB .adjunction
            -- AI 层级原文：名词短语｜家庭联产承包
            | NOUN
              | NOUN "家庭" =>
                  model historicHousehold : ObjectId := ruralOperatingSystem.operationHousehold =>
                      { explanation := "指家庭单位；这个旧版责任制不等同于后来的双层体制。", value := .term historicHousehold }
              | VERB "联产" =>
                  model outputLink : ObjectId := ⟨"cn.constitution.art8.linkedOutput"⟩ =>
                      { explanation := "联产限定旧版承包责任制，不由本条推定合同指标。", value := .term outputLink }
              | VERB "承包" =>
                  model historicContracting : ObjectId := ruralOperatingSystem.contracting =>
                      { explanation := "承包是这一版的责任制中的环节，不推定具体合同。", value := .term historicContracting }
            | AUX "为" =>
                model madePrimary :
                  (ObjectId × ObjectId × ObjectId → ObjectId →
                    PropertyAttribution (ObjectId × ObjectId × ObjectId) ObjectId) :=
                  (fun method degree => ⟨method, degree⟩) =>
                    { explanation := "把主导属性接到家庭联产承包这一整个方式上。", value := .term madePrimary }
            | NOUN "主" =>
                model priority : ObjectId := ⟨"cn.constitution.art8.historicPrimaryMethod"⟩ =>
                    { explanation := "1993 年的为主不等于排除其他合作形式。", value := .term priority }
            | PART "的" []
          | NOUN "责任制" =>
              model responsibility : ObjectId := ⟨"cn.constitution.art8.householdContractResponsibility"⟩ =>
                { explanation := "只在 1993 年原句作为并列成分，不替代 1999 年的双层体制。"
                  value := .term responsibility }
        | CCONJ "和" =>
            model historicCoordination : (List ObjectId → ObjectId → List ObjectId) :=
              List.concat =>
                { explanation := "连接家庭联产承包责任制与其后的合作经济。", value := .term historicCoordination }
      -- AI 层级原文：名词短语｜其他生产、供销、信用、消费等各种形式的合作经济
      | NOUN
        | DET "其他" through .amended1988 =>
            model otherCooperatives : (List ObjectId → ObjectId → Bool) :=
              (fun listed remaining => !listed.contains remaining) =>
                { explanation := "在早期条文中指此前两项以外的合作经济形式。", value := .term otherCooperatives }
        -- AI 层级原文：名词短语·修饰｜生产、供销、信用、消费等各种形式的
        | NOUN .adjunction
          -- AI 层级原文：名词短语｜生产、供销、信用、消费等各种形式
          | NOUN
            | NOUN "生产" =>
                model production : ObjectId := ⟨"cn.constitution.art8.productionCooperation"⟩ =>
                  { explanation := "列举的合作经济形式之一。", value := .term production }
            | PUNCT "、" []
            | NOUN "供销" .conj =>
                model supply : ObjectId := ⟨"cn.constitution.art8.supplyCooperation"⟩ =>
                  { explanation := "列举的合作经济形式之一。", value := .term supply }
            | PUNCT "、" []
            | NOUN "信用" .conj =>
                model credit : ObjectId := ⟨"cn.constitution.art8.creditCooperation"⟩ =>
                  { explanation := "列举的合作经济形式之一。", value := .term credit }
            | PUNCT "、" []
            | NOUN "消费" .conj =>
                model consumption : ObjectId := ⟨"cn.constitution.art8.consumerCooperation"⟩ =>
                  { explanation := "列举的合作经济形式之一。", value := .term consumption }
            | PART "等" =>
                model openExamples : Bool := true =>
                  { explanation := "这组合作经济形式是举例，并未封闭分类。"
                    value := .term openExamples }
            | DET "各种" =>
                model allForms : CnLaw.LegalModel.ScopeQuantifier :=
                  .universal =>
                    { explanation := "各种涵盖各合作形式，等保留开放列举。", value := .term allForms }
            | NOUN "形式" =>
                model ways : ObjectId := ⟨"cn.constitution.art8.cooperativeForms"⟩ =>
                    { explanation := "中心词承接开放的合作形式列举。", value := .term ways }
          | PART "的" =>
              model formQualifier : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) :=
                (fun aspect head => ⟨head, aspect⟩) =>
                  { explanation := "形式限定合作经济。", value := .term formQualifier }
        | NOUN "合作" =>
            model cooperationCharacter : ObjectId := ⟨"cn.constitution.art8.cooperationCharacter"⟩ =>
                { explanation := "分类对象须为合作经济，不是所有农村经济。", value := .term cooperationCharacter }
        | NOUN "经济" =>
            model forms : ObjectId := ⟨"cn.constitution.art8.ruralCooperativeEconomy"⟩ =>
              { explanation := "「等」表明形式列举开放，未列明不等于不属于合作经济。",
                value := .term forms }
    | PUNCT "，"
    | AUX "是" =>
        model classifiedAs : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) :=
          (fun subject category => ⟨subject, category⟩) =>
            { explanation := "将合作经济归入本句的所有制类别。", value := .term classifiedAs }
    -- AI 层级原文：名词短语｜社会主义劳动群众集体所有制经济
    | NOUN
      | NOUN "社会主义" =>
          model socialistCharacter : ObjectId := stateNature.ideology =>
              { explanation := "限定所分类到的所有制经济，不推断单项产权。", value := .term socialistCharacter }
      -- AI 层级原文：名词短语·修饰｜劳动群众集体所有制
      | NOUN .adjunction
        | NOUN "劳动群众" =>
            model ownersAsGroup : ObjectId := publicOwnershipFoundation.workersAsGroup =>
                { explanation := "复用第六条的集体来源，非事实上的个人成员。", value := .term ownersAsGroup }
        | NOUN "集体" =>
            model collectiveCharacter : ObjectId := publicOwnershipFoundation.collectiveOwner =>
                { explanation := "复用第六条集体归属，不指认任一现实资产。", value := .term collectiveCharacter }
        | NOUN "所有制" =>
            model category : ObjectId := publicOwnershipFoundation.collectiveOwnership =>
              { explanation := "引用第六条的劳动群众集体所有制；在本句作为被分类经济的所有制性质。",
                value := .term category }
        , { formalization := fun node => use_term publicOwnershipFoundation.collectiveOwnershipTerm => node }
      | NOUN "经济" =>
          model economicCategoryHead : ObjectId := publicOwnershipFoundation.economicDomain =>
              { explanation := "所分类的是经济，不能把属性当作主体资格。", value := .term economicCategoryHead }
      , { description := "界定农村合作经济的所有制类别，不认定个案财产归属。"
          formalization := fun node =>
            model classification : NKind := .definition => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜参加农村集体经济组织的劳动者，有权在法律规定的范围内经营自留地、自留山、家庭副业和饲养自留畜。
  | S boundedRuralRights source 8 "1"
    -- AI 层级原文：名词短语｜参加农村集体经济组织的劳动者
    | NOUN
      -- AI 层级原文：动词短语·修饰｜参加农村集体经济组织的
      | VERB .adjunction
        | VERB "参加" =>
            model root_field participates : ObjectId := ⟨"cn.constitution.art8.participatesInRuralCollective"⟩ =>
              { explanation := "与农村集体经济组织的参加关系，不当然等同现行法上的登记成员身份。",
                value := .term participates }
        -- AI 层级原文：名词短语｜农村集体经济组织
        | NOUN export_term ruralCollectiveOrganizationTerm
          | NOUN "农村" =>
              model rightsRuralScope : ObjectId := ruralOperatingSystem.ruralScope =>
                { explanation := "参加对象限于农村集体经济组织，不等同于住在农村。", value := .term rightsRuralScope }
          | NOUN "集体" =>
              model rightsCollectiveScope : ObjectId := ruralOperatingSystem.collectiveScope =>
                { explanation := "限定组织类别，不直接认定集体成员资格。", value := .term rightsCollectiveScope }
          | NOUN "经济" =>
              model rightsEconomicScope : ObjectId := ruralOperatingSystem.economicScope =>
                { explanation := "指参加关系的经济领域，不能因为是同一个地点就纳入。", value := .term rightsEconomicScope }
          | NOUN "组织" =>
              model rightsOrganizationHead : ObjectId := ruralOperatingSystem.actor =>
                { explanation := "沿用参加关系中的组织类别，实际参加仍须证据。", value := .term rightsOrganizationHead }
          , { description := "参加关系的组织一端；早期版已出现，不把它的定义移到后来新增的第一句。"
              formalization := fun node =>
                model root_field participatingOrganization : ObjectId := boundedRuralRights.rightsOrganizationHead =>
                model participantOrganizationCharacter :
                  (PropertyAttribution ObjectId (ObjectId × ObjectId × ObjectId)) :=
                  ⟨participatingOrganization, (boundedRuralRights.rightsRuralScope,
                    boundedRuralRights.rightsCollectiveScope, boundedRuralRights.rightsEconomicScope)⟩ => node }
        | PART "的" =>
            model participantCondition : ((ObjectId → ObjectId → ObjectId → FactStatus) → ObjectId → ObjectId → ObjectId → FactStatus) :=
              (fun facts worker relation group => facts worker relation group) =>
                { explanation := "参加组织限定权利主体，不能仅据住所认定。", value := .term participantCondition }
      | NOUN "劳动者" =>
          model root_field holder : ObjectId := ⟨"cn.constitution.art8.participatingRuralWorker"⟩ =>
            { explanation := "权利主体是满足修饰条件的劳动者，不是任意农村居住人。",
              value := .term holder }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜有权在法律规定的范围内经营自留地、自留山、家庭副业和饲养自留畜
    | VERB
      | VERB "有权" =>
          model root_field modality : NKind := .right =>
            { explanation := "权利覆盖列举的经营和饲养活动，且受共同范围限制。",
              value := .term modality }
      -- AI 层级原文：动词短语｜在法律规定的范围内经营自留地、自留山、家庭副业和饲养自留畜
      | VERB
        -- AI 层级原文：介词短语·修饰｜在法律规定的范围内
        | ADP .adjunction
          | ADP "在" =>
              model assessWithin :
                ((ObjectId → ObjectId → ObjectId → FactStatus) → ObjectId → ObjectId → ObjectId → FactStatus) :=
                (fun facts scope action object => facts scope action object) =>
                { explanation := "检查所问动作和对象是否落在同一法定范围里，不借用另一项活动的范围证据。",
                  value := .term assessWithin }
          -- AI 层级原文：名词短语｜法律规定的范围
          | NOUN
            -- AI 层级原文：动词短语·修饰｜法律规定的
            | VERB .adjunction
              | NOUN "法律" =>
                  model scopeLaw : ObjectId := ⟨"cn.constitution.art8.applicableScopeLaw"⟩ =>
                    { explanation := "要求核实适用于所问活动的规范，不以一般“合法”标签代替。", value := .term scopeLaw }
              | VERB "规定" =>
                  model scopePrescription : ObjectId := ⟨"cn.constitution.art8.prescribedScope"⟩ =>
                    { explanation := "规范必须确实规定相关活动范围，不能以法源存在代替。", value := .term scopePrescription }
              | PART "的" =>
                  model prescribedBy : (ObjectId → ObjectId → ObjectId → PropertyAttribution ObjectId (ObjectId × ObjectId)) :=
                    (fun law prescription scope => ⟨scope, (law, prescription)⟩) =>
                      { explanation := "法律规定限定范围的规范依据。", value := .term prescribedBy }
            | NOUN "范围" =>
                model statutoryScopeHead : ObjectId := ⟨"cn.constitution.art8.statutoryActivityScope"⟩ =>
                  { explanation := "法定范围须分别核对到动作和对象。", value := .term statutoryScopeHead }
            , { description := "整个「法律规定的范围」来自适用规范，不由本款的活动列表代替。"
                formalization := fun node =>
                  model root_field statutoryScope : ObjectId := boundedRuralRights.statutoryScopeHead =>
                  model root_field scopeBasis : (PropertyAttribution ObjectId (ObjectId × ObjectId)) :=
                    (boundedRuralRights.prescribedBy boundedRuralRights.scopeLaw boundedRuralRights.scopePrescription statutoryScope) => node }
          | ADP "内" =>
              model legallyWithin : (FactStatus → FactStatus → FactStatus) :=
                (fun source membership => source.and membership) =>
                { explanation := "适用法律确有该范围，并且本项活动已核实在范围内；任一不明按三态处理。",
                  value := .term legallyWithin }
          , { description := "同一法定范围限定经营与饲养；不另猜许可或禁止。",
              adjunctDistribution := .distributive }
        -- AI 层级原文：动词短语｜经营自留地、自留山、家庭副业和饲养自留畜
        | VERB
          -- AI 层级原文：动词短语｜经营自留地、自留山、家庭副业
          | VERB
            | VERB "经营" =>
                model root_field operate : ObjectId := ⟨"cn.constitution.art8.householdOperation"⟩ =>
                  { explanation := "本谓语管辖前三个对象，不把饲养归作家庭副业。",
                    value := .term operate }
            -- AI 层级原文：名词短语｜自留地、自留山、家庭副业
            | NOUN collect operationScope
              | NOUN "自留地" export_term retainedPlotTerm =>
                  model root_field land : ObjectId := ⟨"cn.constitution.art8.retainedPlot"⟩ =>
                    { explanation := "经营的对象之一；不从经营权推出土地所有权。",
                      value := .term land }
              | PUNCT "、" []
              | NOUN "自留山" .conj export_term retainedHillTerm =>
                  model root_field hill : ObjectId := ⟨"cn.constitution.art8.retainedHill"⟩ =>
                    { explanation := "与自留地分别列入经营范围。", value := .term hill }
              | PUNCT "、" []
              -- AI 层级原文：名词短语｜家庭副业
              | NOUN .conj export_term householdSidelineTerm
                | NOUN "家庭" .compound =>
                    model sidelineHousehold : ObjectId := ruralOperatingSystem.operationHousehold =>
                      { explanation := "限定副业是家庭副业，不等同于任意经营。", value := .term sidelineHousehold }
                | NOUN "副业" =>
                    model sidelineHead : ObjectId := ⟨"cn.constitution.art8.householdSideline"⟩ =>
                      { explanation := "与自留地、自留山各为经营对象，不把饲养并入这一名词。", value := .term sidelineHead }
                , { description := "经营的第三个对象，不解释为无限范围的营业权。"
                    formalization := fun node =>
                      model root_field sideline : ObjectId := boundedRuralRights.sidelineHead =>
                      model sidelineCharacter : (PropertyAttribution ObjectId ObjectId) :=
                        ⟨sideline, boundedRuralRights.sidelineHousehold⟩ => node }
          | CCONJ "和" =>
              model permittedActivities : (ObjectId → List ObjectId → ObjectId → ObjectId → List (ObjectId × ObjectId)) :=
                (fun operate targets raise animal => targets.map (operate, ·) ++ [(raise, animal)]) =>
                  { explanation := "经营的三项和饲养的一项分别核对，不交叉配对。", value := .term permittedActivities }
          -- AI 层级原文：动词短语｜饲养自留畜
          | VERB .conj
            | VERB "饲养" =>
                model root_field raise : ObjectId := ⟨"cn.constitution.art8.raiseRetainedLivestock"⟩ =>
                  { explanation := "另一谓语；专门作用于后接自留畜。", value := .term raise }
            | NOUN "自留畜" export_term retainedLivestockTerm =>
                model root_field livestock : ObjectId := ⟨"cn.constitution.art8.retainedLivestock"⟩ =>
                  { explanation := "饲养的对象；该权利也受法律规定范围限制。",
                    value := .term livestock }
      , { description := "适用法源、主体条件、经核的法定范围和所列活动都须明确。",
          formalization := fun node =>
            model root_field rule :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus × FactStatus)
                NKind FactStatus) :=
              { applies := fun (inForce, eligible, withinLaw, coveredActivity) =>
                  FactStatus.all [inForce, eligible, withinLaw, coveredActivity]
                blocked := fun _ => .negated
                effect := .right } =>
            model rightFor :
              (FactStatus → (ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → FactStatus) → ObjectId → ObjectId → FactStatus) :=
              (fun force eligible within action target =>
                let pairs := boundedRuralRights.permittedActivities boundedRuralRights.operate
                  (boundedRuralRights.operationScope.map Prod.fst)
                  boundedRuralRights.raise boundedRuralRights.livestock
                if boundedRuralRights.modality == .right then
                  rule.activeStatus (force,
                    boundedRuralRights.participantCondition eligible boundedRuralRights.holder boundedRuralRights.participates
                      boundedRuralRights.participatingOrganization,
                    boundedRuralRights.assessWithin within boundedRuralRights.statutoryScope action target,
                    if pairs.contains (action, target) then .established else .negated)
                else .undetermined) =>
            model rightForScopeSource :
              (FactStatus → (ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → FactStatus) → (ObjectId → ObjectId → ObjectId → FactStatus) →
                ObjectId → ObjectId → FactStatus) :=
              (fun force eligible sourced within action target =>
                rightFor force eligible (fun scope a b =>
                  let basis := boundedRuralRights.scopeBasis
                  boundedRuralRights.legallyWithin
                    (sourced basis.property.1 basis.property.2) (within scope a b)) action target) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜城镇中的手工业、工业、建筑业、运输业、商业、服务业等行业的各种形式的合作经济，都是社会主义劳动群众集体所有制经济。
  | S urbanCooperatives source 8 "2"
    -- AI 层级原文：名词短语｜城镇中的手工业、工业、建筑业、运输业、商业、服务业等行业的各种形式的合作经济
    | NOUN
      -- AI 层级原文：名词短语·修饰｜城镇中的
      | NOUN .adjunction
        | NOUN "城镇" =>
            model root_field urban : ObjectId := ⟨"cn.constitution.art8.urbanArea"⟩ =>
              { explanation := "限定本款分类的城镇语境；不把乡村的旧称或单位类型套入。",
                value := .term urban }
        | ADP "中" =>
            model withinTown : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) :=
              ruralCooperatives.withinArea =>
                { explanation := "限定城镇范围。", value := .term withinTown }
        | PART "的" =>
            model areaRequirement : ((ObjectId → FactStatus) → PropertyAttribution ObjectId ObjectId → FactStatus) :=
              (fun known location => known location.property) =>
                { explanation := "核对分类对象所处地域。", value := .term areaRequirement }
      -- AI 层级原文：名词短语·修饰｜手工业、工业、建筑业、运输业、商业、服务业等行业的
      | NOUN .adjunction
        -- AI 层级原文：名词短语｜手工业、工业、建筑业、运输业、商业、服务业等行业
        | NOUN
          | NOUN "手工业" =>
              model root_field handicrafts : ObjectId := ⟨"cn.constitution.art8.handicrafts"⟩ =>
                { explanation := "城镇合作经济例示涉及的行业之一。", value := .term handicrafts }
          | PUNCT "、" []
          | NOUN "工业" .conj =>
              model root_field industry : ObjectId := ⟨"cn.constitution.art8.industry"⟩ =>
                { explanation := "与手工业等分别列举。", value := .term industry }
          | PUNCT "、" []
          | NOUN "建筑业" .conj =>
              model root_field construction : ObjectId := ⟨"cn.constitution.art8.construction"⟩ =>
                { explanation := "建筑行业中的合作经济是该分类的例子。", value := .term construction }
          | PUNCT "、" []
          | NOUN "运输业" .conj =>
              model root_field transport : ObjectId := ⟨"cn.constitution.art8.transport"⟩ =>
                { explanation := "运输行业中的合作经济是该分类的例子。", value := .term transport }
          | PUNCT "、" []
          | NOUN "商业" .conj =>
              model root_field commerce : ObjectId := ⟨"cn.constitution.art8.commerce"⟩ =>
                { explanation := "商业行业中的合作经济是该分类的例子。", value := .term commerce }
          | PUNCT "、" []
          | NOUN "服务业" .conj =>
              model root_field services : ObjectId := ⟨"cn.constitution.art8.services"⟩ =>
                { explanation := "服务行业中的合作经济是该分类的例子。", value := .term services }
          | PART "等" =>
              model root_field openIndustries : Bool := true =>
                { explanation := "行业列举开放，不因一个行业未列名而直接排除其合作经济。"
                  value := .term openIndustries }
          | NOUN "行业" =>
              model industryDomain : ObjectId := ⟨"cn.constitution.art8.industryDomain"⟩ =>
                { explanation := "行业限定合作经济的活动领域，列举仍开放。", value := .term industryDomain }
        | PART "的" =>
            model industryQualifier : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) :=
              (fun aspect head => ⟨head, aspect⟩) =>
                { explanation := "将行业限定附着到合作经济。", value := .term industryQualifier }
      -- AI 层级原文：名词短语｜各种形式的合作经济
      | NOUN
        -- AI 层级原文：名词短语·修饰｜各种形式的
        | NOUN .adjunction
          | DET "各种" =>
              model allUrbanForms : CnLaw.LegalModel.ScopeQuantifier :=
                ruralCooperatives.allForms =>
                  { explanation := "各种针对合作形式，并非行业清单封闭。", value := .term allUrbanForms }
          | NOUN "形式" =>
              model urbanWays : ObjectId := ruralCooperatives.ways =>
                { explanation := "各种形式是同一分类下的方式，不限制为前款列出的四种。", value := .term urbanWays }
          | PART "的" =>
              model urbanFormQualifier : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) :=
                ruralCooperatives.formQualifier =>
                  { explanation := "各形式限定合作经济。", value := .term urbanFormQualifier }
        | NOUN "合作" =>
            model urbanCooperation : ObjectId := ruralCooperatives.cooperationCharacter =>
              { explanation := "只分类有合作性质的经营体，不把所有城镇企业都归入。", value := .term urbanCooperation }
        | NOUN "经济" =>
            model root_field form : ObjectId := ⟨"cn.constitution.art8.urbanCooperativeEconomy"⟩ =>
              { explanation := "分类的是这些行业中的合作经济形式，不是相关行业的全部经营体。",
                value := .term form }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜都是社会主义劳动群众集体所有制经济
    | VERB
      | ADV "都" =>
          model root_field quantified : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "在本款条件范围内对各种合作形式逐一分类；「等」并不封闭行业。",
              value := .term quantified }
      | AUX "是" =>
          model urbanClassification : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) :=
            ruralCooperatives.classifiedAs =>
              { explanation := "各项合作经济共同归属本句的类别。", value := .term urbanClassification }
      -- AI 层级原文：名词短语｜社会主义劳动群众集体所有制经济
      | NOUN
        | NOUN "社会主义" =>
            model urbanIdeology : ObjectId := stateNature.ideology =>
              { explanation := "修饰分类结果所指的所有制经济，不等同于资产权属认定。", value := .term urbanIdeology }
        -- AI 层级原文：名词短语·修饰｜劳动群众集体所有制
        | NOUN .adjunction
          | NOUN "劳动群众" =>
              model urbanWorkers : ObjectId := publicOwnershipFoundation.workersAsGroup =>
                { explanation := "复用第六条的劳动群众概念，不认定个案成员。", value := .term urbanWorkers }
          | NOUN "集体" =>
              model urbanCollective : ObjectId := publicOwnershipFoundation.collectiveOwner =>
                { explanation := "群体归属不是个人产权证明。", value := .term urbanCollective }
          | NOUN "所有制" =>
              model root_field category : ObjectId := publicOwnershipFoundation.collectiveOwnership =>
                { explanation := "复用第六条的同一所有制性质，不据此认定单个企业的法律登记。"
                  value := .term category }
          , { formalization := fun node => use_term publicOwnershipFoundation.collectiveOwnershipTerm => node }
        | NOUN "经济" =>
            model urbanClassHead : ObjectId := publicOwnershipFoundation.economicDomain =>
              { explanation := "分类结果是经济领域的所有制类别。", value := .term urbanClassHead }
      , { description := "未列名行业不能仅凭不在清单中而排除；仍须核实是城镇合作经济。"
          formalization := fun node =>
            model classification : NKind := .definition =>
            model classifiedFormCharacter :
              (PropertyAttribution ObjectId (ObjectId × ObjectId × ObjectId)) :=
              ⟨urbanCooperatives.form, (urbanCooperatives.industryDomain,
                urbanCooperatives.urbanWays, urbanCooperatives.urbanCooperation)⟩ =>
            model classifiedOwnershipCharacter :
              (PropertyAttribution ObjectId (ObjectId × ObjectId × ObjectId × ObjectId)) :=
              ⟨urbanCooperatives.category, (urbanCooperatives.urbanIdeology, urbanCooperatives.urbanWorkers,
                urbanCooperatives.urbanCollective, urbanCooperatives.urbanClassHead)⟩ =>
            model ownershipFor :
              (Bool → (ObjectId → FactStatus) → FactStatus × Option ObjectId) :=
              (fun isListed verify =>
                let classified := urbanCooperatives.urbanClassification urbanCooperatives.form urbanCooperatives.category
                let status :=
                  if urbanCooperatives.quantified != .universal || urbanCooperatives.allUrbanForms != .universal then .undetermined
                  else if !isListed && !urbanCooperatives.openIndustries then .negated
                  else verify classified.subject
                (status, if status == .established then some classified.property else none)) =>
            model ownershipForIndustryScope :
              (Bool → (ObjectId → FactStatus) → (ObjectId → ObjectId → FactStatus) →
                FactStatus × Option ObjectId) :=
              (fun listed known verify =>
                ownershipFor listed fun form =>
                  let check := fun (row : PropertyAttribution ObjectId ObjectId) => verify row.property row.subject
                  FactStatus.all [urbanCooperatives.areaRequirement known (urbanCooperatives.withinTown urbanCooperatives.urban form),
                    check (urbanCooperatives.industryQualifier urbanCooperatives.industryDomain form),
                    check (urbanCooperatives.urbanFormQualifier urbanCooperatives.urbanWays form),
                    verify urbanCooperatives.urbanCooperation form]) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家保护城乡集体经济组织的合法的权利和利益，鼓励、指导和帮助集体经济的发展。
  | S protectAndSupport source 8 "3"
    | NOUN "国家" =>
        model root_field state : ObjectId := stateNature.subject.id =>
          { explanation := "保护以及促进集体经济发展的共同主体，未指定个案机关。",
            value := .term state }
    -- AI 层级原文：动词短语｜保护城乡集体经济组织的合法的权利和利益，鼓励、指导和帮助集体经济的发展
    | VERB
      -- AI 层级原文：动词短语｜保护城乡集体经济组织的合法的权利和利益
      | VERB
        | VERB "保护" =>
            model root_field protect : ObjectId := ⟨"cn.constitution.art8.protectCollectiveOrganizations"⟩ =>
              { explanation := "保护对象是这些组织的合法权利和合法利益。",
                value := .term protect }
        -- AI 层级原文：名词短语｜城乡集体经济组织的合法的权利和利益
        | NOUN
          -- AI 层级原文：名词短语·修饰｜城乡集体经济组织的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜城乡集体经济组织
            | NOUN
              | NOUN "城乡" =>
                  model territorialScope : ObjectId := ⟨"cn.constitution.art8.urbanAndRuralScope"⟩ =>
                    { explanation := "城乡都纳入，不能以农村范围排除城镇。", value := .term territorialScope }
              | NOUN "集体" =>
                  model protectedCollective : ObjectId := publicOwnershipFoundation.collectiveOwnership =>
                    { explanation := "此处限定组织类型，而不推定某个组织的权利。", value := .term protectedCollective }
              | NOUN "经济" =>
                  model protectedEconomicDomain : ObjectId := publicOwnershipFoundation.economicDomain =>
                    { explanation := "组织必须属于这里所说的集体经济领域。", value := .term protectedEconomicDomain }
              | NOUN "组织" =>
                  model protectionHead : ObjectId := ⟨"cn.constitution.art8.urbanAndRuralCollectiveOrganizations"⟩ =>
                    { explanation := "中心词指应保护的组织类别，不是国有经济。", value := .term protectionHead }
              , { description := "城乡均在保护范围，不等同为某个具名集体组织。"
                  formalization := fun node =>
                    model root_field organizations : ObjectId := protectAndSupport.protectionHead =>
                    model protectedOrganizationCharacter :
                      (PropertyAttribution ObjectId (ObjectId × ObjectId × ObjectId)) :=
                      ⟨organizations, (protectAndSupport.territorialScope,
                        protectAndSupport.protectedCollective, protectAndSupport.protectedEconomicDomain)⟩ => node }
            | PART "的" =>
                model belongingTo : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) :=
                  (fun aspect head => ⟨head, aspect⟩) =>
                    { explanation := "组织是两项保护对象的归属主体。", value := .term belongingTo }
          -- AI 层级原文：形容词短语·修饰｜合法的
          | ADJ .adjunction
            | ADJ "合法" =>
                model root_field lawful : ObjectId := ⟨"cn.constitution.art8.lawfulRightsAndInterests"⟩ =>
                  { explanation := "同时修饰权利和利益；每一项的合法性仍须核对。"
                    value := .term lawful }
            | PART "的" =>
                model lawfulScope : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) :=
                  (fun aspect head => ⟨head, aspect⟩) =>
                    { explanation := "合法分别限定权利和利益。", value := .term lawfulScope }
          -- AI 层级原文：名词短语｜权利和利益
          | NOUN
            | NOUN "权利" =>
                model root_field rights : ObjectId := ⟨"cn.constitution.art8.protectedRights"⟩ =>
                  { explanation := "保护对象之一，不能由其他利益的合法性代替。"
                    value := .term rights }
            | CCONJ "和" =>
                model protectedPair : (ObjectId → ObjectId → List ObjectId) :=
                  (fun rights interests => [rights, interests]) =>
                    { explanation := "权利和利益分项核证。", value := .term protectedPair }
            | NOUN "利益" .conj =>
                model root_field interests : ObjectId := ⟨"cn.constitution.art8.protectedInterests"⟩ =>
                  { explanation := "与权利并列，单独核对合法性。", value := .term interests }
        , { description := "两类保护对象分别核对同一类合法性要求；不把它套到后文的促进发展。"
            formalization := fun node =>
              model protectionFor :
                (FactStatus → (ObjectId → FactStatus) → (ObjectId → ObjectId → FactStatus) →
                  List (ObjectId × ObjectId × FactStatus)) :=
                (fun force belongs verify => (protectAndSupport.protectedPair
                  protectAndSupport.rights protectAndSupport.interests).map fun object =>
                    let owned := protectAndSupport.belongingTo protectAndSupport.organizations object
                    let protectedItem := protectAndSupport.lawfulScope protectAndSupport.lawful owned.subject
                    (protectAndSupport.protect, protectedItem.subject,
                      FactStatus.all [force, belongs owned.property, verify protectedItem.property protectedItem.subject])) => node }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜鼓励、指导和帮助集体经济的发展
      | VERB .conj
        -- AI 层级原文：动词短语｜鼓励、指导和帮助
        | VERB
          | VERB "鼓励" =>
              model root_field encourage : ObjectId := ⟨"cn.constitution.art8.encourageDevelopment"⟩ =>
                { explanation := "促进发展的方式之一，不等于个案给付或奖励权。", value := .term encourage }
          | PUNCT "、" []
          | VERB "指导" .conj =>
              model root_field guide : ObjectId := ⟨"cn.constitution.art8.guideDevelopment"⟩ =>
                { explanation := "促进发展的方式之一，不直接创设指令权限。", value := .term guide }
          | CCONJ "和" =>
              model supportActions : (ObjectId → ObjectId → ObjectId → List ObjectId) :=
                (fun encourage guide assist => [encourage, guide, assist]) =>
                  { explanation := "三个动作共享发展对象。", value := .term supportActions }
          | VERB "帮助" .conj =>
              model root_field assist : ObjectId := ⟨"cn.constitution.art8.assistDevelopment"⟩ =>
                { explanation := "促进发展的方式之一，本句没有设定具体给付数额。", value := .term assist }
        -- AI 层级原文：名词短语｜集体经济的发展
        | NOUN
          -- AI 层级原文：名词短语·修饰｜集体经济的
          | NOUN .adjunction
            | NOUN "集体" =>
                model promotedCollective : ObjectId := publicOwnershipFoundation.collectiveOwnership =>
                  { explanation := "限定扶持对象是集体经济，不把具体组织的合法性条件套过来。", value := .term promotedCollective }
            | NOUN "经济" =>
                model promotionDomain : ObjectId := publicOwnershipFoundation.economicDomain =>
                  { explanation := "被促进的是集体经济，不是任一户的个案权益。", value := .term promotionDomain }
            | PART "的" =>
                model developmentOf : (ObjectId → ObjectId → ObjectId → PropertyAttribution ObjectId (ObjectId × ObjectId)) :=
                  (fun collective domain development => ⟨development, (collective, domain)⟩) =>
                    { explanation := "发展限于集体经济。", value := .term developmentOf }
          | NOUN "发展" =>
              model developmentHead : ObjectId := ⟨"cn.constitution.art8.collectiveEconomicDevelopment"⟩ =>
                { explanation := "发展是鼓励、指导和帮助三个谓语的共同对象。", value := .term developmentHead }
          , { description := "后三项谓语共享集体经济发展这个对象，而不是前一分句的权利和利益。"
              formalization := fun node =>
                model root_field development : ObjectId := protectAndSupport.developmentHead =>
                model developmentCharacter :
                  (PropertyAttribution ObjectId (ObjectId × ObjectId)) :=
                  (protectAndSupport.developmentOf protectAndSupport.promotedCollective protectAndSupport.promotionDomain development) => node }
        , { description := "鼓励、指导、帮助都指向集体经济的发展，不是保护组织权利利益的同一谓语。"
            formalization := fun node =>
              model developmentSupport :
                (List (ObjectRelation Bool (ObjectId ⊕ ObjectId) ObjectId)) :=
                ((protectAndSupport.supportActions protectAndSupport.encourage protectAndSupport.guide protectAndSupport.assist).map
                  (fun action => ⟨fun isState => if isState then .inl protectAndSupport.state
                    else .inr protectAndSupport.development, action⟩)) => node }
      , { description := "国家承担保护和促进职责，两个分支共享主体，保护范围不延伸到发展行为。"
          formalization := fun node =>
            model responsibility : NKind := .duty => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.CollectiveEconomy

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«008-CollectiveEconomy»
import CnLaw.Syntax.SharedAdjunct

open CnLaw CnLaw.Syntax CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.CollectiveEconomy

private def editions : List Edition :=
  [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018]
private def rows := article8.reviewProjection.sentences
private def textOfRight := boundedRuralRights.model.reading.source.quotation
private def paragraphOne (edition : String) := rows.filter fun row =>
  row.source.provision.edition == edition && row.source.provision.paragraph == "1"

#guard ruralCooperatives.classification == .definition
#guard urbanCooperatives.classification == .definition
#guard protectAndSupport.responsibility == .duty
#guard rows.length == 27
#guard ((paragraphOne "1993-03-29")[1]?).any fun row =>
  row.source.quotation == textOfRight && row.legacyDeclarationKey == `boundedRuralRights
#guard ((paragraphOne "1999-03-15")[2]?).any fun row =>
  row.source.quotation == textOfRight && row.legacyDeclarationKey == `boundedRuralRights
#guard ((paragraphOne "1999-03-15")[1]?).any fun row =>
  row.source.quotation != textOfRight && row.legacyDeclarationKey == `ruralCooperatives
#guard ((paragraphOne "1993-03-29")[1]?).map (·.key) !=
  ((paragraphOne "1999-03-15")[2]?).map (·.key)
private def rightsRows := rows.filter (·.source.quotation == textOfRight)
#guard rightsRows.length == 6
#guard rightsRows.all fun row =>
  let edges := row.sharedAdjunctAttachments
  edges.length == 2 && (edges.map (·.target)).eraseDups.length == 2 &&
  edges.all (·.distribution == .distributive)

private def rule := boundedRuralRights.model.expected.rule
#guard rule.activeStatus (.established, .established, .negated, .established) == .negated
#guard rule.activeStatus (.established, .undetermined, .established, .established) == .undetermined
#guard match rule.conclusion (.established, .established, .established, .established) with
  | .ok .right => true
  | _ => false

#guard (ruralCooperatives.modelAt .enacted1982).any (fun m => m.expected.1.length == 2)
#guard (ruralCooperatives.modelAt .amended1993).any (fun m => m.expected.1.length == 1)
#guard (ruralCooperatives.modelAt .amended1999).any (fun m => m.expected.1.isEmpty)
#guard (ruralCooperatives.modelAt .enacted1982).any fun m =>
  let (_, _, _, _, _, scope) := m.expected
  scope.isNone
#guard [Edition.amended1993, .amended1999, .amended2004, .amended2018].all fun edition =>
  (ruralCooperatives.modelAt edition).any fun m =>
    let (_, _, _, _, _, scope) := m.expected
    scope == some ruralCooperatives.ruralContext
#guard ((paragraphOne "1993-03-29")[0]?).any fun row =>
  row.tree.subtrees.any fun node =>
    node.children.map (fun child => String.join ((PhraseStructure.Tree.terminals child).map (·.2))) ==
      ["农村中的", "家庭联产承包为主的责任制和", "生产、供销、信用、消费等各种形式的合作经济"]
#guard (ruralCooperatives.termOccurrencesAt .amended1993).any (fun e =>
  e.declaresTerm && e.spelling == "家庭联产承包为主的责任制")
#guard !(ruralCooperatives.termOccurrencesAt .amended2018).any (fun e =>
  e.declaresTerm && e.spelling == "家庭联产承包为主的责任制")


#guard ruralOperatingSystem.operatingSystem.participants true == .inl ruralOperatingSystem.actor
#guard ruralOperatingSystem.operatingSystem.participants false == .inr ruralOperatingSystem.system
#guard ruralOperatingSystem.operatingSystem.property ==
  (ruralOperatingSystem.implement,
    (ruralOperatingSystem.householdOperation, ruralOperatingSystem.basis), ruralOperatingSystem.integration)
#guard boundedRuralRights.participatingOrganization == ruralOperatingSystem.actor
#guard (boundedRuralRights.termEntries.filter (·.declaresTerm)).any (fun e =>
  e.spelling == "农村集体经济组织" && e.source.provision.edition == "1982-12-04")

#guard [(boundedRuralRights.operate, boundedRuralRights.land),
        (boundedRuralRights.operate, boundedRuralRights.hill),
        (boundedRuralRights.operate, boundedRuralRights.sideline),
        (boundedRuralRights.raise, boundedRuralRights.livestock)].all fun (action, target) =>
  boundedRuralRights.rightFor .established
    (fun holder relation organization =>
      if (holder, relation, organization) ==
          (boundedRuralRights.holder, boundedRuralRights.participates, boundedRuralRights.participatingOrganization)
      then .established else .undetermined)
    (fun scope a t =>
      if scope == boundedRuralRights.statutoryScope && a == action && t == target
      then .established else .undetermined)
    action target == .established
#guard boundedRuralRights.rightFor .established (fun _ _ _ => .established) (fun _ _ _ => .established)
  boundedRuralRights.raise boundedRuralRights.land == .negated
#guard boundedRuralRights.rightFor .established (fun _ _ _ => .established) (fun _ _ _ => .undetermined)
  boundedRuralRights.operate boundedRuralRights.land == .undetermined
#guard boundedRuralRights.rightFor .established (fun _ _ _ => .established) (fun _ _ _ => .undetermined)
  boundedRuralRights.raise boundedRuralRights.livestock == .undetermined
#guard boundedRuralRights.rightFor .established (fun _ _ _ => .undetermined) (fun _ _ _ => .established)
  boundedRuralRights.raise boundedRuralRights.livestock == .undetermined

#guard editions.all fun e =>
  (ruralCooperatives.modelAt e).any (fun m =>
    let (_, _, _, category, openExamples, _) := m.expected
    category == CnLaw.Semantics.Constitution.EconomicSystem.publicOwnershipFoundation.collectiveOwnership &&
    openExamples)
#guard (urbanCooperatives.ownershipFor false (fun key =>
  if key == urbanCooperatives.form then .established else .undetermined)) ==
    (.established, some urbanCooperatives.category)
#guard urbanCooperatives.ownershipFor true (fun _ => .undetermined) == (.undetermined, none)
#guard urbanCooperatives.ownershipFor false (fun _ => .negated) == (.negated, none)

#guard protectAndSupport.protectionFor .established
  (fun group => if group == protectAndSupport.organizations then .established else .undetermined)
  (fun scope goods =>
    if scope == protectAndSupport.lawful && goods == protectAndSupport.rights
    then .established else .undetermined) ==
    [(protectAndSupport.protect, protectAndSupport.rights, .established),
     (protectAndSupport.protect, protectAndSupport.interests, .undetermined)]
#guard protectAndSupport.developmentSupport.map (fun rel =>
  (rel.participants true, rel.participants false, rel.property)) ==
    [(Sum.inl protectAndSupport.state, Sum.inr protectAndSupport.development, protectAndSupport.encourage),
     (Sum.inl protectAndSupport.state, Sum.inr protectAndSupport.development, protectAndSupport.guide),
     (Sum.inl protectAndSupport.state, Sum.inr protectAndSupport.development, protectAndSupport.assist)]

#guard ruralOperatingSystem.organizationCharacter.subject == ruralOperatingSystem.actor
#guard ruralOperatingSystem.householdContractParts.subject == ruralOperatingSystem.householdOperation
#guard ruralOperatingSystem.operationTiers.subject == ruralOperatingSystem.system
#guard ruralOperatingSystem.operationTiers.property.2.1 == 2
#guard ruralOperatingSystem.operationTiers.property.2.2 ==
  [ruralOperatingSystem.unifiedOperation, ruralOperatingSystem.separateOperation]
#guard ruralOperatingSystem.unifiedOperation != ruralOperatingSystem.separateOperation

#guard boundedRuralRights.participantOrganizationCharacter.property ==
  ruralOperatingSystem.organizationCharacter.property
#guard boundedRuralRights.scopeBasis.subject == boundedRuralRights.statutoryScope
open boundedRuralRights in
#guard operationScope == [(land, none), (hill, none), (sideline, some sidelineHousehold)]
#guard boundedRuralRights.sidelineCharacter.subject == boundedRuralRights.sideline
#guard boundedRuralRights.rightForScopeSource .established (fun _ _ _ => .established)
  (fun _ _ => .undetermined) (fun _ _ _ => .established)
  boundedRuralRights.operate boundedRuralRights.sideline == .undetermined
#guard boundedRuralRights.rightForScopeSource .established (fun _ _ _ => .established)
  (fun statute provision =>
    if statute == boundedRuralRights.scopeLaw && provision == boundedRuralRights.scopePrescription
    then .established else .negated)
  (fun _ _ _ => .established) boundedRuralRights.raise boundedRuralRights.livestock == .established

private def ruralHistoricalSlots (edition : Edition) (isCommune isLinkedContract : Bool) : Bool :=
  ((ruralCooperatives.retainedSyntax edition).join).any fun tree =>
    ((ruralCooperatives.communeScopeAtNode tree).join.isSome == isCommune) &&
    ((ruralCooperatives.outputLinkAtNode tree).join.isSome == isLinkedContract) &&
    ((ruralCooperatives.historicContractingAtNode tree).join.isSome == isLinkedContract) &&
    ((ruralCooperatives.priorityAtNode tree).join.isSome == isLinkedContract) &&
    ((ruralCooperatives.waysAtNode tree).join == some ruralCooperatives.ways)

#guard ruralHistoricalSlots .enacted1982 true false
#guard ruralHistoricalSlots .amended1988 true false
#guard ruralHistoricalSlots .amended1993 false true
#guard [Edition.amended1999, .amended2004, .amended2018].all fun e =>
  ruralHistoricalSlots e false false

#guard urbanCooperatives.classifiedFormCharacter.subject == urbanCooperatives.form
#guard urbanCooperatives.classifiedOwnershipCharacter.subject == urbanCooperatives.category
#guard urbanCooperatives.ownershipForIndustryScope false (fun _ => .established)
  (fun _ _ => .established) == (.established, some urbanCooperatives.category)
#guard urbanCooperatives.ownershipForIndustryScope false (fun _ => .established)
  (fun aspect _ => if aspect == urbanCooperatives.urbanCooperation then .undetermined else .established) ==
  (.undetermined, none)
#guard protectAndSupport.protectedOrganizationCharacter.subject == protectAndSupport.organizations
#guard protectAndSupport.developmentCharacter.subject == protectAndSupport.development
#guard protectAndSupport.developmentCharacter.property.1 ==
  protectAndSupport.protectedOrganizationCharacter.property.2.1

private def limitedActions :=
  [(boundedRuralRights.operate, boundedRuralRights.land),
   (boundedRuralRights.operate, boundedRuralRights.hill),
   (boundedRuralRights.operate, boundedRuralRights.sideline),
   (boundedRuralRights.raise, boundedRuralRights.livestock)]
private def onlyScopeFor (record request : CnLaw.Objects.ObjectId × CnLaw.Objects.ObjectId)
    (lawStatus scopeStatus : Organization.FactStatus) :=
  boundedRuralRights.rightForScopeSource .established (fun _ _ _ => .established)
    (fun law prescription =>
      if (law, prescription) == boundedRuralRights.scopeBasis.property then lawStatus else .negated)
    (fun scope act target =>
      if scope == boundedRuralRights.scopeBasis.subject && (act, target) == record then scopeStatus
      else .undetermined)
    request.1 request.2
-- 固定生效及主体条件。跨项记录没有证明力，明确否定仍优先于缺证。
private def states8 : List Organization.FactStatus := [.established, .negated, .undetermined]
#guard limitedActions.eraseDups.length == 4
private def allPairs :=
  [boundedRuralRights.operate, boundedRuralRights.raise].flatMap fun act =>
    [boundedRuralRights.land, boundedRuralRights.hill, boundedRuralRights.sideline,
      boundedRuralRights.livestock].map (act, ·)
#guard allPairs.eraseDups.length == 8
#guard allPairs.all fun record => allPairs.all fun request =>
  states8.all fun law => states8.all fun member =>
    onlyScopeFor record request law member ==
      (if limitedActions.contains request then
        law.and (if record == request then member else .undetermined)
       else .negated)

private def ruralPrinting (e : Edition) : Nat :=
  if [.enacted1982, .amended1988].contains e then 0 else if e == .amended1993 then 1 else 2

#guard editions.all fun e =>
  (ruralCooperatives.modelAt e).any fun m =>
    let (named, examples, forms, category, isOpen, _) := m.expected
    named == (match ruralPrinting e with
      | 0 => [ruralCooperatives.communes, ruralCooperatives.cooperatives]
      | 1 => [ruralCooperatives.responsibility]
      | _ => []) &&
    examples == [ruralCooperatives.production, ruralCooperatives.supply,
      ruralCooperatives.credit, ruralCooperatives.consumption] &&
    examples.eraseDups.length == 4 && isOpen && forms == ruralCooperatives.forms &&
    category == EconomicSystem.publicOwnershipFoundation.collectiveOwnership

-- 「其他」限定后面的合作经济，不能挂在公社、合作社一侧。
#guard ["1982-12-04", "1988-04-12"].all fun date =>
  ((paragraphOne date)[0]?).any fun row =>
    row.tree.subtrees.any fun node =>
      node.children.map (fun child => String.join ((PhraseStructure.Tree.terminals child).map (·.2))) ==
        ["其他", "生产、供销、信用、消费等各种形式的", "合作", "经济"]

#guard editions.all fun requested => editions.all fun supplied =>
  ((ruralCooperatives.retainedSyntax supplied).join).any fun tree =>
    (ruralCooperatives.retainedSource.evaluate requested tree).isSome ==
      (ruralPrinting requested == ruralPrinting supplied)

-- 旧版可无整个「农村中的」。生效后，少一个连接或重复一个连接均不成句。
#guard editions.all fun e =>
  ((ruralCooperatives.retainedSyntax e).join).any fun t =>
    let applicable := ruralPrinting e != 0
    ((ruralCooperatives.withinAreaAtNode t).join.isSome == applicable) &&
    ((ruralCooperatives.qualifyRangeAtNode t).join.isSome == applicable) &&
    (!applicable || [`withinArea, `qualifyRange].all fun key =>
      let edit := fun (copies : Nat) =>
        t.fold fun label (children : List (ClauseTree CnLaw.LegalModel.ReviewTypeBinding)) =>
          RoseTree.node label (children.flatMap fun child =>
            if child.value.cat.anchor.any (·.slot == key) then List.replicate copies child else [child])
      (ruralCooperatives.retainedSource.evaluate e (edit 0)).isNone &&
      (ruralCooperatives.retainedSource.evaluate e (edit 2)).isNone)

-- Keep every token, but move each operative binding into a wrong role.
#guard editions.all fun edition =>
  ((ruralCooperatives.retainedSyntax edition).join).any fun tree =>
    let keys := match ruralPrinting edition with
      | 0 => [`earlyCoordination, `otherCooperatives]
      | 1 => [`historicCoordination, `madePrimary]
      | _ => []
    (ruralCooperatives.retainedSource.evaluate edition tree).isSome &&
      keys.all fun key =>
        let wrong := RoseTree.map (fun label => match label with
          | .terminal category token =>
            let anchor := category.anchor.map fun anchor =>
              if anchor.slot == key then { anchor with role := .sentence } else anchor
            .terminal { category with anchor := anchor } token
          | _ => label) tree
        (PhraseStructure.Tree.terminals wrong).map (·.2.text) ==
            (PhraseStructure.Tree.terminals tree).map (·.2.text) &&
          (ruralCooperatives.retainedSource.evaluate edition wrong).isNone

#guard urbanCooperatives.ownershipForIndustryScope true
  (fun location => if location == urbanCooperatives.urban then .established else .negated)
  (fun aspect subject =>
    if subject == urbanCooperatives.form &&
      [urbanCooperatives.industryDomain, ruralCooperatives.ways, ruralCooperatives.cooperationCharacter].contains aspect
    then .established else .negated) == (.established, some urbanCooperatives.category)
CNLAW-END-TESTS -/
