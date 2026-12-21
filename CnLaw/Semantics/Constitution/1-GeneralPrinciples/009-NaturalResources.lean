import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«006-EconomicSystem»

/-!
# 宪法总纲：自然资源的归属、保护和禁令

区别自然资源的开放列举、依法集体所有的例外、国家的两项义务和对侵占或破坏的禁令。
不以资源名称代替权属证据，也不由禁令推定执法权限或处罚。
-/
namespace CnLaw.Semantics.Constitution.NaturalResources

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature prohibitUndermine)
open CnLaw.Semantics.Constitution.EconomicSystem (publicOwnershipFoundation)

formalized_article article9
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜矿藏、水流、森林、山岭、草原、荒地、滩涂等自然资源，都属于国家所有，即全民所有；由法律规定属于集体所有的森林和山岭、草原、荒地、滩涂除外。
  | S resourceOwnership source 9 "1"
    -- AI 层级原文：从句｜矿藏、水流、森林、山岭、草原、荒地、滩涂等自然资源，都属于国家所有，即全民所有
    | S
      -- AI 层级原文：名词短语｜矿藏、水流、森林、山岭、草原、荒地、滩涂等自然资源
      | NOUN
        -- AI 层级原文：名词短语·修饰｜矿藏、水流、森林、山岭、草原、荒地、滩涂等
        | NOUN .adjunction
          | NOUN "矿藏" =>
              model root_field mineralDeposit : ObjectId := ⟨"cn.constitution.art9.mineralDeposit"⟩ =>
                { explanation := "本句列出的自然资源例子；个案仍须核对类别。"
                  value := .term mineralDeposit }
          | PUNCT "、" []
          | NOUN "水流" .conj =>
              model root_field waters : ObjectId := ⟨"cn.constitution.art9.waters"⟩ =>
                { explanation := "本句列出的自然资源例子；个案仍须核对类别。"
                  value := .term waters }
          | PUNCT "、" []
          | NOUN "森林" .conj =>
              model root_field forest : ObjectId := ⟨"cn.constitution.art9.forest"⟩ =>
                { explanation := "本句列出的自然资源例子；个案仍须核对类别。"
                  value := .term forest }
          | PUNCT "、" []
          | NOUN "山岭" .conj =>
              model root_field mountain : ObjectId := ⟨"cn.constitution.art9.mountain"⟩ =>
                { explanation := "本句列出的自然资源例子；个案仍须核对类别。"
                  value := .term mountain }
          | PUNCT "、" []
          | NOUN "草原" .conj =>
              model root_field grassland : ObjectId := ⟨"cn.constitution.art9.grassland"⟩ =>
                { explanation := "本句列出的自然资源例子；个案仍须核对类别。"
                  value := .term grassland }
          | PUNCT "、" []
          | NOUN "荒地" .conj =>
              model root_field wasteland : ObjectId := ⟨"cn.constitution.art9.wasteland"⟩ =>
                { explanation := "本句列出的自然资源例子；个案仍须核对类别。"
                  value := .term wasteland }
          | PUNCT "、" []
          | NOUN "滩涂" .conj =>
              model root_field tidalFlat : ObjectId := ⟨"cn.constitution.art9.tidalFlat"⟩ =>
                { explanation := "本句列出的自然资源例子；个案仍须核对类别。"
                  value := .term tidalFlat }
          | PART "等" =>
              model root_field openExamples : Bool := true =>
                { explanation := "开放列举，未列名不等于不属自然资源。", value := .term openExamples }
          , { description := "具体资源是否属于本条范围，仍须有分类证据。" }
        -- AI 层级原文：名词短语｜自然资源
        | NOUN export_term naturalResourcesTerm
          | ADJ "自然" =>
              model root_field naturalCharacter : ObjectId := ⟨"cn.constitution.art9.naturalCharacter"⟩ =>
                { explanation := "限定这里所指的资源类别，不把所有财产都并入。", value := .term naturalCharacter }
          | NOUN "资源" =>
              model resourceHead : ObjectId := ⟨"cn.constitution.art9.naturalResources"⟩ =>
                { explanation := "中心词统摄原文开放列举，不直接认定资产权属。", value := .term resourceHead }
          , { description := "归属、利用和禁令所指的类别；不由此确认某项资产的权属。"
              formalization := fun node =>
                model root_field resources : ObjectId := resourceOwnership.resourceHead =>
                model resourceCharacter : (PropertyAttribution ObjectId ObjectId) :=
                  ⟨resources, resourceOwnership.naturalCharacter⟩ => node }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜都属于国家所有，即全民所有
      | VERB
        | ADV "都" =>
            model root_field quantified : CnLaw.LegalModel.ScopeQuantifier := .universal =>
              { explanation := "逐一覆盖本句范围中的资源；同时保留后面的集体例外。"
                value := .term quantified }
        | VERB "属于" =>
            model defaultRelation : ObjectId := ⟨"cn.constitution.art9.belongsByDefault"⟩ =>
              { explanation := "表达一般归属，仍受后面的法定例外限定。", value := .term defaultRelation }
        -- AI 层级原文：名词短语｜国家所有
        | NOUN
          | NOUN "国家" =>
              model root_field state : ObjectId := stateNature.subject.id =>
                { explanation := "国家所有在本句由「即全民所有」说明。", value := .term state }
          | NOUN "所有" =>
              model stateOwnerMode : ObjectId := ⟨"cn.constitution.art9.stateOwnership"⟩ =>
                { explanation := "国家所有是本句的默认归属，由后面的全民所有说明。", value := .term stateOwnerMode }
        | PUNCT "，"
        | ADV "即" =>
            model explicates :
              (ObjectId → ObjectId → ObjectId → PropertyAttribution (ObjectId × ObjectId) ObjectId) :=
              (fun owner legalMode publicMode => ⟨(owner, legalMode), publicMode⟩) =>
              { explanation := "全民所有说明国家所有的性质，不增加第二个并列所有人。",
                value := .term explicates }
        -- AI 层级原文：名词短语｜全民所有
        | NOUN .appos
          | NOUN "全民" =>
              model allPeople : ObjectId := publicOwnershipFoundation.allPeopleOwner =>
                { explanation := "归属在本句由国家所有说明，不等于另一个并列所有人。", value := .term allPeople }
          | NOUN "所有" =>
              model allOwnedMode : ObjectId := publicOwnershipFoundation.ownershipByAll =>
                { explanation := "沿用第六条所有制概念，句中用来说明国家所有。", value := .term allOwnedMode }
          , { formalization := fun node => use_term publicOwnershipFoundation.ownershipByAllTerm =>
                model root_field ownershipByAll : ObjectId := resourceOwnership.allOwnedMode => node }
        , { description := "「全民所有」同位说明本句中的国家所有，不增加并列所有人。"
            formalization := fun node =>
              model classification : NKind := .definition =>
              model defaultOwnershipExplanation :
                (PropertyAttribution (ObjectId × ObjectId) ObjectId) :=
                (resourceOwnership.explicates resourceOwnership.state resourceOwnership.stateOwnerMode
                  resourceOwnership.ownershipByAll) =>
              model defaultOwner : (PropertyAttribution ObjectId ObjectId) :=
                ⟨defaultOwnershipExplanation.subject.1, defaultOwnershipExplanation.property⟩ =>
              model defaultOwnershipCharacter :
                (PropertyAttribution ObjectId (ObjectId × ObjectId × ObjectId × ObjectId)) :=
                ⟨defaultOwnershipExplanation.subject.1, (resourceOwnership.defaultRelation,
                  defaultOwnershipExplanation.subject.2, resourceOwnership.allPeople,
                  defaultOwnershipExplanation.property)⟩ => node }
    | PUNCT "；"
    -- AI 层级原文：从句｜由法律规定属于集体所有的森林和山岭、草原、荒地、滩涂除外
    | S
      -- AI 层级原文：名词短语｜由法律规定属于集体所有的森林和山岭、草原、荒地、滩涂
      | NOUN
        -- AI 层级原文：动词短语·修饰｜由法律规定属于集体所有的
        | VERB .adjunction
          -- AI 层级原文：介词短语·修饰｜由法律
          | ADP .adjunction
            | ADP "由" =>
                model prescribedBy : ((ObjectId → ObjectId → FactStatus) → ObjectId → ObjectId → FactStatus) :=
                  (fun evidence statute prescription => evidence statute prescription) =>
                  { explanation := "法定例外须核对适用法律及其规定，不仅核对资源类别或所有权。",
                    value := .term prescribedBy }
            | NOUN "法律" =>
                model collectiveLaw : ObjectId := ⟨"cn.constitution.art9.collectiveExceptionLaw"⟩ =>
                  { explanation := "本键核对规定该项资源集体所有的适用法源，不借第五条与行政法规并列的分类键推定适用性。", value := .term collectiveLaw }
          | VERB "规定" =>
              model collectivePrescription : ObjectId := ⟨"cn.constitution.art9.prescribesCollectiveException"⟩ =>
                { explanation := "需要法律确实规定集体所有，非仅出现集体管理。", value := .term collectivePrescription }
          -- AI 层级原文：动词短语｜属于集体所有
          | VERB
            | VERB "属于" =>
                model exceptionRelation : ObjectId := ⟨"cn.constitution.art9.belongsCollectively"⟩ =>
                  { explanation := "例外仍是权属判断，不同于经营或使用。", value := .term exceptionRelation }
            -- AI 层级原文：名词短语｜集体所有
            | NOUN
              | NOUN "集体" =>
                  model collectiveHolder : ObjectId := publicOwnershipFoundation.collectiveOwner =>
                    { explanation := "限定集体这一归属端，不由类别推定个案所有主体。", value := .term collectiveHolder }
              | NOUN "所有" =>
                  model collectiveModeHead : ObjectId := ⟨"cn.constitution.art9.legallyCollectiveOwnership"⟩ =>
                    { explanation := "这里只表达法定集体所有，不能以承包或管理代替。", value := .term collectiveModeHead }
              , { description := "是依法认定的集体所有，不由资源名称或经营方式推定。"
                  formalization := fun node =>
                    model root_field collectiveOwnerMode : ObjectId := resourceOwnership.collectiveModeHead =>
                    model collectiveOwnershipCharacter :
                      (PropertyAttribution ObjectId (ObjectId × ObjectId)) :=
                      ⟨collectiveOwnerMode, (resourceOwnership.exceptionRelation, resourceOwnership.collectiveHolder)⟩ =>
                      node }
          | PART "的" =>
              model byLaw : (FactStatus → FactStatus → FactStatus) :=
                FactStatus.and =>
                  { explanation := "法律依据与集体所有证据共同限定例外。", value := .term byLaw }
        -- AI 层级原文：名词短语｜森林和山岭、草原、荒地、滩涂
        | NOUN
          | NOUN "森林" =>
              model root_field exceptionForest : ObjectId := resourceOwnership.forest =>
                { explanation := "复用前句的资源类别；这一类只有依法集体所有才除外。"
                  value := .term exceptionForest }
          | CCONJ "和" =>
              model exceptionKinds : (FactStatus → FactStatus → FactStatus) :=
                FactStatus.or =>
                  { explanation := "就一项资源核查，五类中任一类均可进入例外审查。", value := .term exceptionKinds }
          | NOUN "山岭" .conj =>
              model root_field exceptionMountain : ObjectId := resourceOwnership.mountain =>
                { explanation := "复用前句的资源类别；这一类只有依法集体所有才除外。"
                  value := .term exceptionMountain }
          | PUNCT "、" []
          | NOUN "草原" .conj =>
              model root_field exceptionGrassland : ObjectId := resourceOwnership.grassland =>
                { explanation := "复用前句的资源类别；这一类只有依法集体所有才除外。"
                  value := .term exceptionGrassland }
          | PUNCT "、" []
          | NOUN "荒地" .conj =>
              model root_field exceptionWasteland : ObjectId := resourceOwnership.wasteland =>
                { explanation := "复用前句的资源类别；这一类只有依法集体所有才除外。"
                  value := .term exceptionWasteland }
          | PUNCT "、" []
          | NOUN "滩涂" .conj =>
              model root_field exceptionTidalFlat : ObjectId := resourceOwnership.tidalFlat =>
                { explanation := "复用前句的资源类别；这一类只有依法集体所有才除外。"
                  value := .term exceptionTidalFlat }
        , { description := "依法认定集体所有的限定覆盖所列五类；不是只有森林带这个限定。" }
      | VERB "除外" =>
          model root_field ownership :
            ((FactStatus × FactStatus × FactStatus) → FactStatus × FactStatus) :=
            (fun (inScopeResource, listedType, collectiveByLaw) =>
              let exception := listedType.and collectiveByLaw
              (inScopeResource.and exception.not, inScopeResource.and exception)) =>
            { explanation := "输入是属本句范围的资源、属例外五类、依法确认集体所有；输出依次为默认归属与集体例外。",
              value := .term ownership }
      , { description := "只用例外组实际绑定的五类；类别和依法确认权属是两个证据。"
          formalization := fun node =>
            model ownershipFor :
              ((ObjectId → FactStatus) → (ObjectId → FactStatus) → FactStatus × FactStatus) :=
              (fun classify rights =>
                let common := classify resourceOwnership.resources
                let listed := ([
                  resourceOwnership.mineralDeposit, resourceOwnership.waters, resourceOwnership.forest,
                  resourceOwnership.mountain, resourceOwnership.grassland, resourceOwnership.wasteland,
                  resourceOwnership.tidalFlat].map classify).foldl FactStatus.or .negated
                let scope := if resourceOwnership.openExamples then common else common.and listed
                let excepted := ([
                  resourceOwnership.exceptionForest, resourceOwnership.exceptionMountain,
                  resourceOwnership.exceptionGrassland, resourceOwnership.exceptionWasteland,
                  resourceOwnership.exceptionTidalFlat].map classify).foldl resourceOwnership.exceptionKinds .negated
                if resourceOwnership.quantified == .universal then
                  resourceOwnership.ownership
                    (scope, excepted, rights resourceOwnership.collectiveOwnerMode)
                else (.undetermined, .undetermined)) =>
            model ownershipForLegalBasis :
              ((ObjectId → FactStatus) → (ObjectId → ObjectId → FactStatus) →
                (ObjectId → FactStatus) → FactStatus × FactStatus) :=
              (fun classify proveLaw rights =>
                ownershipFor classify fun mode =>
                  resourceOwnership.byLaw
                    (resourceOwnership.prescribedBy proveLaw
                      resourceOwnership.collectiveLaw resourceOwnership.collectivePrescription)
                    (rights mode)) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家保障自然资源的合理利用，保护珍贵的动物和植物。
  | S protectResources source 9 "2"
    | NOUN "国家" =>
        model root_field state : ObjectId := stateNature.subject.id =>
          { explanation := "两项职责共用主体；本句不分派给特定机关。", value := .term state }
    -- AI 层级原文：动词短语｜保障自然资源的合理利用，保护珍贵的动物和植物
    | VERB
      -- AI 层级原文：动词短语｜保障自然资源的合理利用
      | VERB
        | VERB "保障" =>
            model root_field guarantee : NKind := .duty =>
              { explanation := "保障合理利用是国家职责，不等于发给某次利用的许可。"
                value := .term guarantee }
        -- AI 层级原文：名词短语｜自然资源的合理利用
        | NOUN
          -- AI 层级原文：名词短语·修饰｜自然资源的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜自然资源
            | NOUN
              | ADJ "自然" =>
                  model protectedNatural : ObjectId := resourceOwnership.naturalCharacter =>
                    { explanation := "复用本条限定自然资源的性质，不将其他对象纳入。", value := .term protectedNatural }
              | NOUN "资源" =>
                  model protectedResourceHead : ObjectId := resourceOwnership.resources =>
                    { explanation := "复用本条的自然资源类别。", value := .term protectedResourceHead }
              , { formalization := fun node => use_term resourceOwnership.naturalResourcesTerm =>
                    model root_field resources : ObjectId := protectResources.protectedResourceHead =>
                    model protectedResourceCharacter : (PropertyAttribution ObjectId ObjectId) :=
                      ⟨resources, protectResources.protectedNatural⟩ => node }
            | PART "的" =>
                model useOf : (ObjectId → ObjectId → ObjectId → PropertyAttribution ObjectId (ObjectId × ObjectId)) :=
                  (fun resource action quality => ⟨resource, (action, quality)⟩) =>
                    { explanation := "资源是合理利用的对象。", value := .term useOf }
          -- AI 层级原文：动词短语｜合理利用
          | VERB
            | ADJ "合理" .amod =>
                model reasonableness : ObjectId := ⟨"cn.constitution.art9.reasonableUseQuality"⟩ =>
                  { explanation := "限定利用的方式是否合理，不由此发放利用许可。", value := .term reasonableness }
            | VERB "利用" =>
                model useAction : ObjectId := ⟨"cn.constitution.art9.useNaturalResources"⟩ =>
                  { explanation := "与合理性共同构成职责对象，个案行为仍须判断。", value := .term useAction }
            , { description := "把合理利用作为职责对象；本句不授权具体利用。"
                formalization := fun node =>
                  model root_field reasonableUse :
                    (CnLaw.RulePair.Rule (FactStatus × FactStatus) NKind FactStatus) :=
                    { applies := fun (inScope, resource) => inScope.and resource
                      blocked := fun _ => .negated
                      effect := .duty } =>
                  model reasonableUseTarget : (PropertyAttribution ObjectId (ObjectId × ObjectId)) :=
                    (protectResources.useOf protectResources.resources protectResources.useAction protectResources.reasonableness) => node }
        , { description := "用同一自然资源类别的证据判断保障义务。"
            formalization := fun node =>
              model reasonableUseFor : (FactStatus → (ObjectId → FactStatus) → FactStatus) :=
                (fun force check =>
                  if protectResources.guarantee == .duty then
                    protectResources.reasonableUse.activeStatus (force, check protectResources.resources)
                  else .undetermined) => node }
      | PUNCT "，" []
      -- AI 层级原文：动词短语｜保护珍贵的动物和植物
      | VERB .conj
        | VERB "保护" =>
            model root_field protection : NKind := .duty =>
              { explanation := "对珍贵动植物的保护职责，不从中推断被指定的执法机关。"
                value := .term protection }
        -- AI 层级原文：名词短语｜珍贵的动物和植物
        | NOUN
          -- AI 层级原文：形容词短语·修饰｜珍贵的
          | ADJ .adjunction
            | ADJ "珍贵" =>
                model root_field precious : ObjectId := ⟨"cn.constitution.art9.preciousSpeciesQualifier"⟩ =>
                  { explanation := "共同限定动物和植物；类别证据不代替珍贵性证据。"
                    value := .term precious }
            | PART "的" =>
                model qualifiedSpecies : (FactStatus → FactStatus → FactStatus) :=
                  FactStatus.and =>
                    { explanation := "珍贵性须就所查对象证明。", value := .term qualifiedSpecies }
          -- AI 层级原文：名词短语｜动物和植物
          | NOUN
            | NOUN "动物" =>
                model root_field animal : ObjectId := ⟨"cn.constitution.art9.animal"⟩ =>
                  { explanation := "所列保护对象类别之一；还须核对珍贵性。", value := .term animal }
            | CCONJ "和" =>
                model speciesKinds : (FactStatus → FactStatus → FactStatus) :=
                  FactStatus.or =>
                    { explanation := "两类均受保护，不要求同一对象兼属两类。", value := .term speciesKinds }
            | NOUN "植物" .conj =>
                model root_field plant : ObjectId := ⟨"cn.constitution.art9.plant"⟩ =>
                  { explanation := "所列保护对象类别之一；同样核对珍贵性。", value := .term plant }
          , { description := "「珍贵」共同限定动物和植物。", formalization := fun node =>
              model root_field preserve :
                (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
                { applies := fun (inScope, animal, plant, precious) =>
                    inScope.and (protectResources.qualifiedSpecies (protectResources.speciesKinds animal plant) precious)
                  blocked := fun _ => .negated
                  effect := .duty } =>
              model preserveFor :
                (FactStatus → (ObjectId → FactStatus) → (ObjectId → FactStatus) → FactStatus) :=
                (fun force classify qualifier =>
                  if protectResources.protection == .duty then
                    preserve.activeStatus (force, classify protectResources.animal,
                      classify protectResources.plant, qualifier protectResources.precious)
                  else .undetermined) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜禁止任何组织或者个人用任何手段侵占或者破坏自然资源。
  | S prohibitEncroachment source 9 "2"
    -- AI 层级原文：动词短语｜禁止任何组织或者个人用任何手段侵占或者破坏自然资源
    | VERB
      | VERB "禁止" =>
          model root_field modality : NKind := .prohibition =>
            { explanation := "禁止所列的两类行为；不由禁令自动推出处罚或授权。"
              value := .term modality }
      -- AI 层级原文：从句｜任何组织或者个人用任何手段侵占或者破坏自然资源
      | S
        -- AI 层级原文：名词短语｜任何组织或者个人
        | NOUN
          | DET "任何" .det =>
              model root_field anyone : CnLaw.LegalModel.ScopeQuantifier := .universal =>
                { explanation := "不预先排除任何组织或个人；实际主体须核实。"
                  value := .term anyone }
          -- AI 层级原文：名词短语｜组织或者个人
          | NOUN
            | NOUN "组织" =>
                use_term prohibitUndermine.organizationTerm =>
                  model root_field organization : ObjectId := ⟨"cn.constitution.art9.organizations"⟩ =>
                    { explanation := "组织分支；不把前条某一限缩解释自动搬来。"
                      value := .term organization }
            | CCONJ "或者" =>
                model eitherActor : (FactStatus → FactStatus → FactStatus) :=
                  FactStatus.or =>
                    { explanation := "组织与个人任一分支均可满足主体条件。", value := .term eitherActor }
            | NOUN "个人" .conj =>
                use_term prohibitUndermine.personTerm =>
                  model root_field person : ObjectId := ⟨"cn.constitution.art9.persons"⟩ =>
                    { explanation := "个人分支；不以组织条件代替。", value := .term person }
        -- AI 层级原文：动词短语｜用任何手段侵占或者破坏自然资源
        | VERB
          -- AI 层级原文：介词短语·修饰｜用任何手段
          | ADP .adjunction
            | ADP "用" =>
                model byMeans :
                  (ObjectId → List ObjectId → PropertyAttribution ObjectId (List ObjectId)) :=
                  (fun manner actions => ⟨manner, actions⟩) =>
                  { explanation := "把不限种类的手段同时挂接到侵占、破坏，不另添特定手段要件。",
                    value := .term byMeans }
            -- AI 层级原文：名词短语｜任何手段
            | NOUN
              | DET "任何" =>
                  model root_field anyMeans : CnLaw.LegalModel.ScopeQuantifier := .universal =>
                    { explanation := "不限定特定手段，同时覆盖侵占与破坏。", value := .term anyMeans }
              | NOUN "手段" =>
                  model meansScope : ObjectId := ⟨"cn.constitution.art9.anyMeansScope"⟩ =>
                    { explanation := "与「任何」合用，不把侵占或破坏限缩为某类手段。", value := .term meansScope }
            , { description := "「任何手段」共辖侵占和破坏；不增加限于某种手段的条件。",
                adjunctDistribution := .distributive }
          -- AI 层级原文：动词短语｜侵占或者破坏
          | VERB
            | VERB "侵占" =>
                model root_field encroach : ObjectId := ⟨"cn.constitution.art9.encroachResources"⟩ =>
                  { explanation := "侵占是一个独立分支；不从该词推出个案定性。"
                    value := .term encroach }
            | CCONJ "或者" =>
                model eitherAction : (FactStatus → FactStatus → FactStatus) :=
                  FactStatus.or =>
                    { explanation := "侵占或破坏任一行为均落入禁止范围。", value := .term eitherAction }
            | VERB "破坏" .conj =>
                model root_field damage : ObjectId := ⟨"cn.constitution.art9.damageResources"⟩ =>
                  { explanation := "破坏是另一分支；不要求侵占同时发生。"
                    value := .term damage }
          -- AI 层级原文：名词短语｜自然资源
          | NOUN
            | ADJ "自然" =>
                model prohibitedNatural : ObjectId := resourceOwnership.naturalCharacter =>
                  { explanation := "复用本条限定自然资源的性质，不将其他对象纳入。", value := .term prohibitedNatural }
            | NOUN "资源" =>
                model prohibitedResourceHead : ObjectId := resourceOwnership.resources =>
                  { explanation := "复用本条的自然资源类别。", value := .term prohibitedResourceHead }
            , { formalization := fun node => use_term resourceOwnership.naturalResourcesTerm =>
                model root_field resources : ObjectId := prohibitEncroachment.prohibitedResourceHead =>
                    model prohibitedResourceCharacter : (PropertyAttribution ObjectId ObjectId) :=
                      ⟨resources, prohibitEncroachment.prohibitedNatural⟩ => node }
      , { description := "主体与行为各为析取，资源和法源适用性仍须证据；不推出处罚或执行的授权。",
          formalization := fun node =>
            model root_field rule :
              (CnLaw.RulePair.Rule
                (FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
              { applies := fun (inScope, organization, person, encroaches, damages, resource) =>
                  inScope.and ((prohibitEncroachment.eitherActor organization person).and
                    ((prohibitEncroachment.eitherAction encroaches damages).and resource))
                blocked := fun _ => .negated
                effect := .prohibition } =>
            model prohibitedMeans : (PropertyAttribution ObjectId (List ObjectId)) :=
              (prohibitEncroachment.byMeans prohibitEncroachment.meansScope
                [prohibitEncroachment.encroach, prohibitEncroachment.damage]) =>
            model prohibitionFor :
              (FactStatus → (ObjectId → FactStatus) → (ObjectId → FactStatus) →
                (ObjectId → ObjectId → FactStatus) → FactStatus) :=
              (fun force subject resource action =>
                if prohibitEncroachment.modality == .prohibition &&
                   prohibitEncroachment.anyone == .universal &&
                   prohibitEncroachment.anyMeans == .universal &&
                   prohibitedMeans.subject == prohibitEncroachment.meansScope &&
                   prohibitedMeans.property ==
                     [prohibitEncroachment.encroach, prohibitEncroachment.damage] then
                  rule.activeStatus
                    (force, subject prohibitEncroachment.organization, subject prohibitEncroachment.person,
                     action prohibitEncroachment.encroach prohibitEncroachment.resources,
                     action prohibitEncroachment.damage prohibitEncroachment.resources,
                     resource prohibitEncroachment.resources)
                else .undetermined) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.NaturalResources

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«009-NaturalResources»
import CnLaw.Syntax.SharedAdjunct

open CnLaw CnLaw.Organization CnLaw.Syntax CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.NaturalResources

private def rows := article9.reviewProjection.sentences
#guard rows.length == 18
#guard (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard (rows.filter (·.source.provision.paragraph == "1")).length == 6
#guard (rows.filter (·.source.provision.paragraph == "2")).length == 12

private def ownership := resourceOwnership.model.expected.ownership
#guard ownership (.established, .established, .established) == (.negated, .established)
#guard ownership (.established, .established, .negated) == (.established, .negated)
#guard ownership (.established, .established, .undetermined) == (.undetermined, .undetermined)
#guard ownership (.established, .negated, .undetermined) == (.established, .negated)
#guard ownership (.negated, .established, .established) == (.negated, .negated)

private def reasonableUse := protectResources.model.expected.reasonableUse
private def preserve := protectResources.model.expected.preserve
#guard reasonableUse.effect == .duty
#guard reasonableUse.activeStatus (.established, .undetermined) == .undetermined
#guard preserve.effect == .duty
#guard preserve.activeStatus (.established, .established, .negated, .established) == .established
#guard preserve.activeStatus (.established, .negated, .established, .established) == .established
#guard preserve.activeStatus (.established, .negated, .established, .negated) == .negated

private def rule := prohibitEncroachment.model.expected.rule
#guard rule.effect == .prohibition
#guard rule.activeStatus (.established, .established, .negated, .established, .negated, .established)
  == .established
#guard rule.activeStatus (.established, .negated, .established, .negated, .established, .established)
  == .established
#guard rule.activeStatus (.undetermined, .established, .negated, .established, .negated, .established)
  == .undetermined
#guard rule.activeStatus (.established, .established, .negated, .negated, .negated, .established)
  == .negated

#guard protectResources.model.expected.resources == resourceOwnership.model.expected.resources
#guard prohibitEncroachment.model.expected.resources == resourceOwnership.model.expected.resources

#guard resourceOwnership.defaultOwner.subject == resourceOwnership.state
#guard resourceOwnership.defaultOwner.property ==
  CnLaw.Semantics.Constitution.EconomicSystem.publicOwnershipFoundation.ownershipByAll
#guard (resourceOwnership.termEntries.filter (·.declaresTerm)).any (·.spelling == "自然资源")

#guard [resourceOwnership.forest, resourceOwnership.mountain, resourceOwnership.grassland,
  resourceOwnership.wasteland, resourceOwnership.tidalFlat].all fun kind =>
    resourceOwnership.ownershipFor
      (fun key => if key == resourceOwnership.resources || key == kind then .established else .negated)
      (fun key => if key == resourceOwnership.collectiveOwnerMode then .established else .undetermined)
      == (.negated, .established)
#guard [resourceOwnership.mineralDeposit, resourceOwnership.waters].all fun kind =>
    resourceOwnership.ownershipFor
      (fun key => if key == resourceOwnership.resources || key == kind then .established else .negated)
      (fun _ => .established) == (.established, .negated)
#guard resourceOwnership.ownershipFor
  (fun key => if key == resourceOwnership.resources || key == resourceOwnership.forest
    then .established else .negated)
  (fun _ => .undetermined) == (.undetermined, .undetermined)
#guard resourceOwnership.ownershipFor
  (fun key => if key == resourceOwnership.resources then .established else .negated)
  (fun _ => .negated) == (.established, .negated)

#guard protectResources.reasonableUseFor .established (fun key =>
  if key == resourceOwnership.resources then .established else .undetermined) == .established
#guard [protectResources.animal, protectResources.plant].all (fun kind =>
  protectResources.preserveFor .established
    (fun key => if key == kind then .established else .negated)
    (fun key => if key == protectResources.precious then .established else .undetermined)
    == .established)
#guard protectResources.preserveFor .established
  (fun key => if key == protectResources.plant then .established else .negated)
  (fun _ => .undetermined) == .undetermined
#guard protectResources.preserveFor .established
  (fun _ => .negated) (fun _ => .established) == .negated

#guard [prohibitEncroachment.organization, prohibitEncroachment.person].all fun actor =>
  [prohibitEncroachment.encroach, prohibitEncroachment.damage].all fun mode =>
    prohibitEncroachment.prohibitionFor .established
      (fun key => if key == actor then .established else .negated)
      (fun key => if key == resourceOwnership.resources then .established else .undetermined)
      (fun act target =>
        if act == mode && target == resourceOwnership.resources then .established else .negated)
      == .established
#guard prohibitEncroachment.prohibitionFor .established
  (fun key => if key == prohibitEncroachment.person then .established else .negated)
  (fun _ => .undetermined) (fun _ _ => .established) == .undetermined
#guard prohibitEncroachment.prohibitionFor .established (fun _ => .negated)
  (fun _ => .established) (fun _ _ => .established) == .negated

private def childrenHave (row : SentenceProjection) (whole : String) (parts : List String) : Bool :=
  let spell := fun node => String.join ((PhraseStructure.Tree.terminals node).map (·.2))
  row.tree.subtrees.any (fun node => spell node == whole &&
    parts.all (fun part => node.children.any (fun child => spell child == part)))
#guard (rows.filter (·.source.provision.paragraph == "1")).all fun row =>
  childrenHave row "由法律规定属于集体所有的森林和山岭、草原、荒地、滩涂"
    ["由法律规定属于集体所有的", "森林和山岭、草原、荒地、滩涂"]
#guard (rows.filter (·.source.quotation.startsWith "国家保障")).all fun row =>
  childrenHave row "珍贵的动物和植物" ["珍贵的", "动物和植物"]
#guard (rows.filter (·.source.quotation.startsWith "禁止")).all fun row =>
  childrenHave row "用任何手段侵占或者破坏自然资源" ["用任何手段", "侵占或者破坏", "自然资源"]

private def forestEvidence (key : CnLaw.Objects.ObjectId) :=
  if key == resourceOwnership.resources || key == resourceOwnership.forest
  then FactStatus.established else .negated

#guard resourceOwnership.ownershipForLegalBasis forestEvidence
  (fun _ _ => .undetermined) (fun _ => .established) == (.undetermined, .undetermined)
#guard resourceOwnership.ownershipForLegalBasis forestEvidence
  (fun law relation =>
    if law == resourceOwnership.collectiveLaw && relation == resourceOwnership.collectivePrescription
    then .established else .negated)
  (fun key => if key == resourceOwnership.collectiveOwnerMode then .established else .negated) ==
  (.negated, .established)

#guard protectResources.protectedResourceCharacter.property ==
  resourceOwnership.resourceCharacter.property
#guard prohibitEncroachment.prohibitedResourceCharacter.property ==
  resourceOwnership.resourceCharacter.property
#guard protectResources.reasonableUseTarget.subject == resourceOwnership.resources
#guard prohibitEncroachment.prohibitedMeans.property ==
  [prohibitEncroachment.encroach, prohibitEncroachment.damage]

-- 法定依据和集体所有证据不得相互替代。
#guard resourceOwnership.ownershipForLegalBasis forestEvidence
  (fun _ relation =>
    if relation == resourceOwnership.defaultRelation then .established else .negated)
  (fun _ => .established) == (.established, .negated)
#guard resourceOwnership.ownershipForLegalBasis forestEvidence
  (fun _ _ => .established) (fun _ => .undetermined) == (.undetermined, .undetermined)

#guard prohibitEncroachment.prohibitedMeans.subject == prohibitEncroachment.meansScope
#guard ([(prohibitEncroachment.encroach, prohibitEncroachment.damage),
          (prohibitEncroachment.damage, prohibitEncroachment.encroach)].all fun (active, other) =>
  prohibitEncroachment.prohibitionFor .established
    (fun key => if key == prohibitEncroachment.organization then .established else .negated)
    (fun key => if key == prohibitEncroachment.resources then .established else .negated)
    (fun act place =>
      if place == prohibitEncroachment.resources && act == active then .established
      else if act == other then .negated else .undetermined) == .established)

#guard resourceOwnership.defaultOwnershipExplanation.subject ==
  (resourceOwnership.state, resourceOwnership.stateOwnerMode)
#guard resourceOwnership.defaultOwnershipExplanation.property == resourceOwnership.ownershipByAll
#guard resourceOwnership.defaultOwnershipCharacter.subject == resourceOwnership.state
#guard resourceOwnership.defaultOwnershipCharacter.property.2.1 == resourceOwnership.stateOwnerMode
#guard resourceOwnership.defaultOwnershipCharacter.property.2.2.2 == resourceOwnership.ownershipByAll
-- 不能用同一个证据键同时测试两个分支。
#guard prohibitEncroachment.organization != prohibitEncroachment.person
#guard prohibitEncroachment.encroach != prohibitEncroachment.damage
#guard protectResources.animal != protectResources.plant
#guard resourceOwnership.collectiveLaw != resourceOwnership.collectivePrescription
#guard resourceOwnership.classification == .definition
private def statuses9 : List FactStatus := [.established, .negated, .undetermined]
#guard statuses9.all fun statute => statuses9.all fun title =>
  let exception := statute.and title
  resourceOwnership.ownershipForLegalBasis forestEvidence (fun _ _ => statute) (fun _ => title) ==
    (exception.not, exception)
#guard statuses9.all fun left => statuses9.all fun right =>
  rule.activeStatus (.established, left, right, .negated, .established, .established) == left.or right &&
  rule.activeStatus (.established, .negated, .established, left, right, .established) == left.or right &&
  statuses9.all fun quality =>
    preserve.activeStatus (.established, left, right, quality) == (left.or right).and quality

-- 公开入口须把各证据按原键传给已独立核验的规则，未定不得折为否定。
#guard [resourceOwnership.exceptionForest, resourceOwnership.exceptionMountain,
        resourceOwnership.exceptionGrassland, resourceOwnership.exceptionWasteland,
        resourceOwnership.exceptionTidalFlat].all fun kind =>
  statuses9.all fun category => statuses9.all fun statute => statuses9.all fun title =>
    resourceOwnership.ownershipForLegalBasis
      (fun key => if key == resourceOwnership.resources then .established
        else if key == kind then category else .negated)
      (fun law relation =>
        if law == resourceOwnership.collectiveLaw && relation == resourceOwnership.collectivePrescription
        then statute else .undetermined)
      (fun mode => if mode == resourceOwnership.collectiveOwnerMode then title else .undetermined) ==
    ownership (.established, category, statute.and title)

#guard statuses9.all fun force => statuses9.all fun organization => statuses9.all fun person =>
  statuses9.all fun encroach => statuses9.all fun damage => statuses9.all fun resource =>
    prohibitEncroachment.prohibitionFor force
      (fun key => if key == prohibitEncroachment.organization then organization
        else if key == prohibitEncroachment.person then person else .undetermined)
      (fun key => if key == prohibitEncroachment.resources then resource else .undetermined)
      (fun act target =>
        if target != prohibitEncroachment.resources then .undetermined
        else if act == prohibitEncroachment.encroach then encroach
        else if act == prohibitEncroachment.damage then damage else .undetermined) ==
    rule.activeStatus (force, organization, person, encroach, damage, resource)

private def hasModifier (t : Tree) (path : List Nat) :=
  (t.atPath? path).any fun part =>
    match part.value with | .phrase _ .adjunction => true | _ => false

#guard rows.all fun row =>
  let t := row.tree
  match row.legacyDeclarationKey with
  | `resourceOwnership =>
    (t.subtrees.filter (·.value.cat.dependency == some .appos)).map (String.join ∘ Tree.tokens) ==
      ["全民所有"] && hasModifier t [2,0,0] &&
    (t.atPath? [2,0,1]).any fun group =>
      (group.children.filter (·.value.cat.dependency == some .conj)).map (String.join ∘ Tree.tokens) ==
        ["山岭", "草原", "荒地", "滩涂"]
  | `protectResources =>
    hasModifier t [1,0,1,0] && hasModifier t [1,2,1,0] &&
    (t.atPath? [1,2,1,1]).any fun pair =>
      match pair.value with | .phrase _ .projection => true | _ => false
  | `prohibitEncroachment =>
    let edges := row.sharedAdjunctAttachments
    edges.map (·.target) == [[0,1,1,1,0], [0,1,1,1,2]] &&
      edges.all (fun e => e.source == [0,1,1,0] && e.distribution == .distributive)
  | _ => false
CNLAW-END-TESTS -/
