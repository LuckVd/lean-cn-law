import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»

/-!
# 宪法总纲：社会主义经济制度、所有制与分配

把经济制度的基础、公有制列举、原则以及初级阶段的两项制度分开。
1999 年合并旧第二款、调整一处标点并新增第二款；法源版次、款号和
适用的社会主义初级阶段不是同一条件。本文不据所有制类型认定具体财产权。
-/

namespace CnLaw.Semantics.Constitution.EconomicSystem

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)

formalized_article article6
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜中华人民共和国的社会主义经济制度的基础是生产资料的社会主义公有制，即全民所有制和劳动群众集体所有制。
  | S publicOwnershipFoundation source 6 "1"
    -- AI 层级原文：名词短语｜中华人民共和国的社会主义经济制度的基础
    | NOUN
      -- AI 层级原文：名词短语·修饰｜中华人民共和国的社会主义经济制度的
      | NOUN .adjunction
        -- AI 层级原文：名词短语·修饰｜中华人民共和国的
        | NOUN .adjunction
          | PROPN "中华人民共和国" =>
              use_term stateNature.prcTerm =>
                model root_field state : ObjectId := stateNature.subject.id =>
                  { explanation := "复用第一条国家主体；这里限定经济制度的归属。",
                    value := .term state }
          | PART "的" =>
              model nationalSystem : (ObjectId → ObjectId → ObjectId × ObjectId) := Prod.mk =>
                { explanation := "国家限定整个经济制度。", value := .term nationalSystem }
        -- AI 层级原文：名词短语｜社会主义经济制度
        | NOUN export_term economicSystemTerm
          | NOUN "社会主义" =>
              use_term stateNature.socialismTerm =>
                model root_field systemDescription : ObjectId := stateNature.ideology =>
                  { explanation := "这里限定经济制度，不把它代替本句具体的经济制度概念。",
                    value := .term systemDescription }
          | NOUN "经济" =>
              model economicDomain : ObjectId := ⟨"cn.constitution.art6.economicDomain"⟩ =>
                { explanation := "限定制度属于经济，区别于法律或政治制度。", value := .term economicDomain }
          | NOUN "制度" =>
              model economicSystemHead : ObjectId := ⟨"cn.constitution.art6.socialistEconomicSystem"⟩ =>
                { explanation := "制度为整个经济制度，不是其基础中的一种所有制。", value := .term economicSystemHead }
          , { description := "被说明其基础的是整个社会主义经济制度，不等同于某一个所有制形式。"
              formalization := fun node =>
                model root_field economicSystem : ObjectId := publicOwnershipFoundation.economicSystemHead =>
                model economicSystemCharacter : (PropertyAttribution ObjectId (ObjectId × ObjectId)) :=
                  ⟨economicSystem, (publicOwnershipFoundation.economicDomain,
                    publicOwnershipFoundation.systemDescription)⟩ => node }
        | PART "的" =>
            model basisOf : (ObjectId → ObjectId → ObjectId × ObjectId) := Prod.mk =>
              { explanation := "说明这个经济制度的基础，不能反读为基础的制度。", value := .term basisOf }
      | NOUN "基础" =>
          model root_field basisRelation : ObjectId := ⟨"cn.constitution.art6.economicBasis"⟩ =>
            { explanation := "说明何者构成该经济制度的基础，不把基础等同于制度的全部。",
              value := .term basisRelation }
    | AUX "是" =>
        model modality : CnLaw.NKind := .definition =>
          { explanation := "界定社会主义经济制度的基础，不是对个案的许可。", value := .term modality }
    -- AI 层级原文：名词短语｜生产资料的社会主义公有制
    | NOUN
      -- AI 层级原文：名词短语·修饰｜生产资料的
      | NOUN .adjunction
        -- AI 层级原文：名词短语｜生产资料
        | NOUN export_term productionMeansTerm
          | NOUN "生产" =>
              model productiveUse : ObjectId := ⟨"cn.constitution.art6.productionUse"⟩ =>
                { explanation := "限定资料用于生产，范围不等同于一切资料或财产。", value := .term productiveUse }
          | NOUN "资料" =>
              model meansHead : ObjectId := ⟨"cn.constitution.art6.meansOfProduction"⟩ =>
                { explanation := "中心词是资料；生产用途限定其在本句中的对象范围。", value := .term meansHead }
          , { description := "限定公有制所指的财产对象范围，不指认个案资产归属。"
              formalization := fun node =>
                model root_field productionMeans : ObjectId := publicOwnershipFoundation.meansHead =>
                model productionPurpose : (PropertyAttribution ObjectId ObjectId) :=
                  ⟨productionMeans, publicOwnershipFoundation.productiveUse⟩ => node }
        | PART "的" =>
            model ownershipOf : (ObjectId → ObjectId → ObjectId × ObjectId) := Prod.mk =>
              { explanation := "把公有制的客体限定为生产资料。", value := .term ownershipOf }
      -- AI 层级原文：名词短语｜社会主义公有制
      | NOUN export_term publicOwnershipTerm
        | NOUN "社会主义" =>
            use_term stateNature.socialismTerm =>
              model publicOwnershipQualifier : ObjectId := stateNature.ideology =>
                { explanation := "此处限定公有制，不把社会主义等同于任一具体所有制形式。"
                  value := .term publicOwnershipQualifier }
        | NOUN "公有制" =>
            model publicOwnershipHead : ObjectId := ⟨"cn.constitution.art6.socialistPublicOwnership"⟩ =>
              { explanation := "指本句的社会主义公有制，不等同于个案财产权。", value := .term publicOwnershipHead }
        , { description := "本句把生产资料的社会主义公有制设为制度基础，后面再说明两种形式。"
            formalization := fun node =>
              model root_field publicOwnership : ObjectId := publicOwnershipFoundation.publicOwnershipHead => node }
      , { description := "生产资料限定公有制的宾域；公有制构成经济制度的基础，不等同于全部制度。"
          formalization := fun node =>
            model nationalBasis : ((ObjectId × ObjectId) × (ObjectId × ObjectId) × (ObjectId × ObjectId)) :=
              (publicOwnershipFoundation.nationalSystem publicOwnershipFoundation.state publicOwnershipFoundation.economicSystem,
               publicOwnershipFoundation.basisOf publicOwnershipFoundation.economicSystem publicOwnershipFoundation.basisRelation,
               publicOwnershipFoundation.ownershipOf publicOwnershipFoundation.publicOwnership publicOwnershipFoundation.productionMeans) =>
            model foundation :
              (ObjectRelation Bool (ObjectId ⊕ ObjectId) (ObjectId × ObjectId)) :=
              ⟨fun isSystem => if isSystem then .inl publicOwnershipFoundation.economicSystem
                else .inr publicOwnershipFoundation.publicOwnership,
                (publicOwnershipFoundation.basisRelation, publicOwnershipFoundation.productionMeans)⟩ => node }
    | PUNCT "，"
    | ADV "即" =>
        model root_field formsLink : ObjectId := ⟨"cn.constitution.art6.identifiesOwnershipForms"⟩ =>
          { explanation := "指回本句的社会主义公有制并引出两种形式，不是追加一个治理目标。"
            value := .term formsLink }
    -- AI 层级原文：名词短语｜全民所有制和劳动群众集体所有制
    | NOUN
      -- AI 层级原文：名词短语｜全民所有制
      | NOUN export_term ownershipByAllTerm
        | NOUN "全民" =>
            model allPeopleOwner : ObjectId := ⟨"cn.constitution.art6.allPeopleOwner"⟩ =>
              { explanation := "归属表述为全民，不等同于各个人各自持有资产份额。", value := .term allPeopleOwner }
        | NOUN "所有制" =>
            model allOwnershipHead : ObjectId := ⟨"cn.constitution.art6.ownershipByAllPeople"⟩ =>
              { explanation := "在全民限定下的所有制形式，不推定个人份额。", value := .term allOwnershipHead }
        , { description := "公有制形式之一，不推出每个人对具体资产有同一份额。"
            formalization := fun node =>
              model root_field ownershipByAll : ObjectId := publicOwnershipFoundation.allOwnershipHead => node }
      | CCONJ "和" =>
          model bothForms : (ObjectId → ObjectId → List ObjectId) := (fun a b => [a, b]) =>
            { explanation := "两种形式都接到前面的社会主义公有制。", value := .term bothForms }
      -- AI 层级原文：名词短语｜劳动群众集体所有制
      | NOUN .conj export_term collectiveOwnershipTerm
        -- AI 层级原文：名词短语·修饰｜劳动群众
        | NOUN .adjunction
          | NOUN "劳动" =>
              model workerQualifier : ObjectId := ⟨"cn.constitution.art6.labourQualifier"⟩ =>
                { explanation := "限定群众的语义范围，不用此句认定个人身份。", value := .term workerQualifier }
          | NOUN "群众" =>
              model workersAsGroup : ObjectId := ⟨"cn.constitution.art6.workingPeople"⟩ =>
                { explanation := "劳动群众是集体的来源，不能反推某人或某单位的成员。", value := .term workersAsGroup }
        | NOUN "集体" =>
            model collectiveOwner : ObjectId := ⟨"cn.constitution.art6.collectiveOwner"⟩ =>
              { explanation := "所有制的归属单位是劳动群众集体，区别于每个人。", value := .term collectiveOwner }
        | NOUN "所有制" =>
            model collectiveOwnershipHead : ObjectId := ⟨"cn.constitution.art6.collectiveOwnershipByWorkers"⟩ =>
              { explanation := "劳动群众集体的所有制形式，不等同于全民所有制。", value := .term collectiveOwnershipHead }
        , { description := "公有制的另一种形式，不确认具体集体或资产权利。"
            formalization := fun node =>
              model root_field collectiveOwnership : ObjectId := publicOwnershipFoundation.collectiveOwnershipHead => node }
      , { description := "「即」说明社会主义公有制在本句中的两种构成形式。"
          formalization := fun node =>
            model ownershipForms :
              (List (ObjectRelation Bool (ObjectId ⊕ ObjectId) ObjectId)) :=
              ((publicOwnershipFoundation.bothForms publicOwnershipFoundation.ownershipByAll
                publicOwnershipFoundation.collectiveOwnership).map
                (fun form => ⟨fun isCategory =>
                  if isCategory then .inl publicOwnershipFoundation.publicOwnership else .inr form,
                  publicOwnershipFoundation.formsLink⟩)) =>
            model ownershipBeneficiary :
              (ObjectId → Option (ObjectId × Option (ObjectId × ObjectId))) :=
              (fun form =>
                if form == publicOwnershipFoundation.ownershipByAll then
                  some (publicOwnershipFoundation.allPeopleOwner, none)
                else if form == publicOwnershipFoundation.collectiveOwnership then
                  some (publicOwnershipFoundation.collectiveOwner,
                    some (publicOwnershipFoundation.workersAsGroup, publicOwnershipFoundation.workerQualifier))
                else none) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜社会主义公有制消灭人剥削人的制度，实行各尽所能，按劳分配的原则。
  | S publicOwnershipPrinciples source 6 "2" retained_from .enacted1982 through .amended1993
      source 6 "1" retained_from .amended1999
      ({ conclusion := "同一公有制说明消灭人剥削人的制度，并实行各尽所能、按劳分配的原则。",
         scopeNote := "不把制度层面的表述作为个案事实；本句没有具体分配率。",
         value := if systemModifier == UD.DepRel.acl && principleModifier == UD.DepRel.acl &&
             nominalizer == UD.DepRel.obj && byLabour == UD.DepRel.advmod then
           some ((retainedIdeology, owner), (abolish, exploitation, exploitationRoles),
           (implement, principle, contributionRule, distributionRule)) else none })
    -- AI 层级原文：名词短语｜社会主义公有制
    | NOUN
      | NOUN "社会主义" =>
          use_term stateNature.socialismTerm =>
            model retainedIdeology : ObjectId := stateNature.ideology =>
                { explanation := "复用第一条的社会主义，只限定本句公有制。", value := .term retainedIdeology }
      | NOUN "公有制" =>
          model owner : ObjectId := publicOwnershipFoundation.publicOwnership =>
            { explanation := "沿用首句所说的公有制，两项谓语均属于这个制度层次。",
              value := .term owner }
    -- AI 层级原文：动词短语｜消灭人剥削人的制度，实行各尽所能，按劳分配的原则
    | VERB
      -- AI 层级原文：动词短语｜消灭人剥削人的制度
      | VERB
        | VERB "消灭" =>
            model abolish : ObjectId := ⟨"cn.constitution.art6.eliminateExploitationSystem"⟩ =>
              { explanation := "本句以「人剥削人的制度」为对象，不由此推断个案没有剥削事实。",
                value := .term abolish }
        -- AI 层级原文：名词短语｜人剥削人的制度
        | NOUN
          -- AI 层级原文：动词短语·修饰｜人剥削人的
          | VERB .adjunction
            -- AI 层级原文：动词短语｜人剥削人
            | VERB bind_selected exploitationRoles := (exploiterKind, exploitedKind, exploitationAct)
              | NOUN "人" =>
                  model exploiterKind : (Lean.Name × UD.DepRel) := (`person, .nsubj) =>
                      { explanation := "剥削关系的行为主体类别；不指认现实个人。"
                        value := .term exploiterKind }
              | VERB "剥削" =>
                  model exploitationAct : ObjectId := ⟨"cn.constitution.art6.exploitationRelation"⟩ =>
                      { explanation := "制度限定所指的关系；本句不据此认定个案的事实或制裁。"
                        value := .term exploitationAct }
              | NOUN "人" =>
                  model exploitedKind : (Lean.Name × UD.DepRel) := (`person, .obj) =>
                      { explanation := "受剥削的一方属于人的类别；不等同于前面的行为主体。"
                        value := .term exploitedKind }
            | PART "的" =>
                model systemModifier : UD.DepRel := .acl =>
                  { explanation := "人剥削人整个关系限定制度。", value := .term systemModifier }
          | NOUN "制度" =>
              model exploitation : ObjectId := ⟨"cn.constitution.art6.systemOfExploitation"⟩ =>
                { explanation := "被说明的对象是制度，不把两个「人」当成已经指明的现实个人。",
                  value := .term exploitation }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜实行各尽所能，按劳分配的原则
      | VERB .conj
        | VERB "实行" =>
            model implement : ObjectId := ⟨"cn.constitution.art6.implementDistributionPrinciples"⟩ =>
              { explanation := "作用于两个并列成分所限定的原则，不与消灭制度合成同一行为。",
                value := .term implement }
        -- AI 层级原文：名词短语｜各尽所能，按劳分配的原则
        | NOUN
          -- AI 层级原文：动词短语·修饰｜各尽所能，按劳分配的
          | VERB .adjunction
            -- AI 层级原文：动词短语｜各尽所能
            | VERB bind_selected contributionRule := (eachContributor, contribution, ability)
              | ADV "各" =>
                  model eachContributor : CnLaw.LegalModel.ScopeQuantifier := .universal =>
                    { explanation := "分指各自所能，不把个人能力换成统一标准。", value := .term eachContributor }
              | VERB "尽" =>
                  model contribution : ObjectId := ⟨"cn.constitution.art6.contributeAccordingToAbility"⟩ =>
                    { explanation := "贡献一侧的原则，不能从能力推定具体贡献数额。",
                      value := .term contribution }
              -- AI 层级原文：名词短语｜所能
              | NOUN
                | PART "所" =>
                    model nominalizer : UD.DepRel := .obj =>
                      { explanation := "所能整体作尽的宾语，能力归于各自。", value := .term nominalizer }
                | AUX "能" =>
                    model ability : ObjectId := ⟨"cn.constitution.art6.individualAbility"⟩ =>
                      { explanation := "所能指各自的能力，不是分配数额的依据。", value := .term ability }
            | PUNCT "，" through .amended1993
            | PUNCT "、" retained_from .amended1999
            -- AI 层级原文：动词短语｜按劳分配
            | VERB .conj export_term workBasedDistributionTerm
              bind_selected distributionRule := (distributionLabour, distribution)
              -- AI 层级原文：介词短语·修饰｜按劳
              | ADP .adjunction
                | ADP "按" =>
                    model byLabour : UD.DepRel := .advmod =>
                      { explanation := "按劳修饰分配，不修饰尽所能。", value := .term byLabour }
                | NOUN "劳" =>
                    model distributionLabour : ObjectId := ⟨"cn.constitution.art6.distributionLabour"⟩ =>
                        { explanation := "「按」所引出的劳动依据；本句不定计量方法或比例。",
                          value := .term distributionLabour }
              | VERB "分配" =>
                  model distribution : ObjectId := ⟨"cn.constitution.art6.distributeAccordingToWork"⟩ =>
                    { explanation := "分配一侧的原则；1999 年的顿号使并列读法更明确，但不独自证明法律含义变更。",
                      value := .term distribution }
              , { description := "「按劳」限定整个分配原则；本层导出术语，版次模型由「分配」的类型化节点提供。" }
            | PART "的" =>
                model principleModifier : UD.DepRel := .acl =>
                  { explanation := "两项并列内容共同限定原则。", value := .term principleModifier }
          | NOUN "原则" =>
              model principle : ObjectId := ⟨"cn.constitution.art6.contributionAndDistributionPrinciple"⟩ =>
                  { explanation := "同时承接各尽所能与按劳分配，不以一项代替另一项。"
                    value := .term principle }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家在社会主义初级阶段，坚持公有制为主体、多种所有制经济共同发展的基本经济制度，坚持按劳分配为主体、多种分配方式并存的分配制度。
  | S primaryStageSystems source 6 "2" retained_from .amended1999
    | NOUN "国家" =>
        model root_field state : ObjectId := stateNature.subject.id =>
          { explanation := "国家是两项制度的共同主体；本款不指定具体机关。",
            value := .term state }
    -- AI 层级原文：动词短语｜在社会主义初级阶段，坚持公有制为主体、多种所有制经济共同发展的基本经济制度，坚持按劳分配为主体、多种分配方式并存的分配制度
    | VERB
      -- AI 层级原文：介词短语·修饰｜在社会主义初级阶段
      | ADP .adjunction
        | ADP "在" =>
            model during : (FactStatus → FactStatus → FactStatus) := FactStatus.and =>
              { explanation := "效力与阶段事实共同限制两个坚持。", value := .term during }
        -- AI 层级原文：名词短语｜社会主义初级阶段
        | NOUN export_term primaryStageTerm
          | NOUN "社会主义" =>
              use_term stateNature.socialismTerm =>
                model stageQualifier : ObjectId := stateNature.ideology =>
                  { explanation := "说明这个阶段属于哪个发展语境；不从词义计算阶段起止。"
                    value := .term stageQualifier }
          | ADJ "初级" =>
              model primaryStageQualifier : ObjectId := ⟨"cn.constitution.art6.primaryStageQualifier"⟩ =>
                { explanation := "限定所说的发展阶段，不从这个词计算起止或同修法日期对齐。",
                  value := .term primaryStageQualifier }
          | NOUN "阶段" =>
              model stageHead : ObjectId := ⟨"cn.constitution.art6.primaryStageOfSocialism"⟩ =>
                { explanation := "两个「坚持」共享的阶段条件，是否处于阶段须另有证据。",
                  value := .term stageHead }
          , { description := "限定两个「坚持」；修正生效日不等同于初级阶段起止日。"
              formalization := fun node =>
                model root_field primaryStage : ObjectId := primaryStageSystems.stageHead =>
                model stageCharacter : (PropertyAttribution ObjectId (ObjectId × ObjectId)) :=
                  ⟨primaryStage, (primaryStageSystems.stageQualifier, primaryStageSystems.primaryStageQualifier)⟩ =>
                  node }
        , { description := "初级阶段共同限定两个坚持谓语。", adjunctDistribution := .distributive }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜坚持公有制为主体、多种所有制经济共同发展的基本经济制度，坚持按劳分配为主体、多种分配方式并存的分配制度
      | VERB
        -- AI 层级原文：动词短语｜坚持公有制为主体、多种所有制经济共同发展的基本经济制度
        | VERB
          | VERB "坚持" =>
              model root_field retainEconomicSystem : ObjectId := ⟨"cn.constitution.art6.retainEconomicSystem"⟩ =>
                { explanation := "作用于「基本经济制度」，与另一处坚持共用阶段条件。"
                  value := .term retainEconomicSystem }
          -- AI 层级原文：名词短语｜公有制为主体、多种所有制经济共同发展的基本经济制度
          | NOUN
            -- AI 层级原文：动词短语·修饰｜公有制为主体、多种所有制经济共同发展的
            | VERB .adjunction
              -- AI 层级原文：从句｜公有制为主体
              | S
                | NOUN "公有制" =>
                    model root_field publicComponent : ObjectId := publicOwnershipFoundation.publicOwnership =>
                      { explanation := "在基本经济制度中为主体，约束不同于首句「基础」。",
                        value := .term publicComponent }
                | AUX "为" =>
                    model ownershipAs : (ObjectId → ObjectId → ObjectId × ObjectId) := Prod.mk =>
                      { explanation := "公有制居主体地位，不排除其他所有制。", value := .term ownershipAs }
                | NOUN "主体" =>
                    model root_field publicOwnershipPriority : ObjectId := ⟨"cn.constitution.art6.publicOwnershipPriority"⟩ =>
                      { explanation := "公有制在基本经济制度中居主体地位，不规定市场份额。"
                        value := .term publicOwnershipPriority }
              | PUNCT "、"
              -- AI 层级原文：从句｜多种所有制经济共同发展
              | S .conj
                -- AI 层级原文：名词短语｜多种所有制经济
                | NOUN
                  | DET "多种" =>
                      model diverseOwnership : (List ObjectId → Bool) := (fun kinds => kinds.eraseDups.length > 1) =>
                        { explanation := "输入须已按所有制类别归组。本处仅对该类标识去重计数，不判定类别归属。", value := .term diverseOwnership }
                  | NOUN "所有制" =>
                      model ownershipDiversity : ObjectId := ⟨"cn.constitution.art6.ownershipDiversity"⟩ =>
                        { explanation := "多种所有制限定经济类别；与多种分配方式是两个问题。",
                          value := .term ownershipDiversity }
                  | NOUN "经济" =>
                      model root_field multipleOwnership : ObjectId := ⟨"cn.constitution.art6.multipleOwnershipEconomies"⟩ =>
                        { explanation := "不同所有制经济共同发展；原文不列尽类别或固定市场份额。",
                          value := .term multipleOwnership }
                | ADV "共同" =>
                    model together : AdjunctDistribution := .collective =>
                      { explanation := "共同发展联系不同所有制经济，不要求同速。", value := .term together }
                | VERB "发展" =>
                    model root_field jointDevelopment : ObjectId := ⟨"cn.constitution.art6.jointDevelopment"⟩ =>
                      { explanation := "与「共同」合用，表示多种所有制经济共同发展，不要求速度相同。"
                        value := .term jointDevelopment }
              | PART "的" =>
                  model economicAttributes : ((ObjectId × ObjectId) → (ObjectId × ObjectId) → List (ObjectId × ObjectId)) := (fun a b => [a, b]) =>
                    { explanation := "主体地位和共同发展并列限定基本经济制度。", value := .term economicAttributes }
            -- AI 层级原文：名词短语｜基本经济制度
            | NOUN
              | ADJ "基本" =>
                  model basicCharacter : ObjectId := ⟨"cn.constitution.art6.basicCharacter"⟩ =>
                    { explanation := "说明在经济制度中的地位，不推出具体市场比例。", value := .term basicCharacter }
              | NOUN "经济" =>
                  model policyEconomicDomain : ObjectId := publicOwnershipFoundation.economicDomain =>
                    { explanation := "沿用首款经济领域；不把分配制度与其两个定语混作一类。",
                      value := .term policyEconomicDomain }
              | NOUN "制度" =>
                  model root_field basicEconomicSystem : ObjectId := ⟨"cn.constitution.art6.basicEconomicSystem"⟩ =>
                    { explanation := "两个定语并列共同限定同一个经济制度。",
                      value := .term basicEconomicSystem }
        | PUNCT "，"
        -- AI 层级原文：动词短语｜坚持按劳分配为主体、多种分配方式并存的分配制度
        | VERB .conj
          | VERB "坚持" =>
              model root_field retainDistributionSystem : ObjectId := ⟨"cn.constitution.art6.retainDistributionSystem"⟩ =>
                { explanation := "作用于「分配制度」，与另一处坚持共用阶段条件。"
                  value := .term retainDistributionSystem }
          -- AI 层级原文：名词短语｜按劳分配为主体、多种分配方式并存的分配制度
          | NOUN
            -- AI 层级原文：动词短语·修饰｜按劳分配为主体、多种分配方式并存的
            | VERB .adjunction
              -- AI 层级原文：从句｜按劳分配为主体
              | S
                -- AI 层级原文：动词短语｜按劳分配
                | VERB
                  -- AI 层级原文：介词短语·修饰｜按劳
                  | ADP .adjunction
                    | ADP "按" =>
                        model distributionBasis : UD.DepRel := publicOwnershipPrinciples.byLabour =>
                          { explanation := "沿用按劳修饰分配的关系。", value := .term distributionBasis }
                    | NOUN "劳" =>
                        model primaryLabourBasis : ObjectId := publicOwnershipPrinciples.distributionLabour =>
                          { explanation := "复用上一款的劳动依据；主体地位不是排除其他方式。",
                            value := .term primaryLabourBasis }
                  | VERB "分配" =>
                      model primaryWorkDistribution : ObjectId := publicOwnershipPrinciples.distribution =>
                        { explanation := "术语所指仍是此前按劳分配原则。", value := .term primaryWorkDistribution }
                  , { description := "沿用此前的按劳分配原则；这里说明它在分配制度中的主体地位。"
                      formalization := fun node => use_term publicOwnershipPrinciples.workBasedDistributionTerm =>
                        model root_field workBasedDistribution : ObjectId :=
                          primaryStageSystems.primaryWorkDistribution => node }
                | AUX "为" =>
                    model distributionAs : (ObjectId → ObjectId → ObjectId × ObjectId) := Prod.mk =>
                      { explanation := "按劳分配在分配制度中居主体地位。", value := .term distributionAs }
                | NOUN "主体" =>
                    model root_field workDistributionPriority : ObjectId := ⟨"cn.constitution.art6.workDistributionPriority"⟩ =>
                      { explanation := "按劳分配在分配制度中居主体地位，不否定其他分配方式。"
                        value := .term workDistributionPriority }
              | PUNCT "、"
              -- AI 层级原文：从句｜多种分配方式并存
              | S .conj
                -- AI 层级原文：名词短语｜多种分配方式
                | NOUN
                  | DET "多种" =>
                      model diverseMethods : (List ObjectId → Bool) := primaryStageSystems.diverseOwnership =>
                        { explanation := "输入须已按分配方式归组。只复用去重算法，不能传入所有制类别。", value := .term diverseMethods }
                  | NOUN "分配" =>
                      model distributionDomain : ObjectId := ⟨"cn.constitution.art6.distributionDomain"⟩ =>
                        { explanation := "这些方式属于分配领域，不能统读为按劳分配。", value := .term distributionDomain }
                  | NOUN "方式" =>
                      model root_field multipleMethods : ObjectId := ⟨"cn.constitution.art6.multipleDistributionMethods"⟩ =>
                        { explanation := "原文允许多种分配方式并存，不据此直接认定某一特定方式的适用。",
                          value := .term multipleMethods }
                | VERB "并存" =>
                    model root_field coexistence : ObjectId := ⟨"cn.constitution.art6.distributionCoexistence"⟩ =>
                      { explanation := "不同分配方式可并存，不据此认定个案应适用某一方式。"
                        value := .term coexistence }
              | PART "的" =>
                  model distributionAttributes : ((ObjectId × ObjectId) → (ObjectId × ObjectId) → List (ObjectId × ObjectId)) := (fun a b => [a, b]) =>
                    { explanation := "主体地位和多种方式并存共同限定分配制度。", value := .term distributionAttributes }
            -- AI 层级原文：名词短语｜分配制度
            | NOUN
              | NOUN "分配" =>
                  model policyDistributionDomain : ObjectId := primaryStageSystems.distributionDomain =>
                    { explanation := "制度属于分配领域，不等同于一种分配方式。", value := .term policyDistributionDomain }
              | NOUN "制度" =>
                  model root_field distributionSystem : ObjectId := ⟨"cn.constitution.art6.distributionSystem"⟩ =>
                    { explanation := "与前一分句的基本经济制度并列，不共享其中心词。",
                      value := .term distributionSystem }
        , { description := "前置社会主义初级阶段同时限定两项制度；具体阶段为外部事实。",
            formalization := fun node =>
              model root_field inStage :
                (FactStatus → FactStatus → FactStatus) := primaryStageSystems.during =>
              model stagePolicies :
                (FactStatus → (ObjectId → FactStatus) →
                  Option (List (ObjectRelation Bool (ObjectId ⊕ ObjectId)
                    (ObjectId × List (ObjectId × ObjectId))))) :=
                (fun force evidenced =>
                  match inStage force (evidenced primaryStageSystems.primaryStage) with
                  | .undetermined => none
                  | .negated => some []
                  | .established =>
                    some ([(primaryStageSystems.retainEconomicSystem, primaryStageSystems.basicEconomicSystem,
                              primaryStageSystems.economicAttributes
                                (primaryStageSystems.ownershipAs primaryStageSystems.publicComponent primaryStageSystems.publicOwnershipPriority)
                                (primaryStageSystems.multipleOwnership, primaryStageSystems.jointDevelopment)),
                           (primaryStageSystems.retainDistributionSystem, primaryStageSystems.distributionSystem,
                              primaryStageSystems.distributionAttributes
                                (primaryStageSystems.distributionAs primaryStageSystems.workBasedDistribution primaryStageSystems.workDistributionPriority)
                                (primaryStageSystems.multipleMethods, primaryStageSystems.coexistence))].map
                      (fun (action, policy, aspects) =>
                        ⟨fun isState => if isState then .inl primaryStageSystems.state else .inr policy,
                          (action, aspects)⟩))) =>
              model stageSystemCharacter :
                (ObjectId → Option (ObjectId × List ObjectId)) :=
                (fun policy =>
                  if policy == primaryStageSystems.basicEconomicSystem then
                    some (primaryStageSystems.policyEconomicDomain,
                      [primaryStageSystems.basicCharacter, primaryStageSystems.ownershipDiversity])
                  else if policy == primaryStageSystems.distributionSystem &&
                      primaryStageSystems.policyDistributionDomain == primaryStageSystems.distributionDomain then
                    some (primaryStageSystems.policyDistributionDomain, [primaryStageSystems.primaryLabourBasis])
                  else none) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.EconomicSystem

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«006-EconomicSystem»
import CnLaw.Syntax.SharedAdjunct

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.EconomicSystem

private def editions : List Edition :=
  [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018]

-- Independent role and order oracle for the public readers across all six printings.
#guard editions.all fun edition =>
  ((publicOwnershipPrinciples.retainedSyntax edition).join).any fun tree =>
    let expected : List (PhraseKind × List Lean.Name) :=
      [(.nominal, [`retainedIdeology, `owner]),
       (.predicate, [`abolish, `exploiterKind, `exploitationAct, `exploitedKind]),
       (.modifier, [`systemModifier]),
       (.nominal, [`exploitation]),
       (.predicate, [`implement, `eachContributor, `contribution]),
       (.nominal, [`nominalizer, `ability]),
       (.modifier, [`byLabour, `distributionLabour]),
       (.predicate, [`distribution]),
       (.coordination, [`principleModifier]),
       (.nominal, [`principle])]
    tree.layout.requiredAnchors == expected.flatMap fun (role, keys) =>
      keys.map fun key => ⟨key, role⟩

private def rows := article6.reviewProjection.sentences

#guard rows.length == 15
#guard (publicOwnershipPrinciples.modelAt .enacted1982).any fun model =>
  model.reading.source.provision.paragraph == "2" &&
  (model.reading.source.quotation.splitOn "各尽所能，").length == 2
#guard (publicOwnershipPrinciples.modelAt .amended1999).any fun model =>
  model.reading.source.provision.paragraph == "1" &&
  (model.reading.source.quotation.splitOn "各尽所能、").length == 2
#guard editions.all (fun edition => (publicOwnershipPrinciples.modelAt edition).any fun m =>
  let old := edition == .enacted1982 || edition == .amended1988 || edition == .amended1993
  m.reading.source.provision.paragraph == (if old then "2" else "1") &&
    (m.reading.source.quotation.splitOn (if old then "各尽所能，" else "各尽所能、")).length == 2)

-- Retain the identity of the sentence without accepting the other printing.
#guard (rows.filter (·.legacyDeclarationKey == `publicOwnershipPrinciples)).length == 6
#guard editions.all fun requested => editions.all fun supplied =>
  ((publicOwnershipPrinciples.retainedSyntax supplied).join).any fun tree =>
    let before := fun e => [Edition.enacted1982, .amended1988, .amended1993].contains e
    (publicOwnershipPrinciples.retainedSource.evaluate requested tree).isSome ==
      (before requested == before supplied)

private def sentenceIndex : CnLaw.LawSource.PrintedSentenceIndex :=
  ⟨"cn_01_001", [(.ordinary 6, rows.filterMap fun row =>
    if row.legacyDeclarationKey == `publicOwnershipPrinciples then
      some (row.source.quotation, [([row.source.provision.edition], row.source.provision.paragraph)])
    else none)]⟩

private def archiveSupport (archive : CnLaw.LawSource.PrintedSentenceIndex) :=
  RetainedSource.fromPrintedTree editionFamily archive (.ordinary 6)
    publicOwnershipPrinciples.retainedSyntax "核验同句移位" "" (fun _ _ => some ())
#guard ((archiveSupport sentenceIndex).readingAt .amended1999).isSome
#guard ((archiveSupport { sentenceIndex with rows := [] }).readingAt .amended1999).isNone
#guard ((archiveSupport { sentenceIndex with rows := sentenceIndex.rows ++ sentenceIndex.rows }
  ).readingAt .amended1999).isNone

-- 单一条目内同版有两个款位时，不能按出现顺序挑选一个。
#guard (publicOwnershipPrinciples.readingAt .amended1999).any fun reading =>
  let located := fun (ps : List String) =>
    archiveSupport ⟨"cn_01_001", [(6, [(reading.source.quotation,
      ps.map fun p => (["1999-03-15"], p))])]⟩
  ((located ["1"]).readingAt .amended1999).isSome &&
    ((located ["1", "2"]).readingAt .amended1999).isNone &&
    ((located ["2", "1"]).readingAt .amended1999).isNone &&
    ((located [""]).readingAt .amended1999).isNone

#guard (publicOwnershipPrinciples.modelAt .enacted1982).map (·.expected) ==
  (publicOwnershipPrinciples.modelAt .amended2018).map (·.expected)

#guard editions.all fun edition =>
  (publicOwnershipPrinciples.modelAt edition).any fun model =>
    let ((ideology, owner), (abolish, system, (subject, object, act)),
         (implement, principle, (scope, contribute, ability), (basis, distribute))) := model.expected
    ideology == GeneralPrinciple.stateNature.ideology &&
    owner == publicOwnershipFoundation.publicOwnership &&
    abolish == publicOwnershipPrinciples.abolish && system == publicOwnershipPrinciples.exploitation &&
    subject == publicOwnershipPrinciples.exploiterKind && object == publicOwnershipPrinciples.exploitedKind &&
    subject == (`person, .nsubj) && object == (`person, .obj) &&
    act == publicOwnershipPrinciples.exploitationAct &&
    implement == publicOwnershipPrinciples.implement && principle == publicOwnershipPrinciples.principle &&
    scope == .universal && contribute == publicOwnershipPrinciples.contribution &&
    ability == publicOwnershipPrinciples.ability && basis == publicOwnershipPrinciples.distributionLabour &&
    ability != basis && distribute == publicOwnershipPrinciples.distribution

#guard (rows.filter (·.source.quotation.startsWith "社会主义公有制消灭")).all fun row =>
  row.tree.subtrees.any fun node =>
    (PhraseStructure.Tree.terminals node).map (·.2) == ["人","剥削","人"] &&
    node.children.length == 3

private def stageRows := rows.filter (fun row =>
  row.source.quotation.startsWith "国家在社会主义初级阶段")
#guard stageRows.map (·.source.provision.edition) == ["1999-03-15","2004-03-14","2018-03-11"]
#guard stageRows.all fun row =>
  row.sharedAdjunctAttachments.length == 2 &&
  row.sharedAdjunctAttachments.all (·.distribution == .distributive)
#guard primaryStageSystems.model.expected.inStage .undetermined .established == .undetermined
#guard primaryStageSystems.model.expected.inStage .negated .established == .negated
#guard primaryStageSystems.model.expected.basicEconomicSystem !=
  primaryStageSystems.model.expected.distributionSystem
#guard publicOwnershipFoundation.model.expected.ownershipByAll !=
  publicOwnershipFoundation.model.expected.collectiveOwnership

#guard publicOwnershipFoundation.modality == .definition
#guard publicOwnershipFoundation.nationalBasis ==
  ((GeneralPrinciple.stateNature.subject.id, publicOwnershipFoundation.economicSystem),
   (publicOwnershipFoundation.economicSystem, publicOwnershipFoundation.basisRelation),
   (publicOwnershipFoundation.publicOwnership, publicOwnershipFoundation.productionMeans))
#guard primaryStageSystems.together == .collective
#guard primaryStageSystems.distributionBasis == .advmod
#guard [primaryStageSystems.diverseOwnership, primaryStageSystems.diverseMethods].all fun diverse =>
  !diverse [] && !diverse [⟨"a"⟩, ⟨"a"⟩] && diverse [⟨"a"⟩, ⟨"b"⟩]
#guard (primaryStageSystems.stagePolicies .undetermined (fun _ => .established)).isNone
#guard publicOwnershipFoundation.foundation.participants true == .inl publicOwnershipFoundation.economicSystem
#guard publicOwnershipFoundation.foundation.participants false == .inr publicOwnershipFoundation.publicOwnership
#guard publicOwnershipFoundation.foundation.property ==
  (publicOwnershipFoundation.basisRelation, publicOwnershipFoundation.productionMeans)
#guard publicOwnershipFoundation.ownershipForms.map (fun rel =>
  (rel.participants true, rel.participants false, rel.property)) ==
  [(.inl publicOwnershipFoundation.publicOwnership, .inr publicOwnershipFoundation.ownershipByAll,
      publicOwnershipFoundation.formsLink),
   (.inl publicOwnershipFoundation.publicOwnership, .inr publicOwnershipFoundation.collectiveOwnership,
      publicOwnershipFoundation.formsLink)]
#guard ["生产资料", "社会主义公有制", "全民所有制", "劳动群众集体所有制", "社会主义经济制度"].all
  (fun term => (publicOwnershipFoundation.termEntries.filter (·.declaresTerm)).any (·.spelling == term))
#guard primaryStageSystems.termEntries.any fun e =>
  e.declaresTerm && e.spelling == "社会主义初级阶段" &&
    e.source.provision.edition == "1999-03-15" &&
    e.recordedWindows.map (·.1) == ["1999-03-15","2004-03-14","2018-03-11"]
#guard (publicOwnershipPrinciples.termOccurrencesAt .enacted1982).any
  (fun e => e.declaresTerm && e.spelling == "按劳分配" && e.source.provision.paragraph == "2")
#guard (publicOwnershipPrinciples.termOccurrencesAt .amended2018).any
  (fun e => e.declaresTerm && e.spelling == "按劳分配" && e.source.provision.paragraph == "1")
#guard primaryStageSystems.workBasedDistribution == publicOwnershipPrinciples.distribution
#guard (primaryStageSystems.stagePolicies .established (fun stage =>
  if stage == primaryStageSystems.primaryStage then .established else .undetermined)).any fun rows =>
    rows.map (fun rel => (rel.participants true, rel.participants false, rel.property)) ==
    [(.inl primaryStageSystems.state, .inr primaryStageSystems.basicEconomicSystem,
      (primaryStageSystems.retainEconomicSystem,
       [(primaryStageSystems.publicComponent, primaryStageSystems.publicOwnershipPriority),
        (primaryStageSystems.multipleOwnership, primaryStageSystems.jointDevelopment)])),
     (.inl primaryStageSystems.state, .inr primaryStageSystems.distributionSystem,
      (primaryStageSystems.retainDistributionSystem,
       [(primaryStageSystems.workBasedDistribution, primaryStageSystems.workDistributionPriority),
        (primaryStageSystems.multipleMethods, primaryStageSystems.coexistence)]))]
#guard (primaryStageSystems.stagePolicies .established (fun _ => .undetermined)).isNone
#guard (primaryStageSystems.stagePolicies .established (fun _ => .negated)).any List.isEmpty
#guard (primaryStageSystems.stagePolicies .negated (fun _ => .established)).any List.isEmpty

#guard publicOwnershipFoundation.economicSystemCharacter.subject ==
  publicOwnershipFoundation.economicSystem
#guard publicOwnershipFoundation.productionPurpose.subject == publicOwnershipFoundation.productionMeans
#guard publicOwnershipFoundation.productionPurpose.property == publicOwnershipFoundation.productiveUse
#guard publicOwnershipFoundation.ownershipBeneficiary publicOwnershipFoundation.ownershipByAll ==
  some (publicOwnershipFoundation.allPeopleOwner, none)
#guard publicOwnershipFoundation.ownershipBeneficiary publicOwnershipFoundation.collectiveOwnership ==
  some (publicOwnershipFoundation.collectiveOwner,
    some (publicOwnershipFoundation.workersAsGroup, publicOwnershipFoundation.workerQualifier))
#guard publicOwnershipFoundation.ownershipBeneficiary ⟨"unlisted-ownership"⟩ == none

#guard editions.all fun edition =>
  ((publicOwnershipPrinciples.retainedSyntax edition).join).any fun tree =>
    (publicOwnershipPrinciples.distributionLabourAtNode tree).join ==
      some publicOwnershipPrinciples.distributionLabour &&
    (publicOwnershipPrinciples.retainedIdeologyAtNode tree).join ==
      some publicOwnershipPrinciples.retainedIdeology
#guard primaryStageSystems.stageCharacter.subject == primaryStageSystems.primaryStage
#guard primaryStageSystems.stageSystemCharacter primaryStageSystems.basicEconomicSystem ==
  some (publicOwnershipFoundation.economicDomain,
    [primaryStageSystems.basicCharacter, primaryStageSystems.ownershipDiversity])
#guard primaryStageSystems.stageSystemCharacter primaryStageSystems.distributionSystem ==
  some (primaryStageSystems.distributionDomain, [publicOwnershipPrinciples.distributionLabour])
#guard primaryStageSystems.stageSystemCharacter ⟨"unknown-system"⟩ == none

private abbrev PrinciplesTree := ClauseTree CnLaw.LegalModel.ReviewTypeBinding

private def changeRelation (attachment : Bool) (tree : PrinciplesTree) : PrinciplesTree :=
  tree.fold fun label (children : List PrinciplesTree) =>
    let unchanged : PrinciplesTree := RoseTree.node label children
    if attachment then
      match label with
      | .phrase cat .adjunction =>
        if children.any (fun n => n.value.cat.anchor.any (·.slot == `principleModifier)) then
          RoseTree.node (.phrase cat .projection) children
        else unchanged
      | _ => unchanged
    else if label.cat.linguistic == some (.lex .ADP) && !children.isEmpty then
      unchanged.withDependency .obj
    else unchanged

private def reuse (change : PrinciplesTree → PrinciplesTree) (which : Edition) :=
  ArticleSentence.retainedCoverage `publicOwnershipPrinciples editionFamily editions
    publicOwnershipPrinciples.retainedSource fun edition =>
      let original := publicOwnershipPrinciples.retainedSyntax edition
      if edition == which then original.map (·.map change) else original

#guard editions.all (reuse id)
#guard editions.all fun edition => !(reuse (changeRelation false) edition)
#guard editions.all fun edition => !(reuse (changeRelation true) edition)

-- Review prose is not part of the grammar or of any selected role.
private def extraExplanation (tree : PrinciplesTree) : PrinciplesTree :=
  tree.fold fun label (children : List PrinciplesTree) =>
    match label with
    | .terminal category token =>
      RoseTree.node (.terminal category { token with explanation := token.explanation ++ "（复核）" }) children
    | _ => RoseTree.node label children

#guard editions.all fun edition =>
  reuse extraExplanation edition &&
  ((publicOwnershipPrinciples.retainedSyntax edition).join.any fun tree =>
    let changed := extraExplanation tree
    tree.components.map (·.explanation) != changed.components.map (·.explanation) &&
      tree.grammar == changed.grammar &&
      publicOwnershipPrinciples.retainedSource.evaluate edition changed ==
        publicOwnershipPrinciples.retainedSource.evaluate edition tree)
-- A reused sentence cannot acquire a source in a gap or from two active addresses.
#guard (RetainedSource.addressInWindows
  [([Edition.amended1993], "2"), ([.amended2004], "1")] .amended1999).isNone
#guard (RetainedSource.addressInWindows
  [([Edition.amended1999], "2"), ([.amended1999], "1")] .amended1999).isNone
CNLAW-END-TESTS -/
