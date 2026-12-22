import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«016-StateEnterprise»

/-!
# 宪法第二章：劳动、就业和劳动保障

劳动的权利与义务分别记载。「在发展生产的基础上」限定提高劳动报酬
和福利待遇，不限定前列就业条件、劳动保护和工作条件。第三款的企业
字样在 1993 年更新；提倡义务劳动不等于本句设处罚规则。第四款训练
针对就业前的公民，并受必要性限定。
-/
namespace CnLaw.Semantics.Constitution.LaborAndEmployment

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.PrivateProperty (protectListedOwnership)
open CnLaw.Semantics.Constitution.StateEnterprise

formalized_article article42
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜中华人民共和国公民有劳动的权利和义务。
  | S laborRights source 42 "1"
    -- AI 层级原文：名词短语｜中华人民共和国公民
    | NOUN
      | PROPN "中华人民共和国" =>
          use_term stateNature.prcTerm =>
            model country : ObjectId := stateNature.subject.id =>
              { explanation := "本句所指国籍。", value := .term country }
      | NOUN "公民" =>
          use_term protectListedOwnership.citizenTerm =>
            model root_field workerCitizen : ObjectId := protectListedOwnership.citizen =>
              { explanation := "复用公民身份；不把劳动资格等同于国籍。", value := .term workerCitizen }
    -- AI 层级原文：动词短语｜有劳动的权利和义务
    | VERB
      | VERB "有" =>
          model links : (FactStatus → FactStatus → FactStatus) := FactStatus.and =>
            { explanation := "同一劳动概念分别承载权利和义务。", value := .term links }
      -- AI 层级原文：名词短语｜劳动的权利和义务
      | NOUN collect_selected laborScope
        -- AI 层级原文：名词短语·修饰｜劳动的
        | NOUN .adjunction
          | NOUN "劳动" export_term laborTerm =>
              model labor : ObjectId := ⟨"cn.constitution.art42.labor"⟩ =>
                { explanation := "本条针对公民劳动，与劳动者身份、就业阶段分别核对。", value := .term labor }
          | PART "的",
            { explanation := "劳动同时限定权利与义务。", value := .term laborRights.labor }
        | NOUN "权利" =>
            model laborRight : NKind := .right =>
              { explanation := "确认公民有劳动的权利。", value := .term laborRight }
        | CCONJ "和",
          { explanation := "两项并存。", value := .term laborRights.links }
        | NOUN "义务" .conj =>
            model laborDuty : NKind := .duty =>
              { explanation := "确认原则性义务，不得从本句推出强制方法或处罚。", value := .term laborDuty }
      , { formalization := fun node =>
          model root_field rightAndDuty : (CnLaw.RulePair.Rule (FactStatus × FactStatus) (List NKind × ObjectId) FactStatus) :=
            { applies := fun (scope, citizen) => laborRights.links scope citizen
              blocked := fun _ => .negated
              effect := laborRights.laborScope } =>
          model statusFor :=
            (fun (who : ObjectId) (scope : FactStatus) (identity : ObjectId → ObjectId → ObjectId → FactStatus)
                (evidence : ObjectId → NKind → ObjectId → FactStatus) =>
              let applies := rightAndDuty.activeStatus (scope, identity who country workerCitizen)
              rightAndDuty.effect.1.map fun kind =>
                (kind, applies, evidence who kind rightAndDuty.effect.2)) => node }
    | PUNCT "。"
  -- AI 层级原文：句子｜国家通过各种途径，创造劳动就业条件，加强劳动保护，改善劳动条件，并在发展生产的基础上，提高劳动报酬和福利待遇。
  | S employmentMeasures source 42 "2"
    | NOUN "国家" =>
        model government : ObjectId := stateNature.subject.id =>
          { explanation := "国家是本句的规范主体，不由此指定具体实施机关。", value := .term government }
    -- AI 层级原文：动词短语｜通过各种途径，创造劳动就业条件，加强劳动保护，改善劳动条件
    | VERB collect_selected measures
      -- AI 层级原文：介词短语·修饰｜通过各种途径
      | ADP .adjunction (channelScope := PropertyAttribution.mk employmentMeasures.channels employmentMeasures.openChannelScope)
        | ADP "通过",
          { explanation := "引出采用的途径。", value := .term employmentMeasures.channelScope.subject }
        -- AI 层级原文：名词短语｜各种途径
        | NOUN
          | DET "各种" =>
              model openChannelScope : ObjectId := ⟨"cn.constitution.art42.openChannelScope"⟩ =>
                { explanation := "途径为开放范围，不列举或限定单一方式。", value := .term openChannelScope }
          | NOUN "途径" =>
              model channels : ObjectId := ⟨"cn.constitution.art42.channels"⟩ =>
                { explanation := "核对具体措施采用的途径，不能用来判定义务是否存在。", value := .term channels }
        , { description := "通过各种途径直接统领以下三项措施；不指定唯一途径，也不预断措施已实施。"
            adjunctDistribution := .distributive }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜创造劳动就业条件，加强劳动保护，改善劳动条件
      | VERB
        -- AI 层级原文：动词短语｜创造劳动就业条件
        | VERB
          | VERB "创造" =>
              model create : ObjectId := ⟨"cn.constitution.art42.create"⟩ =>
                { explanation := "国家创造就业条件，不预先判定某人已获工作。", value := .term create }
          -- AI 层级原文：名词短语｜劳动就业条件
          | NOUN
            | NOUN "劳动" =>
                use_term laborRights.laborTerm =>
                  { explanation := "复用本条劳动概念。" }
            | NOUN "就业" export_term employmentTerm =>
                model employment : ObjectId := ⟨"cn.constitution.art42.employment"⟩ =>
                  { explanation := "与就业相关的制度环境，不同于单笔雇佣。", value := .term employment }
            | NOUN "条件" =>
                model employmentConditions : ObjectId := ⟨"cn.constitution.art42.employmentConditions"⟩ =>
                  { explanation := "就业条件作为国家措施的对象。", value := .term employmentConditions }
        | PUNCT "，" []
        -- AI 层级原文：动词短语｜加强劳动保护
        | VERB .conj
          | VERB "加强" =>
              model strengthen : ObjectId := ⟨"cn.constitution.art42.strengthen"⟩ =>
                { explanation := "加强劳动保护是单独提出的措施。", value := .term strengthen }
          -- AI 层级原文：名词短语｜劳动保护
          | NOUN
            | NOUN "劳动" =>
                use_term laborRights.laborTerm =>
                  model protectedLabor : ObjectId := laborRights.labor =>
                    { explanation := "与本条第一款劳动相连。", value := .term protectedLabor }
            | NOUN "保护" =>
                model laborProtection : ObjectId := ⟨"cn.constitution.art42.laborProtection"⟩ =>
                  { explanation := "劳动保护，不等同于改善所有工作条件。", value := .term laborProtection }
        | PUNCT "，" []
        -- AI 层级原文：动词短语｜改善劳动条件
        | VERB .conj
          | VERB "改善" =>
              model improve : ObjectId := ⟨"cn.constitution.art42.improve"⟩ =>
                { explanation := "劳动条件改善独立于前两项。", value := .term improve }
          -- AI 层级原文：名词短语｜劳动条件
          | NOUN
            | NOUN "劳动" =>
                use_term laborRights.laborTerm =>
                  model conditionsLabor : ObjectId := laborRights.labor =>
                    { explanation := "与第一款劳动同义。", value := .term conditionsLabor }
            | NOUN "条件" =>
                model workingConditions : ObjectId := ⟨"cn.constitution.art42.workingConditions"⟩ =>
                  { explanation := "这里是从事劳动的工作条件。", value := .term workingConditions }
      , { formalization := fun node =>
          model root_field measureDuty : NKind := .duty =>
          model root_field unconditionalMeasures : (CnLaw.RulePair.Rule (FactStatus × (ObjectId → FactStatus)) (NKind × List ObjectId) FactStatus) :=
            { applies := fun (scope, actor) => scope.and (actor employmentMeasures.government)
              blocked := fun _ => .negated
              effect := (employmentMeasures.measureDuty, employmentMeasures.measures.map (·.2.2)) } =>
          model root_field measureMethodStatus : (ObjectId → (ObjectId → ObjectId → FactStatus) → FactStatus) :=
            (fun target evidence => if unconditionalMeasures.effect.2.contains target then
                evidence target employmentMeasures.channelScope.subject
              else .undetermined) =>
          model measuresAt :=
            (fun (event : ObjectId) (scope : FactStatus) (actor : ObjectId → FactStatus)
                (evidence : ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) =>
              let duty := unconditionalMeasures.activeStatus (scope, actor)
              employmentMeasures.measures.map fun (action, _, object) =>
                (object, duty, measureMethodStatus object (evidence event government action))) => node }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜并在发展生产的基础上，提高劳动报酬和福利待遇
    | VERB
      | ADV "并",
        { explanation := "另列有前提的提高待遇措施。", value := .term employmentMeasures.raise }
      -- AI 层级原文：介词短语·修饰｜在发展生产的基础上
      | ADP .adjunction .advmod
        | ADP "在",
          { explanation := "提高待遇的前提。", value := .term employmentMeasures.productionBasis }
        -- AI 层级原文：名词短语｜发展生产的基础
        | NOUN
          -- AI 层级原文：动词短语·修饰｜发展生产的
          | VERB .adjunction
            | VERB "发展" =>
                model developProduction : ObjectId := ⟨"cn.constitution.art42.developProduction"⟩ =>
                  { explanation := "生产发展属于提高待遇的基础。", value := .term developProduction }
            | NOUN "生产" =>
                model production : ObjectId := ⟨"cn.constitution.art42.production"⟩ =>
                  { explanation := "社会生产；不能把另一阶段或无关产业的记录直接作为本项证据。", value := .term production }
            | PART "的",
              { explanation := "以发展生产为基础。", value := .term employmentMeasures.developProduction }
          | NOUN "基础" =>
              model productionBasis : ObjectId := ⟨"cn.constitution.art42.productionBasis"⟩ =>
                { explanation := "限定提高劳动报酬和福利待遇，不及前列三个动词。", value := .term productionBasis }
        | ADP "上",
          { explanation := "前提到此为止。", value := .term employmentMeasures.productionBasis }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜提高劳动报酬和福利待遇
      | VERB
        | VERB "提高" =>
            model raise : ObjectId := ⟨"cn.constitution.art42.raise"⟩ =>
              { explanation := "两个待遇对象共享提高这一措施。", value := .term raise }
        -- AI 层级原文：名词短语｜劳动报酬和福利待遇
        | NOUN collect_selected improvements
          -- AI 层级原文：名词短语｜劳动报酬
          | NOUN
            | NOUN "劳动" =>
                use_term laborRights.laborTerm =>
                  model rewardedLabor : ObjectId := laborRights.labor =>
                    { explanation := "复用第一款劳动。", value := .term rewardedLabor }
            | NOUN "报酬" =>
                model remuneration : ObjectId := ⟨"cn.constitution.art42.remuneration"⟩ =>
                  { explanation := "劳动报酬，独立于福利待遇。", value := .term remuneration }
          | CCONJ "和" []
          -- AI 层级原文：名词短语｜福利待遇
          | NOUN .conj
            | NOUN "福利" =>
                model welfare : ObjectId := ⟨"cn.constitution.art42.welfare"⟩ =>
                  { explanation := "福利是这里待遇的类别。", value := .term welfare }
            | NOUN "待遇" =>
                model benefits : ObjectId := ⟨"cn.constitution.art42.benefits"⟩ =>
                  { explanation := "福利待遇与劳动报酬并列。", value := .term benefits }
      , { formalization := fun node =>
          model root_field qualifiedImprovement : (CnLaw.RulePair.Rule (FactStatus × (ObjectId → FactStatus) × (ObjectId → FactStatus)) (NKind × List ObjectId) FactStatus) :=
            { applies := fun (scope, actor, evidence) => scope.and ((actor employmentMeasures.government).and
                (evidence employmentMeasures.productionBasis))
              blocked := fun _ => .negated
              effect := (employmentMeasures.measureDuty, employmentMeasures.improvements.map Prod.snd) } =>
          model improvementAt :=
            (fun (event : ObjectId) (scope : FactStatus) (actor : ObjectId → FactStatus)
                (foundation : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
                (performance : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) =>
              let due := qualifiedImprovement.activeStatus
                (scope, actor, foundation event developProduction production)
              qualifiedImprovement.effect.2.map fun object =>
                (object, due, performance event government employmentMeasures.raise object)) => node }
    | PUNCT "。"
  -- AI 层级原文：句子｜劳动是一切有劳动能力的公民的光荣职责。
  | S capableLabor source 42 "3"
    | NOUN "劳动" =>
        use_term laborRights.laborTerm =>
          model coveredLabor : ObjectId := laborRights.labor =>
            { explanation := "复用第一款的劳动。", value := .term coveredLabor }
    | VERB "是" =>
        model links : (FactStatus → FactStatus → FactStatus) := FactStatus.and =>
          { explanation := "把劳动归为适格公民的职责。", value := .term links }
    -- AI 层级原文：名词短语｜一切有劳动能力的公民的光荣职责
    | NOUN
      -- AI 层级原文：名词短语·修饰｜一切有劳动能力的公民的
      | NOUN .adjunction
        -- AI 层级原文：名词短语｜一切有劳动能力的公民
        | NOUN
          | DET "一切" =>
              model everyone : CnLaw.LegalModel.ScopeQuantifier := .universal =>
                { explanation := "统摄本短语所列范围。", value := .term everyone }
          -- AI 层级原文：动词短语·修饰｜有劳动能力的
          | VERB .adjunction
            | VERB "有" =>
                model capacityPossession : ObjectId := ⟨"cn.constitution.art42.capacityPossession"⟩ =>
                  { explanation := "核实同一个公民的劳动能力。", value := .term capacityPossession }
            -- AI 层级原文：名词短语｜劳动能力
            | NOUN
              | NOUN "劳动" =>
                  use_term laborRights.laborTerm =>
                    model capacityLabor : ObjectId := laborRights.labor =>
                      { explanation := "劳动是能力的具体领域。", value := .term capacityLabor }
              | NOUN "能力" =>
                  model capacity : ObjectId := ⟨"cn.constitution.art42.capacity"⟩ =>
                    { explanation := "劳动能力须依证据判断，不因国籍或年龄自动推出。", value := .term capacity }
            | PART "的",
              { explanation := "限定具备劳动能力者。", value := .term capableLabor.capacity }
          | NOUN "公民" =>
              use_term protectListedOwnership.citizenTerm =>
                model root_field citizen : ObjectId := protectListedOwnership.citizen =>
                  { explanation := "复用公民身份；不把劳动资格等同于国籍。", value := .term citizen }
        | PART "的",
          { explanation := "职责属于这里限定的公民。", value := .term capableLabor.citizen }
      | ADJ "光荣" =>
          model honorable : ObjectId := ⟨"cn.constitution.art42.honorable"⟩ =>
            { explanation := "职责的价值表达，不推出处罚。", value := .term honorable }
      | NOUN "职责" =>
          model capacityModality : NKind := .duty =>
            { explanation := "有劳动能力的公民的职责。", value := .term capacityModality }
      , { formalization := fun node =>
          model root_field capacityDuty : (CnLaw.RulePair.Rule (FactStatus × FactStatus × (ObjectId → FactStatus)) (NKind × ObjectId) FactStatus) :=
            { applies := fun (scope, citizen, facts) =>
                if capableLabor.everyone == .universal then capableLabor.links scope (citizen.and (facts capableLabor.capacity))
                else .undetermined
              blocked := fun _ => .negated
              effect := (capableLabor.capacityModality, capableLabor.coveredLabor) } =>
          model capacityFor :=
            (fun (person : ObjectId) (scope : FactStatus) (classify : ObjectId → ObjectId → FactStatus)
                (ability : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) =>
              capacityDuty.activeStatus (scope, classify person citizen,
                ability person capacityPossession capacityLabor)) => node }
    | PUNCT "。"
  -- AI 层级原文：句子｜国营企业和城乡集体经济组织的劳动者都应当以国家主人翁的态度对待自己的劳动。
  | S conductAtWork source 42 "3"
      ({ conclusion := "核当版两类组织劳动者对待本人劳动的态度。",
         scopeNote := "1993 年国营改国有。组织性质和劳动关系分别取证，不从职责推定履行。",
         value := conductAssessment earlier later worker employmentOf eitherEmployer collectiveOrganization urbanRural })
    -- AI 层级原文：名词短语｜国营企业和城乡集体经济组织的劳动者
    | NOUN
      -- AI 层级原文：名词短语·修饰｜国营企业和城乡集体经济组织的
      | NOUN .adjunction
        -- AI 层级原文：名词短语｜国营企业和城乡集体经济组织
        | NOUN
          -- AI 层级原文：名词短语｜国营企业
          | NOUN through .amended1988 bind_selected earlier := (runEnterprise, stateRun)
            | NOUN "国营" =>
                model stateRun : ObjectId := operateAutonomously.stateRun =>
                  { explanation := "旧版按国营性质核对。", value := .term stateRun }
            | NOUN "企业" =>
                model runEnterprise : ObjectId := operateAutonomously.runEnterprise =>
                  { explanation := "沿用第十六条的企业类别。", value := .term runEnterprise }
            , { formalization := fun node => use_term operateAutonomously.stateRunTerm => node }
          -- AI 层级原文：名词短语｜国有企业
          | NOUN retained_from .amended1993 bind_selected later := (ownedEnterprise, stateOwned)
            | NOUN "国有" =>
                model stateOwned : ObjectId := operateAutonomously.stateOwned =>
                  { explanation := "新版按国有性质核对。", value := .term stateOwned }
            | NOUN "企业" =>
                model ownedEnterprise : ObjectId := operateAutonomously.ownedEnterprise =>
                  { explanation := "企业同类不代表性质相同。", value := .term ownedEnterprise }
            , { formalization := fun node => use_term operateAutonomously.stateOwnedTerm => node }
          | CCONJ "和" =>
              model eitherEmployer : (FactStatus → FactStatus → FactStatus) := FactStatus.or =>
                { explanation := "两类均列入，个别劳动者所属组织符合其中一类即可。", value := .term eitherEmployer }
          -- AI 层级原文：名词短语｜城乡集体经济组织
          | NOUN .conj
            | NOUN "城乡" =>
                model urbanRural : ObjectId := ⟨"cn.constitution.art42.urbanRural"⟩ =>
                  { explanation := "同时指城镇和乡村，不限农村。", value := .term urbanRural }
            | NOUN "集体经济组织" =>
                model collectiveOrganization : ObjectId := ⟨"cn.constitution.art42.collectiveOrganization"⟩ =>
                  { explanation := "另一并列机构类别；须核劳动者与该组织的关系。", value := .term collectiveOrganization }
        | PART "的" =>
            model employmentOf : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) :=
              PropertyAttribution.mk =>
                { explanation := "确定劳动关系归属。", value := .term employmentOf }
      | NOUN "劳动者" =>
          model worker : ObjectId := ⟨"cn.constitution.art42.worker"⟩ =>
            { explanation := "限定为在上述两类组织劳动的人。", value := .term worker }
    -- AI 层级原文：动词短语｜都应当以国家主人翁的态度对待自己的劳动
    | VERB bind_selected conductAssessment :=
        (fun (earlier later : Option (ObjectId × ObjectId)) (worker : ObjectId)
            (employmentOf : ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId)
            (eitherEmployer : FactStatus → FactStatus → FactStatus) (collectiveOrganization urbanRural : ObjectId) =>
          do
            let [(enterprise, nature)] := [earlier, later].reduceOption | none
            let duty : CnLaw.RulePair.Rule
                (FactStatus × FactStatus × (ObjectId → ObjectId → FactStatus) × (ObjectId → FactStatus))
                (NKind × ObjectId) FactStatus := {
              applies := fun (scope, person, employer, collective) =>
                if allWorkers == CnLaw.LegalModel.ScopeQuantifier.universal then
                  scope.and (person.and (eitherEmployer (employer enterprise nature) (collective collectiveOrganization)))
                else .undetermined
              blocked := fun _ => .negated
              effect := (workDuty, attitude) }
            return (duty, fun (person employer : ObjectId) (scope : FactStatus)
                (works : ObjectId → PropertyAttribution ObjectId ObjectId → FactStatus)
                (classify : ObjectId → ObjectId → ObjectId → FactStatus)
                (observed : ObjectId → PropertyAttribution ObjectId (ObjectId × ObjectId) →
                    PropertyAttribution ObjectId (PropertyAttribution ObjectId (ObjectId × ObjectId)) → FactStatus) =>
              let applies := duty.activeStatus (scope, works person (employmentOf worker employer),
                classify employer, fun kind => classify employer kind urbanRural)
              (applies, observed person (laborOf ownLabor (person, self))
                (mannerOf treat (roleOf attitude (country, master))))))
      | ADV "都" =>
          model allWorkers : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "职责及于两类组织的劳动者。", value := .term allWorkers }
      | AUX "应当" =>
          model workDuty : NKind := .duty =>
            { explanation := "保留该职责的规范表达，不另设处罚。", value := .term workDuty }
      -- AI 层级原文：介词短语·修饰｜以国家主人翁的态度
      | ADP .adjunction .advmod
        | ADP "以" =>
            model mannerOf : (ObjectId → (PropertyAttribution ObjectId (ObjectId × ObjectId)) → PropertyAttribution ObjectId (PropertyAttribution ObjectId (ObjectId × ObjectId))) :=
              PropertyAttribution.mk =>
                { explanation := "对待劳动所持的态度。", value := .term mannerOf }
        -- AI 层级原文：名词短语｜国家主人翁的态度
        | NOUN
          -- AI 层级原文：名词短语·修饰｜国家主人翁的
          | NOUN .adjunction
            | NOUN "国家" =>
                model country : ObjectId := stateNature.subject.id =>
                  { explanation := "主人翁所指的国家。", value := .term country }
            | NOUN "主人翁" =>
                model master : ObjectId := ⟨"cn.constitution.art42.master"⟩ =>
                  { explanation := "态度措辞不同于生产资产所有权。", value := .term master }
            | PART "的" =>
                model roleOf : (ObjectId → (ObjectId × ObjectId) → PropertyAttribution ObjectId (ObjectId × ObjectId)) :=
                  PropertyAttribution.mk =>
                    { explanation := "主人翁修饰态度，不认定所有权。", value := .term roleOf }
          | NOUN "态度" =>
              model attitude : ObjectId := ⟨"cn.constitution.art42.attitude"⟩ =>
                { explanation := "本句描述对待劳动的态度。", value := .term attitude }
      | VERB "对待" =>
          model treat : ObjectId := ⟨"cn.constitution.art42.treat"⟩ =>
            { explanation := "对待自己的劳动。", value := .term treat }
      -- AI 层级原文：名词短语｜自己的劳动
      | NOUN
        -- AI 层级原文：名词短语·修饰｜自己的
        | NOUN .adjunction
          | PRON "自己" =>
              model self : ObjectId := ⟨"cn.constitution.art42.self"⟩ =>
                { explanation := "指当前劳动者本人。", value := .term self }
          | PART "的" =>
              model laborOf : (ObjectId → (ObjectId × ObjectId) → PropertyAttribution ObjectId (ObjectId × ObjectId)) :=
                PropertyAttribution.mk =>
                  { explanation := "劳动属于同一劳动者。", value := .term laborOf }
        | NOUN "劳动" =>
            use_term laborRights.laborTerm =>
              model ownLabor : ObjectId := laborRights.labor =>
                { explanation := "同一劳动概念。", value := .term ownLabor }
    | PUNCT "。"
  -- AI 层级原文：句子｜国家提倡社会主义劳动竞赛，奖励劳动模范和先进工作者。
  | S promoteAndReward source 42 "3"
    | NOUN "国家" =>
        model government : ObjectId := stateNature.subject.id =>
          { explanation := "国家是本句的规范主体，不由此指定具体实施机关。", value := .term government }
    -- AI 层级原文：动词短语｜提倡社会主义劳动竞赛
    | VERB
      | VERB "提倡" =>
          model encourage : NKind := .other =>
            { explanation := "提倡不是设置强制参加义务。", value := .term encourage }
      -- AI 层级原文：名词短语｜社会主义劳动竞赛
      | NOUN
        | NOUN "社会主义" =>
            model socialism : ObjectId := stateNature.ideology =>
              { explanation := "限定劳动竞赛的性质。", value := .term socialism }
        | NOUN "劳动" =>
            use_term laborRights.laborTerm =>
              model competitionLabor : ObjectId := laborRights.labor =>
                { explanation := "指劳动领域。", value := .term competitionLabor }
        | NOUN "竞赛" =>
            model competition : ObjectId := ⟨"cn.constitution.art42.competition"⟩ =>
              { explanation := "所提倡的活动。", value := .term competition }
      , { formalization := fun node =>
            model root_field competitionPolicy :
              (CnLaw.RulePair.Rule (FactStatus × (ObjectId → FactStatus)) (NKind × ObjectId) FactStatus) :=
              { applies := fun (scope, actor) => scope.and (actor promoteAndReward.government)
                blocked := fun _ => .negated
                effect := (promoteAndReward.encourage, promoteAndReward.competition) } => node }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜奖励劳动模范和先进工作者
    | VERB
      | VERB "奖励" =>
          model reward : NKind := .other =>
            { explanation := "国家奖励的另一规范，不是参加竞赛即当然得奖。", value := .term reward }
      -- AI 层级原文：名词短语｜劳动模范和先进工作者
      | NOUN collect_selected recipients
        | NOUN "劳动模范" =>
            model modelWorker : ObjectId := ⟨"cn.constitution.art42.modelWorker"⟩ =>
              { explanation := "奖励所列主体之一。", value := .term modelWorker }
        | CCONJ "和" []
        | NOUN "先进工作者" .conj =>
            model advancedWorker : ObjectId := ⟨"cn.constitution.art42.advancedWorker"⟩ =>
              { explanation := "独立并列，不要求兼为劳动模范。", value := .term advancedWorker }
      , { formalization := fun node =>
          model root_field awards : (CnLaw.RulePair.Rule (FactStatus × (ObjectId → FactStatus) × (ObjectId → FactStatus)) NKind FactStatus) :=
            { applies := fun (scope, actor, qualifying) => scope.and ((actor promoteAndReward.government).and
                (FactStatus.any (promoteAndReward.recipients.map qualifying)))
              blocked := fun _ => .negated
              effect := promoteAndReward.reward } =>
          model awardAt :=
            (fun (event person : ObjectId) (scope : FactStatus) (actor : ObjectId → FactStatus)
                (qualifies : ObjectId → ObjectId → ObjectId → FactStatus)
                (awarded : ObjectId → ObjectId → ObjectId → FactStatus) =>
              (awards.activeStatus (scope, actor, qualifies event person), awarded event government person)) => node }
    | PUNCT "。"
  -- AI 层级原文：句子｜国家提倡公民从事义务劳动。
  | S promoteVolunteering source 42 "3"
    | NOUN "国家" =>
        model government : ObjectId := stateNature.subject.id =>
          { explanation := "国家是本句的规范主体，不由此指定具体实施机关。", value := .term government }
    -- AI 层级原文：动词短语｜提倡公民从事义务劳动
    | VERB
      | VERB "提倡" =>
          model encouragement : NKind := .other =>
            { explanation := "政策倡导，而不是可强制的义务或处分依据。", value := .term encouragement }
      | NOUN "公民" =>
          use_term protectListedOwnership.citizenTerm =>
            model root_field citizen : ObjectId := protectListedOwnership.citizen =>
              { explanation := "复用公民身份；不把劳动资格等同于国籍。", value := .term citizen }
      | VERB "从事" =>
          model participate : ObjectId := ⟨"cn.constitution.art42.participate"⟩ =>
            { explanation := "参加的行为对象为义务劳动。", value := .term participate }
      -- AI 层级原文：名词短语｜义务劳动
      | NOUN
        | NOUN "义务" =>
            model voluntaryCharacter : ObjectId := ⟨"cn.constitution.art42.volunteerLabor"⟩ =>
              { explanation := "义务劳动是所倡导的活动名称，非本句的规范类型。", value := .term voluntaryCharacter }
        | NOUN "劳动" =>
            use_term laborRights.laborTerm =>
              model volunteerLabor : ObjectId := laborRights.labor =>
                { explanation := "此处为倡导从事的义务劳动。", value := .term volunteerLabor }
      , { formalization := fun node =>
          model root_field encouragementRule : (CnLaw.RulePair.Rule (FactStatus × (ObjectId → FactStatus) × FactStatus) (NKind × ObjectId) FactStatus) :=
            { applies := fun (scope, actor, citizen) => scope.and ((actor promoteVolunteering.government).and citizen)
              blocked := fun _ => .negated
              effect := (promoteVolunteering.encouragement, promoteVolunteering.voluntaryCharacter) } => node }
    | PUNCT "。"
  -- AI 层级原文：句子｜国家对就业前的公民进行必要的劳动就业训练。
  | S preEmploymentTraining source 42 "4"
    | NOUN "国家" =>
        model government : ObjectId := stateNature.subject.id =>
          { explanation := "国家是本句的规范主体，不由此指定具体实施机关。", value := .term government }
    -- AI 层级原文：动词短语｜对就业前的公民进行必要的劳动就业训练
    | VERB
      -- AI 层级原文：介词短语·修饰｜对就业前的公民
      | ADP .adjunction
        | ADP "对",
          { explanation := "训练对象。", value := .term preEmploymentTraining.trainee }
        -- AI 层级原文：名词短语｜就业前的公民
        | NOUN
          -- AI 层级原文：名词短语·修饰｜就业前的
          | NOUN .adjunction
            | NOUN "就业" =>
                use_term employmentMeasures.employmentTerm =>
                  model employment : ObjectId := employmentMeasures.employment =>
                    { explanation := "就业阶段的参照。", value := .term employment }
            | NOUN "前" =>
                model beforeEmployment : ObjectId := ⟨"cn.constitution.art42.beforeEmployment"⟩ =>
                  { explanation := "核定该公民在所问时点尚处于就业前。", value := .term beforeEmployment }
            | PART "的",
              { explanation := "限定该公民的就业阶段。", value := .term preEmploymentTraining.beforeEmployment }
          | NOUN "公民" =>
              use_term protectListedOwnership.citizenTerm =>
                model root_field trainee : ObjectId := protectListedOwnership.citizen =>
                  { explanation := "复用公民身份；不把劳动资格等同于国籍。", value := .term trainee }
      | VERB "进行" =>
          model trainingDuty : NKind := .duty =>
            { explanation := "实施必要的就业训练。", value := .term trainingDuty }
      -- AI 层级原文：名词短语｜必要的劳动就业训练
      | NOUN
        -- AI 层级原文：名词短语·修饰｜必要的
        | NOUN .adjunction
          | ADJ "必要" =>
              model necessary : ObjectId := ⟨"cn.constitution.art42.necessary"⟩ =>
                { explanation := "训练须对该对象为必要。", value := .term necessary }
          | PART "的",
            { explanation := "训练须有必要性。", value := .term preEmploymentTraining.necessary }
        -- AI 层级原文：名词短语｜劳动就业训练
        | NOUN
          | NOUN "劳动" =>
              use_term laborRights.laborTerm =>
                model trainingLabor : ObjectId := laborRights.labor =>
                  { explanation := "第一款的劳动概念。", value := .term trainingLabor }
          | NOUN "就业" =>
              use_term employmentMeasures.employmentTerm =>
                model trainingEmployment : ObjectId := employmentMeasures.employment =>
                  { explanation := "就业为训练目的。", value := .term trainingEmployment }
          | NOUN "训练" =>
              model training : ObjectId := ⟨"cn.constitution.art42.training"⟩ =>
                { explanation := "劳动就业训练的行为。", value := .term training }
      , { formalization := fun node =>
          model root_field trainingRule : (CnLaw.RulePair.Rule (FactStatus × (ObjectId → FactStatus) × FactStatus × (ObjectId → FactStatus)) (NKind × ObjectId) FactStatus) :=
            { applies := fun (scope, actor, citizen, evidence) => scope.and ((actor preEmploymentTraining.government).and
                (citizen.and ((evidence preEmploymentTraining.beforeEmployment).and (evidence preEmploymentTraining.necessary))))
              blocked := fun _ => .negated
              effect := (preEmploymentTraining.trainingDuty, preEmploymentTraining.training) } =>
          model trainingFor :=
            (fun (person event : ObjectId) (scope : FactStatus) (actor : ObjectId → FactStatus)
                (classify : ObjectId → ObjectId → FactStatus)
                (condition : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) =>
              trainingRule.activeStatus (scope, actor, classify person trainee, condition event person training)) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.LaborAndEmployment

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«042-LaborAndEmployment»
import CnLawNational.N.Constitution.S001.Part001
import CnLaw.Syntax.SharedAdjunct

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.LaborAndEmployment
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.StateEnterprise

private def sentences := article42.reviewProjection.sentences
#guard sentences.length == 42
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "3")).length == 24


private def firstRule := laborRights.model.expected.rightAndDuty
#guard laborRights.laborScope == ([NKind.right, NKind.duty], laborRights.labor)
#guard firstRule.effect.1 == [.right, .duty]
#guard firstRule.activeStatus (.established, .established) == .established
#guard firstRule.activeStatus (.established, .undetermined) == .undetermined

private def base := employmentMeasures.model.expected.unconditionalMeasures
private def qualified := employmentMeasures.model.expected.qualifiedImprovement
private def state (id : OrgId) : FactStatus :=
  if id == employmentMeasures.government then .established else .negated
#guard base.effect.2.length == 3
#guard qualified.effect.2.length == 2
#guard qualified.effect.2.all (fun o => !(base.effect.2.contains o))
#guard base.activeStatus (.established, state) == .established
#guard qualified.activeStatus (.established, state, fun _ => .negated) == .negated
#guard qualified.activeStatus (.established, state, fun _ => .undetermined) == .undetermined
#guard qualified.activeStatus (.established, state, fun id =>
  if id == employmentMeasures.productionBasis then .established else .negated) == .established

private def methodStatus := employmentMeasures.model.expected.measureMethodStatus
private def evidenceStates : List FactStatus := [.established, .negated, .undetermined]
#guard base.effect.2.all (fun target => evidenceStates.all (fun status =>
  methodStatus target (fun object channel =>
    if object == target && channel == employmentMeasures.channels then status else .negated) == status))
#guard base.effect.2.all (fun target => methodStatus target
  (fun _ channel => if channel == employmentMeasures.channels then .negated else .established) == .negated)
#guard qualified.effect.2.all fun target =>
  methodStatus target (fun _ _ => .established) == .undetermined
#guard (sentences.filter (·.source.provision.paragraph == "2")).all fun row =>
  row.sharedAdjunctAttachments.map (fun edge =>
    ((row.tree.atPath? edge.source).map (String.join ∘ Tree.tokens),
      (row.tree.atPath? edge.target).map (String.join ∘ Tree.tokens), edge.distribution)) ==
    ["创造劳动就业条件", "加强劳动保护", "改善劳动条件"].map fun phrase =>
      (some "通过各种途径", some phrase, .distributive)
#guard employmentMeasures.channelScope.subject == employmentMeasures.channels

#guard capableLabor.capacityDuty.activeStatus (.established, .established, fun _ => .negated) == .negated
#guard capableLabor.capacityDuty.activeStatus (.established, .established, fun _ => .undetermined) == .undetermined
#guard capableLabor.capacityDuty.activeStatus (.established, .established, fun _ => .established)
  == .established

private def statuses : List FactStatus := [.established, .negated, .undetermined]

private def employerAt (edition : Edition) (run owned collective : FactStatus) : Bool :=
  let expected := if edition == .enacted1982 || edition == .amended1988 then run else owned
  (conductAtWork.modelAt edition).any fun m =>
    m.expected.1.activeStatus (.established, .established,
      fun enterprise nature =>
        if enterprise != operateAutonomously.runEnterprise then .negated
        else if nature == operateAutonomously.stateRun then run
        else if nature == operateAutonomously.stateOwned then owned
        else .negated,
      fun id => if id == conductAtWork.collectiveOrganization then collective else .negated)
      == expected.or collective

#guard ([.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018] : List Edition).all
  (fun e => statuses.all fun run => statuses.all fun owned =>
    statuses.all fun collective => employerAt e run owned collective)

#guard promoteVolunteering.encouragementRule.effect.1 == .other
#guard promoteVolunteering.encouragementRule.effect.2 != firstRule.effect.2
#guard promoteAndReward.model.expected.competitionPolicy.activeStatus (.established, state) == .established
#guard promoteAndReward.model.expected.competitionPolicy.effect.1 == .other
#guard promoteAndReward.awards.activeStatus (.established, state, fun k =>
  if k == promoteAndReward.advancedWorker then .established else .negated) == .established
#guard promoteAndReward.awards.activeStatus (.established, state, fun k =>
  if k == promoteAndReward.modelWorker then .established else .negated) == .established
#guard promoteAndReward.awards.activeStatus (.established, state, fun _ => .undetermined) == .undetermined

#guard preEmploymentTraining.trainingRule.activeStatus (.established, state, .established, fun _ => .established)
  == .established
#guard preEmploymentTraining.trainingRule.activeStatus (.established, state, .established, fun k =>
  if k == preEmploymentTraining.beforeEmployment then .negated else .established) == .negated
#guard preEmploymentTraining.trainingRule.activeStatus (.established, state, .established, fun k =>
  if k == preEmploymentTraining.necessary then .undetermined else .established) == .undetermined

private def national1 := CnLawNational.N.Constitution.S001.i_98.rules
private def national2 := CnLawNational.N.Constitution.S001.i_99.rules
private def national3 := CnLawNational.N.Constitution.S001.i_100.rules
private def national4 := CnLawNational.N.Constitution.S001.i_101.rules
private def current := (sentences.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)
-- The published Norm snapshot omits the first sentence of paragraph 3, and
-- records paragraph 1 as a right; the source independently supplies both gaps.
#guard national3.length == 2
#guard national3[0]!.quote == current[3]!
#guard national3[1]!.quote == current[4]! ++ current[5]!
#guard national3.map (·.kind) == [.duty, .other]
#guard [national1[0]!.quote,national2[0]!.quote,national4[0]!.quote] ==
  [current[0]!,current[1]!,current[6]!]

private def spanText (row : SentenceProjection) (span : Nat × Nat) : String :=
  ((row.source.quotation.drop span.1).take (span.2 - span.1)).toString
#guard (sentences.filter (·.source.provision.paragraph == "1")).all fun row =>
  row.source.quotation.endsWith "。" &&
  row.tree.constituentSpans.any (fun modifier =>
    spanText row modifier.span == "劳动的" && modifier.parent.isSome &&
    ["权利", "义务"].all (fun term => row.tree.constituentSpans.any fun member =>
      spanText row member.span == term && member.parent == modifier.parent))

#guard (sentences.filter (·.source.provision.paragraph == "2")).all fun row =>
  row.tree.constituentSpans.any fun foundation =>
    spanText row foundation.span == "在发展生产的基础上" &&
    row.tree.constituentSpans.any (fun increase =>
      spanText row increase.span == "提高劳动报酬和福利待遇" &&
      increase.parent == foundation.parent)

#print axioms conductAtWork.modelAt

#guard ([.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018] : List Edition).all
  (fun e => (editionFamily.reference? e).any fun ref =>
    let workforce := sentences.filter (fun row => row.source.provision.edition == ref.key &&
      row.source.quotation.endsWith "态度对待自己的劳动。")
    let expected := if e == .enacted1982 || e == .amended1988 then "国营企业" else "国有企业"
    workforce.length == 1 && workforce.all (fun row => row.source.quotation.startsWith expected))
#guard laborRights.termEntries.any (fun r => r.spelling == "劳动" && r.declaresTerm)
#guard employmentMeasures.termEntries.any (fun r => r.spelling == "劳动" && !r.declaresTerm)
example : laborRights.laborTerm.exportedModel.value = laborRights.labor := rfl
#guard employmentMeasures.syntax.components.any fun component =>
  component.text == "劳动" && component.explanation == "复用本条劳动概念。" &&
    match component.value with
    | .term _ => true
    | _ => false
#guard preEmploymentTraining.termEntries.any (fun r => r.spelling == "就业" && !r.declaresTerm)

-- 独立列出各措施的取证键，避免用被测清单本身生成预期。
private def targets42 : List ObjectId :=
  [⟨"cn.constitution.art42.employmentConditions"⟩, ⟨"cn.constitution.art42.laborProtection"⟩,
   ⟨"cn.constitution.art42.workingConditions"⟩]
private def benefits42 : List ObjectId :=
  [⟨"cn.constitution.art42.remuneration"⟩, ⟨"cn.constitution.art42.benefits"⟩]
#guard base.effect.2 == targets42 && qualified.effect.2 == benefits42
#guard benefits42.all fun o => methodStatus o (fun _ _ => .established) == .undetermined
#guard national1[0]!.kind == .right

private def worker42 : ObjectId := ⟨"worker"⟩
private def firm42 : ObjectId := ⟨"employer"⟩
private def event42 : ObjectId := ⟨"event"⟩
private def fact42 (b : Bool) : FactStatus := if b then .established else .undetermined
#guard laborRights.statusFor worker42 .established
  (fun p c k => fact42 (p == worker42 && c == employmentMeasures.government && k == laborRights.workerCitizen))
  (fun p k o => fact42 (p == worker42 && k == .right && o == laborRights.labor)) ==
  [(.right, .established, .established), (.duty, .established, .undetermined)]
#guard capableLabor.capacityFor worker42 .established (fun _ _ => .established)
  (fun p a l k => fact42 (p == worker42 && a == capableLabor.capacityPossession &&
    l == laborRights.labor && k == capableLabor.capacity)) == .established
#guard capableLabor.capacityFor firm42 .established (fun _ _ => .established)
  (fun p _ _ _ => fact42 (p == worker42)) == .undetermined
#guard employmentMeasures.measuresAt event42 .established state
  (fun _ _ _ _ _ => .undetermined) ==
  targets42.map (fun o => (o, FactStatus.established, FactStatus.undetermined))
#guard employmentMeasures.measuresAt event42 .established state
  (fun e g a o c => fact42 (e == event42 && g == employmentMeasures.government &&
    c == employmentMeasures.channels && [(employmentMeasures.create, targets42[0]),
      (employmentMeasures.strengthen, targets42[1]), (employmentMeasures.improve, targets42[2])].contains (a,o))) ==
  targets42.map (fun o => (o, FactStatus.established, FactStatus.established))
#guard statuses.all fun basis =>
  employmentMeasures.improvementAt event42 .established state
    (fun e a o k => if e == event42 && a == employmentMeasures.developProduction &&
      o == employmentMeasures.production && k == employmentMeasures.productionBasis then basis else .negated)
    (fun e g a o => fact42 (e == event42 && g == employmentMeasures.government &&
      a == employmentMeasures.raise && o == benefits42[0])) ==
    [(benefits42[0], basis, .established), (benefits42[1], basis, .undetermined)]

private def employment42 (e : Edition) : Bool :=
  let old := e == .enacted1982 || e == .amended1988
  let nature := if old then operateAutonomously.stateRun else operateAutonomously.stateOwned
  let term := if old then operateAutonomously.stateRunTerm else operateAutonomously.stateOwnedTerm
  let refs := (conductAtWork.termOccurrencesAt e).filter fun r =>
    r.term == operateAutonomously.stateRunTerm || r.term == operateAutonomously.stateOwnedTerm
  refs.length == 1 && refs.all (fun r => !r.declaresTerm && r.term == term) &&
    (conductAtWork.modelAt e).any fun m =>
      let check := fun employer =>
        m.expected.2 worker42 employer .established
          (fun p job => fact42 (p == worker42 && job.property == firm42 && job.subject == conductAtWork.worker))
          (fun f k n => fact42 (f == firm42 && k == operateAutonomously.runEnterprise && n == nature))
          (fun p work act =>
            fact42 (p == worker42 && work.subject == laborRights.labor &&
              work.property == (worker42, conductAtWork.self) && act.subject == conductAtWork.treat &&
              act.property.subject == conductAtWork.attitude &&
              act.property.property == (employmentMeasures.government, conductAtWork.master)))
      check firm42 == (.established, .established) && (check event42).1 == .undetermined

#guard ([.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018] : List Edition).all
  employment42

#guard statuses.all fun received =>
  let check := fun e p => promoteAndReward.awardAt e p .established state
    (fun incident who kind => fact42 (incident == event42 && who == worker42 && kind == promoteAndReward.modelWorker))
    (fun incident g who => if incident == event42 && g == employmentMeasures.government && who == worker42
      then received else .undetermined)
  check event42 worker42 == (.established, received) &&
    check firm42 worker42 == (.undetermined, .undetermined) &&
    check event42 firm42 == (.undetermined, .undetermined)
#guard
  let check := fun p e => preEmploymentTraining.trainingFor p e .established state
    (fun who k => fact42 (who == worker42 && k == preEmploymentTraining.trainee))
    (fun incident who what k => fact42 (incident == event42 && who == worker42 &&
      what == preEmploymentTraining.training &&
      [preEmploymentTraining.beforeEmployment, preEmploymentTraining.necessary].contains k))
  check worker42 event42 == .established && check worker42 firm42 == .undetermined &&
    check firm42 event42 == .undetermined

#guard sentences.all fun row =>
  let groups := row.tree.subtrees.map fun n => n.children.map (String.join ∘ Tree.tokens)
  let text := row.source.quotation
  if text.startsWith "国家通过" then
    groups.contains ["通过各种途径", "，", "创造劳动就业条件，加强劳动保护，改善劳动条件"] &&
    groups.contains ["并", "在发展生产的基础上", "，", "提高劳动报酬和福利待遇"]
  else if text.startsWith "劳动是" then groups.contains ["一切有劳动能力的公民的", "光荣", "职责"]
  else if text.endsWith "自己的劳动。" then
    let old := ["1982-12-04", "1988-04-12"].contains row.source.provision.edition
    groups.contains [if old then "国营企业" else "国有企业", "和", "城乡集体经济组织"] &&
    groups.contains ["自己的", "劳动"]
  else if text.contains "奖励" then groups.contains ["劳动模范", "和", "先进工作者"]
  else true
CNLAW-END-TESTS -/
