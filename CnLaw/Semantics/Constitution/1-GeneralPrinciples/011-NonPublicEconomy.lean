import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«006-EconomicSystem»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«015-EconomicOrder»

/-!
# 宪法总纲：个体、私营和其他非公有制经济

1988 年增加私营经济条款，1999 年改写经济地位，2004 年扩展保障并明示依法监管。
经济地位、允许存在发展、保护合法权益、促进发展和监督管理分别建模。
-/
namespace CnLaw.Semantics.Constitution.NonPublicEconomy

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.LegalModel CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.EconomicSystem (publicOwnershipFoundation)
open CnLaw.Semantics.Constitution.EconomicOrder

formalized_article article11
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜在法律规定范围内的城乡劳动者个体经济，是社会主义公有制经济的补充。
  | S individualSupplement source 11 "1" retained_from .enacted1982 through .amended1993
    -- AI 层级原文：名词短语｜在法律规定范围内的城乡劳动者个体经济
    | NOUN
      -- AI 层级原文：介词短语·修饰｜在法律规定范围内的
      | ADP .adjunction
        | ADP "在",
            { explanation := "与内共同引出同一法定范围。", value := .term individualSupplement.statutorilyWithin }
        -- AI 层级原文：名词短语｜法律规定范围
        | NOUN
          | NOUN "法律" =>
              model root_field individualScopeLaw : ObjectId := ⟨"cn.constitution.art11.individualScopeLaw"⟩ =>
                { explanation := "只有适用于该经济活动的法律可以供核对范围。", value := .term individualScopeLaw }
          | NOUN "规定" =>
              model root_field individualScopePrescription : ObjectId := ⟨"cn.constitution.art11.individualScopePrescription"⟩ =>
                { explanation := "要求该法律确有相关规定。", value := .term individualScopePrescription }
          | NOUN "范围" =>
              model root_field individualScope : ObjectId := ⟨"cn.constitution.art11.individualPermittedScope"⟩ =>
                { explanation := "原文范围限定同一经济活动，不能凭经济类型判断其已在范围内。", value := .term individualScope }
        | ADP "内" =>
            model statutorilyWithin :
              ((ObjectId → ObjectId → ObjectId → FactStatus) → FactStatus) :=
              (fun covers => covers individualSupplement.individualScopeLaw
                individualSupplement.individualScopePrescription individualSupplement.individualScope) =>
                { explanation := "核同一法律、规定和范围的证据。", value := .term statutorilyWithin }
        | PART "的" =>
            model restrictIndividual : (FactStatus → FactStatus → FactStatus) := FactStatus.and =>
              { explanation := "上述范围限定后接的个体经济。", value := .term restrictIndividual }
      -- AI 层级原文：名词短语｜城乡劳动者个体经济
      | NOUN
        -- AI 层级原文：名词短语·修饰｜城乡劳动者
        | NOUN .adjunction
          | NOUN "城乡" =>
              model workerAreas : ObjectId := ⟨"cn.constitution.art11.urbanAndRuralWorkers"⟩ =>
                { explanation := "不只限定城镇或乡村其中之一。", value := .term workerAreas }
          | NOUN "劳动者" =>
              model individualWorkers : ObjectId := ⟨"cn.constitution.art11.individualEconomyWorkers"⟩ =>
                { explanation := "限定为劳动者的经济活动，不由其身份自动建立许可。", value := .term individualWorkers }
        -- AI 层级原文：名词短语｜个体经济
        | NOUN export_term individualEconomyTerm
          | ADJ "个体" =>
              model root_field individualCharacter : ObjectId := ⟨"cn.constitution.art11.individualCharacter"⟩ =>
                { explanation := "个体性质不同于后来条文中的私营。", value := .term individualCharacter }
          | NOUN "经济" =>
              model individualHead : ObjectId := ⟨"cn.constitution.art11.individualEconomy"⟩ =>
                { explanation := "旧版有条件分类的个体经济，不等同于全部非公有制经济。",
                  value := .term individualHead }
          , { formalization := fun node =>
                model root_field individualEconomy : ObjectId := individualSupplement.individualHead =>
                model individualCharacterization :
                  (PropertyAttribution ObjectId (ObjectId × ObjectId × ObjectId)) :=
                  ⟨individualEconomy, (individualSupplement.individualCharacter,
                    individualSupplement.individualWorkers, individualSupplement.workerAreas)⟩ => node }
      , { description := "在法律规定范围内的限制作用于所说的城乡劳动者个体经济。",
          formalization := fun node =>
            model root_field supplement :
              (FactStatus × FactStatus × FactStatus → FactStatus) :=
              (fun (inScope, individualWorkersEconomy, withinLaw) =>
                inScope.and (individualSupplement.restrictIndividual individualWorkersEconomy withinLaw)) => node }
    | PUNCT "，"
    | AUX "是" =>
        model assertSupplement :
          (ObjectId → ObjectId × ObjectId × ObjectId × ObjectId →
            PropertyAttribution ObjectId (ObjectId × ObjectId × ObjectId × ObjectId)) :=
          PropertyAttribution.mk =>
            { explanation := "把补充地位断定于前述有法定范围限制的个体经济。", value := .term assertSupplement }
    -- AI 层级原文：名词短语｜社会主义公有制经济的补充
    | NOUN
      -- AI 层级原文：名词短语·修饰｜社会主义公有制经济的
      | NOUN .adjunction
        -- AI 层级原文：名词短语｜社会主义公有制经济
        | NOUN
          | NOUN "社会主义" =>
              use_term stateNature.socialismTerm =>
                model publicIdeology : ObjectId := stateNature.ideology =>
                  { explanation := "这里修饰被补充的公有制经济。", value := .term publicIdeology }
          | NOUN "公有制" =>
              model complementedPublic : ObjectId := publicOwnershipFoundation.publicOwnership =>
                { explanation := "复用第六条的所有制概念，不把经济制度本身当作个体经济。", value := .term complementedPublic }
          | NOUN "经济" =>
              model publicEconomyHead : ObjectId := publicOwnershipFoundation.economicDomain =>
                { explanation := "中心词指公有制经济领域，不是该所有制的具体资产。", value := .term publicEconomyHead }
        | PART "的" =>
            model complementContext : (ObjectId → ObjectId → ObjectId → ObjectId × ObjectId × ObjectId) :=
              (fun ownership economy ideology => (ownership, economy, ideology)) =>
                { explanation := "把公有制经济作为补充所指向的对象。", value := .term complementContext }
      | NOUN "补充" =>
          model supplementRelation : ObjectId := ⟨"cn.constitution.art11.supplementRelation"⟩ =>
            { explanation := "这是旧版规定的制度地位，不表示1999年后的组成部分。", value := .term supplementRelation }
      , { formalization := fun node =>
            model supplementTarget :
              (PropertyAttribution ObjectId (ObjectId × ObjectId × ObjectId × ObjectId)) :=
              (individualSupplement.assertSupplement individualSupplement.individualEconomy
                (individualSupplement.supplementRelation,
                  individualSupplement.complementContext individualSupplement.complementedPublic
                    individualSupplement.publicEconomyHead individualSupplement.publicIdeology)) =>
            model supplementWithSource :
              (FactStatus → (ObjectId → FactStatus) → (ObjectId → ObjectId → ObjectId → FactStatus) → FactStatus) :=
              (fun force isIndividual covered =>
                individualSupplement.supplement (force, isIndividual individualSupplement.individualEconomy,
                  individualSupplement.statutorilyWithin covered)) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家允许私营经济在法律规定的范围内存在和发展。
  | S permitPrivateEconomy source 11 "3" retained_from .amended1988 through .amended1993
    | NOUN "国家" =>
        model permittingState : ObjectId := stateNature.subject.id =>
          { explanation := "国家为许可规范的主体；本句不指定审批人员。", value := .term permittingState }
    -- AI 层级原文：动词短语｜允许私营经济在法律规定的范围内存在和发展
    | VERB
      | VERB "允许" =>
          model permissionModality : NKind := .permission =>
            { explanation := "旧版是有条件允许，不推定个案已经获批。", value := .term permissionModality }
      -- AI 层级原文：从句｜私营经济在法律规定的范围内存在和发展
      | S
        -- AI 层级原文：名词短语｜私营经济
        | NOUN export_term privateEconomyTerm
          | ADJ "私营" =>
              model root_field privateCharacter : ObjectId := ⟨"cn.constitution.art11.privateCharacter"⟩ =>
                { explanation := "限定经营形态，不与个体经济同义。", value := .term privateCharacter }
          | NOUN "经济" =>
              model privateHead : ObjectId := ⟨"cn.constitution.art11.privateEconomy"⟩ =>
                { explanation := "句中主体的经济类别，与其存在和发展分别核证。", value := .term privateHead }
          , { formalization := fun node =>
                model root_field privateEconomy : ObjectId := permitPrivateEconomy.privateHead =>
                model privateCharacterization : (PropertyAttribution ObjectId ObjectId) :=
                  ⟨privateEconomy, permitPrivateEconomy.privateCharacter⟩ => node }
        -- AI 层级原文：动词短语｜在法律规定的范围内存在和发展
        | VERB
          -- AI 层级原文：介词短语·修饰｜在法律规定的范围内
          | ADP .adjunction
            | ADP "在",
                { explanation := "与内共同引出存在和发展的法定范围。", value := .term permitPrivateEconomy.withinPrivateScope }
            -- AI 层级原文：名词短语｜法律规定的范围
            | NOUN
              -- AI 层级原文：名词短语·修饰｜法律规定的
              | NOUN .adjunction
                -- AI 层级原文：名词短语｜法律规定
                | NOUN
                  | NOUN "法律" =>
                      model privateScopeLaw : ObjectId := ⟨"cn.constitution.art11.privateScopeLaw"⟩ =>
                        { explanation := "须为适用于私营经济活动的法源。", value := .term privateScopeLaw }
                  | NOUN "规定" =>
                      model privateScopePrescription : ObjectId := ⟨"cn.constitution.art11.privateScopePrescription"⟩ =>
                        { explanation := "须核对具体规定，不以笼统合法推定范围。", value := .term privateScopePrescription }
                | PART "的" =>
                    model requiredPrescription : (ObjectId → ObjectId → ObjectId × ObjectId) :=
                      Prod.mk =>
                        { explanation := "把范围限定为这个法律的具体规定。", value := .term requiredPrescription }
              | NOUN "范围" =>
                  model privateScope : ObjectId := ⟨"cn.constitution.art11.privatePermittedScope"⟩ =>
                    { explanation := "法律规定范围共同限定存在和发展。", value := .term privateScope }
            | ADP "内" =>
                model withinPrivateScope :
                  ((ObjectId → ObjectId → ObjectId → FactStatus) → FactStatus) :=
                  (fun covers =>
                    let required := permitPrivateEconomy.requiredPrescription
                      permitPrivateEconomy.privateScopeLaw permitPrivateEconomy.privateScopePrescription
                    covers required.1 required.2 permitPrivateEconomy.privateScope) =>
                    { explanation := "只读取上述法律规定的范围证据。", value := .term withinPrivateScope }
          -- AI 层级原文：动词短语｜存在和发展
          | VERB
            | VERB "存在" =>
                model existence : ObjectId := ⟨"cn.constitution.art11.privateExistence"⟩ =>
                  { explanation := "存在是受条件允许的分支之一。", value := .term existence }
            | CCONJ "和" =>
                model coordinatedPrivateActions : (ObjectId → ObjectId → ObjectId × ObjectId) := Prod.mk =>
                  { explanation := "连接共同受法定范围限定的存在与发展。", value := .term coordinatedPrivateActions }
            | VERB "发展" .conj =>
                model development : ObjectId := ⟨"cn.constitution.art11.privateDevelopment"⟩ =>
                  { explanation := "发展也在允许的范围内，不增加获得资助的权利。", value := .term development }
      , { description := "存在、发展共受法律范围限制，不替代经营许可或个案审批。",
          formalization := fun node =>
            model root_field permission :
              (CnLaw.RulePair.Rule
                (FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
              { applies := fun (inScope, privateEconomy, withinLaw, exist, develop) =>
                  inScope.and ((privateEconomy.and withinLaw).and (exist.or develop))
                blocked := fun _ => .negated
                effect := permitPrivateEconomy.permissionModality } =>
            model permissionFromSource :
              (ObjectId → FactStatus → (ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → FactStatus) → (ObjectId → FactStatus) → FactStatus) :=
              (fun authority force belongs covers act =>
                if authority != permitPrivateEconomy.permittingState then .negated else
                let actions := permitPrivateEconomy.coordinatedPrivateActions
                  permitPrivateEconomy.existence permitPrivateEconomy.development
                permission.activeStatus (force, belongs permitPrivateEconomy.privateEconomy,
                  permitPrivateEconomy.withinPrivateScope covers, act actions.1, act actions.2)) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜在法律规定范围内的个体经济、私营经济等非公有制经济，是社会主义市场经济的重要组成部分。
  | S marketComponent source 11 "1" retained_from .amended1999
    -- AI 层级原文：名词短语｜在法律规定范围内的个体经济、私营经济等非公有制经济
    | NOUN
      -- AI 层级原文：介词短语·修饰｜在法律规定范围内的
      | ADP .adjunction
        | ADP "在",
            { explanation := "与内共同标明法定范围。", value := .term marketComponent.statutoryRange }
        -- AI 层级原文：名词短语｜法律规定范围
        | NOUN
          | NOUN "法律" =>
              model marketScopeLaw : ObjectId := ⟨"cn.constitution.art11.marketScopeLaw"⟩ =>
                { explanation := "指规范同一非公有制经济活动的法律。", value := .term marketScopeLaw }
          | NOUN "规定" =>
              model marketScopeProvision : ObjectId := ⟨"cn.constitution.art11.marketScopeProvision"⟩ =>
                { explanation := "须有该法律规定的具体范围依据。", value := .term marketScopeProvision }
          | NOUN "范围" =>
              model marketScope : ObjectId := ⟨"cn.constitution.art11.marketScope"⟩ =>
                { explanation := "同时限定个体、私营和列举之外的非公有制经济。", value := .term marketScope }
        | ADP "内" =>
            model statutoryRange :
              ((ObjectId → ObjectId → ObjectId → FactStatus) → FactStatus) :=
              (fun covers => covers marketComponent.marketScopeLaw marketComponent.marketScopeProvision
                marketComponent.marketScope) =>
              { explanation := "在…内共同要求有相应法律规定的范围依据。", value := .term statutoryRange }
        | PART "的" =>
            model restrictTo : (FactStatus → FactStatus → FactStatus) := FactStatus.and =>
              { explanation := "法律范围修饰整个列举及其上位类别。", value := .term restrictTo }
      -- AI 层级原文：名词短语｜个体经济、私营经济等非公有制经济
      | NOUN
        -- AI 层级原文：名词短语·修饰｜个体经济、私营经济等
        | NOUN .adjunction
          -- AI 层级原文：名词短语｜个体经济
          | NOUN
            | ADJ "个体" =>
                model listedIndividualCharacter : ObjectId := individualSupplement.individualCharacter =>
                  { explanation := "复用本条旧句的个体性质，不能据此推出劳动者身份。", value := .term listedIndividualCharacter }
            | NOUN "经济" =>
                model listedIndividualHead : ObjectId := individualSupplement.individualEconomy =>
                  { explanation := "是列举中的个体经济一支。", value := .term listedIndividualHead }
            , { formalization := fun node => use_term individualSupplement.individualEconomyTerm => node }
          | PUNCT "、"
          -- AI 层级原文：名词短语｜私营经济
          | NOUN .conj
            | ADJ "私营" =>
                model listedPrivateCharacter : ObjectId := permitPrivateEconomy.privateCharacter =>
                  { explanation := "复用同条旧句的私营性质。", value := .term listedPrivateCharacter }
            | NOUN "经济" =>
                model listedPrivateHead : ObjectId := permitPrivateEconomy.privateEconomy =>
                  { explanation := "是列举中的私营经济一支。", value := .term listedPrivateHead }
            , { formalization := fun node => use_term permitPrivateEconomy.privateEconomyTerm => node }
          | PART "等" =>
              model includingOthers : (FactStatus → FactStatus → FactStatus → FactStatus) :=
                (fun individual privateEconomy other => individual.or (privateEconomy.or other)) =>
                  { explanation := "列举不封闭，其他类别仍需归属证据。", value := .term includingOthers }
        -- AI 层级原文：名词短语｜非公有制经济
        | NOUN export_term nonPublicEconomyTerm
          | ADJ "非公有制" =>
              model root_field nonPublicCharacter : ObjectId := ⟨"cn.constitution.art11.nonPublicOwnershipCharacter"⟩ =>
                { explanation := "是未封闭列举的上位所有制性质，不表示任何不属于公有的对象都是经济活动。", value := .term nonPublicCharacter }
          | NOUN "经济" =>
              model nonPublicHead : ObjectId := ⟨"cn.constitution.art11.nonPublicEconomy"⟩ =>
                { explanation := "整个主语归在非公有制经济下。", value := .term nonPublicHead }
          , { formalization := fun node =>
                model root_field nonPublicEconomy : ObjectId :=
                  marketComponent.nonPublicHead => node }
    | PUNCT "，"
    | AUX "是" =>
        model root_field component :
          (FactStatus × FactStatus × FactStatus × FactStatus × FactStatus → FactStatus) :=
          (fun (inScope, individual, privateEconomy, otherNonPublic, withinLaw) =>
            inScope.and (marketComponent.restrictTo
              (marketComponent.includingOthers individual privateEconomy otherNonPublic) withinLaw)) =>
            { explanation := "在法定范围内确立组成部分地位，不是对某项经营的许可。", value := .term component }
    -- AI 层级原文：名词短语｜社会主义市场经济的重要组成部分
    | NOUN
      -- AI 层级原文：名词短语·修饰｜社会主义市场经济的
      | NOUN .adjunction
        -- AI 层级原文：名词短语｜社会主义市场经济
        | NOUN
          | NOUN "社会主义" =>
              model marketSocialistQualifier : ObjectId := stateNature.ideology =>
                { explanation := "修饰市场经济，不能以此取代市场机制的含义。", value := .term marketSocialistQualifier }
          | NOUN "市场" =>
              model marketMechanism : ObjectId := ⟨"cn.constitution.art11.marketMechanism"⟩ =>
                { explanation := "标明体制中的市场机制，不表示个体或私营经济的个案许可。", value := .term marketMechanism }
          | NOUN "经济" =>
              model marketEconomyHead : ObjectId := establishSystem.market =>
                { explanation := "这是组成关系指向的经济体制，不是组成部分。", value := .term marketEconomyHead }
          , { formalization := fun node =>
                use_term marketComponent.marketEconomyTerm =>
                  model root_field marketEconomy : ObjectId :=
                    marketComponent.marketEconomyHead => node }
        | PART "的" =>
            model partOf :
              (ObjectId → (ObjectId × ObjectId × ObjectId) → PropertyAttribution ObjectId (ObjectId × ObjectId × ObjectId)) :=
              PropertyAttribution.mk =>
                { explanation := "以社会主义市场经济为组成关系的整体。", value := .term partOf }
      | ADJ "重要" .amod =>
          model importance : ObjectId := ⟨"cn.constitution.art11.importantComponent"⟩ =>
            { explanation := "重要评价修饰组成部分；不据此决定具体政策或审批。", value := .term importance }
      | VERB "组成" =>
          model composition : ObjectId := ⟨"cn.constitution.art11.constitutesPart"⟩ =>
            { explanation := "以整体和组成部分为两端的关系，异于旧文的补充。", value := .term composition }
      | NOUN "部分" =>
          model componentRole : ObjectId := ⟨"cn.constitution.art11.componentRole"⟩ =>
            { explanation := "主语在总体经济体制中的部分地位，不是该体制的全部。", value := .term componentRole }
      , { formalization := fun node =>
            model componentTarget :
              (PropertyAttribution ObjectId (ObjectId × ObjectId × ObjectId)) :=
              (marketComponent.partOf marketComponent.marketEconomy (marketComponent.importance,
                marketComponent.composition, marketComponent.componentRole)) =>
            model componentFromSource :
              (FactStatus → (ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → FactStatus) → FactStatus) :=
              (fun force qualifies covered =>
                marketComponent.component (force,
                  qualifies marketComponent.listedIndividualHead marketComponent.listedIndividualCharacter,
                  qualifies marketComponent.listedPrivateHead marketComponent.listedPrivateCharacter,
                  qualifies marketComponent.nonPublicEconomy marketComponent.nonPublicCharacter,
                  marketComponent.statutoryRange covered)) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家保护个体经济的合法的权利和利益。
  | S protectRights source 11 "1" retained_from .enacted1982 through .amended1993
      source 11 "2" retained_from .amended1999
      ({ conclusion := "保护当版所列经济的合法权利和利益。",
         scopeNote := "旧版首款第二句仅列个体；1999 年移到第二款并列私营，2004 年扩至其他非公有制经济；权利和利益历版都分别核证。",
         value := do
           guard (individualCharacter == individualSupplement.individualCharacter)
           guard (privateEconomy.all fun x => x.2 == permitPrivateEconomy.privateCharacter)
           guard (other.all fun x => x.2 == marketComponent.nonPublicCharacter)
           let (individual, privateOwner, otherOwner) := owners.subject
           let rule := protection privateOwner.isSome otherOwner.isSome
           return (rule, fun (inScope : FactStatus) (actor : ObjectId)
               (classify : ObjectId → FactStatus) (legal : ObjectId → ObjectId → FactStatus) =>
             lawfulObjects.property.map fun target =>
               (rule.effect, target,
                 rule.activeStatus
                   (if actor == state then inScope else .negated,
                    classify individual,
                    privateOwner.elim .negated classify,
                    otherOwner.elim .negated classify,
                    legal lawfulObjects.subject target))) })
    | NOUN "国家" =>
        model state : ObjectId := stateNature.subject.id =>
          { explanation := "国家负有保障职责，不直接指定负责处理个案的机关。", value := .term state }
    -- AI 层级原文：动词短语｜保护个体经济的合法的权利和利益
    | VERB
      | VERB "保护" =>
          model protection :
            (Bool → Bool → CnLaw.RulePair.Rule
              (FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
            (fun hasPrivate hasOther =>
              { applies := fun (inScope, individual, privateEconomy, other, lawfulInterest) =>
                  let covered := individual.or
                    ((if hasPrivate then privateEconomy else .negated).or (if hasOther then other else .negated))
                  inScope.and (covered.and lawfulInterest)
                blocked := fun _ => .negated
                effect := .duty }) =>
              { explanation := "主体类别之外，还须有权利或利益合法的证据。", value := .term protection }
      -- AI 层级原文：名词短语｜个体经济的合法的权利和利益
      | NOUN bind_selected owners :=
          (entitlement (individualScope, privateEconomy.map Prod.fst, other.map Prod.fst) goods)
        bind_selected lawfulObjects := (lawfulScope lawfulness owners.property)
        -- AI 层级原文：名词短语·修饰｜个体经济的
        | NOUN .adjunction
          -- AI 层级原文：名词短语｜个体经济
          | NOUN
            | ADJ "个体" =>
                model individualCharacter : ObjectId := individualSupplement.individualCharacter =>
                  { explanation := "此项是个体经济，不把它和后来增加的私营、其他经济混同。",
                    value := .term individualCharacter }
            | NOUN "经济" =>
                model individualScope : ObjectId := individualSupplement.individualEconomy =>
                  { explanation := "保护对象所属的第一个经济类别，历版沿用。", value := .term individualScope }
            , { formalization := fun node => use_term individualSupplement.individualEconomyTerm => node }
          -- AI 层级原文：名词短语｜、私营经济
          | NOUN .conj retained_from .amended1999 bind_selected privateEconomy := (privateScope, privateCharacter)
            | PUNCT "、"
            | ADJ "私营" =>
                model privateCharacter : ObjectId := permitPrivateEconomy.privateCharacter =>
                  { explanation := "私营是本项经济的性质，不修饰相邻的个体经济。", value := .term privateCharacter }
            | NOUN "经济" =>
                model privateScope : ObjectId := permitPrivateEconomy.privateEconomy =>
                  { explanation := "此句自 1999 年起另列私营经济。", value := .term privateScope }
          -- AI 层级原文：名词短语｜等非公有制经济
          | NOUN retained_from .amended2004 bind_selected other := (extendTo otherScope otherCharacter)
            | PART "等" =>
                model extendTo : (ObjectId → ObjectId → ObjectId × ObjectId) := Prod.mk =>
                  { explanation := "纳入经核属非公有制的其他经济。", value := .term extendTo }
            | ADJ "非公有制" =>
                model otherCharacter : ObjectId := marketComponent.nonPublicCharacter =>
                  { explanation := "2004 年扩展时的上位所有制性质。", value := .term otherCharacter }
            | NOUN "经济" =>
                model otherScope : ObjectId := marketComponent.nonPublicEconomy =>
                  { explanation := "2004 年本句扩到其他经查属非公有制的经济。", value := .term otherScope }
          | PART "的" =>
              model entitlement :
                ((ObjectId × Option ObjectId × Option ObjectId) → List ObjectId →
                  PropertyAttribution (ObjectId × Option ObjectId × Option ObjectId) (List ObjectId)) :=
                PropertyAttribution.mk =>
                  { explanation := "列举的经济类别共用后面的权利和利益。", value := .term entitlement }
        -- AI 层级原文：形容词短语·修饰｜合法的
        | ADJ .adjunction
          | ADJ "合法" =>
              model lawfulness : ObjectId := ⟨"cn.constitution.art11.lawfulProtectionObject"⟩ =>
                  { explanation := "权利与利益各自需要合法性证据。", value := .term lawfulness }
          | PART "的" =>
              model lawfulScope : (ObjectId → List ObjectId → PropertyAttribution ObjectId (List ObjectId)) :=
                PropertyAttribution.mk =>
                  { explanation := "合法性同时限定两项，分别取证。", value := .term lawfulScope }
        -- AI 层级原文：名词短语｜权利和利益
        | NOUN bind_selected goods := (joint right interest)
          | NOUN "权利" =>
              model right : ObjectId := ⟨"cn.constitution.art11.protectedRight"⟩ =>
                  { explanation := "保护客体之一，与利益分别取证。", value := .term right }
          | CCONJ "和" =>
              model joint : (ObjectId → ObjectId → List ObjectId) := (fun x y => [x, y]) =>
                { explanation := "权利和利益并列受保护。", value := .term joint }
          | NOUN "利益" .conj =>
              model interest : ObjectId := ⟨"cn.constitution.art11.protectedInterest"⟩ =>
                  { explanation := "不从权利合法直接推出利益合法。", value := .term interest }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家通过行政管理，指导、帮助和监督个体经济。
  | S administerIndividual source 11 "2" retained_from .enacted1982 through .amended1993
    | NOUN "国家" =>
        model state : ObjectId := stateNature.subject.id =>
          { explanation := "国家是本句三项行为的主体。", value := .term state }
    -- AI 层级原文：动词短语｜通过行政管理，指导、帮助和监督个体经济
    | VERB
      -- AI 层级原文：介词短语·修饰｜通过行政管理
      | ADP .adjunction
        | ADP "通过" =>
            model administrativeChannel :
              (ObjectId → (ObjectId → ObjectId → FactStatus) → ObjectId → FactStatus) :=
              (fun method evidence action => evidence action method) =>
                { explanation := "同一行政管理途径分别关联三个行为。", value := .term administrativeChannel }
        -- AI 层级原文：名词短语｜行政管理
        | NOUN export_term administrativeMeansTerm
          | NOUN "行政" =>
              model publicAdministration : ObjectId := ⟨"cn.constitution.art11.administrativeCapacity"⟩ =>
                { explanation := "把管理途径限定为行政管理，而不是泛称一切管理。", value := .term publicAdministration }
          | NOUN "管理" =>
              model administrativeMeans : ObjectId := ⟨"cn.constitution.art11.administrativeMeans"⟩ =>
                { explanation := "三项行为共用的途径是整个行政管理，不是任意管理。"
                  value := .term administrativeMeans }
          , { formalization := fun node =>
                model meansKind : (PropertyAttribution ObjectId ObjectId) :=
                  ⟨administerIndividual.administrativeMeans, administerIndividual.publicAdministration⟩ => node }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜指导、帮助和监督
      | VERB
        | VERB "指导" =>
            model guideIndividual : ObjectId := ⟨"cn.constitution.art11.guideIndividual"⟩ =>
              { explanation := "通过行政管理，针对个体经济采取本项行为。", value := .term guideIndividual }
        | PUNCT "、"
        | VERB "帮助" .conj =>
            model helpIndividual : ObjectId := ⟨"cn.constitution.art11.helpIndividual"⟩ =>
              { explanation := "通过行政管理，针对个体经济采取本项行为。", value := .term helpIndividual }
        | CCONJ "和" =>
            model administrativeActions : (ObjectId → ObjectId → ObjectId → List ObjectId) :=
              (fun first second third => [first, second, third]) =>
                { explanation := "依原文合为一组行为，各项保留自己的证据。", value := .term administrativeActions }
        | VERB "监督" .conj =>
            model superviseIndividual : ObjectId := ⟨"cn.constitution.art11.superviseIndividual"⟩ =>
              { explanation := "通过行政管理，针对个体经济采取本项行为。", value := .term superviseIndividual }
      -- AI 层级原文：名词短语｜个体经济
      | NOUN
        | ADJ "个体" =>
            model objectCharacter : ObjectId := individualSupplement.individualCharacter =>
              { explanation := "旧款只列个体经济，不能扩大到全部非公有制经济。", value := .term objectCharacter }
        | NOUN "经济" =>
            model regulatedEconomy : ObjectId := individualSupplement.individualEconomy =>
              { explanation := "三项行为共享的是这一个经济类别。", value := .term regulatedEconomy }
        , { formalization := fun node => use_term individualSupplement.individualEconomyTerm => node }
      , { description := "指导、帮助和监督共享对象和途径；不据此赋予任意措施。"
          formalization := fun node =>
            model root_field actions :
              (FactStatus → ObjectId → (ObjectId → FactStatus) →
                (ObjectId → ObjectId → FactStatus) → List (ObjectId × FactStatus)) :=
              (fun inScope actor classify means =>
                let covered := if actor == administerIndividual.state then
                  inScope.and (classify administerIndividual.regulatedEconomy) else .negated
                (administerIndividual.administrativeActions administerIndividual.guideIndividual
                  administerIndividual.helpIndividual administerIndividual.superviseIndividual).map fun action =>
                  (action, covered.and (administerIndividual.administrativeChannel
                    administerIndividual.administrativeMeans means action))) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜私营经济是社会主义公有制经济的补充。
  | S privateSupplement source 11 "3" retained_from .amended1988 through .amended1993
    -- AI 层级原文：名词短语｜私营经济
    | NOUN
      | ADJ "私营" =>
          model subjectCharacter : ObjectId := permitPrivateEconomy.privateCharacter =>
            { explanation := "旧版以私营性质限定本句主语，不是个体经济。", value := .term subjectCharacter }
      | NOUN "经济" =>
          model subjectEconomy : ObjectId := permitPrivateEconomy.privateEconomy =>
            { explanation := "这是补充关系的主体，不是它补充的对象。", value := .term subjectEconomy }
      , { formalization := fun node => use_term permitPrivateEconomy.privateEconomyTerm => node }
    | AUX "是" =>
        model attributeSupplement :
          (ObjectId → ObjectId × ObjectId × ObjectId →
            PropertyAttribution ObjectId (ObjectId × ObjectId × ObjectId)) :=
          PropertyAttribution.mk =>
            { explanation := "把补充地位赋给私营经济。", value := .term attributeSupplement }
    -- AI 层级原文：名词短语｜社会主义公有制经济的补充
    | NOUN
      -- AI 层级原文：名词短语·修饰｜社会主义公有制经济的
      | NOUN .adjunction
        -- AI 层级原文：名词短语｜社会主义公有制经济
        | NOUN
          | NOUN "社会主义" =>
              use_term stateNature.socialismTerm =>
                model complementedIdeology : ObjectId := stateNature.ideology =>
                  { explanation := "修饰补充关系的客体。", value := .term complementedIdeology }
          | NOUN "公有制" =>
              model complementedOwnership : ObjectId := publicOwnershipFoundation.publicOwnership =>
                { explanation := "客体的所有制取自第六条，不改变私营经济本身的性质。", value := .term complementedOwnership }
          | NOUN "经济" =>
              model complementedDomain : ObjectId := publicOwnershipFoundation.economicDomain =>
                { explanation := "以公有制经济为被补充者，而非某一资产。", value := .term complementedDomain }
        | PART "的" =>
            model supplementObject : (ObjectId → ObjectId → ObjectId → ObjectId × ObjectId × ObjectId) :=
              individualSupplement.complementContext =>
                { explanation := "其后的补充地位以社会主义公有制经济为对象。", value := .term supplementObject }
      | NOUN "补充" =>
          model root_field supplement :
            (FactStatus × FactStatus → FactStatus) :=
            (fun (inScope, privateEconomy) => inScope.and privateEconomy) =>
              { explanation := "旧第三款定性为补充，不与 1999 年的市场经济组成部分混同。", value := .term supplement }
      , { formalization := fun node =>
            model supplementRelation :
              (PropertyAttribution ObjectId (ObjectId × ObjectId × ObjectId)) :=
              (privateSupplement.attributeSupplement privateSupplement.subjectEconomy
                (privateSupplement.supplementObject privateSupplement.complementedDomain
                  privateSupplement.complementedOwnership privateSupplement.complementedIdeology)) =>
            model supplementFromSource :
              (FactStatus → (ObjectId → ObjectId → FactStatus) → FactStatus) :=
              (fun withinEdition classifies => withinEdition.and
                (classifies privateSupplement.subjectEconomy privateSupplement.subjectCharacter)) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家保护私营经济的合法的权利和利益，对私营经济实行引导、监督和管理。
  | S protectAndAdministerPrivate source 11 "3" retained_from .amended1988 through .amended1993
    | NOUN "国家" =>
        model state : ObjectId := stateNature.subject.id =>
          { explanation := "这是该版句中的义务主体，并未指出具体执法机关。", value := .term state }
    -- AI 层级原文：动词短语｜保护私营经济的合法的权利和利益，对私营经济实行引导、监督和管理
    | VERB
      -- AI 层级原文：动词短语｜保护私营经济的合法的权利和利益
      | VERB
        | VERB "保护" =>
            model protectionKind : NKind := .duty =>
              { explanation := "仅表达保护职责，不指明个案救济或管理措施。", value := .term protectionKind }
        -- AI 层级原文：名词短语｜私营经济的合法的权利和利益
        | NOUN
          -- AI 层级原文：名词短语·修饰｜私营经济的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜私营经济
            | NOUN
              | ADJ "私营" =>
                  model protectedCharacter : ObjectId := permitPrivateEconomy.privateCharacter =>
                    { explanation := "限定保护一支的经济性质。", value := .term protectedCharacter }
              | NOUN "经济" =>
                  model protectedPrivate : ObjectId := permitPrivateEconomy.privateEconomy =>
                    { explanation := "保护一支对应的私营经济类别。", value := .term protectedPrivate }
              , { formalization := fun node => use_term permitPrivateEconomy.privateEconomyTerm => node }
            | PART "的" =>
                model rightsHolder :
                  ((ObjectId → ObjectId → FactStatus) → ObjectId → ObjectId → FactStatus) :=
                  (fun classify economy character => classify economy character) =>
                    { explanation := "保护客体归属于相应私营经济。", value := .term rightsHolder }
          -- AI 层级原文：形容词短语·修饰｜合法的
          | ADJ .adjunction
            | ADJ "合法" =>
                model lawfulness : ObjectId := ⟨"cn.constitution.art11.privateLawfulProtectionObject"⟩ =>
                  { explanation := "权利和利益分别核对合法性。", value := .term lawfulness }
            | PART "的" =>
                model lawfulQualification :
                  ((ObjectId → ObjectId → FactStatus) → ObjectId → ObjectId → FactStatus) :=
                  protectAndAdministerPrivate.rightsHolder =>
                    { explanation := "权利和利益各自读取合法性证据。", value := .term lawfulQualification }
          -- AI 层级原文：名词短语｜权利和利益
          | NOUN
            | NOUN "权利" =>
                model right : ObjectId := ⟨"cn.constitution.art11.privateProtectedRight"⟩ =>
                  { explanation := "保护客体之一。", value := .term right }
            | CCONJ "和" =>
                model protectionObjects : (ObjectId → ObjectId → List ObjectId) :=
                  (fun right interest => [right, interest]) =>
                    { explanation := "权利和利益都进入保护判断。", value := .term protectionObjects }
            | NOUN "利益" .conj =>
                model interest : ObjectId := ⟨"cn.constitution.art11.privateProtectedInterest"⟩ =>
                  { explanation := "保护利益并不由权利的证据代替。", value := .term interest }
        , { formalization := fun node =>
              model root_field protection :
                (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
                { applies := fun (inScope, privateEconomy, lawfulInterest) =>
                    inScope.and (privateEconomy.and lawfulInterest)
                  blocked := fun _ => .negated
                  effect := .duty } =>
              model protectedObjects :
                (FactStatus → ObjectId → (ObjectId → ObjectId → FactStatus) →
                  (ObjectId → ObjectId → FactStatus) → List (NKind × ObjectId × FactStatus)) :=
                (fun inScope actor classify lawful =>
                  (protectAndAdministerPrivate.protectionObjects protectAndAdministerPrivate.right
                    protectAndAdministerPrivate.interest).map fun key =>
                    (protectAndAdministerPrivate.protectionKind, key,
                      protection.activeStatus
                        (if actor == protectAndAdministerPrivate.state then inScope else .negated,
                          protectAndAdministerPrivate.rightsHolder classify
                            protectAndAdministerPrivate.protectedPrivate protectAndAdministerPrivate.protectedCharacter,
                          protectAndAdministerPrivate.lawfulQualification lawful
                            protectAndAdministerPrivate.lawfulness key))) => node }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜对私营经济实行引导、监督和管理
      | VERB .conj
        -- AI 层级原文：介词短语·修饰｜对私营经济
        | ADP .adjunction
          | ADP "对" =>
              model regulatedTarget :
                ((ObjectId → ObjectId → FactStatus) → ObjectId → ObjectId → FactStatus) :=
                protectAndAdministerPrivate.rightsHolder =>
                  { explanation := "监管分支独立判定其对象。", value := .term regulatedTarget }
          -- AI 层级原文：名词短语｜私营经济
          | NOUN
            | ADJ "私营" =>
                model regulatedCharacter : ObjectId := permitPrivateEconomy.privateCharacter =>
                  { explanation := "限定监管一支的经济性质。", value := .term regulatedCharacter }
            | NOUN "经济" =>
                model regulatedPrivate : ObjectId := permitPrivateEconomy.privateEconomy =>
                  { explanation := "监管一支对应的私营经济类别。", value := .term regulatedPrivate }
            , { formalization := fun node => use_term permitPrivateEconomy.privateEconomyTerm => node }
        | VERB "实行" =>
            model implementation : ObjectId := ⟨"cn.constitution.art11.oldRegulatoryImplementation"⟩ =>
              { explanation := "支配后列三个行为，和其中的管理不是同一项。", value := .term implementation }
        -- AI 层级原文：动词短语｜引导、监督和管理
        | VERB
          | VERB "引导" =>
              model root_field guide : ObjectId := ⟨"cn.constitution.art11.guideRegulated"⟩ =>
                { explanation := "是本版监管并列中的独立行为。", value := .term guide }
          | PUNCT "、"
          | VERB "监督" .conj =>
              model root_field supervise : ObjectId := ⟨"cn.constitution.art11.superviseRegulated"⟩ =>
                { explanation := "是本版监管并列中的独立行为。", value := .term supervise }
          | CCONJ "和" =>
              model regulatoryActions : (ObjectId → ObjectId → ObjectId → List ObjectId) :=
                administerIndividual.administrativeActions =>
                  { explanation := "连接引导、监督和管理，共用私营经济对象。", value := .term regulatoryActions }
          | VERB "管理" .conj =>
              model root_field manage : ObjectId := ⟨"cn.constitution.art11.manageRegulated"⟩ =>
                { explanation := "是本版监管并列中的独立行为。", value := .term manage }
        , { description := "此分支共同适用于私营经济，不以前项个案权益的合法性作为监管条件。",
            formalization := fun node =>
              model root_field administration : (FactStatus → FactStatus → FactStatus) :=
                FactStatus.and =>
              model regulation :
                (FactStatus → ObjectId → (ObjectId → ObjectId → FactStatus) →
                  (ObjectId → ObjectId → FactStatus) → List (ObjectId × FactStatus)) :=
                (fun inScope actor classify applies =>
                  let scope := if actor == protectAndAdministerPrivate.state then inScope else .negated
                  let market := protectAndAdministerPrivate.regulatedTarget classify
                    protectAndAdministerPrivate.regulatedPrivate protectAndAdministerPrivate.regulatedCharacter
                  (protectAndAdministerPrivate.regulatoryActions protectAndAdministerPrivate.guide
                    protectAndAdministerPrivate.supervise protectAndAdministerPrivate.manage).map fun action =>
                    (action, (scope.and market).and (applies protectAndAdministerPrivate.implementation action))) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家对个体经济、私营经济实行引导、监督和管理。
  | S administerIndividualAndPrivate source 11 "2" retained_from .amended1999 through .amended1999
    | NOUN "国家" =>
        model state : ObjectId := stateNature.subject.id =>
          { explanation := "这是该版句中的义务主体，并未指出具体执法机关。", value := .term state }
    -- AI 层级原文：动词短语｜对个体经济、私营经济实行引导、监督和管理
    | VERB
      -- AI 层级原文：介词短语·修饰｜对个体经济、私营经济
      | ADP .adjunction
        | ADP "对" =>
            model twoRegulatoryTargets : (FactStatus → FactStatus → FactStatus) := FactStatus.or =>
              { explanation := "两个列明对象各自核对，任一类别满足即可。", value := .term twoRegulatoryTargets }
        -- AI 层级原文：名词短语｜个体经济、私营经济
        | NOUN
          -- AI 层级原文：名词短语｜个体经济
          | NOUN
            | ADJ "个体" =>
                model individualCharacter : ObjectId := individualSupplement.individualCharacter =>
                  { explanation := "取本句列举的两类经济之一，不扩大到其余类别。", value := .term individualCharacter }
            | NOUN "经济" =>
                model individualObject : ObjectId := individualSupplement.individualEconomy =>
                  { explanation := "取本句列举的两类经济之一，不扩大到其余类别。", value := .term individualObject }
            , { formalization := fun node => use_term individualSupplement.individualEconomyTerm => node }
          | PUNCT "、"
          -- AI 层级原文：名词短语｜私营经济
          | NOUN .conj
            | ADJ "私营" =>
                model privateCharacter : ObjectId := permitPrivateEconomy.privateCharacter =>
                  { explanation := "取本句列举的两类经济之一，不扩大到其余类别。", value := .term privateCharacter }
            | NOUN "经济" =>
                model privateObject : ObjectId := permitPrivateEconomy.privateEconomy =>
                  { explanation := "取本句列举的两类经济之一，不扩大到其余类别。", value := .term privateObject }
            , { formalization := fun node => use_term permitPrivateEconomy.privateEconomyTerm => node }
      | VERB "实行" =>
          model implementation : ObjectId := ⟨"cn.constitution.art11.newRegulatoryImplementation"⟩ =>
            { explanation := "支配后列三个行为，和其中的管理不是同一项。", value := .term implementation }
      -- AI 层级原文：动词短语｜引导、监督和管理
      | VERB
        | VERB "引导" =>
            model guide : ObjectId := protectAndAdministerPrivate.guide =>
              { explanation := "是本版监管并列中的独立行为。", value := .term guide }
        | PUNCT "、"
        | VERB "监督" .conj =>
            model supervise : ObjectId := protectAndAdministerPrivate.supervise =>
              { explanation := "是本版监管并列中的独立行为。", value := .term supervise }
        | CCONJ "和" =>
            model regulatoryActions : (ObjectId → ObjectId → ObjectId → List ObjectId) :=
              protectAndAdministerPrivate.regulatoryActions =>
                { explanation := "连接对两个所列对象实施的三项行为。", value := .term regulatoryActions }
        | VERB "管理" .conj =>
            model manage : ObjectId := protectAndAdministerPrivate.manage =>
              { explanation := "是本版监管并列中的独立行为。", value := .term manage }
      , { description := "三项行为共用两个所列对象；不把 2004 年才采用的对象表述带回这一版。",
          formalization := fun node =>
            model root_field administration :
              (FactStatus × FactStatus × FactStatus → FactStatus) :=
              (fun (inScope, individual, privateEconomy) => inScope.and (individual.or privateEconomy)) =>
            model regulation :
              (FactStatus → ObjectId → (ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → FactStatus) → List (ObjectId × FactStatus)) :=
              (fun inScope actor classify applies =>
                let scope := if actor == administerIndividualAndPrivate.state then inScope else .negated
                let market := administerIndividualAndPrivate.twoRegulatoryTargets
                  (classify administerIndividualAndPrivate.individualObject
                    administerIndividualAndPrivate.individualCharacter)
                  (classify administerIndividualAndPrivate.privateObject administerIndividualAndPrivate.privateCharacter)
                (administerIndividualAndPrivate.regulatoryActions administerIndividualAndPrivate.guide
                  administerIndividualAndPrivate.supervise administerIndividualAndPrivate.manage).map fun action =>
                  (action, (scope.and market).and (applies administerIndividualAndPrivate.implementation action))) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家鼓励、支持和引导非公有制经济的发展，并对非公有制经济依法实行监督和管理。
  | S promoteAndSupervise source 11 "2"
      ({ conclusion := "国家促进非公有制经济发展，依法监督和管理非公有制经济。",
         scopeNote := "同一主体，两支分别取证。依法只限定监督和管理，不能用引导代替管理。",
         value := some (fun (inScope : FactStatus) (who : ObjectId) (nonPublic : ObjectId → FactStatus)
             (promotes : ObjectId → ObjectId → FactStatus)
             (byLaw : ObjectId → ObjectId → ObjectId → FactStatus) =>
           concurrent (fun force => promotion force nonPublic promotes)
             (fun force => regulation force nonPublic byLaw)
             (if who == state then inScope else .negated)) })
      retained_from .amended2004
    | NOUN "国家" =>
        model state : ObjectId := stateNature.subject.id =>
          { explanation := "国家是两支的主体；本句不指定具体机关。", value := .term state }
    -- AI 层级原文：动词短语｜鼓励、支持和引导非公有制经济的发展，并对非公有制经济依法实行监督和管理
    | VERB
      -- AI 层级原文：动词短语｜鼓励、支持和引导非公有制经济的发展
      | VERB bind_selected promotion := (fun (force : FactStatus) (classify : ObjectId → FactStatus)
          (promotes : ObjectId → ObjectId → FactStatus) =>
            let status := (force.and (classify promotionEconomy)).and (promotes goal.subject goal.property)
            incentives.map fun act => (NKind.duty, act, status))
        -- AI 层级原文：动词短语｜鼓励、支持和引导
        | VERB bind_selected incentives := (jointPromotion encourage support guide)
          | VERB "鼓励" =>
              model encourage : ObjectId := ⟨"cn.constitution.art11.encourage"⟩ =>
                  { explanation := "促进发展，并不决定具体资助。", value := .term encourage }
          | PUNCT "、" []
          | VERB "支持" .conj =>
              model support : ObjectId := ⟨"cn.constitution.art11.support"⟩ =>
                  { explanation := "与鼓励、引导共用发展对象。", value := .term support }
          | CCONJ "和" =>
              model jointPromotion : (ObjectId → ObjectId → ObjectId → List ObjectId) :=
                (fun a b c => [a, b, c]) =>
                  { explanation := "三项促进行为共用发展对象。", value := .term jointPromotion }
          | VERB "引导" .conj =>
              model guide : ObjectId := ⟨"cn.constitution.art11.guide"⟩ =>
                  { explanation := "此处是促进发展，不是依法监管。", value := .term guide }
        -- AI 层级原文：名词短语｜非公有制经济的发展
        | NOUN bind_selected goal := (developmentOf promotionEconomy development)
          -- AI 层级原文：名词短语·修饰｜非公有制经济的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜非公有制经济
            | NOUN
              | ADJ "非公有制" =>
                  model promotionCharacter : ObjectId := marketComponent.nonPublicCharacter =>
                    { explanation := "限定经济类别，不由动作是否具有法律依据反推。", value := .term promotionCharacter }
              | NOUN "经济" =>
                  model promotionEconomy : ObjectId := marketComponent.nonPublicEconomy =>
                    { explanation := "本分支的经济对象，与另一分支分别由树定位。", value := .term promotionEconomy }
              , { formalization := fun node => use_term marketComponent.nonPublicEconomyTerm => node }
            | PART "的" =>
                model developmentOf : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) :=
                  PropertyAttribution.mk =>
                    { explanation := "限定发展的经济类别。", value := .term developmentOf }
          | NOUN "发展" =>
              model development : ObjectId := ⟨"cn.constitution.art11.nonPublicDevelopment"⟩ =>
                  { explanation := "三项促进动作共同指向发展，不要求发展结果已经发生。", value := .term development }
      | PUNCT "，" []
      -- AI 层级原文：动词短语｜并对非公有制经济依法实行监督和管理
      | VERB .conj bind_selected regulation := (fun (force : FactStatus) (classify : ObjectId → FactStatus)
          (byLaw : ObjectId → ObjectId → ObjectId → FactStatus) =>
            let status := force.and (regulatorTarget classify supervisionEconomy)
            measures.map fun act =>
              (NKind.duty, act, status.and (accordingTo byLaw implementation act legalBasis)))
        | ADV "并" =>
            model concurrent :
              ((FactStatus → List (NKind × ObjectId × FactStatus)) →
                (FactStatus → List (NKind × ObjectId × FactStatus)) → FactStatus →
                List (NKind × ObjectId × FactStatus) × List (NKind × ObjectId × FactStatus)) :=
              (fun promote regulate subjectScope => (promote subjectScope, regulate subjectScope)) =>
                { explanation := "两支并行，各自保留证据结果。", value := .term concurrent }
        -- AI 层级原文：介词短语·修饰｜对非公有制经济
        | ADP .adjunction
          | ADP "对" =>
              model regulatorTarget : ((ObjectId → FactStatus) → ObjectId → FactStatus) :=
                (fun classification economy => classification economy) =>
                  { explanation := "依法监管指向本分支的经济对象，不读取另一分支的发展结果。",
                    value := .term regulatorTarget }
          -- AI 层级原文：名词短语｜非公有制经济
          | NOUN
            | ADJ "非公有制" =>
                model supervisionCharacter : ObjectId := marketComponent.nonPublicCharacter =>
                  { explanation := "限定经济类别，不由动作是否具有法律依据反推。", value := .term supervisionCharacter }
            | NOUN "经济" =>
                model supervisionEconomy : ObjectId := marketComponent.nonPublicEconomy =>
                  { explanation := "本分支的经济对象，与另一分支分别由树定位。", value := .term supervisionEconomy }
            , { formalization := fun node => use_term marketComponent.nonPublicEconomyTerm => node }
        -- AI 层级原文：介词短语·修饰｜依法
        | ADP .adjunction
          | ADP "依" =>
              model accordingTo :
                ((ObjectId → ObjectId → ObjectId → FactStatus) → ObjectId → ObjectId → ObjectId → FactStatus) :=
                (fun evidence implementation behavior basis => evidence implementation behavior basis) =>
                  { explanation := "分别核对监督、管理的法律依据；两项不能互借，也不约束促进发展。",
                    value := .term accordingTo }
          | NOUN "法" =>
              model legalBasis : ObjectId := ⟨"cn.constitution.art11.legalBasis"⟩ =>
                  { explanation := "依法限定监督和管理；由实际法律依据取证。", value := .term legalBasis }
        | VERB "实行" =>
            model implementation : ObjectId := ⟨"cn.constitution.art11.lawfulImplementation"⟩ =>
                { explanation := "两项监管行为的实行须有适用的法律依据。", value := .term implementation }
        -- AI 层级原文：动词短语｜监督和管理
        | VERB bind_selected measures := (jointRegulation supervise manage)
          | VERB "监督" =>
              model supervise : ObjectId := ⟨"cn.constitution.art11.supervise"⟩ =>
                  { explanation := "对非公有制经济依法实施监督。", value := .term supervise }
          | CCONJ "和" =>
              model jointRegulation : (ObjectId → ObjectId → List ObjectId) :=
                (fun a b => [a, b]) =>
                  { explanation := "两项行为分别核对法律依据。", value := .term jointRegulation }
          | VERB "管理" .conj =>
              model manage : ObjectId := ⟨"cn.constitution.art11.manage"⟩ =>
                  { explanation := "对非公有制经济依法实施管理。", value := .term manage }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.NonPublicEconomy

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«011-NonPublicEconomy»

open CnLaw CnLaw.Organization CnLaw.Syntax CnLaw.LegalModel CnLaw.Objects CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.NonPublicEconomy

private def sentences := article11.reviewProjection.sentences
#guard sentences.length == 24
private def rights := sentences.filter (·.legacyDeclarationKey == `protectRights)
#guard rights.length == 6
#guard rights.map (·.source.provision.paragraph) == ["1", "1", "1", "2", "2", "2"]

#guard individualSupplement.model.expected.supplement (.established, .established, .undetermined)
  == .undetermined
#guard marketComponent.model.expected.component (.established, .negated, .negated, .established, .established)
  == .established
#guard marketComponent.model.expected.component (.established, .established, .negated, .negated, .negated)
  == .negated
#guard marketComponent.model.expected.component (.established, .negated, .negated, .undetermined, .established)
  == .undetermined

#guard (protectRights.modelAt .enacted1982).any (fun m =>
  m.expected.1.activeStatus (.established, .negated, .established, .negated, .established) == .negated)
#guard (protectRights.modelAt .amended1999).any (fun m =>
  m.expected.1.activeStatus (.established, .negated, .established, .negated, .established) == .established)
#guard (protectRights.modelAt .amended1999).any (fun m =>
  m.expected.1.activeStatus (.established, .negated, .negated, .established, .established) == .negated)
#guard (protectRights.modelAt .amended2004).any (fun m =>
  m.expected.1.activeStatus (.established, .negated, .negated, .established, .established) == .established)
#guard (protectRights.modelAt .amended2018).any (fun m =>
  m.expected.1.activeStatus (.established, .established, .negated, .negated, .undetermined) == .undetermined)

-- The historical subject choice and each protected object's own evidence
-- are read from the selected tree, not from generic unlinked inputs.
#guard (protectRights.modelAt .amended1999).any (fun m =>
  m.expected.2 .established protectRights.state
    (fun id => if id == permitPrivateEconomy.privateEconomy then .established else .negated)
    (fun law target => if law == protectRights.lawfulness && target == protectRights.right
      then .established else .undetermined)
  == [(.duty, protectRights.right, .established), (.duty, protectRights.interest, .undetermined)])
#guard (protectRights.modelAt .enacted1982).any (fun m =>
  (m.expected.2 .established protectRights.state
    (fun id => if id == permitPrivateEconomy.privateEconomy then .established else .negated)
    (fun _ _ => .established)).all (·.2.2 == .negated))

#guard permitPrivateEconomy.model.expected.permission.effect == .permission
#guard permitPrivateEconomy.model.expected.permission.activeStatus
  (.established, .established, .established, .negated, .established) == .established
#guard permitPrivateEconomy.model.expected.permission.activeStatus
  (.established, .established, .undetermined, .established, .negated) == .undetermined
#guard protectAndAdministerPrivate.model.expected.protection.activeStatus
  (.established, .established, .negated) == .negated
#guard protectAndAdministerPrivate.model.expected.administration .established .established == .established

private def competenceExamples (e : Edition) (supervise manage : FactStatus) (development : FactStatus := .established) :
    List (List (NKind × ObjectId × FactStatus) × List (NKind × ObjectId × FactStatus)) :=
  (promoteAndSupervise.modelAt e).toList.map fun m =>
    m.expected
      .established promoteAndSupervise.state
      (fun id => if id == marketComponent.nonPublicEconomy then .established else .negated)
      (fun id target => if id == marketComponent.nonPublicEconomy && target == promoteAndSupervise.development
        then development else .negated)
      (fun implementation act basis =>
        if implementation != promoteAndSupervise.implementation || basis != promoteAndSupervise.legalBasis then .negated
        else if act == promoteAndSupervise.supervise then supervise
        else if act == promoteAndSupervise.manage then manage else .undetermined)

#guard (competenceExamples .amended1999 .established .established).isEmpty
#guard (competenceExamples .amended2004 .negated .established).any (fun (promote, supervise) =>
  promote == [(.duty, promoteAndSupervise.encourage, .established),
              (.duty, promoteAndSupervise.support, .established),
              (.duty, promoteAndSupervise.guide, .established)] &&
  supervise == [(.duty, promoteAndSupervise.supervise, .negated), (.duty, promoteAndSupervise.manage, .established)])
#guard (competenceExamples .amended2018 .established .undetermined).any (fun (promote, supervise) =>
  promote.all (·.2.2 == .established) &&
  supervise == [(.duty, promoteAndSupervise.supervise, .established), (.duty, promoteAndSupervise.manage, .undetermined)])

private def withoutLegalMarker (tree : ClauseTree ReviewTypeBinding) : ClauseTree ReviewTypeBinding :=
  tree.fold fun tag children =>
    let label := match tag with
      | .terminal category token =>
        if token.text == "法" then
          .terminal { category with tokenLayout := .token, anchor := none } token
        else tag
      | _ => tag
    RoseTree.node label children

#guard [Edition.amended2004, .amended2018].all fun e =>
  ((promoteAndSupervise.retainedSyntax e).join).any fun tree =>
    let bad := withoutLegalMarker tree
    bad.components.map (·.text) == tree.components.map (·.text) &&
      (promoteAndSupervise.retainedSource.evaluate e bad).isNone

#guard individualSupplement.termEntries.any (fun e => e.declaresTerm && e.spelling == "个体经济" &&
  e.source.provision.edition == "1982-12-04")
#guard permitPrivateEconomy.termEntries.any (fun e => e.declaresTerm && e.spelling == "私营经济" &&
  e.source.provision.edition == "1988-04-12")
#guard marketComponent.termEntries.any (fun e => e.declaresTerm && e.spelling == "非公有制经济" &&
  e.source.provision.edition == "1999-03-15")
#guard marketComponent.termEntries.any (fun e => !e.declaresTerm && e.spelling == "社会主义市场经济" &&
  e.source.provision.edition == "1999-03-15")
#guard marketComponent.marketEconomy ==
  CnLaw.Semantics.Constitution.EconomicOrder.establishSystem.market


#guard administerIndividual.model.expected.actions .established administerIndividual.state
    (fun id => if id == individualSupplement.individualEconomy then .established else .negated)
    (fun action means => if means != administerIndividual.administrativeMeans then .negated
      else if action == administerIndividual.helpIndividual then .undetermined else .established)
  == [(administerIndividual.guideIndividual, .established),
      (administerIndividual.helpIndividual, .undetermined),
      (administerIndividual.superviseIndividual, .established)]
#guard administerIndividual.termEntries.any (fun e =>
  e.declaresTerm && e.spelling == "行政管理" && e.source.provision.edition == "1982-12-04")

#guard individualSupplement.supplementTarget.subject == individualSupplement.individualEconomy
#guard individualSupplement.supplementWithSource .established (fun _ => .established)
  (fun _ _ _ => .undetermined) == .undetermined
#guard individualSupplement.supplementWithSource .established (fun _ => .established)
  (fun statute rule scope =>
    if statute == individualSupplement.individualScopeLaw &&
      rule == individualSupplement.individualScopePrescription && scope == individualSupplement.individualScope
    then .established else .negated) == .established
#guard [permitPrivateEconomy.existence, permitPrivateEconomy.development].all (fun branch =>
  permitPrivateEconomy.permissionFromSource permitPrivateEconomy.permittingState .established
    (fun key => if key == permitPrivateEconomy.privateEconomy then .established else .negated)
    (fun _ _ _ => .established)
    (fun key => if key == branch then .established else .negated) == .established)
#guard permitPrivateEconomy.permissionFromSource permitPrivateEconomy.permittingState .established
  (fun _ => .established) (fun _ _ _ => .undetermined) (fun _ => .established) == .undetermined

-- Protection for one historical form cannot supply the other form's scope.
#guard permitPrivateEconomy.permissionFromSource permitPrivateEconomy.permittingState .established
  (fun _ => .established)
  (fun statute prescription scope =>
    if statute == individualSupplement.individualScopeLaw &&
      prescription == individualSupplement.individualScopePrescription &&
      scope == individualSupplement.individualScope then .established else .negated)
  (fun _ => .established) == .negated

#guard marketComponent.componentTarget.subject == marketComponent.marketEconomy
#guard marketComponent.componentTarget.property.2.1 != individualSupplement.supplementRelation
#guard marketComponent.componentFromSource .established
  (fun head character =>
    if head == marketComponent.nonPublicEconomy && character == marketComponent.nonPublicCharacter
      then .established else .negated)
  (fun statute provision scope =>
    if statute == marketComponent.marketScopeLaw && provision == marketComponent.marketScopeProvision &&
        scope == marketComponent.marketScope then .established else .negated) == .established
#guard marketComponent.componentFromSource .established
  (fun head character =>
    if head == marketComponent.listedPrivateHead && character == marketComponent.listedPrivateCharacter
      then .established else .negated)
  (fun _ _ _ => .undetermined) == .undetermined
#guard marketComponent.componentFromSource .established
  (fun head character =>
    if head == marketComponent.listedPrivateHead && character == marketComponent.listedIndividualCharacter
      then .established else .negated)
  (fun _ _ _ => .established) == .negated

-- Later inclusion of other non-public economies must not change rights in the earlier edition.
private def otherRightsAt (edition : Edition) (rightsStatus interestsStatus : FactStatus) :=
  (protectRights.modelAt edition).map fun m =>
    m.expected.2 .established protectRights.state
      (fun id => if id == marketComponent.nonPublicEconomy then .established else .negated)
      (fun law target => if law != protectRights.lawfulness then .negated
        else if target == protectRights.right then rightsStatus
        else if target == protectRights.interest then interestsStatus else .negated)

#guard otherRightsAt .amended1999 .established .established
  == some [(.duty, protectRights.right, .negated), (.duty, protectRights.interest, .negated)]
#guard otherRightsAt .amended2004 .negated .undetermined
  == some [(.duty, protectRights.right, .negated), (.duty, protectRights.interest, .undetermined)]
#guard otherRightsAt .amended2018 .undetermined .established
  == some [(.duty, protectRights.right, .undetermined), (.duty, protectRights.interest, .established)]

#guard administerIndividual.meansKind.subject == administerIndividual.administrativeMeans
#guard (administerIndividual.actions .established administerIndividual.state (fun _ => .established)
  (fun _ means => if means == administerIndividual.publicAdministration then .established else .undetermined)).all
  (fun (_, status) => status == .undetermined)
#guard privateSupplement.supplementRelation.subject == permitPrivateEconomy.privateEconomy
#guard privateSupplement.supplementRelation.property.1 != permitPrivateEconomy.privateEconomy
#guard privateSupplement.supplementFromSource .established
  (fun subject character =>
    if subject == permitPrivateEconomy.privateEconomy && character == permitPrivateEconomy.privateCharacter
      then .established else .negated) == .established
#guard privateSupplement.supplementFromSource .established
  (fun subject character =>
    if subject == individualSupplement.individualEconomy && character == individualSupplement.individualCharacter
      then .established else .negated) == .negated
#guard privateSupplement.supplementFromSource .undetermined (fun _ _ => .established) == .undetermined

#guard protectAndAdministerPrivate.protectedObjects .established protectAndAdministerPrivate.state
  (fun id nature => if id == permitPrivateEconomy.privateEconomy && nature == permitPrivateEconomy.privateCharacter
    then .established else .negated)
  (fun _ key => if key == protectAndAdministerPrivate.right then .negated else .undetermined)
  == [(.duty, protectAndAdministerPrivate.right, .negated), (.duty, protectAndAdministerPrivate.interest, .undetermined)]
#guard protectAndAdministerPrivate.regulation .established protectAndAdministerPrivate.state
  (fun id _ => if id == permitPrivateEconomy.privateEconomy then .established else .negated)
  (fun implementation key => if implementation != protectAndAdministerPrivate.implementation then .negated
    else if key == protectAndAdministerPrivate.supervise then .undetermined else .established)
  == [(protectAndAdministerPrivate.guide, .established), (protectAndAdministerPrivate.supervise, .undetermined),
      (protectAndAdministerPrivate.manage, .established)]
#guard (protectAndAdministerPrivate.regulation .established protectAndAdministerPrivate.state
  (fun id _ => if id == individualSupplement.individualEconomy then .established else .negated)
  (fun _ _ => .established)).all (·.2 == .negated)
#guard (administerIndividualAndPrivate.regulation .established administerIndividualAndPrivate.state
  (fun id nature => if id == individualSupplement.individualEconomy && nature == individualSupplement.individualCharacter
    then .established else .negated)
  (fun implementation key => if implementation == administerIndividualAndPrivate.implementation
    then if key == protectAndAdministerPrivate.manage then .undetermined else .established else .negated))
  == [(protectAndAdministerPrivate.guide, .established), (protectAndAdministerPrivate.supervise, .established),
      (protectAndAdministerPrivate.manage, .undetermined)]
#guard (administerIndividualAndPrivate.regulation .established administerIndividualAndPrivate.state
  (fun id _ => if id == marketComponent.nonPublicEconomy then .established else .negated)
  (fun _ _ => .established)).all (·.2 == .negated)


-- Unknown development scope affects every promotion duty, not either regulatory duty.
#guard (competenceExamples .amended2018 .established .established .undetermined).any (fun (promotion, regulation) =>
  promotion.all (·.2.2 == .undetermined) && regulation.all (·.2.2 == .established))

-- 对监督、管理、发展分别给三态证据。未识别的动作不得借用管理依据。
private def allStates11 := [FactStatus.established, .negated, .undetermined]
#guard [Edition.amended2004, .amended2018].all fun edition =>
  allStates11.all fun a => allStates11.all fun b => allStates11.all fun development =>
    (competenceExamples edition a b development).any fun (promotion, regulation) =>
      promotion.map (·.2.2) == [development, development, development] &&
      regulation.map (·.2.2) == [a, b]

-- 旧版另有私营经济条款，不能因此把它提前加入本句。
private def editions11 :=
  [Edition.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018]

private def classCount : Edition → Nat
  | .amended2018 | .amended2004 => 3
  | .amended1999 => 2
  | _ => 1

#guard editions11.all fun e =>
  (protectRights.modelAt e).any fun m =>
    let query := m.expected.2
    let kinds := [individualSupplement.individualEconomy, permitPrivateEconomy.privateEconomy,
      marketComponent.nonPublicEconomy]
    let expected := fun (a b : FactStatus) =>
      [(NKind.duty, protectRights.right, a), (.duty, protectRights.interest, b)]
    query .established ⟨"other"⟩ (fun _ => .established) (fun _ _ => .established) ==
      expected .negated .negated &&
    query .undetermined CnLaw.Semantics.Constitution.GeneralPrinciple.stateNature.subject.id (fun _ => .established) (fun _ _ => .established) ==
      expected .undetermined .undetermined &&
    kinds.zipIdx.all fun (kind, i) =>
      allStates11.all fun status =>
        let facts := fun id => if id == kind then status else FactStatus.negated
        let covered := if i < classCount e then status else FactStatus.negated
        query .established CnLaw.Semantics.Constitution.GeneralPrinciple.stateNature.subject.id facts (fun key target =>
          if key != protectRights.lawfulness then .negated
          else if target == protectRights.right then .established else .undetermined) ==
            expected covered (covered.and .undetermined)

-- 相同字面下对调两个经济类别，或撤掉合法性证据落点。
private def corruptRights (tree : ClauseTree ReviewTypeBinding) (swap : Bool) :
    ClauseTree ReviewTypeBinding :=
  tree.fold fun tag children =>
    let label := match tag with
      | .terminal category token =>
        if !swap && token.text == "合法" then
          .terminal { category with tokenLayout := .token, anchor := none } token
        else if swap && token.text == "经济" then
          match category.anchor with
          | some a =>
            let bad := { a with slot := if a.slot == `individualScope then `privateScope
              else if a.slot == `privateScope then `individualScope else a.slot }
            .terminal { category with tokenLayout := .anchored bad, anchor := some bad } token
          | none => tag
        else tag
      | _ => tag
    RoseTree.node label children

#guard editions11.all fun e =>
  ((protectRights.retainedSyntax e).join).any fun tree =>
    ([false, true].all fun swap =>
      let bad := corruptRights tree swap
      bad.components.map (·.text) == tree.components.map (·.text) &&
        (protectRights.retainedSource.evaluate e bad).isNone) &&
    editions11.all fun other =>
      (protectRights.retainedSource.evaluate other tree).isSome == (classCount e == classCount other)

private def children11 (row : SentenceProjection) (whole : String) (parts : List String)
    (conjuncts : List Nat := []) (modifiers : List Nat := []) : Bool :=
  row.tree.subtrees.any fun node =>
    String.join (Tree.tokens node) == whole && node.children.map (String.join ∘ Tree.tokens) == parts &&
    node.children.zipIdx.all fun (child, i) =>
      ((child.value.cat.dependency == some .conj) == conjuncts.contains i) &&
      ((match child.value with | .phrase _ .adjunction => true | _ => false) == modifiers.contains i)

#guard rights.all fun row =>
  let group := (row.source.quotation.dropEnd 1).drop "国家保护".length
  let owners := (group.dropEnd "合法的权利和利益".length).toString
  children11 row group.toString [owners, "合法的", "权利和利益"] [] [0, 1] &&
    children11 row "权利和利益" ["权利", "和", "利益"] [2]

#guard (sentences.filter (·.legacyDeclarationKey == `promoteAndSupervise)).length == 2
#guard sentences.all fun row => row.legacyDeclarationKey != `promoteAndSupervise ||
  (children11 row "鼓励、支持和引导非公有制经济的发展" ["鼓励、支持和引导", "非公有制经济的发展"] &&
   children11 row "鼓励、支持和引导" ["鼓励", "、", "支持", "和", "引导"] [2, 4] &&
   children11 row "非公有制经济的发展" ["非公有制经济的", "发展"] [] [0] &&
   children11 row "并对非公有制经济依法实行监督和管理" ["并", "对非公有制经济", "依法", "实行", "监督和管理"] [] [1, 2] &&
   children11 row "监督和管理" ["监督", "和", "管理"] [2])
CNLAW-END-TESTS -/
