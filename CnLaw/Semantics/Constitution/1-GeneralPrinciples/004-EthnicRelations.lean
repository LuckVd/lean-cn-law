import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«112-AutonomousOrganComposition»

/-!
# 宪法总纲：民族平等、自治与民族自由

按原句区分平等原则、国家保障和维护职责、禁止行为、区域自治与语言风俗自由。
不从本条补出民族身份认定、个案职权、处罚或执行程序。2018 年只有第一款
第二句的关系列举变化，其他词和作用范围沿用。
-/

namespace CnLaw.Semantics.Constitution.EthnicRelations

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLaw.Semantics.Constitution.StateInstitution

formalized_article article4
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜中华人民共和国各民族一律平等。
  | S ethnicEquality source 4 "1"
    -- AI 层级原文：名词短语｜中华人民共和国各民族
    | NOUN
      | PROPN "中华人民共和国" =>
          use_term stateNature.prcTerm =>
            model root_field state : TemporalOrganization := stateNature.subject =>
              { explanation := "复用第一条同一国家的标识；此处限定平等原则涉及的各民族。", value := .term state }
      -- AI 层级原文：名词短语｜各民族
      | NOUN
        | DET "各" =>
            model root_field quantifier : CnLaw.LegalModel.ScopeQuantifier := .universal =>
              { explanation := "覆盖本句范围内的各民族，不按民族大小作例外。", value := .term quantifier }
        | NOUN "民族" export_term communityTerm =>
            model root_field community : ObjectId := ⟨"cn.constitution.art4.ethnicCommunities"⟩ =>
              { explanation := "以民族为平等关系的对象，不在本句定义民族身份、成员或识别规则。", value := .term community }
    -- AI 层级原文：形容词短语｜一律平等
    | ADJ
      | ADV "一律" =>
          model uniformScope : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "各民族适用同一平等判断，不因具体民族不同而变更。"
              value := .term uniformScope }
      | ADJ "平等" =>
          model root_field relation : ObjectId := ⟨"cn.constitution.art4.equalStanding"⟩ =>
            { explanation := "确立不区分民族的平等原则，不据此列举所有具体权利或认定某个人的民族归属。", value := .term relation }
      , { description := "只表达各民族普遍适用同一平等关系；不推断具体民族身份。"
          formalization := fun node =>
            -- 一律平等是各民族共同适用的宪法原则，不是个案结论。
            model principle : NKind := .purpose =>
            model equalStandingFor :
              ((ObjectId → ObjectId → FactStatus) → ObjectId →
                Option (PropertyAttribution ObjectId ObjectId)) :=
              (fun membership group =>
                if ethnicEquality.quantifier == .universal &&
                   ethnicEquality.uniformScope == .universal &&
                   membership group ethnicEquality.community == .established then
                  some ⟨group, ethnicEquality.relation⟩
                else none) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家保障各少数民族的合法的权利和利益，维护和发展各民族的平等、团结、互助关系。
  | S protectionAndRelations source 4 "1"
      ({ conclusion := "国家保障合法权利和利益；同一国家维护并发展逐版列明的民族关系。",
         scopeNote := "合法性同时限定权利和利益；关系性质只列入该版原文所列各项。",
         value :=
           match minorityScope, communityScope, groups.property with
           | .universal, .universal, [shared] =>
             some (state, (protect, owners.subject, lawfulGoods.subject, lawfulGoods.property),
               (actions, groups.subject, shared, qualities))
           | _, _, _ => none })
    | NOUN "国家" =>
        model state : TemporalOrganization := stateNature.subject =>
          { explanation := "同一主体承担保障、维护与发展；本句不指派具体机关。", value := .term state }
    -- AI 层级原文：动词短语｜保障各少数民族的合法的权利和利益，维护和发展各民族的平等、团结、互助关系
    | VERB
      -- AI 层级原文：动词短语｜保障各少数民族的合法的权利和利益
      | VERB
        | VERB "保障" =>
            model protect : ObjectId := ⟨"cn.constitution.art4.protectRightsInterests"⟩ =>
              { explanation := "保障的对象是后接的合法权利和合法利益。", value := .term protect }
        -- AI 层级原文：名词短语｜各少数民族的合法的权利和利益
        | NOUN bind_selected owners := (entitlement minority goods)
          bind_selected lawfulGoods := (lawfulScope lawful owners.property)
          -- AI 层级原文：名词短语·修饰｜各少数民族的
          | NOUN .adjunction
            | DET "各" =>
                model minorityScope : CnLaw.LegalModel.ScopeQuantifier := .universal =>
                  { explanation := "逐一涉及各少数民族，不能只保护某一民族。", value := .term minorityScope }
            | NOUN "少数民族" export_term minorityTerm =>
                model minority : ObjectId := ⟨"cn.constitution.art4.ethnicMinorities"⟩ =>
                  { explanation := "限定受保障权利及利益的归属，不列举或推定民族分类或人口比例。", value := .term minority }
            | PART "的" =>
                model entitlement : (ObjectId → List ObjectId → PropertyAttribution ObjectId (List ObjectId)) :=
                  PropertyAttribution.mk =>
                  { explanation := "受保障的两类对象都归于各少数民族。", value := .term entitlement }
          -- AI 层级原文：形容词短语·修饰｜合法的
          | ADJ .adjunction
            | ADJ "合法" =>
                model lawful : ObjectId := ⟨"cn.constitution.art4.lawful"⟩ =>
                  { explanation := "同时限定权利和利益，具体合法性须由相应法源和事实判断。", value := .term lawful }
            | PART "的" =>
                model lawfulScope : (ObjectId → List ObjectId → PropertyAttribution ObjectId (List ObjectId)) :=
                  PropertyAttribution.mk =>
                  { explanation := "合法性同时限定两个并列对象。", value := .term lawfulScope }
          -- AI 层级原文：名词短语｜权利和利益
          | NOUN bind_selected goods := (goodsPair rights interests)
            | NOUN "权利" =>
                model rights : ObjectId := ⟨"cn.constitution.art4.protectedRights"⟩ =>
                  { explanation := "权利是受保障对象之一；本句不另列其具体内容。", value := .term rights }
            | CCONJ "和" =>
                model goodsPair : (ObjectId → ObjectId → List ObjectId) :=
                  (fun left right => [left, right]) =>
                  { explanation := "权利、利益同受保障。", value := .term goodsPair }
            | NOUN "利益" .conj =>
                model interests : ObjectId := ⟨"cn.constitution.art4.protectedInterests"⟩ =>
                  { explanation := "利益与权利并列，不把二者视为完全相同。", value := .term interests }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜维护和发展各民族的平等、团结、互助关系
      | VERB .conj
        -- AI 层级原文：动词短语｜维护和发展
        | VERB bind_selected actions := (actionPair maintain develop)
          | VERB "维护" =>
              model maintain : ObjectId := ⟨"cn.constitution.art4.maintainRelations"⟩ =>
                { explanation := "与「发展」共享后接的各民族关系，而非前一分句的权利和利益。", value := .term maintain }
          | CCONJ "和" =>
              model actionPair : (ObjectId → ObjectId → List ObjectId) :=
                (fun left right => [left, right]) =>
                { explanation := "维护、发展并列，二者共享关系对象。", value := .term actionPair }
          | VERB "发展" .conj =>
              model develop : ObjectId := ⟨"cn.constitution.art4.developRelations"⟩ =>
                { explanation := "与「维护」并行；两项职责均取该版所列的民族关系。", value := .term develop }
        -- AI 层级原文：名词短语｜各民族的平等、团结、互助关系
        | NOUN bind_selected groups := (relationScope community [relation])
          -- AI 层级原文：名词短语·修饰｜各民族的
          | NOUN .adjunction
            | DET "各" =>
                model communityScope : CnLaw.LegalModel.ScopeQuantifier :=
                  .universal =>
                  { explanation := "关系涉及各民族，不限于少数民族。", value := .term communityScope }
            | NOUN "民族" =>
                model community : ObjectId := ethnicEquality.community =>
                  { explanation := "复用本款首句民族对象；这里指各民族之间的关系，并不限于少数民族。", value := .term community }
            | PART "的" =>
                model relationScope : (ObjectId → List ObjectId → PropertyAttribution ObjectId (List ObjectId)) :=
                  PropertyAttribution.mk =>
                  { explanation := "限定民族关系的群体范围，不修饰维护行为。", value := .term relationScope }
          -- AI 层级原文：名词短语·修饰｜平等、团结、互助
          | NOUN .adjunction collect_selected qualities
            | ADJ "平等" =>
                model equal : ObjectId := ethnicEquality.relation =>
                  { explanation := "复用首句平等概念；在这里是国家维护和发展关系的性质之一。", value := .term equal }
            | PUNCT "、" through .amended2004
            | NOUN "团结" .conj =>
                model unity : ObjectId := ⟨"cn.constitution.art4.ethnicUnity"⟩ =>
                  { explanation := "团结是各版均保留的关系性质。", value := .term unity }
            | PUNCT "、" through .amended2004
            | NOUN "互助" .conj =>
                model aid : ObjectId := ⟨"cn.constitution.art4.mutualAssistance"⟩ =>
                  { explanation := "互助与平等、团结并列，不推定某项具体给付义务。", value := .term aid }
            | ADJ "和谐" .conj retained_from .amended2018 =>
                model harmony : ObjectId := ⟨"cn.constitution.art4.harmony"⟩ =>
                  { explanation := spelling ++ "自 2018 年改文起新增为关系性质，不回填早期版原文。", value := .term harmony }
          | NOUN "关系" =>
              model relation : ObjectId := ⟨"cn.constitution.art4.interethnicRelations"⟩ =>
                { explanation := "平等、团结、互助及当版所列和谐都限定这个中心词。", value := .term relation }
      , { description := "国家承担保障、维护和发展三项职责，范围随当版并列对象确定，不指定个案救济。"
          formalization := fun node =>
            model responsibility : NKind := .duty => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜禁止对任何民族的歧视和压迫，禁止破坏民族团结和制造民族分裂的行为。
  | S ethnicConductBans source 4 "1"
    -- AI 层级原文：动词短语｜禁止对任何民族的歧视和压迫
    | VERB
      | VERB "禁止" =>
          model root_field targetedModality : NKind := .prohibition =>
            { explanation := "本分句禁止对任一民族的歧视或压迫，不要求两者同时发生。",
              value := .term targetedModality }
      -- AI 层级原文：名词短语｜对任何民族的歧视和压迫
      | NOUN
        -- AI 层级原文：介词短语·修饰｜对任何民族的
        | ADP .adjunction
          | ADP "对" =>
              model directedAt : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) := PropertyAttribution.mk =>
                { explanation := "把民族放在受行为指向的一端，不将其当作行为人。", value := .term directedAt }
          -- AI 层级原文：名词短语｜任何民族
          | NOUN
            | DET "任何" =>
                model root_field targetScope : CnLaw.LegalModel.ScopeQuantifier := .universal =>
                  { explanation := "不预先排除任何民族；具体个案受对象仍须查证。"
                    value := .term targetScope }
            | NOUN "民族" condition_input =>
                use_term ethnicEquality.communityTerm =>
                  model root_field protectedCommunity : ObjectId := ethnicEquality.community =>
                    { explanation := "适用对象不因少数民族身份而限缩；具体受对象是否落入范围仍须查证。"
                      value := .term protectedCommunity }
          | PART "的" =>
              model targets : (List (PropertyAttribution ObjectId ObjectId)) :=
                (ethnicConductBans.targetedActions.map (ethnicConductBans.directedAt ethnicConductBans.protectedCommunity)) =>
                { explanation := "两个行为都以同一范围的民族为对象。", value := .term targets }
        -- AI 层级原文：名词短语｜歧视和压迫
        | NOUN collect_selected targetedActions
          | NOUN "歧视" condition_input =>
              model root_field discrimination : ObjectId := ⟨"cn.constitution.art4.discrimination"⟩ =>
                { explanation := "歧视是本句单列的一种行为，不用另一个行为的发生补证。",
                  value := .term discrimination }
          | CCONJ "和" =>
              model eitherConduct : (FactStatus → FactStatus → FactStatus) := FactStatus.or =>
                { explanation := "两类行为分别禁止，核对一项时无需另项也已发生。", value := .term eitherConduct }
          | NOUN "压迫" .conj condition_input =>
              model root_field oppression : ObjectId := ⟨"cn.constitution.art4.oppression"⟩ =>
                { explanation := "压迫与歧视并列；该词不自行认定具体事实构成压迫。",
                  value := .term oppression }
      , { description := "同一待核行为落入任一分支即可；对象和法源效力另核。不从禁止推出处罚。",
          formalization := fun node =>
            model root_field targetedRule :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus × FactStatus)
                NKind FactStatus) :=
              { applies := fun (force, target, discriminates, oppresses) =>
                  force.and (target.and (ethnicConductBans.eitherConduct discriminates oppresses))
                blocked := fun _ => .negated
                effect := .prohibition } =>
            model targetedStatus :
              (FactStatus → (ObjectId → FactStatus) → FactStatus) :=
              (fun force get =>
                match ethnicConductBans.targets with
                | [first, second] =>
                  if first.subject == second.subject && ethnicConductBans.targetScope == .universal &&
                     ethnicConductBans.targetedModality == .prohibition then
                    targetedRule.activeStatus
                      (force, get first.subject, get first.property, get second.property)
                  else .undetermined
                | _ => .undetermined) => node }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜禁止破坏民族团结和制造民族分裂的行为
    | VERB .conj
      | VERB "禁止" =>
          model root_field divisionModality : NKind := .prohibition =>
            { explanation := "此处的禁止作用于后一组行为，不重复前一分句的行为和对象。",
              value := .term divisionModality }
      -- AI 层级原文：名词短语｜破坏民族团结和制造民族分裂的行为
      | NOUN
        -- AI 层级原文：动词短语·修饰｜破坏民族团结和制造民族分裂的
        | VERB .adjunction
          -- AI 层级原文：动词短语｜破坏民族团结和制造民族分裂
          | VERB
            -- AI 层级原文：动词短语｜破坏民族团结
            | VERB
              | VERB "破坏" condition_input =>
                  model root_field undermining : ObjectId := ⟨"cn.constitution.art4.undermineEthnicUnity"⟩ =>
                    { explanation := "破坏的宾语在此是民族团结，不因同字复用第一条的行为解释。",
                      value := .term undermining }
              -- AI 层级原文：名词短语｜民族团结
              | NOUN export_term ethnicUnityTerm
                | NOUN "民族" =>
                    use_term ethnicEquality.communityTerm =>
                      model unityGroup : ObjectId := ethnicEquality.community =>
                        { explanation := "限定本短语所涉及的民族群体。", value := .term unityGroup }
                | NOUN "团结" =>
                    model unityHead : ObjectId := protectionAndRelations.unity =>
                      { explanation := "复用同条前句的团结关系。", value := .term unityHead }
                , { description := "把前句民族关系中的团结性质放在破坏的对象位置，不把任意团结都算进来。"
                    formalization := fun node =>
                      model root_field unityTarget : ObjectId := ethnicConductBans.unityHead => node }
            | CCONJ "和" =>
                model eitherHarm : (FactStatus → FactStatus → FactStatus) := FactStatus.or =>
                  { explanation := "两个动宾短语并列，任一分支可单独满足行为要件。", value := .term eitherHarm }
            -- AI 层级原文：动词短语｜制造民族分裂
            | VERB .conj
              | VERB "制造" condition_input =>
                  model root_field causing : ObjectId := ⟨"cn.constitution.art4.causeEthnicDivision"⟩ =>
                    { explanation := "另一分支的动作，不要求先发生前一分支。",
                      value := .term causing }
              -- AI 层级原文：名词短语｜民族分裂
              | NOUN export_term ethnicDivisionTerm
                | NOUN "民族" =>
                    use_term ethnicEquality.communityTerm =>
                      model divisionGroup : ObjectId := ethnicEquality.community =>
                        { explanation := "限定本短语所涉及的民族群体。", value := .term divisionGroup }
                | NOUN "分裂" =>
                    model divisionHead : ObjectId := ⟨"cn.constitution.art4.ethnicDivision"⟩ =>
                      { explanation := "指民族之间的分裂，不能从团结证据不足反推。", value := .term divisionHead }
                , { description := "这里是制造的对象「民族分裂」，不是空间分割，也不能由团结缺证推出。"
                    formalization := fun node =>
                      model root_field divisionTarget : ObjectId := ethnicConductBans.divisionHead => node }
          | PART "的" =>
              model conductObjects : (List (ObjectId × ObjectId)) :=
                [(ethnicConductBans.undermining, ethnicConductBans.unityTarget), (ethnicConductBans.causing, ethnicConductBans.divisionTarget)] =>
                { explanation := "两个动宾短语共同限定行为，保留各自对象。", value := .term conductObjects }
        | NOUN "行为" =>
            model prohibitedConduct : (FactStatus → FactStatus → FactStatus) := ethnicConductBans.eitherHarm =>
              { explanation := "承接两个行为分支，任一分支有证据即纳入；不把词语本身判为违法。",
                value := .term prohibitedConduct }
      , { description := "同一待核行为构成破坏民族团结或制造民族分裂即落入此项；不认定制裁。",
          formalization := fun node =>
            model root_field divisionRule :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus)
                NKind FactStatus) :=
              { applies := fun (force, undermines, causes) =>
                    force.and (ethnicConductBans.prohibitedConduct undermines causes)
                blocked := fun _ => .negated
                effect := .prohibition } =>
            model divisionStatus :
              (FactStatus → (ObjectId → ObjectId → FactStatus) → FactStatus) :=
              (fun force get =>
                match ethnicConductBans.conductObjects with
                | [(first, unity), (second, division)] =>
                  if ethnicConductBans.divisionModality == .prohibition then
                    divisionRule.activeStatus
                      (force,
                        (FactStatus.ofBool (ethnicConductBans.unityGroup == ethnicEquality.community)).and
                          (get first unity),
                        (FactStatus.ofBool (ethnicConductBans.divisionGroup == ethnicEquality.community)).and
                          (get second division))
                  else .undetermined
                | _ => .undetermined) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家根据各少数民族的特点和需要，帮助各少数民族地区加速经济和文化的发展。
  | S minorityDevelopment source 4 "2"
    | NOUN "国家" =>
        model root_field state : TemporalOrganization := stateNature.subject =>
          { explanation := "国家是提供帮助的主体；本款不指定某一机关或具体财政工具。",
            value := .term state }
    -- AI 层级原文：介词短语·修饰｜根据各少数民族的特点和需要
    | ADP .adjunction
      | ADP "根据" =>
          model root_field basis : (ObjectId × ObjectId × List ObjectId) :=
            (let grounds := minorityDevelopment.groupFeatures
             (minorityDevelopment.assist, grounds.subject, grounds.property)) =>
            { explanation := "依据限定帮助行为，保留特点与需要的归属。", value := .term basis }
      -- AI 层级原文：名词短语｜各少数民族的特点和需要
      | NOUN
        -- AI 层级原文：名词短语·修饰｜各少数民族的
        | NOUN .adjunction
          | DET "各" =>
              model groupScope : CnLaw.LegalModel.ScopeQuantifier := .universal =>
                { explanation := "以各少数民族为参照，特点和需要都依相应民族判断。", value := .term groupScope }
          | NOUN "少数民族" =>
              use_term protectionAndRelations.minorityTerm =>
                model root_field groups : ObjectId := protectionAndRelations.minority =>
                  { explanation := "复用第一款少数民族概念；特点和需要归属于这些群体。",
                    value := .term groups }
          | PART "的" =>
              model groupFeatures : (PropertyAttribution ObjectId (List ObjectId)) :=
                ⟨minorityDevelopment.groups, minorityDevelopment.grounds minorityDevelopment.features minorityDevelopment.needs⟩ =>
                { explanation := "特点与需要归于各少数民族。", value := .term groupFeatures }
        -- AI 层级原文：名词短语｜特点和需要
        | NOUN
          | NOUN "特点" =>
              model root_field features : ObjectId := ⟨"cn.constitution.art4.minorityFeatures"⟩ =>
                { explanation := "采取帮助措施时应当参照的群体特点，不作为民族身份标准。",
                  value := .term features }
          | CCONJ "和" =>
              model grounds : (ObjectId → ObjectId → List ObjectId) := (fun left right => [left, right]) =>
                { explanation := "特点和需要并列，均应考虑。", value := .term grounds }
          | NOUN "需要" .conj =>
              model root_field needs : ObjectId := ⟨"cn.constitution.art4.minorityNeeds"⟩ =>
                { explanation := "与特点并列的另一类依据；缺实证不能代填具体需要。",
                  value := .term needs }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜帮助各少数民族地区加速经济和文化的发展
    | VERB
      | VERB "帮助" =>
          model root_field assist : ObjectId := ⟨"cn.constitution.art4.assistDevelopment"⟩ =>
            { explanation := "「根据……」修饰国家帮助如何进行，不是定义发展或自治地区。",
              value := .term assist }
      -- AI 层级原文：名词短语｜各少数民族地区
      | NOUN
        | DET "各" =>
            model areaScope : CnLaw.LegalModel.ScopeQuantifier := .universal =>
              { explanation := "受帮助的是各少数民族地区，并非仅自治地方。", value := .term areaScope }
        | NOUN "少数民族" =>
            use_term protectionAndRelations.minorityTerm =>
              model beneficiaryGroups : ObjectId := protectionAndRelations.minority =>
                { explanation := "少数民族限定受帮助地区；群体本身不等于地域。"
                  value := .term beneficiaryGroups }
        | NOUN "地区" =>
            model root_field beneficiaries : ObjectId := ⟨"cn.constitution.art4.ethnicMinorityAreas"⟩ =>
              { explanation := "帮助面向少数民族地区，不等同于第三款或第三十条列明的民族自治地方。",
                value := .term beneficiaries }
      -- AI 层级原文：动词短语｜加速经济和文化的发展
      | VERB
        | VERB "加速" =>
            model speedUp : ObjectId := ⟨"cn.constitution.art4.accelerateDevelopment"⟩ =>
              { explanation := "帮助促使两个领域的发展加速；本款未规定速度或硬性期限。"
                value := .term speedUp }
        -- AI 层级原文：名词短语｜经济和文化的发展
        | NOUN
          -- AI 层级原文：名词短语·修饰｜经济和文化的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜经济和文化
            | NOUN
              | NOUN "经济" =>
                  model root_field economic : ObjectId := ⟨"cn.constitution.art4.economicDevelopment"⟩ =>
                    { explanation := "发展的领域之一；不把「经济的发展」偷换成第二条的「经济事业」。",
                      value := .term economic }
              | CCONJ "和" =>
                  model domains : (ObjectId → ObjectId → List ObjectId) := (fun left right => [left, right]) =>
                    { explanation := "经济和文化同为加速发展的领域。", value := .term domains }
              | NOUN "文化" .conj =>
                  model root_field cultural : ObjectId := ⟨"cn.constitution.art4.culturalDevelopment"⟩ =>
                    { explanation := "与经济共享「发展」作为中心，不另指定具体文化活动。",
                      value := .term cultural }
            | PART "的" =>
                model developmentFields : (PropertyAttribution ObjectId (List ObjectId)) :=
                  ⟨minorityDevelopment.development, minorityDevelopment.domains minorityDevelopment.economic minorityDevelopment.cultural⟩ =>
                  { explanation := "两个领域共同限定发展。", value := .term developmentFields }
          | NOUN "发展" =>
              model root_field development : ObjectId := ⟨"cn.constitution.art4.minorityAreaDevelopment"⟩ =>
                { explanation := "共同中心语，同时受经济和文化限定。", value := .term development }
        , { description := "共同的加速发展目的覆盖经济与文化，但不把地区当成提供帮助的一方。"
            formalization := fun node =>
              model developmentPurpose :
                (List (ObjectRelation Bool (ObjectId ⊕ ObjectId) (ObjectId × ObjectId))) :=
                (minorityDevelopment.developmentFields.property.map fun domain =>
                  ⟨fun isArea => if isArea then .inl minorityDevelopment.beneficiaries
                    else .inr domain, (minorityDevelopment.speedUp, minorityDevelopment.developmentFields.subject)⟩) => node }
      , { description := "国家是帮助主体，地区是受帮助对象，特点与需要均属于作为参照的少数民族。"
          formalization := fun node =>
            -- 国家有按特点和需要提供帮助的职责，不保证某一速度或结果。
            model responsibility : NKind := .duty =>
            model root_field assistanceScope :
              (CnLaw.LegalModel.ScopeQuantifier × ObjectId × CnLaw.LegalModel.ScopeQuantifier × ObjectId) :=
              (minorityDevelopment.groupScope, minorityDevelopment.groups,
                minorityDevelopment.areaScope, minorityDevelopment.beneficiaryGroups) =>
            model assistance :
              (ObjectRelation Bool (TemporalOrganization ⊕ ObjectId) (ObjectId × ObjectId × List ObjectId)) :=
              ⟨fun isState => if isState then .inl minorityDevelopment.state
                else .inr minorityDevelopment.beneficiaries,
                minorityDevelopment.basis⟩ => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜各少数民族聚居的地方实行区域自治，设立自治机关，行使自治权。
  | S regionalAutonomy source 4 "3"
    -- AI 层级原文：名词短语｜各少数民族聚居的地方
    | NOUN
      -- AI 层级原文：动词短语·修饰｜各少数民族聚居的
      | VERB .adjunction
        -- AI 层级原文：名词短语｜各少数民族
        | NOUN
          | DET "各" =>
              model settlementScope : CnLaw.LegalModel.ScopeQuantifier := .universal =>
                { explanation := "遍及各少数民族，未规定聚居的人口门槛。", value := .term settlementScope }
          | NOUN "少数民族" =>
              use_term protectionAndRelations.minorityTerm =>
                model root_field groups : ObjectId := protectionAndRelations.minority =>
                  { explanation := "复用第一款的少数民族；在这里是聚居关系的群体端。"
                    value := .term groups }
        | VERB "聚居" =>
            model root_field concentration : ObjectId := ⟨"cn.constitution.art4.livesInConcentration"⟩ =>
              { explanation := "把群体与地方连起来；本款未给出认定聚居的人口阈值。",
                value := .term concentration }
        | PART "的" =>
            model root_field settlement : (ObjectRelation Bool ObjectId ObjectId) :=
              ⟨fun group => if group then regionalAutonomy.groups else regionalAutonomy.place, regionalAutonomy.concentration⟩ =>
              { explanation := "聚居的主体是少数民族，地方是聚居所在。", value := .term settlement }
      | NOUN "地方" =>
          model root_field place : ObjectId := ⟨"cn.constitution.art4.placeOfEthnicConcentration"⟩ =>
            { explanation := "原句的适用地域；不直接推定任何现实地方已依法成为民族自治地方。",
              value := .term place }
    -- AI 层级原文：动词短语｜实行区域自治，设立自治机关，行使自治权
    | VERB
      -- AI 层级原文：动词短语｜实行区域自治
      | VERB
        | VERB "实行" =>
            model root_field implement : ObjectId := ⟨"cn.constitution.art4.implementRegionalAutonomy"⟩ =>
              { explanation := "表示实行区域自治制度，不指认地区本身是某一行为主体。"
                value := .term implement }
        -- AI 层级原文：名词短语｜区域自治
        | NOUN export_term regionalAutonomyTerm
          | NOUN "区域" =>
              model autonomyTerritory : ObjectId := regionalAutonomy.place =>
                { explanation := "限定前文少数民族聚居的地域，而非自治行使主体。",
                  value := .term autonomyTerritory }
          | NOUN "自治" =>
              model autonomySystem : ObjectId := ⟨"cn.constitution.art4.regionalAutonomy"⟩ =>
                { explanation := "这里的自治是实行的制度，不等于设立的机关或行使的权力。",
                  value := .term autonomySystem }
          , { description := "在符合本款所述条件的地域实行的区域自治制度。"
              formalization := fun node =>
                model root_field autonomy : ObjectId := regionalAutonomy.autonomySystem => node }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜设立自治机关
      | VERB .conj
        | VERB "设立" =>
            model root_field establish : ObjectId := ⟨"cn.constitution.art4.establishAutonomousOrgans"⟩ =>
              { explanation := "表示组织设置，不由本款推定设立程序或任命权限。",
                value := .term establish }
        -- AI 层级原文：名词短语｜自治机关
        | NOUN export_term autonomousOrganTerm
          | NOUN "自治" =>
              model organPurpose : ObjectId := regionalAutonomy.autonomy =>
                { explanation := "限定该类机关在区域自治中的性质，不等于授予全部自治权。",
                  value := .term organPurpose }
          | NOUN "机关" =>
              model organClass : OrgType :=
                autonomousComposition.autonomyOrganRole =>
                { explanation := "机关类别按第一百一十二条识别，不增设其他机关。", value := .term organClass }
          , { description := "复用第一百一十二条的组织角色，不假设另有第三个独立机关。"
              formalization := fun node =>
                model root_field organRole : OrgType := regionalAutonomy.organClass => node }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜行使自治权
      | VERB .conj
        | VERB "行使" =>
            model root_field exercise : ObjectId := ⟨"cn.constitution.art4.exercisePowerOfAutonomy"⟩ =>
              { explanation := "表示行使自治权；具体行使者及权限仍须核对有关规范。"
                value := .term exercise }
        -- AI 层级原文：名词短语｜自治权
        | NOUN export_term autonomyPowerTerm
          | NOUN "自治" =>
              model competenceScope : ObjectId := regionalAutonomy.autonomy =>
                { explanation := "将权限限定在自治制度语境，不把其他地方职权纳入。",
                  value := .term competenceScope }
          | NOUN "权" =>
              model competence : ObjectId := ⟨"cn.constitution.art4.autonomyPower"⟩ =>
                { explanation := "中心词指行使的权限，不从此款推定每项具体权限。", value := .term competence }
          , { description := "自治权是行使的对象；行使主体、方式和具体权限须分别依据有关条文。"
              formalization := fun node =>
                model root_field autonomyPower : ObjectId := regionalAutonomy.competence => node }
      , { description := "三个谓语共用聚居地域这个话题。地域是适用范围。承前把自治机关读作行使者是一种体系读法，具体机关须另核同版第一百一十二条和属地事实。"
          formalization := fun node =>
            model root_field exerciseByRole :
              (Option (ObjectRelation Bool (OrgType ⊕ ObjectId) ObjectId)) :=
              (if regionalAutonomy.settlementScope == .universal &&
                  regionalAutonomy.settlement.participants true == protectionAndRelations.minority &&
                  regionalAutonomy.settlement.participants false == regionalAutonomy.autonomyTerritory &&
                  regionalAutonomy.organPurpose == regionalAutonomy.autonomy &&
                  regionalAutonomy.competenceScope == regionalAutonomy.autonomy then
                some ⟨fun actor => if actor then .inl regionalAutonomy.organRole
                      else .inr regionalAutonomy.autonomyPower, regionalAutonomy.exercise⟩
               else none) =>
            model autonomyAtPlace :
              (List (ObjectRelation Bool (ObjectId ⊕ (ObjectId ⊕ OrgType)) ObjectId)) :=
              (([(regionalAutonomy.implement, .inl regionalAutonomy.autonomy,
                    regionalAutonomy.autonomyTerritory == regionalAutonomy.place),
                 (regionalAutonomy.establish, .inr regionalAutonomy.organRole,
                    regionalAutonomy.organPurpose == regionalAutonomy.autonomy),
                 (regionalAutonomy.exercise, .inl regionalAutonomy.autonomyPower,
                    regionalAutonomy.competenceScope == regionalAutonomy.autonomy)] :
                    List (ObjectId × (ObjectId ⊕ OrgType) × Bool)).filterMap
                fun (action, object, withinScope) =>
                  if withinScope then some
                    ⟨fun isPlace => if isPlace then .inl regionalAutonomy.place else .inr object, action⟩
                  else none) =>
            model candidateTypes :
              (Edition → ObjectId → Option (List OrgType)) :=
              (fun edition area => do
                let role ← regionalAutonomy.exerciseByRole
                guard (edition == .amended2018 &&
                  role.participants true == .inl autonomousComposition.autonomyOrganRole)
                return autonomousComposition.membersFor area) =>
            model exerciseRequest :
              (Edition → ObjectId → OrgType →
                TemporalOrganization → ObjectId → Option (CnLaw.LegalModel.ScopeCondition
                  (CnLaw.LegalModel.ConceptReading × ObjectId ×
                    OrgType × ObjectId × ObjectRelation Bool (TemporalOrganization ⊕ ObjectId) ObjectId))) :=
              (fun edition area category institution event =>
                match regionalAutonomy.candidateTypes edition area, regionalAutonomy.exerciseByRole,
                    autonomousComposition.retainedSource.readingAt edition with
                | some kinds, some role, some reading =>
                  match role.participants false with
                  | .inr power =>
                    if kinds.contains category then
                      some (.requires (reading, area, category, event,
                        ⟨fun actor => if actor then .inl institution else .inr power, role.property⟩))
                    else some .excluded
                  | _ => none
                | _, _, _ => none) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜各民族自治地方都是中华人民共和国不可分离的部分。
  | S autonomousAreasInState source 4 "3"
    -- AI 层级原文：名词短语｜各民族自治地方
    | NOUN
      | DET "各" =>
          model allAreas : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "就每个法定民族自治地方而言。", value := .term allAreas }
      -- AI 层级原文：名词短语｜民族自治地方
      | NOUN export_term autonomousAreasTerm
        | NOUN "民族" =>
            use_term ethnicEquality.communityTerm =>
              model areaCommunity : ObjectId := ethnicEquality.community =>
                { explanation := "民族限定本短语的自治类别，不直接认定某群体或其成员。", value := .term areaCommunity }
        | NOUN "自治" =>
            use_term regionalAutonomy.regionalAutonomyTerm =>
              model areaSystem : ObjectId := regionalAutonomy.autonomy =>
                { explanation := "在地域上适用的自治制度，不以聚居事实代替法定设立。", value := .term areaSystem }
        | NOUN "地方" =>
            model lawfulAreas : (List ObjectId) :=
              autonomousAreas.units =>
                { explanation := "中心词指法定民族自治地方类别，不指自治机关或任何聚居地。",
                  value := .term lawfulAreas }
        , { description := "复用第三十条第三款的法定类别；不以聚居事实代替设立认定。"
            formalization := fun node =>
              model root_field classifiedAreas :
                (List ObjectId) :=
                autonomousAreasInState.lawfulAreas => node }
    -- AI 层级原文：动词短语｜都是中华人民共和国不可分离的部分
    | VERB
      | ADV "都" =>
          model root_field quantifier : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "对每一个法定民族自治地方，而不是只对三种类别各取一个地方。",
              value := .term quantifier }
      | AUX "是" =>
          model classification : NKind := .definition =>
            { explanation := "说明整体与部分的关系，不是对分离行为的授权。", value := .term classification }
      -- AI 层级原文：名词短语｜中华人民共和国不可分离的部分
      | NOUN
        | PROPN "中华人民共和国" =>
            use_term stateNature.prcTerm =>
              model root_field state : TemporalOrganization := stateNature.subject =>
                { explanation := "整体是中华人民共和国，不是具体自治机关或上一级行政区。",
                  value := .term state }
        -- AI 层级原文：形容词短语·修饰｜不可分离的
        | ADJ .adjunction
          -- AI 层级原文：形容词短语｜不可分离
          | ADJ
            | ADV "不" =>
                model root_field negationOfSeparability : Bool := true =>
                  { explanation := "否定「可分离」整个性质，不是否定「部分」。"
                    value := .term negationOfSeparability }
            -- AI 层级原文：动词短语｜可分离
            | VERB
              | AUX "可" =>
                  model separability : ObjectId := ⟨"cn.constitution.art4.possibilityOfSeparation"⟩ =>
                    { explanation := "「可」指分离可能性，外层「不」否定该可能性。", value := .term separability }


              | VERB "分离" =>
                  model root_field separation : ObjectId := ⟨"cn.constitution.art4.territorialSeparation"⟩ =>
                    { explanation := "涉及民族自治地方与国家整体分离，不涉及内部区划依法调整。"
                      value := .term separation }
          | PART "的" =>
              model inseparable : (PropertyAttribution ObjectId (ObjectId × Bool)) :=
                ⟨autonomousAreasInState.separation,
                  (autonomousAreasInState.separability, !autonomousAreasInState.negationOfSeparability)⟩ =>
                { explanation := "不可分离限定部分与整体的关系。", value := .term inseparable }
        | NOUN "部分" =>
            model root_field relation : ObjectId := ⟨"cn.constitution.art4.inseparablePartOfState"⟩ =>
              { explanation := "限定民族自治地方与国家的整体部分关系，不抵消前句的法定自治。",
                value := .term relation }
      , { description := "把法定民族自治地方与国家整体相连，保留「不可」的否定，不自动生成处罚规范。"
          formalization := fun node =>
            model partOfState :
              (Option (ObjectRelation Bool (List ObjectId ⊕ TemporalOrganization)
                (ObjectId × ObjectId × Bool))) :=
              (if autonomousAreasInState.allAreas == .universal &&
                   autonomousAreasInState.classification == .definition &&
                   autonomousAreasInState.inseparable.property.1 == autonomousAreasInState.separability &&
                   autonomousAreasInState.quantifier == .universal &&
                   autonomousAreasInState.areaCommunity == ethnicEquality.community &&
                   autonomousAreasInState.areaSystem == regionalAutonomy.autonomy then
                some ⟨fun isPart => if isPart then .inl autonomousAreasInState.classifiedAreas
                  else .inr autonomousAreasInState.state,
                  (autonomousAreasInState.relation, autonomousAreasInState.inseparable.subject,
                    autonomousAreasInState.inseparable.property.2)⟩
               else none) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜各民族都有使用和发展自己的语言文字的自由，都有保持或者改革自己的风俗习惯的自由。
  | S culturalFreedoms source 4 "4"
    -- AI 层级原文：名词短语｜各民族
    | NOUN
      | DET "各" =>
          model holderScope : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "两项自由的共同主体范围均为各民族。", value := .term holderScope }
      | NOUN "民族" =>
          use_term ethnicEquality.communityTerm =>
            model root_field holders : ObjectId := ethnicEquality.community =>
              { explanation := "两项自由共用各民族作为主体，不限于第一、二款所称少数民族。"
                value := .term holders }
    -- AI 层级原文：动词短语｜都有使用和发展自己的语言文字的自由，都有保持或者改革自己的风俗习惯的自由
    | VERB
      -- AI 层级原文：动词短语｜都有使用和发展自己的语言文字的自由
      | VERB
        | ADV "都" =>
            model languageEach : CnLaw.LegalModel.ScopeQuantifier := .universal =>
              { explanation := "逐一覆盖本句的各民族；本标记限定使用和发展本民族语言文字的自由。"
                value := .term languageEach }
        | VERB "有" =>
            model languageModality : NKind := .right =>
              { explanation := "宣示使用和发展语言文字的自由，不是强制行使。"
                value := .term languageModality }
        -- AI 层级原文：名词短语｜使用和发展自己的语言文字的自由
        | NOUN
          -- AI 层级原文：动词短语·修饰｜使用和发展自己的语言文字的
          | VERB .adjunction
            -- AI 层级原文：动词短语｜使用和发展
            | VERB collect_selected languageActions
              | VERB "使用" =>
                  model root_field useLanguage : ObjectId := ⟨"cn.constitution.art4.useLanguageScript"⟩ =>
                    { explanation := "语言文字自由的行动之一；不把场景限缩为第一百三十九条的诉讼。",
                      value := .term useLanguage }
              | CCONJ "和" =>
                  model languageCoordination : Clause.Linking := .unorderedAddition =>
                    { explanation := "列举范围包括使用和发展，不要求同时实施。", value := .term languageCoordination }
              | VERB "发展" .conj =>
                  model root_field developLanguage : ObjectId := ⟨"cn.constitution.art4.developLanguageScript"⟩ =>
                    { explanation := "与使用共用本民族自己的语言文字作为对象；不要求两个行为同一时间发生。",
                      value := .term developLanguage }
            -- AI 层级原文：名词短语｜自己的语言文字
            | NOUN
              -- AI 层级原文：名词短语·修饰｜自己的
              | NOUN .adjunction
                | PRON "自己" =>
                    model root_field languageOwner : ObjectId := culturalFreedoms.holders =>
                      { explanation := "逐一回指本句的各民族，不指国家或任一外部群体。",
                        value := .term languageOwner }
                | PART "的" =>
                    model languagePossession : (PropertyAttribution ObjectId ObjectId) :=
                      ⟨culturalFreedoms.languageOwner, culturalFreedoms.languageScript⟩ =>
                      { explanation := "所属民族随当前自由主体确定。", value := .term languagePossession }
              -- AI 层级原文：名词短语｜语言文字
              | NOUN
                | NOUN "语言" =>
                    model languageFacet : ObjectId := ⟨"cn.constitution.art4.language"⟩ =>
                      { explanation := "语言是「语言文字」整体的一个对象，不由字形或方言名称判定归属。", value := .term languageFacet }
                | NOUN "文字" =>
                    model writingFacet : ObjectId := ⟨"cn.constitution.art4.writing"⟩ =>
                      { explanation := "文字是同一自由的另一对象，不以同时存在对应口语为行使条件。", value := .term writingFacet }
                , { description := "「语言文字」是使用和发展的共同对象；这里不判断属于哪一个群体。"
                    formalization := fun node =>
                      model root_field languageScript : ObjectId :=
                        ⟨"cn.constitution.art4.languageScript"⟩ => node }
            | PART "的" =>
                model languageContent : (PropertyAttribution ObjectId (List ObjectId)) :=
                  ⟨culturalFreedoms.languageFreedom, culturalFreedoms.languageActions⟩ =>
                  { explanation := "明确自由的内容，不能把两个行为当作义务。", value := .term languageContent }
          | NOUN "自由" =>
              model root_field languageFreedom : ObjectId := ⟨"cn.constitution.art4.languageScriptFreedom"⟩ =>
                { explanation := "自由的内容是使用与发展自己的语言文字，不因此推出个案执行程序。",
                  value := .term languageFreedom }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜都有保持或者改革自己的风俗习惯的自由
      | VERB .conj
        | ADV "都" =>
            model customsEach : CnLaw.LegalModel.ScopeQuantifier := .universal =>
              { explanation := "逐一覆盖本句的各民族；本标记限定保持或者改革本民族风俗习惯的自由。"
                value := .term customsEach }
        | VERB "有" =>
            model customsModality : NKind := .right =>
              { explanation := "宣示保持或者改革风俗习惯的自由，不是强制行使。"
                value := .term customsModality }
        -- AI 层级原文：名词短语｜保持或者改革自己的风俗习惯的自由
        | NOUN
          -- AI 层级原文：动词短语·修饰｜保持或者改革自己的风俗习惯的
          | VERB .adjunction
            -- AI 层级原文：动词短语｜保持或者改革
            | VERB collect_selected customsActions
              | VERB "保持" =>
                  model root_field retainCustoms : ObjectId := ⟨"cn.constitution.art4.retainCustoms"⟩ =>
                    { explanation := "保持风俗习惯是自由的一种行使方式，不是一项必须保持的义务。",
                      value := .term retainCustoms }
              | CCONJ "或者" =>
                  model customsCoordination : Clause.Linking := .disjunction =>
                    { explanation := "可选择保持或改革，不排除两种方式并用。", value := .term customsCoordination }
              | VERB "改革" .conj =>
                  model root_field reformCustoms : ObjectId := ⟨"cn.constitution.art4.reformCustoms"⟩ =>
                    { explanation := "改革同样受本款保障，不据「或者」推定互斥或须选定单一方式。",
                      value := .term reformCustoms }
            -- AI 层级原文：名词短语｜自己的风俗习惯
            | NOUN
              -- AI 层级原文：名词短语·修饰｜自己的
              | NOUN .adjunction
                | PRON "自己" =>
                    model root_field customsOwner : ObjectId := culturalFreedoms.holders =>
                      { explanation := "指逐一的本民族；与前一分句的回指一致。",
                        value := .term customsOwner }
                | PART "的" =>
                    model customsPossession : (PropertyAttribution ObjectId ObjectId) :=
                      ⟨culturalFreedoms.customsOwner, culturalFreedoms.customaryPractice⟩ =>
                      { explanation := "所属民族随当前自由主体确定。", value := .term customsPossession }
              -- AI 层级原文：名词短语｜风俗习惯
              | NOUN
                | NOUN "风俗" =>
                    model customFacet : ObjectId := ⟨"cn.constitution.art4.custom"⟩ =>
                      { explanation := "风俗是共同对象中的一类，保留或改革均不强制。", value := .term customFacet }
                | NOUN "习惯" =>
                    model practiceFacet : ObjectId := ⟨"cn.constitution.art4.practice"⟩ =>
                      { explanation := "习惯也是共同对象的一类，不从其存在推定法律效力。", value := .term practiceFacet }
                , { description := "「风俗习惯」是保持与改革的共同对象；这里不判定某一习惯的具体内容。"
                    formalization := fun node =>
                      model root_field customaryPractice : ObjectId :=
                        ⟨"cn.constitution.art4.customaryPractice"⟩ => node }
            | PART "的" =>
                model customsContent : (PropertyAttribution ObjectId (List ObjectId)) :=
                  ⟨culturalFreedoms.customsFreedom, culturalFreedoms.customsActions⟩ =>
                  { explanation := "明确自由的内容，不能把两个行为当作义务。", value := .term customsContent }
          | NOUN "自由" =>
              model root_field customsFreedom : ObjectId := ⟨"cn.constitution.art4.customsFreedom"⟩ =>
                { explanation := "第二项自由以保持或改革风俗习惯为内容，与语言文字自由分别建模。",
                  value := .term customsFreedom }
      , { description := "两次「都」分别约束自己的自由；两个「自己」均回指当前核实的同一民族。"
          formalization := fun node =>
            model freedomsFor :
              ((ObjectId → ObjectId → FactStatus) → ObjectId →
                Option (List (ObjectRelation Bool (ObjectId ⊕ (ObjectId × ObjectId))
                  (ObjectId × List ObjectId)))) :=
              (fun membership holder =>
                match membership holder culturalFreedoms.holders with
                | .undetermined => none
                | .negated => some []
                | .established =>
                  let grant := fun target property actions =>
                    (⟨fun isHolder => if isHolder then .inl holder else .inr (holder, target),
                      (property, actions)⟩ :
                      ObjectRelation Bool (ObjectId ⊕ (ObjectId × ObjectId))
                        (ObjectId × List ObjectId))
                  some (
                    (if culturalFreedoms.holderScope == .universal &&
                         culturalFreedoms.languageCoordination == .unorderedAddition &&
                         culturalFreedoms.languageEach == .universal &&
                         culturalFreedoms.languageModality == .right &&
                         culturalFreedoms.languagePossession.subject == culturalFreedoms.holders then
                      [grant culturalFreedoms.languagePossession.property culturalFreedoms.languageContent.subject
                        culturalFreedoms.languageContent.property]
                     else []) ++
                    (if culturalFreedoms.holderScope == .universal &&
                         culturalFreedoms.customsCoordination == .disjunction &&
                         culturalFreedoms.customsEach == .universal &&
                         culturalFreedoms.customsModality == .right &&
                         culturalFreedoms.customsPossession.subject == culturalFreedoms.holders then
                      [grant culturalFreedoms.customsPossession.property culturalFreedoms.customsContent.subject
                        culturalFreedoms.customsContent.property]
                     else []))) =>
            model freedomForConstituent :
              ((ObjectId → ObjectId → FactStatus) → ObjectId → ObjectId → Option (List ObjectId)) :=
              (fun membership holder constituent =>
                let language := constituent == culturalFreedoms.languageFacet ||
                  constituent == culturalFreedoms.writingFacet
                let custom := constituent == culturalFreedoms.customFacet ||
                  constituent == culturalFreedoms.practiceFacet
                if !language && !custom then none else
                  (culturalFreedoms.freedomsFor membership holder).map fun rights =>
                    (rights.filterMap fun right =>
                      let (property, actions) := right.property
                      if (language && property == culturalFreedoms.languageFreedom) ||
                          (custom && property == culturalFreedoms.customsFreedom)
                      then some actions else none).flatten) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.EthnicRelations

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Syntax.SentenceSource
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization

open CnLaw.Syntax CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.EthnicRelations
open CnLaw.Semantics.Constitution.GeneralPrinciple (divisionOutline)

/-! Edition, scope and semantic boundary regressions for Article 4. -/
namespace CnLaw.ConstitutionArticle4Checks

private def retained : List Edition :=
  [.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018]

-- Independent role and order oracle for the public readers across all six printings.
#guard retained.all fun edition =>
  ((protectionAndRelations.retainedSyntax edition).join).any fun tree =>
    let expected : List (PhraseKind × List Lean.Name) :=
      [(.sentence, [`state]),
       (.predicate, [`protect]),
       (.modifier, [`minorityScope, `minority, `entitlement, `lawful, `lawfulScope]),
       (.coordination, [`rights, `goodsPair, `interests, `maintain, `actionPair, `develop]),
       (.modifier, [`communityScope, `community, `relationScope]),
       (.coordination, [`equal, `unity, `aid] ++ if edition == .amended2018 then [`harmony] else []),
       (.nominal, [`relation])]
    tree.layout.requiredAnchors == expected.flatMap fun (role, keys) =>
      keys.map fun key => ⟨key, role⟩

private def sourceSentence (edition : Edition) (ordinal : Nat) :=
  (editionFamily.reference? edition).bind fun ref =>
    article4.reviewProjection.findSource? ref (.ordinary 4) s!"1[{ordinal + 1}]"

-- A local index exercises compatibility lookup; independent printings are checked externally.
private def articleSentenceIndex : CnLaw.LawSource.PrintedSentenceIndex :=
  ⟨"cn_01_001", [(.ordinary 4, retained.filterMap fun e =>
    (sourceSentence e 1).map fun source =>
      (source.quotation, [([source.provision.edition], source.provision.paragraph)]))]⟩

private def fromArchive (archive : CnLaw.LawSource.PrintedSentenceIndex) :=
  RetainedSource.fromPrintedTree editionFamily archive (.ordinary 4)
    protectionAndRelations.retainedSyntax "" "" protectionAndRelations.retainedSource.evaluate

#guard retained.all fun e =>
  ((fromArchive articleSentenceIndex).readingAt e).map (·.source) == sourceSentence e 1
#guard ((fromArchive { articleSentenceIndex with rows := [] }).readingAt .amended2018).isNone
#guard ((fromArchive { articleSentenceIndex with rows := articleSentenceIndex.rows ++
  articleSentenceIndex.rows }).readingAt .amended2018).isNone
#guard (sourceSentence .amended2018 1).any fun current =>
  let misplaced := { articleSentenceIndex with
    rows := [(.ordinary 4, [(current.quotation, [(["2004-03-14"], "1")])])] }
  [Edition.amended2004, .amended2018].all fun e => ((fromArchive misplaced).readingAt e).isNone

#guard (sourceSentence .amended2018 3).isNone
#guard (sourceSentence .amended1980 1).isNone

#guard ethnicEquality.principle == .purpose
#guard protectionAndRelations.responsibility == .duty
#guard minorityDevelopment.responsibility == .duty

private def relationQualities (e : Edition) :=
  (protectionAndRelations.modelAt e).map fun model => model.expected.2.2.2.2.2

#guard retained.all fun era =>
  relationQualities era == some ([protectionAndRelations.equal, protectionAndRelations.unity,
    protectionAndRelations.aid] ++
    (if era == .amended2018 then [protectionAndRelations.harmony] else []))

#guard retained.all fun e => (protectionAndRelations.modelAt e).any fun model =>
  let (state, (act, groups, scope, goods), (actions, communities, relations, _)) := model.expected
  state == GeneralPrinciple.stateNature.subject && state == ethnicEquality.state && act == protectionAndRelations.protect &&
  groups == protectionAndRelations.minority && scope == protectionAndRelations.lawful &&
  goods == [protectionAndRelations.rights, protectionAndRelations.interests] &&
  actions == [protectionAndRelations.maintain, protectionAndRelations.develop] &&
  communities == ethnicEquality.community && relations == protectionAndRelations.relation

-- The reader must resolve even when this edition has no harmony slot.
#guard retained.all fun edition =>
  match (protectionAndRelations.retainedSyntax edition).join.bind protectionAndRelations.harmonyAtNode with
  | some (some quality) => edition == .amended2018 && quality == protectionAndRelations.harmony
  | some none => edition != .amended2018
  | none => false

-- Keep the original word and anchor. Changing only its actual parent
-- must invalidate even the standalone reader, before sentence evaluation.
private abbrev ProtectionTree := ClauseTree CnLaw.LegalModel.ReviewTypeBinding

private def reattachLawful (tree : ProtectionTree) : ProtectionTree :=
  tree.fold fun label (children : List ProtectionTree) =>
    match label with
    | .phrase cat .adjunction =>
      if children.any (fun n => n.value.cat.anchor.any (·.slot == `lawful)) then
        RoseTree.node (.phrase cat .projection) children
      else RoseTree.node label children
    | _ => RoseTree.node label children

#guard retained.all fun e =>
  ((protectionAndRelations.retainedSyntax e).join).any fun tree =>
    let moved := reattachLawful tree
    let doubled : ProtectionTree := RoseTree.node tree.value (tree.children ++ tree.children)
    (protectionAndRelations.lawfulAtNode tree).join == some protectionAndRelations.lawful &&
    (moved.components.map (·.text)) == (tree.components.map (·.text)) &&
    (protectionAndRelations.lawfulAtNode moved).isNone &&
    (protectionAndRelations.lawfulAtNode doubled).isNone

-- A versioned collection may omit a word only in its own edition.
#guard [(.amended2004, .amended2018), (.amended2018, .amended2004)].all
  fun (requested, supplied) =>
    ((protectionAndRelations.retainedSyntax (supplied : Edition)).join).any fun tree =>
      (protectionAndRelations.retainedSource.evaluate (requested : Edition) tree).isNone

-- The corpus excerpt must be exactly the one selected by the retained tree.
#guard (ArticleSentence.atRetainedTreeWith? `wrong editionFamily
  protectionAndRelations.retainedSyntax
  (fun edition => (protectionAndRelations.readingAt edition).map fun r =>
    { r with source := (sourceSentence edition 0).getD r.source })
  protectionAndRelations.retainedSource.evaluate .amended2018).isNone

private def prohibitions := ethnicConductBans.model.expected

#guard prohibitions.targetedRule.activeStatus
  (.established, .established, .established, .negated) == .established
#guard prohibitions.targetedRule.activeStatus
  (.established, .established, .negated, .established) == .established
#guard prohibitions.targetedRule.activeStatus
  (.established, .undetermined, .established, .negated) == .undetermined
#guard prohibitions.targetedRule.activeStatus
  (.negated, .established, .established, .established) == .negated
#guard prohibitions.divisionRule.activeStatus
  (.established, .established, .negated) == .established
#guard prohibitions.divisionRule.activeStatus
  (.established, .negated, .established) == .established
#guard prohibitions.divisionRule.activeStatus
  (.established, .undetermined, .negated) == .undetermined
#guard prohibitions.divisionRule.activeStatus
  (.established, .negated, .negated) == .negated
#guard match prohibitions.divisionRule.conclusion (.established, .negated, .established) with
  | .ok .prohibition => true
  | _ => false

#guard minorityDevelopment.model.expected.state == ethnicEquality.state
#guard minorityDevelopment.model.expected.groups == protectionAndRelations.minority
#guard minorityDevelopment.model.expected.assistanceScope ==
  (.universal, protectionAndRelations.minority, .universal, protectionAndRelations.minority)
#guard minorityDevelopment.model.expected.basis ==
  (minorityDevelopment.assist, protectionAndRelations.minority,
    [minorityDevelopment.features, minorityDevelopment.needs])
#guard minorityDevelopment.model.expected.economic != minorityDevelopment.model.expected.cultural

private def rows := article4.reviewProjection.sentences
#guard rows.length == 42
#guard retained.all fun edition =>
  let actual := rows.filter fun row =>
    (editionFamily.reference? edition).any fun e => row.source.provision.edition == e.key
  actual.map (·.source.provision.paragraph) == ["1", "1", "1", "2", "3", "3", "4"] &&
  actual.all (fun row => String.join row.tree.tokens == row.source.quotation)

-- Check direct siblings and dependency edges together. Matching a span alone
-- would accept a lost conjunct or a modifier attached to just the last item.
private def groupAt (t : Tree) (path : ChildPath) (parts : List String)
    (conjuncts : List Nat := []) (modifiers : List Nat := []) : Bool :=
  (t.atPath? path).any fun group =>
    group.children.map (String.join ∘ Tree.tokens) == parts &&
    group.children.zipIdx.all fun (child, i) =>
      (parts[i]? != some "、" || child.children.isEmpty) &&
      ((child.value.cat.dependency == some .conj) == conjuncts.contains i) &&
      ((match child.value with | .phrase _ .adjunction => true | _ => false) == modifiers.contains i)

private def layered (row : SentenceProjection) : Bool :=
  let t := row.tree
  match row.legacyDeclarationKey with
  | `ethnicEquality =>
    groupAt t [0] ["中华人民共和国", "各民族"] &&
    groupAt t [0,1] ["各", "民族"] && groupAt t [1] ["一律", "平等"]
  | `protectionAndRelations =>
    let current := row.source.provision.edition == "2018-03-11"
    let qualities := if current then "平等团结互助和谐" else "平等、团结、互助"
    groupAt t [1] ["保障各少数民族的合法的权利和利益", "，", "维护和发展各民族的" ++ qualities ++ "关系"] [2] &&
    groupAt t [1,0,1] ["各少数民族的", "合法的", "权利和利益"] [] [0,1] &&
    groupAt t [1,0,1,2] ["权利", "和", "利益"] [2] &&
    groupAt t [1,2,0] ["维护", "和", "发展"] [2] &&
    groupAt t [1,2,1] ["各民族的", qualities, "关系"] [] [0,1] &&
    if current then groupAt t [1,2,1,1] ["平等", "团结", "互助", "和谐"] [1,2,3]
    else groupAt t [1,2,1,1] ["平等", "、", "团结", "、", "互助"] [2,4]
  | `ethnicConductBans =>
    groupAt t [] ["禁止对任何民族的歧视和压迫", "，", "禁止破坏民族团结和制造民族分裂的行为", "。"] [2] &&
    groupAt t [0,1] ["对任何民族的", "歧视和压迫"] [] [0] &&
    groupAt t [0,1,1] ["歧视", "和", "压迫"] [2] &&
    groupAt t [2,1] ["破坏民族团结和制造民族分裂的", "行为"] [] [0] &&
    groupAt t [2,1,0,0] ["破坏民族团结", "和", "制造民族分裂"] [2]
  | `minorityDevelopment =>
    groupAt t [] ["国家", "根据各少数民族的特点和需要", "，", "帮助各少数民族地区加速经济和文化的发展", "。"] [] [1] &&
    groupAt t [1,1] ["各少数民族的", "特点和需要"] [] [0] &&
    groupAt t [1,1,1] ["特点", "和", "需要"] [2] &&
    groupAt t [3,2,1,0,0] ["经济", "和", "文化"] [2]
  | `regionalAutonomy =>
    groupAt t [0] ["各少数民族聚居的", "地方"] [] [0] &&
    groupAt t [1] ["实行区域自治", "，", "设立自治机关", "，", "行使自治权"] [2,4]
  | `autonomousAreasInState =>
    groupAt t [0] ["各", "民族自治地方"] &&
    groupAt t [1] ["都", "是", "中华人民共和国不可分离的部分"] &&
    groupAt t [1,2] ["中华人民共和国", "不可分离的", "部分"] [] [1] &&
    groupAt t [1,2,1,0] ["不", "可分离"] && groupAt t [1,2,1,0,1] ["可", "分离"]
  | `culturalFreedoms =>
    groupAt t [1] ["都有使用和发展自己的语言文字的自由", "，", "都有保持或者改革自己的风俗习惯的自由"] [2] &&
    groupAt t [1,0,2,0,0] ["使用", "和", "发展"] [2] &&
    groupAt t [1,2,2,0,0] ["保持", "或者", "改革"] [2] &&
    groupAt t [1,0,2,0,1] ["自己的", "语言文字"] [] [0] &&
    groupAt t [1,2,2,0,1] ["自己的", "风俗习惯"] [] [0] &&
    groupAt t [1,0,2,0,1,1] ["语言", "文字"] &&
    groupAt t [1,2,2,0,1,1] ["风俗", "习惯"]
  | _ => false

#eval show IO Unit from do
  let bad := (rows.filter fun row => !(layered row)).map fun row =>
    (row.source.provision.edition, row.legacyDeclarationKey)
  unless bad.isEmpty do throw (IO.userError s!"Article 4 syntax failed {repr bad}")

private def childrenHave (row : SentenceProjection) (whole : String) (parts : List String) : Bool :=
  row.tree.subtrees.any fun node => String.join ((PhraseStructure.Tree.terminals node).map (·.2)) == whole &&
    parts.all (fun part => node.children.any fun child => String.join ((PhraseStructure.Tree.terminals child).map (·.2)) == part)

#guard (rows.filter (fun row => row.source.provision.paragraph == "2")).all fun row =>
  childrenHave row row.source.quotation ["根据各少数民族的特点和需要", "帮助各少数民族地区加速经济和文化的发展"] &&
  childrenHave row "加速经济和文化的发展" ["加速", "经济和文化的发展"] &&
  childrenHave row "经济和文化的发展" ["经济和文化的", "发展"]

#guard (rows.filter (fun row => row.source.provision.paragraph == "4")).all fun row =>
  childrenHave row "都有使用和发展自己的语言文字的自由" ["都", "有", "使用和发展自己的语言文字的自由"] &&
  childrenHave row "都有保持或者改革自己的风俗习惯的自由" ["都", "有", "保持或者改革自己的风俗习惯的自由"] &&
  childrenHave row "自己的语言文字" ["自己的", "语言文字"] &&
  childrenHave row "自己的风俗习惯" ["自己的", "风俗习惯"]

open CnLaw.Semantics.Constitution.LocalOrgans (Unit autonomousOrganRole localCongressType localGovernmentType)
open CnLaw.Organization CnLaw.Objects
private def autonomy := regionalAutonomy.model.expected
private def constituentState := autonomousAreasInState.model.expected

private theorem equalStandingRequiresMembership
    (membership : ObjectId → ObjectId → FactStatus) (group : ObjectId) :
    ethnicEquality.equalStandingFor membership group =
      match membership group ethnicEquality.community with
      | .established => some ⟨group, ethnicEquality.relation⟩
      | .negated | .undetermined => none := by
  unfold ethnicEquality.equalStandingFor
  cases membership group ethnicEquality.community <;> rfl

#guard (ethnicEquality.equalStandingFor
  (fun _ category => if category == ethnicEquality.community then .established else .undetermined)
  ⟨"test.groupA"⟩).any (fun relation =>
    relation.subject == ⟨"test.groupA"⟩ && relation.property == ethnicEquality.relation)
#guard (ethnicEquality.equalStandingFor (fun _ _ => .undetermined) ⟨"test.groupA"⟩).isNone
#guard (autonomousAreasInState.partOfState).any (fun relation =>
  relation.participants true == .inl constituentState.classifiedAreas &&
  relation.participants false == .inr constituentState.state &&
  relation.property == (constituentState.relation, autonomousAreasInState.separation, false))
#guard constituentState.state == ethnicEquality.state
#guard constituentState.classifiedAreas ==
  [divisionOutline.kindAutonomousRegion, divisionOutline.kindAutonomousPrefecture, divisionOutline.kindAutonomousCounty]
#guard !(constituentState.classifiedAreas.contains divisionOutline.kindEthnicTownship)
#guard autonomy.organRole == autonomousOrganRole.expected
#guard autonomy.establish != autonomy.autonomyPower
#guard retained.all fun edition =>
  (editionFamily.reference? edition).any fun ref =>
    let selected := regionalAutonomyHistory.rules.filter fun m => m.provision.edition == ref.key
    selected.length == 1 && selected.all fun model =>
      let m := model.expected
      m.settlement.participants true == protectionAndRelations.minority &&
      m.settlement.participants false == m.place && m.settlement.property == m.concentration &&
      m.exerciseByRole.any fun role =>
        role.participants true == .inl autonomousOrganRole.expected &&
        role.participants false == .inr m.autonomyPower && role.property == m.exercise &&
        m.exercise != m.establish && m.autonomy != m.autonomyPower

-- The systematic reading of the omitted subject has a pinned Article 112
-- classifier only for 2018. Earlier versions still have the Article 4 text.
#guard retained.dropLast.all fun e =>
  (regionalAutonomy.candidateTypes e divisionOutline.kindAutonomousCounty).isNone
#guard constituentState.classifiedAreas.all fun area =>
  regionalAutonomy.candidateTypes .amended2018 area == some [localCongressType, localGovernmentType]
#guard regionalAutonomy.candidateTypes .amended2018 divisionOutline.kindEthnicTownship == some []

private def institution : TemporalOrganization := ⟨⟨"fixture.institution"⟩⟩
open ethnicConductBans in
example (force : FactStatus) (facts : ObjectId → FactStatus) :
    targetedStatus force facts = targetedRule.activeStatus
      (force, facts protectedCommunity, facts discrimination, facts oppression) := by rfl

open ethnicConductBans in
example (force : FactStatus) (facts : ObjectId → ObjectId → FactStatus) :
    divisionStatus force facts = divisionRule.activeStatus
      (force, facts undermining unityTarget, facts causing divisionTarget) := by
  have identity (v : FactStatus) : FactStatus.established.and v = v := by cases v <;> rfl
  change divisionRule.activeStatus (force, FactStatus.established.and (facts undermining unityTarget),
    FactStatus.established.and (facts causing divisionTarget)) = _
  rw [identity, identity]

open CnLaw.Semantics.Constitution.LocalOrgans (autonomousOrganTypesBinding) in
open CnLaw.Semantics.Constitution.StateInstitution in
private def classificationOfLegacyArea : LocalOrgans.Unit → ObjectId
  | .autonomousRegion => divisionOutline.kindAutonomousRegion
  | .autonomousPrefecture => divisionOutline.kindAutonomousPrefecture
  | .autonomousCounty => divisionOutline.kindAutonomousCounty
  | _ => ⟨"fixture.other-area-category"⟩

open CnLaw.Semantics.Constitution.LocalOrgans (autonomousOrganTypesBinding) in
open CnLaw.Semantics.Constitution.StateInstitution in
example (area : LocalOrgans.Unit) (category : OrgType) (institution : TemporalOrganization) (event : ObjectId) :
    regionalAutonomy.exerciseRequest .amended2018 (classificationOfLegacyArea area) category institution event =
      if (autonomousOrganTypesBinding.expected area).contains category then
        (autonomousComposition.retainedSource.readingAt .amended2018).map (fun reading =>
          .requires (reading, classificationOfLegacyArea area, category, event,
          ⟨fun actor => if actor then .inl institution else .inr regionalAutonomy.autonomyPower,
            regionalAutonomy.exercise⟩))
      else some .excluded := by cases area <;> rfl

private def request := regionalAutonomy.exerciseRequest .amended2018 divisionOutline.kindAutonomousCounty
private def event : ObjectId := ⟨"fixture.event"⟩
#guard (request localGovernmentType institution event).any fun result =>
  match result with
  | .requires (reading, area, kind, occurrence, link) =>
    reading.source.provision.article == 112 && area == divisionOutline.kindAutonomousCounty &&
    kind == localGovernmentType && occurrence == event &&
    link.participants true == .inl institution && link.participants false == .inr autonomy.autonomyPower &&
    link.property == autonomy.exercise
  | _ => false
#guard (request autonomousOrganRole.expected institution event).any fun result =>
  match result with | .excluded => true | _ => false
#guard institution.categoryStatusAt ([] : List (OrganizationCategoryRecord Nat))
  (fun _ _ => true) localGovernmentType 1 == .undetermined
example (org : TemporalOrganization) (e : ObjectId) :
    ∀ result ∈ request localGovernmentType org e,
      ¬ result.afterEvidence (fun _ => False) := by
  intro result h
  change some (.requires _) = some result at h
  cases h
  exact id
-- The territorial argument is a locus, not the organizational authority.
#guard regionalAutonomy.autonomyAtPlace.map (fun rel =>
  (rel.participants true, rel.participants false, rel.property)) ==
  [(.inl autonomy.place, .inr (.inl autonomy.autonomy), autonomy.implement),
   (.inl autonomy.place, .inr (.inr autonomy.organRole), autonomy.establish),
   (.inl autonomy.place, .inr (.inl autonomy.autonomyPower), autonomy.exercise)]

#guard minorityDevelopment.assistance.participants true == .inl minorityDevelopment.state
#guard minorityDevelopment.assistance.participants false == .inr minorityDevelopment.beneficiaries
#guard minorityDevelopment.assistance.property ==
  (minorityDevelopment.assist, protectionAndRelations.minority,
    [minorityDevelopment.features, minorityDevelopment.needs])
#guard minorityDevelopment.developmentPurpose.map (fun rel =>
  (rel.participants true, rel.participants false, rel.property)) ==
  [(.inl minorityDevelopment.beneficiaries, .inr minorityDevelopment.economic,
    (minorityDevelopment.speedUp, minorityDevelopment.development)),
   (.inl minorityDevelopment.beneficiaries, .inr minorityDevelopment.cultural,
    (minorityDevelopment.speedUp, minorityDevelopment.development))]


#guard ethnicConductBans.targetedStatus .established (fun key =>
  if key == ethnicConductBans.protectedCommunity || key == ethnicConductBans.discrimination
  then .established else .negated) == .established
#guard ethnicConductBans.targetedStatus .established (fun key =>
  if key == ethnicConductBans.protectedCommunity then .established
  else if key == ethnicConductBans.discrimination then .undetermined else .negated) == .undetermined
#guard ethnicConductBans.targetedStatus .established (fun key =>
  if key == ethnicConductBans.protectedCommunity || key == ethnicConductBans.causing
  then .established else .negated) == .negated
#guard ethnicConductBans.divisionStatus .established (fun key object =>
  if key == ethnicConductBans.causing && object == ethnicConductBans.divisionTarget
  then .established else .negated) == .established
#guard ethnicConductBans.divisionStatus .established (fun key object =>
  if key == ethnicConductBans.causing && object == ethnicConductBans.unityTarget
  then .established else .negated) == .negated
#guard ethnicConductBans.divisionStatus .established (fun key _ =>
  if key == ethnicConductBans.discrimination then .established else .negated) == .negated

private def freedoms := culturalFreedoms.model.expected
#guard freedoms.languageOwner == freedoms.holders && freedoms.customsOwner == freedoms.holders
#guard freedoms.languageFreedom != freedoms.customsFreedom
#guard freedoms.useLanguage != freedoms.developLanguage
#guard freedoms.retainCustoms != freedoms.reformCustoms

private def terms (entries : List CnLaw.Syntax.Terminology.Entry) :=
  (entries.filter (·.declaresTerm)).map (·.spelling)

#guard (terms ethnicEquality.termEntries).contains "民族"
#guard (terms (protectionAndRelations.termOccurrencesAt .enacted1982)).contains "少数民族"
-- The first occurrence qualifies the grounds, the second qualifies the areas.
#guard retained.all fun era =>
  (editionFamily.reference? era).any fun ref =>
    (minorityDevelopment.termEntries.filter fun e =>
      !e.declaresTerm && e.term == protectionAndRelations.minorityTerm &&
      e.spelling == "少数民族" && (e.fixedSources.getD []).any fun src =>
        src.provision.edition == ref.key && src.provision.paragraph == "2").map (·.firstToken) == [3, 11]

#guard (terms ethnicConductBans.termEntries).contains "民族团结"
#guard (terms ethnicConductBans.termEntries).contains "民族分裂"
#guard !(terms ethnicConductBans.termEntries).contains "分裂"
#guard ["区域自治", "自治机关", "自治权"].all (terms regionalAutonomy.termEntries).contains
#guard !(terms regionalAutonomy.termEntries).contains "自治"
#guard (terms autonomousAreasInState.termEntries).contains "民族自治地方"

-- Same subject category, but separate holders and their own objects.
private def freedomEndpoints (holder : CnLaw.Objects.ObjectId) :=
  (culturalFreedoms.freedomsFor
      (fun h category => if h == holder && category == freedoms.holders then .established else .undetermined) holder).map (·.map fun r =>
    (r.participants true, r.participants false, r.property))

#guard freedomEndpoints ⟨"test.groupA"⟩ == some [
  (.inl ⟨"test.groupA"⟩, .inr (⟨"test.groupA"⟩, culturalFreedoms.languageScript),
    (freedoms.languageFreedom, [freedoms.useLanguage, freedoms.developLanguage])),
  (.inl ⟨"test.groupA"⟩, .inr (⟨"test.groupA"⟩, culturalFreedoms.customaryPractice),
    (freedoms.customsFreedom, [freedoms.retainCustoms, freedoms.reformCustoms]))]
#guard (freedomEndpoints ⟨"test.groupB"⟩).any (·.all fun (_, target, _) =>
  target.getRight?.any (·.1 == ⟨"test.groupB"⟩))
#guard (culturalFreedoms.freedomsFor (fun _ _ => .undetermined) ⟨"test.groupA"⟩).isNone
#guard (culturalFreedoms.freedomsFor (fun _ _ => .negated) ⟨"test.groupA"⟩).any List.isEmpty

-- Resolve membership for the holder, never for a facet of the protected object.
open culturalFreedoms in
example (membership : ObjectId → ObjectId → FactStatus) (holder : ObjectId) :
    [languageFacet, writingFacet, customFacet, practiceFacet].map
      (freedomForConstituent membership holder) =
    match membership holder holders with
    | .established =>
      let language := some [freedoms.useLanguage, freedoms.developLanguage]
      let customs := some [freedoms.retainCustoms, freedoms.reformCustoms]
      [language, language, customs, customs]
    | .negated => List.replicate 4 (some [])
    | .undetermined => List.replicate 4 none := by
  simp only [List.map_cons, List.map_nil, freedomForConstituent, freedomsFor]
  cases membership holder holders <;> rfl

#guard culturalFreedoms.freedomForConstituent (fun _ _ => .established)
  ⟨"test.groupC"⟩ ⟨"foreign-facet"⟩ == none

end CnLaw.ConstitutionArticle4Checks
CNLAW-END-TESTS -/
