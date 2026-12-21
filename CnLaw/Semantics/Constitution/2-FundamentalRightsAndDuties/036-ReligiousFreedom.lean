import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«028-PublicOrder»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«034-ElectoralRights»

/-!
# 宪法第二章：宗教信仰自由

第三十六条自 1982 年以来正文未改。四款规定公民的宗教信仰自由、
不受强制和歧视、正常宗教活动的保护及其界限，以及不受外国势力支配。
「正常」「利用宗教」「支配」等是待证条件；本条不据此认定具体行为或制裁。
-/
namespace CnLaw.Semantics.Constitution.ReligiousFreedom

open CnLaw.Semantics.Constitution.PublicOrder

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature prohibitUndermine)
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.PrivateProperty (protectListedOwnership)
open CnLaw.Semantics.Constitution.ElectoralRights

formalized_article article36
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜中华人民共和国公民有宗教信仰自由。
  | S religiousFreedom source 36 "1"
    -- AI 层级原文：名词短语｜中华人民共和国公民
    | NOUN
      | PROPN "中华人民共和国" =>
          use_term stateNature.prcTerm =>
            model_word country : ObjectId := stateNature.subject.id =>
              { explanation := "本国公民，不要求证明已经信仰宗教。", value := .term country }
      | NOUN "公民" =>
          use_term protectListedOwnership.citizenTerm =>
            model_word citizen : ObjectId := protectListedOwnership.citizen =>
              { explanation := "自由适用于公民，不以有信仰作为前提。", value := .term citizen }
    -- AI 层级原文：动词短语｜有宗教信仰自由
    | VERB
      | VERB "有" =>
          model_word entitled : NKind := .right =>
            { explanation := "公民具有信仰自由，不以有信仰为条件。", value := .term entitled }
      -- AI 层级原文：名词短语｜宗教信仰自由
      | NOUN
        -- AI 层级原文：名词短语·修饰｜宗教信仰
        | NOUN .adjunction
          | NOUN "宗教" =>
              model_word root_field religion : ObjectId := votingAndCandidacy.religion =>
                { explanation := "复用上一条的宗教限定，作为信仰自由的范围。", value := .term religion }
          | NOUN "信仰" =>
              model_word belief : ObjectId := votingAndCandidacy.religiousBelief =>
                { explanation := "信仰是受保障的自由范围，不是公民资格。", value := .term belief }
          , { formalization := fun node => use_term votingAndCandidacy.religiousBeliefTerm => node }
        | NOUN "自由" =>
            model_word beliefRule :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus) (List ObjectId) FactStatus) :=
              { applies := fun (inScope, citizen) => inScope.and citizen
                blocked := fun _ => .negated
                effect := [⟨"cn.constitution.art36.freedomToBelieve"⟩,
                  ⟨"cn.constitution.art36.freedomNotToBelieve"⟩] } =>
              { explanation := "宗教信仰自由是公民权利；结合第二款，包含信仰宗教与不信仰宗教两向自由，具体活动仍受第三款等界限。",
                value := .term beliefRule }
      , { description := "中心语「自由」由「宗教信仰」限定；不把宗教信仰拆成两个并列自由，也不从自由本身推出任何具体活动必然受保护。",
          formalization := fun node =>
            model_phrase root_field entitlement :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus) (List ObjectId) FactStatus) :=
              religiousFreedom.beliefRule =>
            model_phrase root_field freedomFor :
              (ObjectId → FactStatus → (ObjectId → FactStatus) → FactStatus) :=
              (fun subject inScope evidence =>
                let rule := religiousFreedom.beliefRule
                if subject == religiousFreedom.belief
                then rule.activeStatus (inScope, evidence religiousFreedom.citizen) else .negated) =>
            model_phrase freedomStatus :
              (FactStatus → ObjectId → ObjectId → (ObjectId → ObjectId → FactStatus) → NKind × FactStatus) :=
              (fun scope individual field identity =>
                (religiousFreedom.entitled,
                 if field == religiousFreedom.religion then freedomFor religiousFreedom.belief scope (identity individual)
                 else .negated)) =>
            model_phrase freedomOfCitizen :
              (FactStatus → ObjectId → ObjectId → (ObjectId → ObjectId → ObjectId → FactStatus) → NKind × FactStatus) :=
              (fun scope person field identity =>
                freedomStatus scope person field (fun who => identity who religiousFreedom.country)) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜任何国家机关、社会团体和个人不得强制公民信仰宗教或者不信仰宗教，不得歧视信仰宗教的公民和不信仰宗教的公民。
  | S coercionAndDiscrimination source 36 "2"
    -- AI 层级原文：名词短语｜任何国家机关、社会团体和个人
    | NOUN
      | DET "任何" =>
          model_word root_field quantified : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "逐一覆盖国家机关、社会团体和个人三类主体，不要求同一主体同时属于所有类别。",
              value := .term quantified }
      -- AI 层级原文：名词短语｜国家机关
      | NOUN
        | NOUN "国家" =>
            model_word organCountry : ObjectId := complianceDuty.organState =>
              { explanation := "区分国家机关和国家本身。", value := .term organCountry }
        | NOUN "机关" =>
            model_word stateOrgan : ObjectId := complianceDuty.stateOrgans =>
              { explanation := "名单中的国家机关类别，不是国家本身。", value := .term stateOrgan }
        , { formalization := fun node => use_term complianceDuty.stateAuthorityTerm => node }
      | PUNCT "、" []
      -- AI 层级原文：名词短语｜社会团体
      | NOUN .conj
        | NOUN "社会" =>
            model_word associationScope : ObjectId := ⟨"cn.constitution.art36.socialOrganizationScope"⟩ =>
              { explanation := "社会限定团体的种类。", value := .term associationScope }
        | NOUN "团体" =>
            model_word socialGroup : ObjectId := complianceDuty.associations =>
              { explanation := "名单中的社会团体类别。", value := .term socialGroup }
        , { formalization := fun node => use_term complianceDuty.socialAssociationsTerm => node }
      | CCONJ "和",
        { explanation := "任何同时限定三类行为主体。", value := .term coercionAndDiscrimination.quantified }
      | NOUN "个人" .conj =>
          use_term prohibitUndermine.personTerm =>
            model_word individual : ObjectId := ⟨"cn.constitution.art36.individual"⟩ =>
              { explanation := "引用前文的个人类别，不移植第一条的备选管辖解释。", value := .term individual }
    -- AI 层级原文：动词短语｜不得强制公民信仰宗教或者不信仰宗教，不得歧视信仰宗教的公民和不信仰宗教的公民
    | VERB
      -- AI 层级原文：动词短语｜不得强制公民信仰宗教或者不信仰宗教
      | VERB
        | AUX "不得" =>
            model_word banCoercion : NKind := .prohibition =>
              { explanation := "禁止强制两种选择。", value := .term banCoercion }
        | VERB "强制" =>
            model_word coercion : ObjectId := ⟨"cn.constitution.art36.coercion"⟩ =>
              { explanation := "强制与歧视是两项不同的行为。", value := .term coercion }
        -- AI 层级原文：从句｜公民信仰宗教或者不信仰宗教
        | S
          | NOUN "公民" =>
              use_term protectListedOwnership.citizenTerm =>
                model_word coercionCitizen : ObjectId := protectListedOwnership.citizen =>
                  { explanation := "对象为公民；不得用行为证据代替公民身份。", value := .term coercionCitizen }
          -- AI 层级原文：动词短语｜信仰宗教或者不信仰宗教
          | VERB collect_selected choices
            -- AI 层级原文：动词短语｜信仰宗教
            | VERB
              | VERB "信仰" =>
                  model_word believe : ObjectId := ⟨"cn.constitution.art36.beliefChoice"⟩ =>
                    { explanation := "强制公民作出信仰选择。", value := .term believe }
              | NOUN "宗教" =>
                  model_word coercedBelief : ObjectId := ⟨"cn.constitution.art36.coercedBelief"⟩ =>
                    { explanation := "一项禁止分支：强制公民信仰宗教。", value := .term coercedBelief }
            | CCONJ "或者" []
            -- AI 层级原文：动词短语｜不信仰宗教
            | VERB .conj
              | ADV "不",
                { explanation := "否定第二种被强制的选择。", value := .term coercionAndDiscrimination.notBelieve }
              | VERB "信仰" =>
                  model_word notBelieve : ObjectId := ⟨"cn.constitution.art36.nonbeliefChoice"⟩ =>
                    { explanation := "在否定下对应不信仰，不能与前项替换。", value := .term notBelieve }
              | NOUN "宗教" =>
                  model_word coercedNonbelief : ObjectId := ⟨"cn.constitution.art36.coercedNonbelief"⟩ =>
                    { explanation := "一项禁止分支：强制公民不信仰宗教。", value := .term coercedNonbelief }
        , { description := "任何一类主体强制公民信仰宗教或不信仰宗教均落入禁止；两向择一，不要求同时发生。",
            formalization := fun node =>
              model_phrase root_field coercionRule :
                (CnLaw.RulePair.Rule
                  (FactStatus × FactStatus × FactStatus × FactStatus ×
                    FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
                { applies := fun (inScope, stateOrgan, socialGroup, individual, citizen,
                    coercesToBelieve, coercesNotToBelieve) =>
                    inScope.and ((stateOrgan.or (socialGroup.or individual)).and
                      (citizen.and (coercesToBelieve.or coercesNotToBelieve)))
                  blocked := fun _ => .negated
                  effect := coercionAndDiscrimination.banCoercion } =>
              model_phrase root_field coercionFor :
                (FactStatus → (ObjectId → FactStatus) → FactStatus) :=
                (fun inScope e =>
                  coercionAndDiscrimination.coercionRule.activeStatus
                    (inScope, e coercionAndDiscrimination.stateOrgan, e coercionAndDiscrimination.socialGroup,
                      e coercionAndDiscrimination.individual, e coercionAndDiscrimination.coercionCitizen,
                      (e coercionAndDiscrimination.coercion).and (e coercionAndDiscrimination.coercedBelief),
                      (e coercionAndDiscrimination.coercion).and (e coercionAndDiscrimination.coercedNonbelief))) =>
              model_phrase coercionOn :
                (FactStatus → ObjectId → ObjectId → (ObjectId → ObjectId → FactStatus) →
                  (ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) → FactStatus) :=
                (fun scope actor target typed event =>
                  match coercionAndDiscrimination.choices with
                  | [yes, no] =>
                    let forced := event actor target coercionAndDiscrimination.coercion
                    coercionAndDiscrimination.coercionRule.activeStatus
                      (scope, typed actor coercionAndDiscrimination.stateOrgan,
                       typed actor coercionAndDiscrimination.socialGroup, typed actor coercionAndDiscrimination.individual,
                       typed target coercionAndDiscrimination.coercionCitizen,
                       forced yes.1 yes.2, forced no.1 no.2)
                  | _ => .undetermined) => node }
      | PUNCT "，" []
      -- AI 层级原文：动词短语｜不得歧视信仰宗教的公民和不信仰宗教的公民
      | VERB .conj
        | AUX "不得" =>
            model_word banDiscrimination : NKind := .prohibition =>
              { explanation := "禁止歧视两类公民。", value := .term banDiscrimination }
        | VERB "歧视" =>
            model_word discrimination : ObjectId := ⟨"cn.constitution.art36.discrimination"⟩ =>
              { explanation := "歧视与强制是两项不同的行为。", value := .term discrimination }
        -- AI 层级原文：名词短语｜信仰宗教的公民和不信仰宗教的公民
        | NOUN collect_selected targets
          -- AI 层级原文：名词短语｜信仰宗教的公民
          | NOUN
            -- AI 层级原文：动词短语·修饰｜信仰宗教的
            | VERB .adjunction
              | VERB "信仰" =>
                  model_word believer : ObjectId := ⟨"cn.constitution.art36.believerStatus"⟩ =>
                    { explanation := "在第一类歧视对象中限定信仰者。", value := .term believer }
              | NOUN "宗教" =>
                  model_word discriminatedBelief : ObjectId := ⟨"cn.constitution.art36.discriminatedBelief"⟩ =>
                    { explanation := "一项禁止分支：歧视信仰宗教的公民。", value := .term discriminatedBelief }
              | PART "的",
                { explanation := "限定第一类受歧视公民。", value := .term coercionAndDiscrimination.believer }
            | NOUN "公民" =>
                use_term protectListedOwnership.citizenTerm =>
                  model_word religiousCitizen : ObjectId := protectListedOwnership.citizen =>
                    { explanation := "对象为公民；不得用行为证据代替公民身份。", value := .term religiousCitizen }
          | CCONJ "和" []
          -- AI 层级原文：名词短语｜不信仰宗教的公民
          | NOUN .conj
            -- AI 层级原文：动词短语·修饰｜不信仰宗教的
            | VERB .adjunction
              | ADV "不",
                { explanation := "不信仰不是信仰状态缺证。", value := .term coercionAndDiscrimination.nonbeliever }
              | VERB "信仰" =>
                  model_word nonbeliever : ObjectId := ⟨"cn.constitution.art36.nonbelieverStatus"⟩ =>
                    { explanation := "在第二类歧视对象中此词受不否定。", value := .term nonbeliever }
              | NOUN "宗教" =>
                  model_word discriminatedNonbelief : ObjectId := ⟨"cn.constitution.art36.discriminatedNonbelief"⟩ =>
                    { explanation := "一项禁止分支：歧视不信仰宗教的公民。", value := .term discriminatedNonbelief }
              | PART "的",
                { explanation := "限定第二类受歧视公民。", value := .term coercionAndDiscrimination.nonbeliever }
            | NOUN "公民" =>
                use_term protectListedOwnership.citizenTerm =>
                  model_word nonreligiousCitizen : ObjectId := protectListedOwnership.citizen =>
                    { explanation := "对象为公民；不得用行为证据代替公民身份。", value := .term nonreligiousCitizen }
        , { description := "任何一类主体歧视信仰宗教或不信仰宗教的公民均落入禁止；两类对象择一，不要求同时发生。",
            formalization := fun node =>
              model_phrase root_field discriminationRule :
                (CnLaw.RulePair.Rule
                  (FactStatus × FactStatus × FactStatus × FactStatus ×
                    FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
                { applies := fun (inScope, stateOrgan, socialGroup, individual, citizen,
                    discriminatesAgainstBeliever, discriminatesAgainstNonBeliever) =>
                    inScope.and ((stateOrgan.or (socialGroup.or individual)).and
                      (citizen.and (discriminatesAgainstBeliever.or discriminatesAgainstNonBeliever)))
                  blocked := fun _ => .negated
                  effect := coercionAndDiscrimination.banDiscrimination } =>
              model_phrase root_field discriminationFor :
                (FactStatus → (ObjectId → FactStatus) → FactStatus) :=
                (fun inScope e =>
                  coercionAndDiscrimination.discriminationRule.activeStatus
                    (inScope, e coercionAndDiscrimination.stateOrgan, e coercionAndDiscrimination.socialGroup,
                      e coercionAndDiscrimination.individual,
                      (e coercionAndDiscrimination.religiousCitizen).or (e coercionAndDiscrimination.nonreligiousCitizen),
                      (e coercionAndDiscrimination.religiousCitizen).and
                        ((e coercionAndDiscrimination.discrimination).and (e coercionAndDiscrimination.discriminatedBelief)),
                      (e coercionAndDiscrimination.discrimination).and
                        ((e coercionAndDiscrimination.nonreligiousCitizen).and
                          (e coercionAndDiscrimination.discriminatedNonbelief)))) =>
              model_phrase discriminationOn :
                (FactStatus → ObjectId → ObjectId → (ObjectId → ObjectId → FactStatus) →
                  (ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) → FactStatus) :=
                (fun scope actor target typed event =>
                  match coercionAndDiscrimination.targets with
                  | [yes, no] =>
                    let against := event actor target coercionAndDiscrimination.discrimination
                    coercionAndDiscrimination.discriminationRule.activeStatus
                      (scope, typed actor coercionAndDiscrimination.stateOrgan,
                       typed actor coercionAndDiscrimination.socialGroup, typed actor coercionAndDiscrimination.individual,
                       (typed target yes.2.2).or (typed target no.2.2),
                       (typed target yes.2.2).and (against yes.1 yes.2.1),
                       (typed target no.2.2).and (against no.1 no.2.1))
                  | _ => .undetermined) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家保护正常的宗教活动。
  | S protectNormalReligiousActivities source 36 "3"
    | NOUN "国家" =>
        model_word root_field state : ObjectId := stateNature.subject.id =>
          { explanation := "保护义务的主体；本句不指定主管机关。",
            value := .term state }
    -- AI 层级原文：动词短语｜保护正常的宗教活动
    | VERB
      | VERB "保护" =>
          model_word protect : ObjectId := ⟨"cn.constitution.art36.protectNormalActivity"⟩ =>
            { explanation := "国家的保护义务，不能由此判定个案许可或处罚。", value := .term protect }
      -- AI 层级原文：名词短语｜正常的宗教活动
      | NOUN
        -- AI 层级原文：形容词短语·修饰｜正常的
        | ADJ .adjunction
          | ADJ "正常" =>
              model_word normal : ObjectId := ⟨"cn.constitution.art36.normal"⟩ =>
                { explanation := "是否正常需独立核证。", value := .term normal }
          | PART "的",
            { explanation := "正常限定宗教活动。", value := .term protectNormalReligiousActivities.normal }
        -- AI 层级原文：名词短语｜宗教活动
        | NOUN export_term religiousActivityTerm
          | NOUN "宗教" =>
              model_word religiousDomain : ObjectId := religiousFreedom.religion =>
                { explanation := "限制此处活动类型。", value := .term religiousDomain }
          | NOUN "活动" =>
              model_word activity : ObjectId := ⟨"cn.constitution.art36.activity"⟩ =>
                { explanation := "第三款保护的是正常宗教活动；不等于认定所有活动均正常。", value := .term activity }
      , { description := "「正常」是独立条件；缺证不等于不正常。保护义务与实际保护行为分别取证，后者也不单独证明已充分履行。",
          formalization := fun node =>
            model_phrase root_field protection :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
              { applies := fun (inScope, religiousActivity, normal) =>
                  inScope.and (religiousActivity.and normal)
                blocked := fun _ => .negated
                effect := .duty } =>
            model_phrase root_field protectionFor :
              (ObjectId → FactStatus → (ObjectId → FactStatus) → FactStatus) :=
              (fun actor inScope e =>
                if actor == protectNormalReligiousActivities.state then
                  protectNormalReligiousActivities.protection.activeStatus
                    (inScope, e protectNormalReligiousActivities.activity, e protectNormalReligiousActivities.normal)
                else .negated) =>
            model_phrase protectionOn :
              (ObjectId → FactStatus → ObjectId → (ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → FactStatus) → FactStatus) :=
              (fun actor scope event classified applies =>
                if actor != protectNormalReligiousActivities.state then .negated else
                  protection.activeStatus
                    (scope,
                     classified event protectNormalReligiousActivities.activity protectNormalReligiousActivities.religiousDomain,
                     applies event protectNormalReligiousActivities.normal)) =>
            model_phrase protectionPerformedOn :
              (ObjectId → ObjectId → (ObjectId → ObjectId → ObjectId → FactStatus) → FactStatus) :=
              (fun actor event performed =>
                if actor != protectNormalReligiousActivities.state then .negated else
                  performed actor event protectNormalReligiousActivities.protect) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜任何人不得利用宗教进行破坏社会秩序、损害公民身体健康、妨碍国家教育制度的活动。
  | S prohibitReligiousAbuse source 36 "3"
    -- AI 层级原文：名词短语｜任何人
    | NOUN
      | DET "任何" =>
          model_word root_field quantified : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "逐一覆盖任何人；不要求同一主体同时实施三类危害。",
              value := .term quantified }
      | NOUN "人" =>
          model_word person : ObjectId := ⟨"cn.constitution.art36.person"⟩ =>
            { explanation := "义务主体为任何人，不限公民。", value := .term person }
    -- AI 层级原文：动词短语｜不得利用宗教进行破坏社会秩序、损害公民身体健康、妨碍国家教育制度的活动
    | VERB
      | AUX "不得" =>
          model_word banAbuse : NKind := .prohibition =>
            { explanation := "禁止利用宗教进行所列活动。", value := .term banAbuse }
      -- AI 层级原文：动词短语｜利用宗教进行破坏社会秩序、损害公民身体健康、妨碍国家教育制度的活动
      | VERB
        -- AI 层级原文：动词短语·修饰｜利用宗教
        | VERB .adjunction
          | VERB "利用" =>
              model_word means : ObjectId := ⟨"cn.constitution.art36.means"⟩ =>
                { explanation := "同一活动须利用宗教；信仰事实本身不等于利用。", value := .term means }
          | NOUN "宗教" =>
              model_word religion : ObjectId := religiousFreedom.religion =>
                { explanation := "信仰事实与用作行为手段的证据分开。", value := .term religion }
        | VERB "进行" =>
            model_word carryOut : ObjectId := ⟨"cn.constitution.art36.conductActivity"⟩ =>
              { explanation := "宗教手段要用于同一次实施的活动。", value := .term carryOut }
        -- AI 层级原文：名词短语｜破坏社会秩序、损害公民身体健康、妨碍国家教育制度的活动
        | NOUN
          -- AI 层级原文：动词短语·修饰｜破坏社会秩序、损害公民身体健康、妨碍国家教育制度的
          | VERB .adjunction
            -- AI 层级原文：动词短语｜破坏社会秩序
            | VERB
              | VERB "破坏" =>
                  model_word disruption : ObjectId := ⟨"cn.constitution.art36.disruption"⟩ =>
                    { explanation := "以社会秩序为对象的危害。", value := .term disruption }
              -- AI 层级原文：名词短语｜社会秩序
              | NOUN
                | NOUN "社会" =>
                    model_word socialScope : ObjectId := ⟨"cn.constitution.art36.publicSocialScope"⟩ =>
                      { explanation := "限定相关秩序的社会性。", value := .term socialScope }
                | NOUN "秩序" =>
                    model_word publicOrder : ObjectId := maintainPublicOrder.order =>
                      { explanation := "使用同法社会秩序含义，不据名称预设危害。", value := .term publicOrder }
            | PUNCT "、" []
            -- AI 层级原文：动词短语｜损害公民身体健康
            | VERB .conj
              | VERB "损害" =>
                  model_word harm : ObjectId := ⟨"cn.constitution.art36.harm"⟩ =>
                    { explanation := "以公民身体健康为对象的危害。", value := .term harm }
              -- AI 层级原文：名词短语｜公民身体健康
              | NOUN
                | NOUN "公民" =>
                    use_term protectListedOwnership.citizenTerm =>
                      model_word affectedCitizen : ObjectId := protectListedOwnership.citizen =>
                        { explanation := "公民是健康受损对象，不限制规范的行为主体类别。", value := .term affectedCitizen }
                | NOUN "身体健康" =>
                    model_word bodyHealth : ObjectId := ⟨"cn.constitution.art36.citizenPhysicalHealth"⟩ =>
                      { explanation := "危害对象是公民身体健康，不用其他主体或权利来替代。", value := .term bodyHealth }
            | PUNCT "、" []
            -- AI 层级原文：动词短语｜妨碍国家教育制度
            | VERB .conj
              | VERB "妨碍" =>
                  model_word impedance : ObjectId := ⟨"cn.constitution.art36.impedance"⟩ =>
                    { explanation := "以国家教育制度为对象的危害。", value := .term impedance }
              -- AI 层级原文：名词短语｜国家教育制度
              | NOUN
                | NOUN "国家" =>
                    model_word educationState : ObjectId := stateNature.subject.id =>
                      { explanation := "限定被妨碍的教育制度的国家层面。", value := .term educationState }
                | NOUN "教育" =>
                    model_word education : ObjectId := ⟨"cn.constitution.art36.educationalDomain"⟩ =>
                      { explanation := "制度所属领域是教育。", value := .term education }
                | NOUN "制度" =>
                    model_word educationalSystem : ObjectId := ⟨"cn.constitution.art36.nationalEducationSystem"⟩ =>
                      { explanation := "独立的第三类对象，需要同一活动的证据。", value := .term educationalSystem }
            | PART "的",
              { explanation := "三项危害并列修饰活动。", value := .term prohibitReligiousAbuse.activity }
          | NOUN "活动" =>
              model_word activity : ObjectId := ⟨"cn.constitution.art36.abuseActivity"⟩ =>
                { explanation := "同一活动须关联手段和列明危害，不把两个事件拼起来。", value := .term activity }
      , { description := "同一次行为须以宗教为手段，并涉及三类危害之一；不据此认定制裁。",
          formalization := fun node =>
            model_phrase root_field abuseBan :
              (CnLaw.RulePair.Rule
                (FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus)
                NKind FactStatus) :=
              { applies := fun (inScope, person, usesReligion, disrupts, harms, impedes) =>
                  inScope.and (person.and (usesReligion.and (disrupts.or (harms.or impedes))))
                blocked := fun _ => .negated
                effect := prohibitReligiousAbuse.banAbuse } =>
            model_phrase root_field abuseFor :
              (FactStatus → (ObjectId → FactStatus) → FactStatus) :=
              (fun inScope e =>
                prohibitReligiousAbuse.abuseBan.activeStatus
                  (inScope, e prohibitReligiousAbuse.person, e prohibitReligiousAbuse.means,
                    e prohibitReligiousAbuse.disruption,
                    (e prohibitReligiousAbuse.harm).and (e prohibitReligiousAbuse.affectedCitizen),
                    e prohibitReligiousAbuse.impedance)) =>
            model_phrase abuseOn :
              (FactStatus → ObjectId → ObjectId → Option ObjectId → (ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) → FactStatus) :=
              (fun scope actor event victim classified uses runs harms injury =>
                let healthHarm := match victim with
                  | some who => (classified who prohibitReligiousAbuse.affectedCitizen).and
                      (injury event who prohibitReligiousAbuse.harm prohibitReligiousAbuse.bodyHealth)
                  | none => .undetermined
                prohibitReligiousAbuse.abuseBan.activeStatus
                  (scope.and (runs actor event prohibitReligiousAbuse.carryOut prohibitReligiousAbuse.activity),
                   classified actor prohibitReligiousAbuse.person,
                   uses actor event prohibitReligiousAbuse.means prohibitReligiousAbuse.religion,
                   harms event prohibitReligiousAbuse.disruption prohibitReligiousAbuse.publicOrder,
                   healthHarm, harms event prohibitReligiousAbuse.impedance prohibitReligiousAbuse.educationalSystem)) =>
            model_phrase abuseWithContext :
              (FactStatus → ObjectId → ObjectId → Option ObjectId → (ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) → FactStatus) :=
              (fun scope actor event victim classified uses runs order education injury =>
                abuseOn scope actor event victim classified uses runs
                  (fun id act object =>
                    if act == prohibitReligiousAbuse.disruption then
                      order id act prohibitReligiousAbuse.socialScope object
                    else if act == prohibitReligiousAbuse.impedance then
                      education id act prohibitReligiousAbuse.educationState prohibitReligiousAbuse.education object
                    else .undetermined)
                  injury) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜宗教团体和宗教事务不受外国势力的支配。
  | S religiousIndependence source 36 "4"
    -- AI 层级原文：名词短语｜宗教团体和宗教事务
    | NOUN collect_selected subjects
      -- AI 层级原文：名词短语｜宗教团体
      | NOUN
        | NOUN "宗教" =>
            model_word groupReligion : ObjectId := religiousFreedom.religion =>
              { explanation := "限定第一类受保护对象。", value := .term groupReligion }
        | NOUN "团体" =>
            model_word religiousGroup : ObjectId := ⟨"cn.constitution.art36.religiousGroup"⟩ =>
              { explanation := "受保护对象之一，不指具体团体。", value := .term religiousGroup }
      | CCONJ "和" []
      -- AI 层级原文：名词短语｜宗教事务
      | NOUN .conj
        | NOUN "宗教" =>
            model_word affairReligion : ObjectId := religiousFreedom.religion =>
              { explanation := "限定宗教事务，不把一切事务自动带入。", value := .term affairReligion }
        | NOUN "事务" =>
            model_word religiousAffair : ObjectId := ⟨"cn.constitution.art36.religiousAffair"⟩ =>
              { explanation := "受保护对象之一，与团体不要求同时出现。", value := .term religiousAffair }
    -- AI 层级原文：动词短语｜不受外国势力的支配
    | VERB
      | ADV "不" =>
          model_word banControl : NKind := .prohibition =>
            { explanation := "禁止外国势力支配宗教团体或宗教事务。", value := .term banControl }
      | AUX "受",
        { explanation := "团体和事务是支配的受事。", value := .term religiousIndependence.domination }
      -- AI 层级原文：名词短语｜外国势力的支配
      | NOUN
        -- AI 层级原文：名词短语·修饰｜外国势力的
        | NOUN .adjunction
          -- AI 层级原文：名词短语｜外国势力
          | NOUN
            | ADJ "外国" =>
                model_word foreignCharacter : ObjectId := ⟨"cn.constitution.art36.foreignCharacter"⟩ =>
                  { explanation := "外国性修饰所说势力，不能把正常的对外联系算成支配。", value := .term foreignCharacter }
            | NOUN "势力" =>
                model_word foreignForce : ObjectId := ⟨"cn.constitution.art36.foreignForce"⟩ =>
                  { explanation := "支配来自外国势力；不能以单纯外国人身份代替。", value := .term foreignForce }
          | PART "的",
            { explanation := "外国势力是支配者。", value := .term religiousIndependence.foreignForce }
        | NOUN "支配" =>
            model_word domination : ObjectId := ⟨"cn.constitution.art36.domination"⟩ =>
              { explanation := "要求实质支配的证据，不把普通交往当成支配。", value := .term domination }
      , { description := "「支配」须有事实证明；仅有外国身份或正常对外交往，不足以认定。",
          formalization := fun node =>
            model_phrase root_field independence :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus × FactStatus)
                NKind FactStatus) :=
              { applies := fun (inScope, religiousGroup, religiousAffair, foreignDomination) =>
                  inScope.and ((religiousGroup.or religiousAffair).and foreignDomination)
                blocked := fun _ => .negated
                effect := religiousIndependence.banControl } =>
            model_phrase root_field independenceFor :
              (FactStatus → (ObjectId → FactStatus) → FactStatus) :=
              (fun inScope e =>
                religiousIndependence.independence.activeStatus
                  (inScope, e religiousIndependence.religiousGroup, e religiousIndependence.religiousAffair,
                    (e religiousIndependence.foreignForce).and (e religiousIndependence.domination))) =>
            model_phrase independenceOn :
              (FactStatus → ObjectId → ObjectId → (ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → FactStatus) → FactStatus) :=
              (fun scope outside target classify control =>
                let source := classify outside religiousIndependence.foreignForce religiousIndependence.foreignCharacter
                match religiousIndependence.subjects with
                | [group, affair] =>
                  religiousIndependence.independence.activeStatus
                    (scope, classify target group.2 group.1, classify target affair.2 affair.1,
                     source.and (control outside target religiousIndependence.domination))
                | _ => .undetermined) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.ReligiousFreedom

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«036-ReligiousFreedom»

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitution.ReligiousFreedom

private def sentences := article36.reviewProjection.sentences
#guard sentences.length == 30
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "1")).length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 6
#guard (sentences.filter (·.source.provision.paragraph == "3")).length == 12
#guard (sentences.filter (·.source.provision.paragraph == "4")).length == 6

private def paragraphQuotations :=
  (sentences.map (fun row => (row.source.provision.paragraph, row.source.quotation))).eraseDups
#guard paragraphQuotations.length == 5
#guard paragraphQuotations.contains
  ("1", "中华人民共和国公民有宗教信仰自由。")
#guard paragraphQuotations.contains
  ("2", "任何国家机关、社会团体和个人不得强制公民信仰宗教或者不信仰宗教，不得歧视信仰宗教的公民和不信仰宗教的公民。")
#guard paragraphQuotations.contains
  ("3", "国家保护正常的宗教活动。")
#guard paragraphQuotations.contains
  ("3", "任何人不得利用宗教进行破坏社会秩序、损害公民身体健康、妨碍国家教育制度的活动。")
#guard paragraphQuotations.contains
  ("4", "宗教团体和宗教事务不受外国势力的支配。")

private def first := religiousFreedom.model.expected
#guard first.entitlement.effect ==
  [⟨"cn.constitution.art36.freedomToBelieve"⟩, ⟨"cn.constitution.art36.freedomNotToBelieve"⟩]
#guard first.entitlement.activeStatus (.established, .established) == .established
#guard first.entitlement.activeStatus (.negated, .established) == .negated
#guard first.entitlement.activeStatus (.established, .negated) == .negated
#guard first.entitlement.activeStatus (.established, .undetermined) == .undetermined

private def second := coercionAndDiscrimination.model.expected
#guard second.quantified == .universal
#guard second.coercionRule.effect == .prohibition
#guard second.coercionRule.activeStatus
  (.established, .established, .established, .established, .established, .established, .established)
  == .established
#guard second.coercionRule.activeStatus
  (.established, .established, .negated, .negated, .established, .established, .negated)
  == .established
#guard second.coercionRule.activeStatus
  (.established, .negated, .negated, .negated, .established, .negated, .negated)
  == .negated
#guard second.coercionRule.activeStatus
  (.established, .established, .negated, .negated, .undetermined, .established, .negated)
  == .undetermined
#guard second.coercionRule.activeStatus
  (.negated, .established, .established, .established, .established, .established, .established)
  == .negated
#guard second.discriminationRule.effect == .prohibition
#guard second.discriminationRule.activeStatus
  (.established, .established, .established, .established, .established, .established, .established)
  == .established
#guard second.discriminationRule.activeStatus
  (.established, .negated, .established, .negated, .established, .negated, .established)
  == .established
#guard second.discriminationRule.activeStatus
  (.established, .established, .negated, .negated, .established, .negated, .negated)
  == .negated
#guard second.discriminationRule.activeStatus
  (.established, .negated, .established, .negated, .undetermined, .established, .negated)
  == .undetermined
#guard second.discriminationRule.activeStatus
  (.negated, .established, .established, .established, .established, .established, .established)
  == .negated

-- Hold scope and citizenship fixed. Every listed actor and each protected branch
-- must work alone; an all-positive example cannot detect a dropped disjunct.
private def listedActors : List (FactStatus × FactStatus × FactStatus) :=
  [(.established, .negated, .negated), (.negated, .established, .negated),
    (.negated, .negated, .established)]
private def separateBranches : List (FactStatus × FactStatus) :=
  [(.established, .negated), (.negated, .established)]

#guard listedActors.all fun (organ, group, person) =>
  separateBranches.all fun (believing, nonbelieving) =>
    second.coercionRule.activeStatus
      (.established, organ, group, person, .established, believing, nonbelieving) == .established &&
    second.discriminationRule.activeStatus
      (.established, organ, group, person, .established, believing, nonbelieving) == .established

private def thirdProtection := protectNormalReligiousActivities.model.expected
#guard thirdProtection.state ==
  CnLaw.Semantics.Constitution.GeneralPrinciple.stateNature.subject.id
#guard thirdProtection.protection.effect == .duty
#guard thirdProtection.protection.activeStatus (.established, .established, .established) == .established
#guard thirdProtection.protection.activeStatus (.established, .established, .negated) == .negated
#guard thirdProtection.protection.activeStatus (.established, .negated, .established) == .negated
#guard thirdProtection.protection.activeStatus (.established, .established, .undetermined) == .undetermined
#guard thirdProtection.protection.activeStatus (.negated, .established, .established) == .negated

private def thirdProhibition := prohibitReligiousAbuse.model.expected
#guard thirdProhibition.quantified == .universal
#guard thirdProhibition.abuseBan.effect == .prohibition
#guard thirdProhibition.abuseBan.activeStatus
  (.established, .established, .established, .established, .established, .established) == .established
#guard thirdProhibition.abuseBan.activeStatus
  (.established, .established, .established, .negated, .established, .negated) == .established
#guard thirdProhibition.abuseBan.activeStatus
  (.established, .established, .established, .negated, .negated, .established) == .established
#guard thirdProhibition.abuseBan.activeStatus
  (.established, .established, .established, .negated, .negated, .negated) == .negated
#guard thirdProhibition.abuseBan.activeStatus
  (.established, .established, .negated, .established, .established, .established) == .negated
#guard thirdProhibition.abuseBan.activeStatus
  (.established, .established, .established, .negated, .undetermined, .negated) == .undetermined
#guard thirdProhibition.abuseBan.activeStatus
  (.negated, .established, .established, .established, .established, .established) == .negated

-- Distinguish an excluded subject from a subject whose identity is unknown.
#guard thirdProhibition.abuseBan.activeStatus
  (.established, .negated, .established, .established, .negated, .negated) == .negated
#guard thirdProhibition.abuseBan.activeStatus
  (.established, .undetermined, .established, .established, .negated, .negated) == .undetermined
#guard thirdProhibition.abuseBan.activeStatus
  (.established, .established, .established, .established, .negated, .negated) == .established

private def fourth := religiousIndependence.model.expected
#guard fourth.independence.effect == .prohibition
#guard fourth.independence.activeStatus (.established, .established, .established, .established)
  == .established
#guard fourth.independence.activeStatus (.established, .established, .negated, .established)
  == .established
#guard fourth.independence.activeStatus (.established, .negated, .established, .established)
  == .established
#guard fourth.independence.activeStatus (.established, .negated, .negated, .established)
  == .negated
#guard fourth.independence.activeStatus (.established, .established, .established, .negated)
  == .negated
#guard fourth.independence.activeStatus (.established, .established, .established, .undetermined)
  == .undetermined
#guard fourth.independence.activeStatus (.negated, .established, .established, .established)
  == .negated

open CnLaw.Objects

#guard religiousFreedom.termEntries.any (fun row => !row.declaresTerm && row.spelling == "宗教信仰")
#guard coercionAndDiscrimination.termEntries.any (fun row => !row.declaresTerm && row.spelling == "社会团体")
#guard first.freedomFor religiousFreedom.belief .established (fun key =>
  if key == religiousFreedom.citizen then .established else .negated) == .established
#guard first.freedomFor religiousFreedom.belief .established (fun key =>
  if key == religiousFreedom.citizen then .undetermined else .established) == .undetermined

private def indicators (positive : List ObjectId) (key : ObjectId) : FactStatus :=
  if positive.contains key then .established else .negated
#guard second.coercionFor .established (indicators [coercionAndDiscrimination.individual,
  coercionAndDiscrimination.coercionCitizen, coercionAndDiscrimination.coercion,
  coercionAndDiscrimination.coercedNonbelief]) == .established
#guard second.coercionFor .established (indicators [coercionAndDiscrimination.individual,
  coercionAndDiscrimination.coercionCitizen, coercionAndDiscrimination.discrimination,
  coercionAndDiscrimination.coercedNonbelief]) == .negated
#guard second.discriminationFor .established (indicators [coercionAndDiscrimination.socialGroup,
  coercionAndDiscrimination.nonreligiousCitizen, coercionAndDiscrimination.discrimination,
  coercionAndDiscrimination.discriminatedNonbelief]) == .established
#guard thirdProtection.protectionFor protectNormalReligiousActivities.state .established
  (fun key => if key == protectNormalReligiousActivities.normal then .undetermined else .established)
  == .undetermined
#guard thirdProhibition.abuseFor .established
  (indicators [prohibitReligiousAbuse.person, prohibitReligiousAbuse.means,
    prohibitReligiousAbuse.harm, prohibitReligiousAbuse.affectedCitizen]) == .established
#guard thirdProhibition.abuseFor .established
  (indicators [prohibitReligiousAbuse.person, prohibitReligiousAbuse.disruption]) == .negated
#guard fourth.independenceFor .established
  (indicators [religiousIndependence.religiousAffair, religiousIndependence.foreignForce]) == .negated
#guard fourth.independenceFor .established (fun key =>
  if key == religiousIndependence.domination then .undetermined else .established) == .undetermined

private def witnessActor : ObjectId := ⟨"case.actor"⟩
private def witnessTarget : ObjectId := ⟨"case.target"⟩
private def witnessActivity : ObjectId := ⟨"case.activity"⟩
private def otherActivity : ObjectId := ⟨"case.other-activity"⟩

private def protectionQueries (normal actual : FactStatus) (actualTarget : ObjectId) :
    FactStatus × FactStatus :=
  let duty := protectNormalReligiousActivities.protectionOn
    protectNormalReligiousActivities.state .established witnessActivity
    (fun event act domain =>
      if event == witnessActivity && act == protectNormalReligiousActivities.activity &&
        domain == protectNormalReligiousActivities.religiousDomain then .established else .negated)
    (fun event key =>
      if event == witnessActivity && key == protectNormalReligiousActivities.normal then normal else actual)
  let performed := protectNormalReligiousActivities.protectionPerformedOn
    protectNormalReligiousActivities.state witnessActivity
    (fun actor event key =>
      if actor == protectNormalReligiousActivities.state && event == actualTarget &&
        key == protectNormalReligiousActivities.protect then actual else .negated)
  (duty, performed)

-- The duty does not depend on whether protection happened, and actual
-- protection does not establish that the event falls under this duty.
private def protectionStates : List FactStatus := [.established, .negated, .undetermined]
#guard protectionStates.all (fun normal =>
  protectionStates.all (fun actual => protectionQueries normal actual witnessActivity == (normal, actual)))
#guard protectionQueries .established .established otherActivity == (.established, .negated)

private def caseAbuse (meansEvent : ObjectId) :=
  prohibitReligiousAbuse.abuseOn .established witnessActor witnessActivity (some witnessTarget)
    (fun who kind =>
      if (who == witnessActor && kind == prohibitReligiousAbuse.person) ||
        (who == witnessTarget && kind == prohibitReligiousAbuse.affectedCitizen)
      then .established else .negated)
    (fun who event method object =>
      if who == witnessActor && event == meansEvent && method == prohibitReligiousAbuse.means &&
        object == prohibitReligiousAbuse.religion then .established else .negated)
    (fun who event act kind => if who == witnessActor && event == witnessActivity &&
      act == prohibitReligiousAbuse.carryOut && kind == prohibitReligiousAbuse.activity then .established else .negated)
    (fun _ _ _ => .negated)
    (fun event who act object => if event == witnessActivity && who == witnessTarget &&
      act == prohibitReligiousAbuse.harm && object == prohibitReligiousAbuse.bodyHealth then .established else .negated)
#guard caseAbuse witnessActivity == .established
#guard caseAbuse otherActivity == .negated
#guard religiousIndependence.independenceOn .established witnessActor witnessTarget
  (fun id kind _ => if (id == witnessActor && kind == religiousIndependence.foreignForce) ||
    (id == witnessTarget && kind == religiousIndependence.religiousGroup) then .established else .negated)
  (fun _ _ _ => .undetermined) == .undetermined

open CnLaw.Syntax CnLaw.Semantics.Constitution

private def group36 (row : SentenceProjection) (parts : List String) (conjuncts : List Nat) :=
  row.tree.subtrees.any fun t =>
    t.children.map (String.join ∘ Tree.tokens) == parts &&
    t.children.zipIdx.all fun (child, i) =>
      (child.value.cat.dependency == some .conj) == conjuncts.contains i

#guard sentences.all fun row =>
  match row.legacyDeclarationKey with
  | `religiousFreedom => group36 row ["宗教信仰", "自由"] []
  | `coercionAndDiscrimination =>
    group36 row ["任何", "国家机关", "、", "社会团体", "和", "个人"] [3, 5] &&
    group36 row ["社会", "团体"] [] &&
    group36 row ["信仰宗教", "或者", "不信仰宗教"] [2] &&
    group36 row ["信仰宗教的公民", "和", "不信仰宗教的公民"] [2] &&
    group36 row ["不得强制公民信仰宗教或者不信仰宗教", "，", "不得歧视信仰宗教的公民和不信仰宗教的公民"] [2]
  | `protectNormalReligiousActivities => group36 row ["正常的", "宗教活动"] []
  | `prohibitReligiousAbuse =>
    group36 row ["破坏社会秩序", "、", "损害公民身体健康", "、", "妨碍国家教育制度", "的"] [2, 4] &&
    group36 row ["利用宗教", "进行", "破坏社会秩序、损害公民身体健康、妨碍国家教育制度的活动"] []
  | `religiousIndependence =>
    group36 row ["宗教团体", "和", "宗教事务"] [2] && group36 row ["不", "受", "外国势力的支配"] []
  | _ => false

#guard protectionStates.all fun status =>
  religiousFreedom.freedomOfCitizen .established witnessTarget ElectoralRights.votingAndCandidacy.religion
    (fun person country kind =>
      if person == witnessTarget && country == GeneralPrinciple.stateNature.subject.id &&
        kind == PrivateProperty.protectListedOwnership.citizen then status else .undetermined) == (.right, status)

open coercionAndDiscrimination in
private def bans36 (role target action choice object : ObjectId) (status : FactStatus) :=
  let typed := fun (who kind : ObjectId) => FactStatus.ofBool
    ((who == witnessActor && kind == role) ||
     (who == witnessTarget && kind == PrivateProperty.protectListedOwnership.citizen))
  let event := fun (actor person act branch item : ObjectId) =>
    if actor == witnessActor && person == target && act == action && branch == choice && item == object
    then status else FactStatus.undetermined
  (coercionOn .established witnessActor witnessTarget typed event,
   discriminationOn .established witnessActor witnessTarget typed event)

open coercionAndDiscrimination in
#guard [stateOrgan, socialGroup, individual].all fun role =>
  let test := bans36 role witnessTarget
  test coercion believe coercedBelief .established == (.established, .undetermined) &&
  test coercion notBelieve coercedNonbelief .established == (.established, .undetermined) &&
  test discrimination believer discriminatedBelief .established == (.undetermined, .established) &&
  test discrimination nonbeliever discriminatedNonbelief .established == (.undetermined, .established) &&
  test discrimination believer discriminatedNonbelief .established == (.undetermined, .undetermined) &&
  test coercion believe coercedNonbelief .established == (.undetermined, .undetermined) &&
  bans36 role witnessActor coercion believe coercedBelief .established == (.undetermined, .undetermined) &&
  test coercion believe coercedBelief .negated == (.undetermined, .undetermined)

open coercionAndDiscrimination in
#guard bans36 coercionCitizen witnessTarget coercion believe coercedBelief .established == (.negated, .negated)

#guard protectNormalReligiousActivities.protectionOn ⟨"other"⟩ .established witnessActivity
  (fun _ _ _ => .established) (fun _ _ => .established) == .negated
#guard protectNormalReligiousActivities.protectionPerformedOn ⟨"other"⟩ witnessActivity
  (fun _ _ _ => .established) == .negated

open prohibitReligiousAbuse in
private def harm36 (orderStatus educationStatus : FactStatus) :=
  abuseWithContext .established witnessActor witnessActivity (some witnessTarget)
    (fun who kind => .ofBool (who == witnessActor && kind == person))
    (fun who id act item => .ofBool (who == witnessActor && id == witnessActivity &&
      act == means && item == religiousFreedom.religion))
    (fun who id act item => .ofBool (who == witnessActor && id == witnessActivity &&
      act == carryOut && item == activity))
    (fun id act domain item =>
      if id == witnessActivity && act == disruption && domain == socialScope &&
        item == PublicOrder.maintainPublicOrder.order then orderStatus else .undetermined)
    (fun id act state domain item =>
      if id == witnessActivity && act == impedance && state == GeneralPrinciple.stateNature.subject.id &&
        domain == education && item == educationalSystem then educationStatus else .undetermined)
    (fun _ _ _ _ => .negated)
#guard protectionStates.all fun status =>
  harm36 status .negated == status && harm36 .negated status == status

open religiousIndependence in
private def control36 (kind recordedTarget : ObjectId) (status : FactStatus) :=
  independenceOn .established witnessActor witnessTarget
    (fun id category aspect => .ofBool
      ((id == witnessActor && category == foreignForce && aspect == foreignCharacter) ||
       (id == witnessTarget && category == kind && aspect == religiousFreedom.religion)))
    (fun actor target act =>
      if actor == witnessActor && target == recordedTarget && act == domination then status else .undetermined)

open religiousIndependence in
#guard [religiousGroup, religiousAffair].all fun kind =>
  control36 kind otherActivity .established == .undetermined &&
  protectionStates.all fun status => control36 kind witnessTarget status == status
CNLAW-END-TESTS -/
