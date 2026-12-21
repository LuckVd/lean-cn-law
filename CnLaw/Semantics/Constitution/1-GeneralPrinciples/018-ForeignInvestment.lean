import CnLaw.Syntax.SharedAdjunct
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«006-EconomicSystem»

/-!
# 宪法总纲：外国投资、经济合作与权益保护

首款规定依法投资和经济合作的许可；次款列明境内组织的守法义务，末句用「它们」回指该组。
不把投资许可当作准入批准，也不把首款的外国个人自动带入第二款的组织范围。
-/
namespace CnLaw.Semantics.Constitution.ForeignInvestment

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature prohibitUndermine)
open CnLaw.Semantics.Constitution.EconomicSystem (publicOwnershipFoundation)

formalized_article article18
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜中华人民共和国允许外国的企业和其他经济组织或者个人依照中华人民共和国法律的规定在中国投资，同中国的企业或者其他经济组织进行各种形式的经济合作。
  | S permitInvestment source 18 "1"
    | PROPN "中华人民共和国" =>
        use_term stateNature.prcTerm =>
          model_word root_field state : ObjectId := stateNature.subject.id =>
            { explanation := "许可的规范主体，不直接指定准入审批机关。", value := .term state }
    -- AI 层级原文：动词短语｜允许外国的企业和其他经济组织或者个人依照中华人民共和国法律的规定在中国投资，同中国的企业或者其他经济组织进行各种形式的经济合作
    | VERB
      | VERB "允许" =>
          model_word permissionKind : NKind := .permission =>
            { explanation := "这是许可，不等于已获个案准入批准。", value := .term permissionKind }
      -- AI 层级原文：从句｜外国的企业和其他经济组织或者个人依照中华人民共和国法律的规定在中国投资，同中国的企业或者其他经济组织进行各种形式的经济合作
      | S
        -- AI 层级原文：名词短语｜外国的企业和其他经济组织或者个人
        | NOUN
          -- AI 层级原文：名词短语·修饰｜外国的
          | NOUN .adjunction
            | NOUN "外国" =>
                model_word foreignRelation : ObjectId := ⟨"cn.constitution.art18.foreignRelation"⟩ =>
                  { explanation := "三类申请对象都须核对涉外身份。", value := .term foreignRelation }
            | PART "的" =>
                model_word foreignScope : (FactStatus → FactStatus → FactStatus) := FactStatus.and =>
                  { explanation := "外国限定申请主体的整个并列范围。", value := .term foreignScope }
          -- AI 层级原文：名词短语｜企业和其他经济组织或者个人
          | NOUN
            -- AI 层级原文：名词短语｜企业和其他经济组织
            | NOUN
              | NOUN "企业" =>
                  model_word investorEnterprise : ObjectId := ⟨"cn.constitution.art18.investorEnterprise"⟩ =>
                    { explanation := "许可主体的企业类别；另核涉外身份。", value := .term investorEnterprise }
              | CCONJ "和" =>
                  model_word organizations : (FactStatus → FactStatus → FactStatus) := FactStatus.or =>
                    { explanation := "列举可单独适用的两类组织，不要求兼具两种身份。", value := .term organizations }
              -- AI 层级原文：名词短语｜其他经济组织
              | NOUN .conj
                | ADJ "其他" =>
                    model_word foreignOpenCategory : ObjectId := ⟨"cn.constitution.art18.otherForeignCategory"⟩ =>
                      { explanation := "企业之外的经济组织是独立备选类别。", value := .term foreignOpenCategory }
                | NOUN "经济" =>
                    model_word foreignEconomicDomain : ObjectId := publicOwnershipFoundation.economicDomain =>
                      { explanation := "限定其他组织须属经济组织。", value := .term foreignEconomicDomain }
                | NOUN "组织" =>
                    model_word investorOrganization : ObjectId := ⟨"cn.constitution.art18.investorOrganization"⟩ =>
                      { explanation := "许可主体的其他经济组织类别。", value := .term investorOrganization }
            | CCONJ "或者" =>
                model_word orPerson : (FactStatus → FactStatus → FactStatus) := FactStatus.or =>
                  { explanation := "个人与前述组织择一，不从组织身份的否定推出个人身份。", value := .term orPerson }
            | NOUN "个人" .conj =>
                use_term prohibitUndermine.personTerm =>
                  model_word investorPerson : ObjectId := ⟨"cn.constitution.art18.investorPerson"⟩ =>
                    { explanation := "首款许可主体之一；不因此成为第二款「它们」的指代对象。"
                      value := .term investorPerson }
          , { description := "本款把外国限定共同用于企业、其他经济组织和个人；分类及其涉外联系须有证据。" }
        -- AI 层级原文：动词短语｜依照中华人民共和国法律的规定在中国投资，同中国的企业或者其他经济组织进行各种形式的经济合作
        | VERB
          -- AI 层级原文：介词短语·修饰｜依照中华人民共和国法律的规定
          | ADP .adjunction
            | ADP "依照" =>
                model_word underLaw : ((ObjectId → ObjectId → FactStatus) → ObjectId → ObjectId → FactStatus) := (fun proof basis act => proof act basis) =>
                  { explanation := "同一法律规定分别限定投资和合作，证据按行为区分。", value := .term underLaw }
            -- AI 层级原文：名词短语｜中华人民共和国法律的规定
            | NOUN
              -- AI 层级原文：名词短语·修饰｜中华人民共和国法律的
              | NOUN .adjunction
                -- AI 层级原文：名词短语｜中华人民共和国法律
                | NOUN
                  | PROPN "中华人民共和国" =>
                      use_term stateNature.prcTerm =>
                        model_word lawIssuer : ObjectId := stateNature.subject.id =>
                          { explanation := "中国法源与合作方属国是不同关系。", value := .term lawIssuer }
                  | NOUN "法律" =>
                      model_word statute : ObjectId := ⟨"cn.constitution.art18.prcApplicableInvestmentLaw"⟩ =>
                        { explanation := "两个分支都须有中华人民共和国适用的法律。", value := .term statute }
                | PART "的" =>
                    model_word provisionOf : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) := (fun subject property => ⟨subject, property⟩) =>
                      { explanation := "规定来自所引法律，不是合作方提供的规则。", value := .term provisionOf }
              | NOUN "规定" =>
                  model_word investmentLegalBasis : ObjectId := ⟨"cn.constitution.art18.investmentLegalBasis"⟩ =>
                    { explanation := "投资和合作均须依照中国法律，依据按活动分别核对。", value := .term investmentLegalBasis }
            , { description := "共同限定投资和合作，不必逐项重写。"
                adjunctDistribution := .distributive }
          -- AI 层级原文：动词短语｜在中国投资，同中国的企业或者其他经济组织进行各种形式的经济合作
          | VERB
            -- AI 层级原文：动词短语｜在中国投资
            | VERB
              -- AI 层级原文：介词短语·修饰｜在中国
              | ADP .adjunction
                | ADP "在" =>
                    model_word investIn : (FactStatus → FactStatus → FactStatus) := FactStatus.and =>
                      { explanation := "投资须在中国，此地点条件不移到经济合作。", value := .term investIn }
                | PROPN "中国" =>
                    model_word investmentLocation : ObjectId := ⟨"cn.constitution.art18.investmentLocation"⟩ =>
                      { explanation := "在中国这一地点条件只作用于投资分支。", value := .term investmentLocation }
              | VERB "投资" =>
                  model_word investment : ObjectId := ⟨"cn.constitution.art18.investment"⟩ =>
                    { explanation := "投资许可不等于已获个案准入批准。", value := .term investment }
            | PUNCT "，"
            -- AI 层级原文：动词短语｜同中国的企业或者其他经济组织进行各种形式的经济合作
            | VERB .conj
              -- AI 层级原文：介词短语·修饰｜同中国的企业或者其他经济组织
              | ADP .adjunction
                | ADP "同" =>
                    model_word withPartner : (FactStatus → FactStatus → FactStatus) := FactStatus.and =>
                      { explanation := "经济合作须有符合本款的中方相对人。", value := .term withPartner }
                -- AI 层级原文：名词短语｜中国的企业或者其他经济组织
                | NOUN
                  -- AI 层级原文：名词短语·修饰｜中国的
                  | NOUN .adjunction
                    | PROPN "中国" =>
                        model_word partnerCountry : ObjectId := stateNature.subject.id =>
                          { explanation := "这里限定合作相对人的属国，不是投资地点。", value := .term partnerCountry }
                    | PART "的" =>
                        model_word basedIn : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) := (fun subject property => ⟨subject, property⟩) =>
                          { explanation := "中国限定两类合作相对人。", value := .term basedIn }
                  -- AI 层级原文：名词短语｜企业或者其他经济组织
                  | NOUN
                    | NOUN "企业" =>
                        model_word domesticEnterprise : ObjectId := ⟨"cn.constitution.art18.domesticEnterprise"⟩ =>
                          { explanation := "经济合作的一类中国方面相对人。", value := .term domesticEnterprise }
                    | CCONJ "或者" =>
                        model_word eitherPartner : (FactStatus → FactStatus → FactStatus) := FactStatus.or =>
                          { explanation := "中方企业与其他经济组织可分别作为相对人。", value := .term eitherPartner }
                    -- AI 层级原文：名词短语｜其他经济组织
                    | NOUN .conj
                      | ADJ "其他" =>
                          model_word domesticOpenCategory : ObjectId := ⟨"cn.constitution.art18.otherChineseCategory"⟩ =>
                            { explanation := "其他经济组织不是企业的同义反复。", value := .term domesticOpenCategory }
                      | NOUN "经济" =>
                          model_word domesticEconomicDomain : ObjectId := publicOwnershipFoundation.economicDomain =>
                            { explanation := "限定相对方的另一类型是经济组织。", value := .term domesticEconomicDomain }
                      | NOUN "组织" =>
                          model_word domesticOrganization : ObjectId := ⟨"cn.constitution.art18.domesticOrganization"⟩ =>
                            { explanation := "经济合作的另一类中国方面相对人。", value := .term domesticOrganization }
              | VERB "进行" =>
                  model_word carryOut : ObjectId := ⟨"cn.constitution.art18.carryOutEconomicCooperation"⟩ =>
                    { explanation := "进行指向下层的经济合作，不把已发生作为一般许可前提。", value := .term carryOut }
              -- AI 层级原文：名词短语｜各种形式的经济合作
              | NOUN
                -- AI 层级原文：名词短语·修饰｜各种形式的
                | NOUN .adjunction
                  | DET "各种" =>
                      model_word variety : ScopeQuantifier := .universal =>
                        { explanation := "形式开放；只对依法符合条件的形式逐项判断。", value := .term variety }
                  | NOUN "形式" =>
                      model_word cooperationForm : ObjectId := ⟨"cn.constitution.art18.cooperationForm"⟩ =>
                        { explanation := "形式不封闭；不满足法律条件的形式不能从各种二字取得许可。", value := .term cooperationForm }
                  | PART "的" =>
                      model_word formOf : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) := (fun subject property => ⟨subject, property⟩) =>
                        { explanation := "形式限定经济合作，不限定投资。", value := .term formOf }
                -- AI 层级原文：名词短语｜经济合作
                | NOUN export_term economicCooperationTerm
                  | NOUN "经济" =>
                      model_word cooperationDomain : ObjectId := publicOwnershipFoundation.economicDomain =>
                        { explanation := "此处许可的是经济合作。", value := .term cooperationDomain }
                  | NOUN "合作" =>
                      model_word cooperation : ObjectId := ⟨"cn.constitution.art18.cooperation"⟩ =>
                        { explanation := "与中国企业或其他经济组织的经济合作；形式并不封闭。", value := .term cooperation }
          , { description := "依法的限定覆盖两个谓语；投资须核对在中国，合作须核对中国方面的企业或其他经济组织。",
              formalization := fun node =>
                model_phrase root_field permit :
                  (CnLaw.RulePair.Rule
                    (FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus ×
                      FactStatus × FactStatus × FactStatus × FactStatus × FactStatus)
                    NKind FactStatus) :=
                  { applies := fun (inScope, foreignLink, enterprise, economicOrg, person, legalBasis,
                      invests, inChina, cooperates, chineseEnterprise, chineseEconomicOrg) =>
                      let investor := permitInvestment.foreignScope foreignLink
                        (permitInvestment.orPerson (permitInvestment.organizations enterprise economicOrg) person)
                      let activity := (permitInvestment.investIn invests inChina).or
                        (permitInvestment.withPartner cooperates
                          (permitInvestment.eitherPartner chineseEnterprise chineseEconomicOrg))
                      inScope.and ((investor.and legalBasis).and activity)
                    blocked := fun _ => .negated
                    effect := permitInvestment.permissionKind } =>
                model_phrase root_field permissionFor :
                  (FactStatus → (ObjectId → FactStatus) →
                    (ObjectId → ObjectId → FactStatus) → (ObjectId → FactStatus) →
                    (ObjectId → FactStatus) → List (NKind × ObjectId × FactStatus)) :=
                  (fun scope classify legal conduct context =>
                    let enterprise := classify permitInvestment.investorEnterprise
                    let econOrg := classify permitInvestment.investorOrganization
                    let person := classify permitInvestment.investorPerson
                    let effective := permitInvestment.permit
                    let foreign := classify permitInvestment.foreignRelation
                    let investment := permitInvestment.investment
                    let cooperation := permitInvestment.cooperation
                    let legalFor := permitInvestment.underLaw legal permitInvestment.investmentLegalBasis
                    [(effective.effect, investment, effective.activeStatus
                       (scope, foreign, enterprise, econOrg, person, legalFor investment,
                        conduct investment, context permitInvestment.investmentLocation,
                        .negated, .negated, .negated)),
                     (effective.effect, cooperation, effective.activeStatus
                       (scope, foreign, enterprise, econOrg, person, legalFor cooperation,
                        .negated, .negated, conduct cooperation, context permitInvestment.domesticEnterprise,
                        context permitInvestment.domesticOrganization))]) =>
                model_phrase allowedForms :
                  ((ObjectId → Prop) → (ObjectId → Prop) → Prop) :=
                  permitInvestment.variety.holds =>
                model_phrase permissionOn :
                  (FactStatus → (ObjectId → FactStatus) →
                    (ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                    (ObjectId → FactStatus) → (ObjectId → FactStatus) →
                    (ObjectId → ObjectId → ObjectId → FactStatus) → List (NKind × ObjectId × FactStatus)) :=
                  (fun scope classify legal action territory counterpart =>
                    let law := fun act basis =>
                      let norm := permitInvestment.provisionOf permitInvestment.statute basis
                      legal act permitInvestment.lawIssuer norm.subject norm.property
                    let form := permitInvestment.formOf permitInvestment.cooperation permitInvestment.cooperationForm
                    let partner := fun key aspect =>
                      let party := permitInvestment.basedIn permitInvestment.partnerCountry key
                      counterpart party.subject party.property aspect
                    let context := fun key =>
                      if key == permitInvestment.investmentLocation then territory key
                      else if key == permitInvestment.domesticEnterprise then
                        partner key form.property
                      else if key == permitInvestment.domesticOrganization then
                        (partner key form.property).and
                          (partner key permitInvestment.domesticEconomicDomain)
                      else .negated
                    -- 直接分类入口接受已核的整体类别；这里分开核经济领域和主体。
                    let investor := fun key =>
                      if key == permitInvestment.investorOrganization then
                        (classify key).and (classify permitInvestment.foreignEconomicDomain)
                      else classify key
                    let proposed := fun key =>
                      if key == form.subject then (action key).and (action permitInvestment.cooperationDomain)
                      else action key
                    permissionFor scope investor law proposed context) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜在中国境内的外国企业和其他外国经济组织以及中外合资经营的企业，都必须遵守中华人民共和国的法律。
  | S entitiesComply source 18 "2"
    -- AI 层级原文：名词短语｜在中国境内的外国企业和其他外国经济组织以及中外合资经营的企业
    | NOUN
      -- AI 层级原文：介词短语·修饰｜在中国境内的
      | ADP .adjunction
        | ADP "在" =>
            model_word within : (FactStatus → FactStatus → FactStatus) := FactStatus.and =>
              { explanation := "境内范围与任一列明的主体资格须同时具备。", value := .term within }
        -- AI 层级原文：名词短语｜中国境内
        | NOUN
          | PROPN "中国" =>
              model_word territory : ObjectId := stateNature.subject.id =>
                { explanation := "与实际境内存在一同核对，不是合作相对方的国别。", value := .term territory }
          | NOUN "境内" =>
              model_word domesticPresence : ObjectId := ⟨"cn.constitution.art18.domesticPresence"⟩ =>
                { explanation := "境内限定共用于三类组织。", value := .term domesticPresence }
        | PART "的" =>
            model_word locatedIn : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) := (fun subject property => ⟨subject, property⟩) =>
              { explanation := "境内地点以中国为参照。", value := .term locatedIn }
      -- AI 层级原文：名词短语｜外国企业和其他外国经济组织以及中外合资经营的企业
      | NOUN
        -- AI 层级原文：名词短语｜外国企业
        | NOUN
          | ADJ "外国" =>
              model_word foreignEnterpriseLink : ObjectId := ⟨"cn.constitution.art18.foreignEnterpriseLink"⟩ =>
                { explanation := "本款第一类组织须具有外国联系。", value := .term foreignEnterpriseLink }
          | NOUN "企业" =>
              model_word foreignEnterprise : ObjectId := ⟨"cn.constitution.art18.foreignEnterprise"⟩ =>
                { explanation := "属于境内适用时的第一类组织。", value := .term foreignEnterprise }
        | CCONJ "和" =>
            model_word foreignEntities : (FactStatus → FactStatus → FactStatus) := FactStatus.or =>
              { explanation := "外国企业和其他外国经济组织分别归类。", value := .term foreignEntities }
        -- AI 层级原文：名词短语｜其他外国经济组织
        | NOUN .conj
          | ADJ "其他" =>
              model_word otherOrganizationCategory : ObjectId := ⟨"cn.constitution.art18.otherForeignOrganizationCategory"⟩ =>
                { explanation := "第一类以外另列经济组织，不包括自然人。", value := .term otherOrganizationCategory }
          | ADJ "外国" =>
              model_word foreignOrganizationLink : ObjectId := ⟨"cn.constitution.art18.foreignOrganizationLink"⟩ =>
                { explanation := "本款第二类组织也须有外国联系。", value := .term foreignOrganizationLink }
          | NOUN "经济" =>
              model_word organizationDomain : ObjectId := publicOwnershipFoundation.economicDomain =>
                { explanation := "限定第二类须为经济组织。", value := .term organizationDomain }
          | NOUN "组织" =>
              model_word otherForeignEconomicOrg : ObjectId := ⟨"cn.constitution.art18.otherForeignEconomicOrg"⟩ =>
                { explanation := "其他外国经济组织是第二类。", value := .term otherForeignEconomicOrg }
        | CCONJ "以及" =>
            model_word includingVentures : (FactStatus → FactStatus → FactStatus) := FactStatus.or =>
              { explanation := "合资经营企业是第三类，不以同时属于前两类为条件。", value := .term includingVentures }
        -- AI 层级原文：名词短语｜中外合资经营的企业
        | NOUN .conj
          -- AI 层级原文：动词短语·修饰｜中外合资经营的
          | VERB .adjunction
            | ADJ "中外" =>
                model_word counterpartCountries : ObjectId := ⟨"cn.constitution.art18.chineseAndForeignJointVenture"⟩ =>
                  { explanation := "合资的双方范围涉及中外，不等同于单一外国企业。", value := .term counterpartCountries }
            | ADJ "合资" =>
                model_word jointCapital : ObjectId := ⟨"cn.constitution.art18.jointCapital"⟩ =>
                  { explanation := "限定合资经营，不能用任意一次合作代替。", value := .term jointCapital }
            | VERB "经营" =>
                model_word jointOperation : ObjectId := ⟨"cn.constitution.art18.jointOperation"⟩ =>
                  { explanation := "共同经营方面，区别于只持有财产。", value := .term jointOperation }
            | PART "的" =>
                model_word jointlyOperated : (FactStatus → FactStatus → FactStatus) := FactStatus.and =>
                  { explanation := "合资与经营共同限定企业，不能仅凭出资认定。", value := .term jointlyOperated }
          | NOUN "企业" =>
              model_word jointVenture : ObjectId := ⟨"cn.constitution.art18.jointVenture"⟩ =>
                { explanation := "在中国境内的中外合资经营企业是第三类。", value := .term jointVenture }
      , { description := "境内限定覆盖三类组织，并列不要求兼具三种身份；这里不列个人。",
          formalization := fun node =>
            model_phrase root_field scope :
              (FactStatus × FactStatus × FactStatus × FactStatus → FactStatus) :=
              (fun (inChina, foreignEnterprise, otherForeignEconomicOrg, jointVenture) =>
                entitiesComply.within inChina (entitiesComply.includingVentures
                  (entitiesComply.foreignEntities foreignEnterprise otherForeignEconomicOrg) jointVenture)) =>
            model_phrase root_field entityFacts :
              ((ObjectId → FactStatus) → FactStatus × FactStatus × FactStatus × FactStatus) :=
              (fun evidence =>
                (evidence entitiesComply.domesticPresence, evidence entitiesComply.foreignEnterprise,
                 evidence entitiesComply.otherForeignEconomicOrg, evidence entitiesComply.jointVenture)) =>
            model_phrase root_field detailedEntities :
              (ObjectId → (ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → FactStatus) →
                FactStatus × FactStatus × FactStatus × FactStatus) :=
              (fun id placed kind =>
                let place := entitiesComply.locatedIn entitiesComply.territory entitiesComply.domesticPresence
                let atHome := placed id place.subject place.property
                let enterprise := kind id entitiesComply.foreignEnterprise entitiesComply.foreignEnterpriseLink
                let economicOrg := (kind id entitiesComply.otherForeignEconomicOrg entitiesComply.foreignOrganizationLink).and
                  (kind id entitiesComply.otherForeignEconomicOrg entitiesComply.organizationDomain)
                let joint := (kind id entitiesComply.jointVenture entitiesComply.counterpartCountries).and
                  (entitiesComply.jointlyOperated (kind id entitiesComply.jointVenture entitiesComply.jointCapital)
                   (kind id entitiesComply.jointVenture entitiesComply.jointOperation))
                (atHome, enterprise, economicOrg, joint)) => node }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜都必须遵守中华人民共和国的法律
    | VERB
      | ADV "都" =>
          model_word allEntities : ScopeQuantifier := .universal =>
            { explanation := "三类境内组织中符合任一类别者均受该义务约束。"
              value := .term allEntities }
      | AUX "必须" =>
          model_word kind : NKind := .duty =>
            { explanation := "设定职责，不是实际合规的事实。", value := .term kind }
      | VERB "遵守" =>
          model_word comply : ObjectId := ⟨"cn.constitution.art18.complianceAction"⟩ =>
            { explanation := "行为是遵守中国法律，职责成立并不表示行为已完成。", value := .term comply }
      -- AI 层级原文：名词短语｜中华人民共和国的法律
      | NOUN
        -- AI 层级原文：名词短语·修饰｜中华人民共和国的
        | NOUN .adjunction
          | PROPN "中华人民共和国" =>
              use_term stateNature.prcTerm =>
                model_word governingState : ObjectId := stateNature.subject.id =>
                  { explanation := "指明须遵守法律的制定法域。", value := .term governingState }
          | PART "的" =>
              model_word lawOf : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) := (fun subject property => ⟨subject, property⟩) =>
                { explanation := "遵守的对象为中华人民共和国的法律。", value := .term lawOf }
        | NOUN "法律" =>
            model_word statute : ObjectId := ⟨"cn.constitution.art18.applicablePRCLaw"⟩ =>
              { explanation := "境内组织依法遵守的是中华人民共和国法律。", value := .term statute }
      , { formalization := fun node =>
            model_phrase root_field rule :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus) NKind FactStatus) :=
              { applies := fun (inScope, listedEntity) => inScope.and listedEntity
                blocked := fun _ => .negated
                effect := entitiesComply.kind } =>
            model_phrase root_field complianceDuty :
              (FactStatus → (ObjectId → FactStatus) → Option (NKind × FactStatus)) :=
              (fun scope evidence => do
                guard (entitiesComply.allEntities == .universal)
                let rule := entitiesComply.rule
                return (rule.effect, rule.activeStatus
                  (scope, entitiesComply.scope (entitiesComply.entityFacts evidence)))) =>
            model_phrase complianceOn :
              (FactStatus → ObjectId → (ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) → NKind × FactStatus × FactStatus) :=
              (fun scope id located classification observes =>
                let rule := entitiesComply.rule
                let law := entitiesComply.lawOf entitiesComply.governingState entitiesComply.statute
                let duty := rule.activeStatus
                   (scope, entitiesComply.scope (entitiesComply.detailedEntities id located classification))
                (rule.effect, duty, duty.and
                  (observes id entitiesComply.comply law.subject law.property))) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜它们的合法的权利和利益受中华人民共和国法律的保护。
  | S protectEntities source 18 "2"
    -- AI 层级原文：名词短语｜它们的合法的权利和利益
    | NOUN
      -- AI 层级原文：名词短语·修饰｜它们的
      | NOUN .adjunction
        | PRON "它们" =>
            model_word root_field entityScope :
              (FactStatus × FactStatus × FactStatus × FactStatus → FactStatus) := entitiesComply.scope =>
                { explanation := "回指本款上一句的三类境内组织，不回指首款的外国个人。",
                  value := .term entityScope }
        | PART "的" =>
            model_word holderScope : (FactStatus → FactStatus → FactStatus) := FactStatus.and =>
              { explanation := "归属于前句主体的权益才在本句范围内。", value := .term holderScope }
      -- AI 层级原文：形容词短语·修饰｜合法的
      | ADJ .adjunction
        | ADJ "合法" =>
            model_word lawfulness : ObjectId := ⟨"cn.constitution.art18.lawfulness"⟩ =>
              { explanation := "合法性限定权利和利益，须分别核实。", value := .term lawfulness }
        | PART "的" =>
            model_word lawfulSubject : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) := (fun subject property => ⟨subject, property⟩) =>
              { explanation := "合法分别限定权利、利益。", value := .term lawfulSubject }
      -- AI 层级原文：名词短语｜权利和利益
      | NOUN
        | NOUN "权利" =>
            model_word lawfulRight : ObjectId := ⟨"cn.constitution.art18.lawfulRight"⟩ =>
              { explanation := "受保护的一类客体。", value := .term lawfulRight }
        | CCONJ "和" =>
            model_word eachObject : (ObjectId → ObjectId → List ObjectId) := (fun right interest => [right, interest]) =>
              { explanation := "两类对象分开核证，一项合法不推出另一项合法。", value := .term eachObject }
        | NOUN "利益" .conj =>
            model_word lawfulInterest : ObjectId := ⟨"cn.constitution.art18.lawfulInterest"⟩ =>
              { explanation := "与权利分开取合法性证据。", value := .term lawfulInterest }
    -- AI 层级原文：动词短语｜受中华人民共和国法律的保护
    | VERB
      | AUX "受" =>
          model_word protectedWhen : (FactStatus → FactStatus → FactStatus) := FactStatus.and =>
            { explanation := "主体属于适用范围且相应权益合法才落入本句保护。", value := .term protectedWhen }
      -- AI 层级原文：名词短语｜中华人民共和国法律的保护
      | NOUN
        -- AI 层级原文：名词短语·修饰｜中华人民共和国法律的
        | NOUN .adjunction
          -- AI 层级原文：名词短语｜中华人民共和国法律
          | NOUN
            | PROPN "中华人民共和国" =>
                use_term stateNature.prcTerm =>
                  model_word protectingState : ObjectId := stateNature.subject.id =>
                    { explanation := "这里只确定保护法源的法域。", value := .term protectingState }
            | NOUN "法律" =>
                model_word statute : ObjectId := ⟨"cn.constitution.art18.protectivePRCLaw"⟩ =>
                  { explanation := "是权益保护的法源。", value := .term statute }
          | PART "的" =>
              model_word protectedBy : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) := (fun subject property => ⟨subject, property⟩) =>
                { explanation := "法律的保护指向中华人民共和国法律。", value := .term protectedBy }
        | NOUN "保护" =>
            model_word protectionKind : NKind := .right =>
              { explanation := "表达受保护的权利，不选择个案救济机关。", value := .term protectionKind }
      , { description := "保护的是回指对象的合法权益，不以本句顶替个案的资格和权利证据。",
          formalization := fun node =>
            model_phrase root_field protection :
              (CnLaw.RulePair.Rule
                (FactStatus × (FactStatus × FactStatus × FactStatus × FactStatus) × FactStatus) NKind FactStatus) :=
              { applies := fun (inScope, target, lawfulInterest) =>
                  protectEntities.protectedWhen (protectEntities.holderScope inScope (entityScope target)) lawfulInterest
                blocked := fun _ => .negated
                effect := protectEntities.protectionKind } =>
            model_phrase root_field protectionFor :
              (FactStatus → (ObjectId → FactStatus) → (ObjectId → ObjectId → FactStatus) →
                List (NKind × ObjectId × FactStatus)) :=
              (fun scope evidence lawful =>
                let rule := protectEntities.protection
                let entity := entitiesComply.entityFacts evidence
                (protectEntities.eachObject protectEntities.lawfulRight protectEntities.lawfulInterest).map fun target =>
                  let item := protectEntities.lawfulSubject target protectEntities.lawfulness
                  (rule.effect, target, rule.activeStatus (scope, entity, lawful item.property item.subject))) =>
            model_phrase protectionOn :
              (FactStatus → ObjectId → (ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                List (NKind × ObjectId × FactStatus)) :=
              (fun scope holder location classify lawful =>
                let rule := protectEntities.protection
                let entity := entitiesComply.detailedEntities holder location classify
                let basis := protectEntities.protectedBy protectEntities.protectingState protectEntities.statute
                (protectEntities.eachObject protectEntities.lawfulRight protectEntities.lawfulInterest).map fun target =>
                  let item := protectEntities.lawfulSubject target protectEntities.lawfulness
                  (rule.effect, target, rule.activeStatus (scope, entity,
                    lawful holder item.subject item.property basis.subject basis.property))) =>
              node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.ForeignInvestment

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«018-ForeignInvestment»

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.ForeignInvestment

private def sentences := article18.reviewProjection.sentences
#guard sentences.length == 18
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 12

private def permit := permitInvestment.model.expected.permit
#guard permit.effect == .permission
#guard permit.activeStatus
  (.established, .established, .negated, .negated, .established, .established,
    .established, .established, .negated, .negated, .negated) == .established
#guard permit.activeStatus
  (.established, .established, .established, .negated, .negated, .established,
    .negated, .undetermined, .established, .negated, .established) == .established
#guard permit.activeStatus
  (.established, .undetermined, .established, .negated, .negated, .established,
    .established, .established, .negated, .negated, .negated) == .undetermined
#guard permit.activeStatus
  (.established, .established, .established, .negated, .negated, .undetermined,
    .established, .established, .negated, .negated, .negated) == .undetermined
#guard permit.activeStatus
  (.established, .established, .established, .negated, .negated, .established,
    .established, .negated, .negated, .negated, .negated) == .negated

private def scope := entitiesComply.model.expected.scope
private def protection := protectEntities.model.expected.protection
#guard scope (.established, .negated, .negated, .established) == .established
#guard scope (.negated, .negated, .established, .established) == .negated
#guard scope (.undetermined, .established, .negated, .negated) == .undetermined
#guard entitiesComply.model.expected.rule.effect == .duty
#guard protection.effect == .right
#guard protection.activeStatus (.established, (.established, .negated, .negated, .established), .established)
  == .established
#guard protection.activeStatus (.established, (.established, .negated, .negated, .negated), .established)
  == .negated
#guard protection.activeStatus (.established, (.established, .established, .negated, .negated), .undetermined)
  == .undetermined

private def investmentAndCooperation (location investLaw cooperationLaw : FactStatus) :=
  permitInvestment.model.expected.permissionFor .established
    (fun id => if id == permitInvestment.foreignRelation || id == permitInvestment.investorPerson
      then .established else .negated)
    (fun act basis => if basis != permitInvestment.investmentLegalBasis then .negated
       else if act == permitInvestment.investment then investLaw else cooperationLaw)
    (fun act => if act == permitInvestment.investment || act == permitInvestment.cooperation
      then .established else .negated)
    (fun id => if id == permitInvestment.investmentLocation then location
      else if id == permitInvestment.domesticOrganization then .established else .negated)

#guard investmentAndCooperation .negated .established .established ==
  [(.permission, permitInvestment.investment, .negated),
   (.permission, permitInvestment.cooperation, .established)]
#guard investmentAndCooperation .established .undetermined .established ==
  [(.permission, permitInvestment.investment, .undetermined),
   (.permission, permitInvestment.cooperation, .established)]
#guard investmentAndCooperation .established .established .undetermined ==
  [(.permission, permitInvestment.investment, .established),
   (.permission, permitInvestment.cooperation, .undetermined)]

private def protectionOfOrganization (loc organization : FactStatus) :=
  protectEntities.model.expected.protectionFor .established
    (fun id => if id == entitiesComply.domesticPresence then loc
      else if id == entitiesComply.otherForeignEconomicOrg then organization else .negated)
    (fun key target => if key != protectEntities.lawfulness then .negated
      else if target == protectEntities.lawfulRight then .established else .undetermined)

#guard protectionOfOrganization .negated .established ==
  [(.right, protectEntities.lawfulRight, .negated), (.right, protectEntities.lawfulInterest, .negated)]
#guard protectionOfOrganization .established .established ==
  [(.right, protectEntities.lawfulRight, .established), (.right, protectEntities.lawfulInterest, .undetermined)]
#guard protectionOfOrganization .established .negated ==
  [(.right, protectEntities.lawfulRight, .negated), (.right, protectEntities.lawfulInterest, .negated)]

#guard permitInvestment.termEntries.any (fun e =>
  e.declaresTerm && e.spelling == "经济合作" && e.source.provision.edition == "1982-12-04")

#guard [entitiesComply.foreignEnterprise, entitiesComply.otherForeignEconomicOrg,
  entitiesComply.jointVenture].all fun category =>
  entitiesComply.model.expected.complianceDuty .established
    (fun id => if id == entitiesComply.domesticPresence || id == category then .established else .negated)
  == some (.duty, .established)
#guard entitiesComply.model.expected.complianceDuty .established
    (fun id => if id == entitiesComply.domesticPresence || id == permitInvestment.investorPerson
      then .established else .negated)
  == some (.duty, .negated)

private def atText (tree : Tree) (path : List Nat) :=
  (tree.atPath? path).map (String.join ∘ Tree.tokens)

#guard (sentences.filter (·.legacyDeclarationKey == `permitInvestment)).all fun row =>
  row.sharedAdjunctAttachments.map (fun edge =>
    (atText row.tree edge.source, atText row.tree edge.target, edge.distribution)) ==
  [(some "依照中华人民共和国法律的规定", some "在中国投资", .distributive),
   (some "依照中华人民共和国法律的规定",
    some "同中国的企业或者其他经济组织进行各种形式的经济合作", .distributive)]

#guard (sentences.filter (·.legacyDeclarationKey == `entitiesComply)).all fun row =>
  row.tree.subtrees.any (fun node => node.children.map (String.join ∘ Tree.tokens) ==
    ["在中国境内的", "外国企业和其他外国经济组织以及中外合资经营的企业"])

private def scopedPermission (partnerLawfulness : FactStatus) :=
  permitInvestment.permissionOn .established
    (fun key => if key == permitInvestment.foreignRelation || key == permitInvestment.investorPerson
      then .established else .negated)
    (fun act issuer statute basis =>
      if issuer == permitInvestment.lawIssuer && statute == permitInvestment.statute &&
        basis == permitInvestment.investmentLegalBasis then
        if act == permitInvestment.investment then .established else partnerLawfulness
      else .negated)
    (fun _ => .established)
    (fun _ => .negated)
    (fun country key aspect =>
      if country == permitInvestment.partnerCountry && key == permitInvestment.domesticOrganization &&
        [permitInvestment.cooperationForm, permitInvestment.domesticEconomicDomain].contains aspect
      then .established else .negated)

#guard scopedPermission .established ==
  [(.permission, permitInvestment.investment, .negated), (.permission, permitInvestment.cooperation, .established)]
#guard scopedPermission .undetermined ==
  [(.permission, permitInvestment.investment, .negated), (.permission, permitInvestment.cooperation, .undetermined)]

private def jointHolder : ObjectId := ⟨"facts.joint-holder"⟩
private def foreignPerson : ObjectId := ⟨"facts.foreign-person"⟩
private def located (id : ObjectId) (whereId : OrgId) (kind : ObjectId) :=
  if id == jointHolder && whereId == entitiesComply.territory && kind == entitiesComply.domesticPresence
  then FactStatus.established else .negated
private def jointClassification (operation : FactStatus) (id kind facet : ObjectId) : FactStatus :=
  if id != jointHolder || kind != entitiesComply.jointVenture then .negated
  else if facet == entitiesComply.counterpartCountries || facet == entitiesComply.jointCapital then .established
  else if facet == entitiesComply.jointOperation then operation else .negated

#guard entitiesComply.complianceOn .established jointHolder located (jointClassification .established)
  (fun _ _ _ _ => .undetermined) == (.duty, .established, .undetermined)
#guard entitiesComply.complianceOn .established jointHolder located (jointClassification .undetermined)
  (fun _ _ _ _ => .established) == (.duty, .undetermined, .undetermined)
#guard protectEntities.protectionOn .established jointHolder located (jointClassification .established)
  (fun id target condition country statute =>
    if id == jointHolder && target == protectEntities.lawfulRight && country == protectEntities.protectingState &&
      condition == protectEntities.lawfulness && statute == protectEntities.statute then .established else .undetermined)
  == [(.right, protectEntities.lawfulRight, .established), (.right, protectEntities.lawfulInterest, .undetermined)]
#guard (protectEntities.protectionOn .established foreignPerson located (jointClassification .established)
  (fun _ _ _ _ _ => .established)).all (·.2.2 == .negated)

#guard sentences.all fun row => String.join (Tree.tokens row.tree) == row.source.quotation
#guard (sentences.filter (·.legacyDeclarationKey == `protectEntities)).all fun row =>
  row.tree.subtrees.any fun node =>
    node.children.map (String.join ∘ Tree.tokens) == ["它们的", "合法的", "权利和利益"]
#guard (sentences.filter (·.legacyDeclarationKey == `permitInvestment)).all fun row =>
  row.tree.subtrees.any (fun node => node.children.map (String.join ∘ Tree.tokens) ==
    ["外国的", "企业和其他经济组织或者个人"]) &&
  row.tree.subtrees.any (fun node => node.children.map (String.join ∘ Tree.tokens) ==
    ["中国的", "企业或者其他经济组织"])

-- 各种不封闭形式，也不替一项具体形式证明合法。
example (eligible allowed : ObjectId → Prop) :
    permitInvestment.allowedForms eligible allowed ↔ ∀ form, eligible form → allowed form := Iff.rfl

private def detailedPermission (foreign sector economicCooperation partner : FactStatus) :=
  permitInvestment.permissionOn .established
    (fun key =>
      if key == permitInvestment.foreignRelation then foreign
      else if key == permitInvestment.investorOrganization then .established
      else if key == permitInvestment.foreignEconomicDomain then sector else .negated)
    (fun _ nation statute basis => if nation == permitInvestment.state &&
      statute == permitInvestment.statute && basis == permitInvestment.investmentLegalBasis
      then .established else .negated)
    (fun key =>
      if key == permitInvestment.cooperationDomain then economicCooperation
      else if [permitInvestment.investment, permitInvestment.cooperation].contains key
        then .established else .negated)
    (fun key => if key == permitInvestment.investmentLocation then .established else .negated)
    (fun country actor form => if country == permitInvestment.state &&
      actor == permitInvestment.domesticEnterprise && form == permitInvestment.cooperationForm
      then partner else .negated)

#guard (detailedPermission .negated .established .established .established).all (·.2.2 == .negated)
#guard (detailedPermission .established .undetermined .established .established).all (·.2.2 == .undetermined)
#guard (detailedPermission .established .established .negated .established).map (·.2.2) ==
  [.established, .negated]
#guard (detailedPermission .established .established .established .undetermined).map (·.2.2) ==
  [.established, .undetermined]
#guard (detailedPermission .established .established .established .established).map (·.2.2) ==
  [.established, .established]

-- 地点、实体、行为、法律都须指向同一被核对象；权利与利益的合法性分开。
#guard entitiesComply.complianceOn .established jointHolder located (jointClassification .established)
  (fun who act nation law => if who == jointHolder && act == entitiesComply.comply &&
    nation == entitiesComply.governingState && law == entitiesComply.statute then .established else .negated)
  == (.duty, .established, .established)
#guard entitiesComply.complianceOn .established jointHolder located (jointClassification .established)
  (fun _ _ _ law => if law == protectEntities.statute then .established else .negated)
  == (.duty, .established, .negated)
#guard protectEntities.protectionOn .established jointHolder located (jointClassification .established)
  (fun id target _ _ _ =>
    if id == jointHolder && target == protectEntities.lawfulInterest then .established else .negated)
  == [(.right, protectEntities.lawfulRight, .negated), (.right, protectEntities.lawfulInterest, .established)]
#guard (protectEntities.protectionOn .established jointHolder located (jointClassification .established)
  (fun id _ _ _ _ => if id == foreignPerson then .established else .undetermined)).all
    (·.2.2 == .undetermined)
CNLAW-END-TESTS -/
