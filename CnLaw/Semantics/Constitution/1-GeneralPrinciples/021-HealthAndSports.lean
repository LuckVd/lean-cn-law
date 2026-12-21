import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«008-CollectiveEconomy»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«019-Education»

/-!
# 宪法总纲：医疗卫生与体育

分别记录发展医疗卫生和医药、支持举办设施、开展卫生活动、保护健康以及体育职责。
支持兴办医疗卫生设施不等于准予营业，也不由医药类别判定具体治疗的效果或准入。
-/
namespace CnLaw.Semantics.Constitution.HealthAndSports

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature popularSovereignty)
open CnLaw.Semantics.Constitution.CollectiveEconomy
open CnLaw.Semantics.Constitution.Education

formalized_article article21
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜国家发展医疗卫生事业，发展现代医药和我国传统医药，鼓励和支持农村集体经济组织、国家企业事业组织和街道组织举办各种医疗卫生设施，开展群众性的卫生活动，保护人民健康。
  | S promotePublicHealth source 21 "1"
    | NOUN "国家" =>
        model_word root_field state : ObjectId := stateNature.subject.id =>
          { explanation := "各项医疗卫生职责和支持政策共用主体；不指定个案执行机关。",
            value := .term state }
    -- AI 层级原文：动词短语｜发展医疗卫生事业，发展现代医药和我国传统医药，鼓励和支持农村集体经济组织、国家企业事业组织和街道组织举办各种医疗卫生设施，开展群众性的卫生活动，保护人民健康
    | VERB
      -- AI 层级原文：动词短语｜发展医疗卫生事业
      | VERB
        | VERB "发展" =>
            model_word developServices : ObjectId := ⟨"cn.constitution.art21.developServices"⟩ =>
              { explanation := "发展医疗卫生事业。", value := .term developServices }
        -- AI 层级原文：名词短语｜医疗卫生事业
        | NOUN export_term healthServicesTerm
          -- AI 层级原文：名词短语｜医疗卫生
          | NOUN
            | NOUN "医疗" =>
                model_word serviceCare : ObjectId := ⟨"cn.constitution.art21.medicalCare"⟩ =>
                  { explanation := "医疗是事业的一个服务方面。", value := .term serviceCare }
            | NOUN "卫生" =>
                model_word serviceHygiene : ObjectId := ⟨"cn.constitution.art21.healthServicesAspect"⟩ =>
                  { explanation := "卫生是事业的另一个方面，不直接认定个案治疗。", value := .term serviceHygiene }
          | NOUN "事业" =>
              model_word healthServices : ObjectId := ⟨"cn.constitution.art21.healthServices"⟩ =>
                { explanation := "医疗卫生事业的发展任务，不直接产生给付资格。",
                  value := .term healthServices }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜发展现代医药和我国传统医药
      | VERB .conj
        | VERB "发展" =>
            model_word developMedicines : ObjectId := ⟨"cn.constitution.art21.developMedicines"⟩ =>
              { explanation := "现代医药、我国传统医药是两个发展对象。", value := .term developMedicines }
        -- AI 层级原文：名词短语｜现代医药和我国传统医药
        | NOUN
          -- AI 层级原文：名词短语｜现代医药
          | NOUN export_term modernMedicineTerm
            | ADJ "现代" =>
                model_word modern : ObjectId := ⟨"cn.constitution.art21.modernMedicineAspect"⟩ =>
                  { explanation := "限定第一项所指医药，不能把现代性质代给另一项。", value := .term modern }
            | NOUN "医药" =>
                model_word modernMedicine : ObjectId := ⟨"cn.constitution.art21.modernMedicine"⟩ =>
                  { explanation := "发展医药的对象之一，和本国传统医药并列。",
                    value := .term modernMedicine }
          | CCONJ "和",
              { explanation := "两项均属发展对象，我国仅限后项。", value := .term (promotePublicHealth.modernMedicine, promotePublicHealth.traditionalMedicine) }
          -- AI 层级原文：名词短语｜我国传统医药
          | NOUN .conj export_term domesticTraditionalMedicineTerm
            | PRON "我国" =>
                model_word domesticTradition : ObjectId := stateNature.subject.id =>
                  { explanation := "只修饰本国传统医药，不修饰现代医药。", value := .term domesticTradition }
            | ADJ "传统" =>
                model_word traditional : ObjectId := ⟨"cn.constitution.art21.traditionalMedicineAspect"⟩ =>
                  { explanation := "限定第二项医药的传统性质。", value := .term traditional }
            | NOUN "医药" =>
                model_word traditionalMedicine : ObjectId := ⟨"cn.constitution.art21.traditionalMedicine"⟩ =>
                  { explanation := "「我国」直接限定此项；并列不代表对任一疗法作同等效果认定。",
                    value := .term traditionalMedicine }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜鼓励和支持农村集体经济组织、国家企业事业组织和街道组织举办各种医疗卫生设施
      | VERB .conj
        -- AI 层级原文：动词短语｜鼓励和支持
        | VERB collect_selected measures
          | VERB "鼓励" =>
              model_word encourageFacilities : ObjectId := ⟨"cn.constitution.art21.encourageFacilities"⟩ =>
                { explanation := "政策上的鼓励；不从此认定设施审批。", value := .term encourageFacilities }
          | CCONJ "和" []
          | VERB "支持" .conj =>
              model_word supportFacilities : ObjectId := ⟨"cn.constitution.art21.supportFacilities"⟩ =>
                { explanation := "与鼓励共用举办设施的从句。", value := .term supportFacilities }
        -- AI 层级原文：从句｜农村集体经济组织、国家企业事业组织和街道组织举办各种医疗卫生设施
        | S
          -- AI 层级原文：名词短语｜农村集体经济组织、国家企业事业组织和街道组织
          | NOUN
            -- AI 层级原文：名词短语｜农村集体经济组织
            | NOUN
              | ADJ "农村" =>
                  model_word ruralScope : ObjectId := ruralOperatingSystem.ruralScope =>
                    { explanation := "复用第八条的农村范围。", value := .term ruralScope }
              | ADJ "集体" =>
                  model_word collectiveScope : ObjectId := ruralOperatingSystem.collectiveScope =>
                    { explanation := "复用集体性质，不把同段的街道组织放入其中。", value := .term collectiveScope }
              | NOUN "经济" =>
                  model_word economicScope : ObjectId := ruralOperatingSystem.economicScope =>
                    { explanation := "限定第一类为经济组织。", value := .term economicScope }
              | NOUN "组织" =>
                  model_word ruralOrganization : ObjectId := boundedRuralRights.participatingOrganization =>
                    { explanation := "第一类承接第八条农村集体经济组织。", value := .term ruralOrganization }
              , { formalization := fun node => use_term boundedRuralRights.ruralCollectiveOrganizationTerm => node }
            | PUNCT "、"
            -- AI 层级原文：名词短语｜国家企业事业组织
            | NOUN .conj
              -- AI 层级原文：名词短语·修饰｜国家
              | NOUN .adjunction
                | NOUN "国家" =>
                    model_word nationalProvider : ObjectId := stateNature.subject.id =>
                      { explanation := "同时限定企业组织和事业组织，不引申为政府机关。", value := .term nationalProvider }
              -- AI 层级原文：名词短语｜企业事业组织
              | NOUN
                -- AI 层级原文：名词短语·修饰｜企业事业
                | NOUN .adjunction collect_selected stateBodies
                  | NOUN "企业" =>
                      model_word enterprise : ObjectId := encourageSocialEducation.enterpriseBranch =>
                        { explanation := "复用第十九条国家企业事业组织的企业侧。", value := .term enterprise }
                  | NOUN "事业" .conj =>
                      model_word institution : ObjectId := encourageSocialEducation.institutionBranch =>
                        { explanation := "复用第十九条的事业侧。", value := .term institution }
                | NOUN "组织" =>
                    model_word stateInstitution : ObjectId := encourageSocialEducation.stateInstitution =>
                      { explanation := "第二类组织承接第十九条的范围。", value := .term stateInstitution }
              , { formalization := fun node => use_term encourageSocialEducation.stateEnterpriseInstitutionTerm => node }
            | CCONJ "和",
                { explanation := "三类举办主体任选其一，非要求共同举办。", value := .term FactStatus.or }
            -- AI 层级原文：名词短语｜街道组织
            | NOUN .conj export_term streetOrganizationsTerm
              | NOUN "街道" =>
                  model_word streetScope : ObjectId := ⟨"cn.constitution.art21.streetScope"⟩ =>
                    { explanation := "限定街道组织，不能凭所在地推定为街道办事处。", value := .term streetScope }
              | NOUN "组织" =>
                  model_word streetOrganization : ObjectId := ⟨"cn.constitution.art21.streetOrganization"⟩ =>
                    { explanation := "组织类型，并非直接指一个街道办事处。", value := .term streetOrganization }
          -- AI 层级原文：动词短语｜举办各种医疗卫生设施
          | VERB
            | VERB "举办" =>
                model_word hostingHealthFacility : ObjectId := ⟨"cn.constitution.art21.hostingHealthFacility"⟩ =>
                  { explanation := "所鼓励的行为是举办各种医疗卫生设施。", value := .term hostingHealthFacility }
            -- AI 层级原文：名词短语｜各种医疗卫生设施
            | NOUN
              | DET "各种",
                  { explanation := "按适用设施种类逐项考察，不限单一种类。", value := .term CnLaw.LegalModel.ScopeQuantifier.universal }
              -- AI 层级原文：名词短语｜医疗卫生
              | NOUN
                | NOUN "医疗" =>
                    model_word facilityCare : ObjectId := promotePublicHealth.serviceCare =>
                      { explanation := "两种鼓励行为均指举办医疗或卫生设施。", value := .term facilityCare }
                | NOUN "卫生" =>
                    model_word facilityHygiene : ObjectId := promotePublicHealth.serviceHygiene =>
                      { explanation := "同一设施须有医疗卫生用途之一。", value := .term facilityHygiene }
              | NOUN "设施" =>
                  model_word facility : ObjectId := ⟨"cn.constitution.art21.healthcareFacility"⟩ =>
                    { explanation := "是举办的客体，医疗卫生是其用途范围。", value := .term facility }
        , { description := "鼓励和支持共同作用于三类组织办设施；街道组织不径行等同于街道办事处。",
            formalization := fun node =>
              model_phrase root_field support :
                (CnLaw.RulePair.Rule
                  (FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
                { applies := fun (inScope, ruralCollective, stateEnterpriseOrInstitution, streetOrg, hostsFacility) =>
                    inScope.and ((ruralCollective.or (stateEnterpriseOrInstitution.or streetOrg)).and hostsFacility)
                  blocked := fun _ => .negated
                  effect := .purpose } =>
              model_phrase root_field supportFor :
                (FactStatus → (ObjectId → FactStatus) → (ObjectId → FactStatus) →
                  List (NKind × ObjectId × FactStatus)) :=
                (fun scope classify conduct =>
                  let rule := promotePublicHealth.support
                  let evidence := (scope, classify promotePublicHealth.ruralOrganization,
                      classify promotePublicHealth.stateInstitution, classify promotePublicHealth.streetOrganization,
                      conduct promotePublicHealth.hostingHealthFacility)
                  promotePublicHealth.measures.map
                    (fun action => (rule.effect, action, rule.activeStatus evidence))) =>
              model_phrase facilitySupportOn :
                (FactStatus → ObjectId → ObjectId → (ObjectId → ObjectId → FactStatus) →
                  (ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                  (ObjectId → ObjectId → ObjectId → FactStatus) → List (NKind × ObjectId × FactStatus)) :=
                (fun scope organizer facility classify hosts usage =>
                  let support := promotePublicHealth.support
                  let actual := hosts organizer facility promotePublicHealth.hostingHealthFacility
                    promotePublicHealth.facility
                  let fits := (usage facility promotePublicHealth.facility promotePublicHealth.facilityCare).or
                    (usage facility promotePublicHealth.facility promotePublicHealth.facilityHygiene)
                  let qualifies := (scope, classify organizer promotePublicHealth.ruralOrganization,
                    classify organizer promotePublicHealth.stateInstitution,
                    classify organizer promotePublicHealth.streetOrganization, actual.and fits)
                  promotePublicHealth.measures.map fun which =>
                    (support.effect, which, support.activeStatus qualifies)) =>
              model_phrase measuresOn :
                (ObjectId → FactStatus → ObjectId → ObjectId → (ObjectId → ObjectId → FactStatus) →
                  (ObjectId → ObjectId → ObjectId → FactStatus) →
                  (ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                  (ObjectId → ObjectId → ObjectId → FactStatus) →
                  (ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                  List (NKind × ObjectId × FactStatus)) :=
                (fun issuer scope provider asset classify linked hosts usage observe =>
                  if issuer != promotePublicHealth.state then [] else
                  let eligible := fun who kind =>
                    if kind == promotePublicHealth.stateInstitution then
                      promotePublicHealth.stateBodies.foldl (fun status branch =>
                        status.or (linked who branch promotePublicHealth.nationalProvider)) FactStatus.negated
                    else classify who kind
                  (facilitySupportOn scope provider asset eligible hosts usage).map fun (kind, action, status) =>
                    (kind, action, status.and (observe issuer action provider asset))) => node }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜开展群众性的卫生活动
      | VERB .conj
        | VERB "开展" =>
            model_word runHealthActivities : ObjectId := ⟨"cn.constitution.art21.runHealthActivities"⟩ =>
              { explanation := "国家开展群众性的卫生活动，独立于上一分句。", value := .term runHealthActivities }
        -- AI 层级原文：名词短语｜群众性的卫生活动
        | NOUN
          -- AI 层级原文：形容词短语·修饰｜群众性的
          | ADJ .adjunction
            | ADJ "群众性" =>
                model_word massParticipation : ObjectId := ⟨"cn.constitution.art21.massParticipation"⟩ =>
                  { explanation := "只限定卫生活动，不前移到举办设施或药品发展。", value := .term massParticipation }
            | PART "的",
                { explanation := "群众性限定卫生活动。", value := .term promotePublicHealth.massParticipation }
          | NOUN "卫生" =>
              model_word activityHygiene : ObjectId := promotePublicHealth.serviceHygiene =>
                { explanation := "国家开展活动的卫生领域。", value := .term activityHygiene }
          | NOUN "活动" =>
              model_word healthActivities : ObjectId := ⟨"cn.constitution.art21.healthActivities"⟩ =>
                { explanation := "国家开展的群众性卫生活动，不是前项所支持的唯一设施类型。",
                  value := .term healthActivities }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜保护人民健康
      | VERB .conj
        | VERB "保护" =>
            model_word protectHealth : ObjectId := ⟨"cn.constitution.art21.protectHealth"⟩ =>
              { explanation := "保护人民健康，不是给付或个案效果。", value := .term protectHealth }
        -- AI 层级原文：名词短语｜人民健康
        | NOUN
          | NOUN "人民" =>
              use_term popularSovereignty.peopleTerm =>
                model_word people : ObjectId := popularSovereignty.holder =>
                  { explanation := "人民是健康的主体，国家是履行职责的主体。", value := .term people }
          | NOUN "健康" =>
              model_word publicHealth : ObjectId := ⟨"cn.constitution.art21.publicHealth"⟩ =>
                { explanation := "保护对象是人民健康；不能由此直接判定个案措施已经实现该目的。",
                  value := .term publicHealth }
      , { description := "「开展」和「保护」仍由国家承接；第二款用同样的排比列举国家职责。"
          formalization := fun node =>
            model_phrase root_field modality : NKind := .duty =>
            model_phrase root_field duties :
              (ObjectId → List (ObjectId × ObjectId)) :=
              (fun actor => if actor == promotePublicHealth.state then
                [(promotePublicHealth.developServices, promotePublicHealth.healthServices),
                 (promotePublicHealth.developMedicines, promotePublicHealth.modernMedicine),
                 (promotePublicHealth.developMedicines, promotePublicHealth.traditionalMedicine),
                 (promotePublicHealth.runHealthActivities, promotePublicHealth.healthActivities),
                 (promotePublicHealth.protectHealth, promotePublicHealth.publicHealth)] else []) =>
            model_phrase healthEvidence :
              (ObjectId → (ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → FactStatus) → List (ObjectId × ObjectId × FactStatus)) :=
              (fun who observe origin => (duties who).map fun (act, target) =>
                let check := observe act target
                let status := if target == promotePublicHealth.healthServices then
                    (check promotePublicHealth.serviceCare).and (check promotePublicHealth.serviceHygiene)
                  else if target == promotePublicHealth.modernMedicine then check promotePublicHealth.modern
                  else if target == promotePublicHealth.traditionalMedicine then
                    (check promotePublicHealth.traditional).and (origin target promotePublicHealth.domesticTradition)
                  else if target == promotePublicHealth.healthActivities then
                    (check promotePublicHealth.activityHygiene).and (check promotePublicHealth.massParticipation)
                  else check promotePublicHealth.people
                (act, target, status)) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家发展体育事业，开展群众性的体育活动，增强人民体质。
  | S promoteSports source 21 "2"
    | NOUN "国家" =>
        model_word state : ObjectId := stateNature.subject.id =>
          { explanation := "体育三项职责共同的法定主体。", value := .term state }
    -- AI 层级原文：动词短语｜发展体育事业，开展群众性的体育活动，增强人民体质
    | VERB
      -- AI 层级原文：动词短语｜发展体育事业
      | VERB
        | VERB "发展" =>
            model_word developSports : ObjectId := ⟨"cn.constitution.art21.developSports"⟩ =>
              { explanation := "发展体育事业。", value := .term developSports }
        -- AI 层级原文：名词短语｜体育事业
        | NOUN export_term sportsServicesTerm
          | NOUN "体育" =>
              model_word sportsDomain : ObjectId := ⟨"cn.constitution.art21.sportsDomain"⟩ =>
                { explanation := "体育事业的领域，不沿用医疗卫生事业。", value := .term sportsDomain }
          | NOUN "事业" =>
              model_word sportServices : ObjectId := ⟨"cn.constitution.art21.sportServices"⟩ =>
                { explanation := "体育事业是第二款独立的职责领域。", value := .term sportServices }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜开展群众性的体育活动
      | VERB .conj
        | VERB "开展" =>
            model_word runSports : ObjectId := ⟨"cn.constitution.art21.runSports"⟩ =>
              { explanation := "群众性的体育活动，与上款的卫生活动不同。", value := .term runSports }
        -- AI 层级原文：名词短语｜群众性的体育活动
        | NOUN
          -- AI 层级原文：形容词短语·修饰｜群众性的
          | ADJ .adjunction
            | ADJ "群众性" =>
                model_word massParticipation : ObjectId := ⟨"cn.constitution.art21.sportsMassParticipation"⟩ =>
                  { explanation := "此处群众性只限定体育活动，不代用卫生活动。", value := .term massParticipation }
            | PART "的",
                { explanation := "群众性限定体育活动。", value := .term promoteSports.massParticipation }
          | NOUN "体育" =>
              model_word activityDomain : ObjectId := promoteSports.sportsDomain =>
                { explanation := "体育活动与培养体质目的关联，非卫生设施。", value := .term activityDomain }
          | NOUN "活动" =>
              model_word sportsActivities : ObjectId := ⟨"cn.constitution.art21.sportsActivities"⟩ =>
                { explanation := "群众性在本款限定体育活动，不复用上款卫生活动的对象。",
                  value := .term sportsActivities }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜增强人民体质
      | VERB .conj
        | VERB "增强" =>
            model_word strengthenPhysique : ObjectId := ⟨"cn.constitution.art21.strengthenPhysique"⟩ =>
              { explanation := "目标是人民体质，不断言个体已达标。", value := .term strengthenPhysique }
        -- AI 层级原文：名词短语｜人民体质
        | NOUN
          | NOUN "人民" =>
              use_term popularSovereignty.peopleTerm =>
                model_word people : ObjectId := popularSovereignty.holder =>
                  { explanation := "人民是体质的主体，国家是履行职责的主体。", value := .term people }
          | NOUN "体质" =>
              model_word physique : ObjectId := ⟨"cn.constitution.art21.physique"⟩ =>
                { explanation := "第三项以增强人民体质为目标，不推出具体公民的结果。",
                  value := .term physique }
      , { formalization := fun node =>
            model_phrase root_field modality : NKind := .duty =>
            model_phrase root_field duties :
              (ObjectId → List (ObjectId × ObjectId)) :=
              (fun actor => if actor == promoteSports.state then
                [(promoteSports.developSports, promoteSports.sportServices),
                 (promoteSports.runSports, promoteSports.sportsActivities),
                 (promoteSports.strengthenPhysique, promoteSports.physique)] else []) =>
            model_phrase publicSportsScope :
              (ObjectId → (ObjectId → ObjectId → ObjectId → FactStatus) → Option (NKind × FactStatus)) :=
              (fun actor evidence => if actor == promoteSports.state then
                some (promoteSports.modality, evidence promoteSports.runSports promoteSports.sportsActivities
                  promoteSports.massParticipation) else none) =>
            model_phrase sportsEvidence :
              (ObjectId → (ObjectId → ObjectId → ObjectId → FactStatus) → List (ObjectId × ObjectId × FactStatus)) :=
              (fun who observe => (duties who).map fun (act, target) =>
                let check := observe act target
                let status := if target == promoteSports.sportServices then check promoteSports.sportsDomain
                  else if target == promoteSports.sportsActivities then
                    (check promoteSports.activityDomain).and (check promoteSports.massParticipation)
                  else check promoteSports.people
                (act, target, status)) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.HealthAndSports

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«021-HealthAndSports»

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.CollectiveEconomy
open CnLaw.Semantics.Constitution.Education
open CnLaw.Semantics.Constitution.HealthAndSports

private def sentences := article21.reviewProjection.sentences
#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "1")).length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 6

private def health := promotePublicHealth.model.expected
private def sport := promoteSports.model.expected
#guard health.modality == .duty
#guard sport.modality == .duty
#guard promotePublicHealth.modernMedicine != promotePublicHealth.traditionalMedicine
#guard promotePublicHealth.healthActivities != promoteSports.sportsActivities

#guard health.support.effect == .purpose
#guard health.support.activeStatus (.established, .established, .negated, .negated, .established)
  == .established
#guard health.support.activeStatus (.established, .negated, .established, .negated, .established)
  == .established
#guard health.support.activeStatus (.established, .negated, .negated, .established, .established)
  == .established
#guard health.support.activeStatus (.established, .negated, .negated, .undetermined, .established)
  == .undetermined
#guard health.support.activeStatus (.established, .established, .negated, .negated, .negated)
  == .negated

private def facilities (category : ObjectId) (hosts : FactStatus) :=
  health.supportFor .established (fun id => if category == id then .established else .negated)
    (fun id => if id == promotePublicHealth.hostingHealthFacility then hosts else .negated)

#guard [boundedRuralRights.participatingOrganization, encourageSocialEducation.stateInstitution,
        promotePublicHealth.streetOrganization].all fun category =>
  facilities category .established ==
    [(.purpose, promotePublicHealth.encourageFacilities, .established),
     (.purpose, promotePublicHealth.supportFacilities, .established)]
#guard facilities promotePublicHealth.streetOrganization .undetermined ==
  [(.purpose, promotePublicHealth.encourageFacilities, .undetermined),
   (.purpose, promotePublicHealth.supportFacilities, .undetermined)]
#guard facilities promotePublicHealth.healthActivities .established ==
  [(.purpose, promotePublicHealth.encourageFacilities, .negated),
   (.purpose, promotePublicHealth.supportFacilities, .negated)]
#guard health.duties promotePublicHealth.state ==
  [(promotePublicHealth.developServices, promotePublicHealth.healthServices),
   (promotePublicHealth.developMedicines, promotePublicHealth.modernMedicine),
   (promotePublicHealth.developMedicines, promotePublicHealth.traditionalMedicine),
   (promotePublicHealth.runHealthActivities, promotePublicHealth.healthActivities),
   (promotePublicHealth.protectHealth, promotePublicHealth.publicHealth)]
#guard (sport.duties promotePublicHealth.state).map (·.2) ==
  [promoteSports.sportServices, promoteSports.sportsActivities, promoteSports.physique]

private def organizer : ObjectId := ⟨"case.neighborhood-organization"⟩
private def clinic : ObjectId := ⟨"case.clinic"⟩
private def testFacilitySupport (classified : ObjectId) (typeEvidence : FactStatus) :=
  promotePublicHealth.facilitySupportOn .established organizer clinic
    (fun who kind => if who == organizer && kind == promotePublicHealth.streetOrganization
      then .established else .negated)
    (fun who asset act category =>
      if who == organizer && asset == clinic && act == promotePublicHealth.hostingHealthFacility &&
         category == promotePublicHealth.facility then .established else .negated)
    (fun asset category use => if asset == classified && category == promotePublicHealth.facility &&
      use == promotePublicHealth.facilityHygiene then typeEvidence else .negated)

#guard (testFacilitySupport clinic .established).all (·.2.2 == .established)
#guard (testFacilitySupport clinic .undetermined).all (·.2.2 == .undetermined)
#guard (testFacilitySupport organizer .established).all (·.2.2 == .negated)
#guard promoteSports.publicSportsScope promoteSports.state
  (fun act target style => if act == promoteSports.runSports && target == promoteSports.sportsActivities &&
    style == promoteSports.massParticipation then .established else .negated) == some (.duty, .established)

#guard sentences.all fun row => String.join (Tree.tokens row.tree) == row.source.quotation

private def containsGroup (tree : Tree) (text : String) (parts : List String) : Bool :=
  tree.subtrees.any fun node =>
    String.join (Tree.tokens node) == text &&
    node.children.map (fun child => String.join (Tree.tokens child)) == parts

#guard (sentences.filter (·.source.provision.paragraph == "1")).all fun row =>
  containsGroup row.tree "群众性的卫生活动" ["群众性的", "卫生", "活动"] &&
  containsGroup row.tree "现代医药和我国传统医药" ["现代医药", "和", "我国传统医药"] &&
  containsGroup row.tree "农村集体经济组织、国家企业事业组织和街道组织举办各种医疗卫生设施"
    ["农村集体经济组织、国家企业事业组织和街道组织", "举办各种医疗卫生设施"]
#guard (sentences.filter (·.source.provision.paragraph == "2")).all fun row =>
  containsGroup row.tree "群众性的体育活动" ["群众性的", "体育", "活动"]

open promotePublicHealth in
#guard (healthEvidence state
    (fun _ _ key => if key == massParticipation then .undetermined else .established)
    (fun _ _ => .established)).filter (·.2.2 != .established) ==
  [(runHealthActivities, healthActivities, .undetermined)]
open promotePublicHealth in
#guard (healthEvidence state (fun _ _ _ => .established)
    (fun target country => if target == traditionalMedicine && country == state
      then .undetermined else .negated)).filter (·.2.2 != .established) ==
  [(developMedicines, traditionalMedicine, .undetermined)]
open promotePublicHealth in
#guard (healthEvidence state
    (fun act obj key => if act == developServices && obj == healthServices && key == serviceHygiene
      then .negated else .established)
    (fun _ _ => .established)).filter (·.2.2 != .established) ==
  [(developServices, healthServices, .negated)]
open promoteSports in
#guard (sportsEvidence state (fun _ _ key => if key == GeneralPrinciple.popularSovereignty.holder
    then .undetermined else .established)).filter (·.2.2 != .established) ==
  [(strengthenPhysique, physique, .undetermined)]
#guard (health.duties ⟨"other"⟩).isEmpty && (sport.duties ⟨"other"⟩).isEmpty

open promotePublicHealth in
private def observedMeasures (authority : OrgId) (branch : ObjectId) (missing : ObjectId) :=
  measuresOn authority .established organizer clinic (fun _ _ => .negated)
    (fun who kind country =>
      if who == organizer && kind == branch && country == state then .established else .negated)
    (fun who asset act target => if who == organizer && asset == clinic &&
      act == hostingHealthFacility && target == facility then .established else .negated)
    (fun asset target key => if asset == clinic && target == facility && key == facilityCare
      then .established else .negated)
    (fun issuer act who asset =>
      if issuer != state || who != organizer || asset != clinic then .negated
      else if act == missing then .undetermined else .established)

open promotePublicHealth in
#guard [enterprise, institution].all fun branch =>
  [encourageFacilities, supportFacilities].all fun missing =>
    let results := observedMeasures state branch missing
    results.map (·.2.1) == [encourageFacilities, supportFacilities] &&
    results.filter (·.2.2 != .established) == [(.purpose, missing, .undetermined)]
open promotePublicHealth in
#guard (observedMeasures ⟨"other"⟩ institution supportFacilities).isEmpty &&
  (observedMeasures state healthActivities encourageFacilities).all (·.2.2 == .negated)
CNLAW-END-TESTS -/
