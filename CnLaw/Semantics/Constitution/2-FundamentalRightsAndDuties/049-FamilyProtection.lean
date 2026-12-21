import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«025-PopulationPolicy»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«046-EducationRights»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«048-EqualRights»

/-!
# 婚姻家庭保护及家庭成员的义务

亲子关系按父母在前、子女在后取证。未成年、成年分别取证，不从一项缺证推定另一项。
两项禁令核具体行为，不推定已经违法或应受何种处罚。
-/

namespace CnLaw.Semantics.Constitution.FamilyProtection

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.PopulationPolicy (populationPolicy)
open CnLaw.Semantics.Constitution.EducationRights (cultivateFullDevelopment)
open CnLaw.Semantics.Constitution.EqualRights (equalLifeRights)

formalized_article article49
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜婚姻、家庭、母亲和儿童受国家的保护。
  | S protectFamily source 49 "1"
    -- AI 层级原文：名词短语｜婚姻、家庭、母亲和儿童
    | NOUN collect_selected protectedGroups
      | NOUN "婚姻" export_term marriageTerm =>
          model_word marriage : ObjectId := ⟨"cn.constitution.art49.marriage"⟩ =>
            { explanation := "与家庭并列的保护对象。", value := .term marriage }
      | PUNCT "、"
      | NOUN "家庭" .conj export_term familyTerm =>
          model_word family : ObjectId := ⟨"cn.constitution.art49.family"⟩ =>
            { explanation := "保护家庭本身，区别于家庭生活领域的平等。", value := .term family }
      | PUNCT "、"
      | NOUN "母亲" .conj export_term motherTerm =>
          model_word mother : ObjectId := ⟨"cn.constitution.art49.mother"⟩ =>
            { explanation := "母亲是单独列举的保护对象。", value := .term mother }
      | CCONJ "和" =>
          ClauseTree.word { explanation := "连接最后两项。", value := .term protectFamily.protectedGroups }
      | NOUN "儿童" .conj export_term childrenTerm =>
          model_word children : ObjectId := cultivateFullDevelopment.children =>
            { explanation := "沿用第四十六条的儿童，不与亲子关系中的子女混同。", value := .term children }
    -- AI 层级原文：动词短语｜受国家的保护
    | VERB
      | VERB "受",
        { explanation := "前列四项都是受保护对象。", value := .term protectFamily.protection }
      -- AI 层级原文：名词短语｜国家的保护
      | NOUN
        -- AI 层级原文：名词短语·修饰｜国家的
        | NOUN .adjunction
          | NOUN "国家" =>
              model_word state : ObjectId := stateNature.subject.id =>
                { explanation := "保护职责归于国家。", value := .term state }
          | PART "的",
            { explanation := "限定保护的主体。", value := .term protectFamily.state }
        | NOUN "保护" =>
            model_word protection : NKind := .duty =>
              { explanation := "国家承担保护职责。", value := .term protection }
      , { formalization := fun node =>
          model_phrase root_field protectionRule : (CnLaw.RulePair.Rule (FactStatus × (ObjectId → FactStatus)) (NKind × List ObjectId) FactStatus) :=
            { applies := fun (scope, actor) => scope.and (actor protectFamily.state)
              blocked := fun _ => .negated
              effect := (protectFamily.protection, protectFamily.protectedGroups) } =>
          model_phrase protectionAt :=
            (fun (event : ObjectId) (scope : FactStatus) (actor : ObjectId → FactStatus)
                (observed : ObjectId → ObjectId → ObjectId → FactStatus) =>
              protectionRule.effect.2.map fun target =>
                (target, protectionRule.activeStatus (scope, actor), observed event state target)) => node }
    | PUNCT "。"
  -- AI 层级原文：句子｜夫妻双方有实行计划生育的义务。
  | S spousalPlanning source 49 "2"
    -- AI 层级原文：名词短语｜夫妻双方
    | NOUN
      | NOUN "夫妻" export_term spousesTerm =>
          model_word spouses : ObjectId := ⟨"cn.constitution.art49.spouses"⟩ =>
            { explanation := "配偶关系须由个案证据确定。", value := .term spouses }
      | NUM "双方" =>
          model_word both : Nat := 2 =>
            { explanation := "分别核对每一方，不以一方行为替代另一方。", value := .term both }
    -- AI 层级原文：动词短语｜有实行计划生育的义务
    | VERB
      | VERB "有",
        { explanation := "将义务归于双方。", value := .term spousalPlanning.planningDuty }
      -- AI 层级原文：名词短语｜实行计划生育的义务
      | NOUN
        -- AI 层级原文：动词短语·修饰｜实行计划生育的
        | VERB .adjunction
          -- AI 层级原文：动词短语｜实行计划生育
          | VERB
            | VERB "实行" =>
                model_word practice : ObjectId := ⟨"cn.constitution.art49.practice"⟩ =>
                  { explanation := "夫妻实行，与国家推行是不同的行为。", value := .term practice }
            | NOUN "计划生育" =>
                use_term populationPolicy.familyPlanningTerm =>
                  model_word policy : ObjectId := populationPolicy.policy =>
                    { explanation := "沿用第二十五条的政策对象。", value := .term policy }
          | PART "的",
            { explanation := "限定义务内容。", value := .term spousalPlanning.practice }
        | NOUN "义务" =>
            model_word planningDuty : NKind := .duty =>
              { explanation := "未规定具体生育数量或处罚。", value := .term planningDuty }
      , { formalization := fun node =>
          model_phrase root_field planningRule : (CnLaw.RulePair.Rule (FactStatus × FactStatus) (NKind × ObjectId × ObjectId) FactStatus) :=
            { applies := fun (scope, married) => scope.and married
              blocked := fun _ => .negated
              effect := (spousalPlanning.planningDuty, spousalPlanning.practice, spousalPlanning.policy) } =>
          model_phrase planningAt :=
            (fun (event first second : ObjectId) (scope : FactStatus)
                (relation : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
                (observed : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) =>
              let parties := [first, second]
              let married := if parties.eraseDups.length == both then relation event spouses first second else .negated
              parties.map fun person =>
                (person, planningRule.activeStatus (scope, married), observed event person practice policy)) => node }
    | PUNCT "。"
  -- AI 层级原文：句子｜父母有抚养教育未成年子女的义务，成年子女有赡养扶助父母的义务。
  | S familyCare source 49 "3"
    -- AI 层级原文：动词短语｜父母有抚养教育未成年子女的义务
    | VERB
      | NOUN "父母" export_term parentTerm =>
          model_word parent : ObjectId := ⟨"cn.constitution.art49.parent"⟩ =>
            { explanation := "以对应亲子关系确定父母。", value := .term parent }
      -- AI 层级原文：动词短语｜有抚养教育未成年子女的义务
      | VERB
        | VERB "有",
          { explanation := "义务归于本分句主语。", value := .term familyCare.raiseDuty }
        -- AI 层级原文：名词短语｜抚养教育未成年子女的义务
        | NOUN
          -- AI 层级原文：动词短语·修饰｜抚养教育未成年子女的
          | VERB .adjunction
            -- AI 层级原文：动词短语｜抚养教育未成年子女
            | VERB
              -- AI 层级原文：动词短语｜抚养教育
              | VERB collect_selected careSteps
                | VERB "抚养" =>
                    model_word nurture : ObjectId := ⟨"cn.constitution.art49.nurture"⟩ =>
                      { explanation := "抚养义务单独核对。", value := .term nurture }
                | VERB "教育" .conj =>
                    model_word educate : ObjectId := ⟨"cn.constitution.art49.educate"⟩ =>
                      { explanation := "教育义务单独核对。", value := .term educate }
              -- AI 层级原文：名词短语｜未成年子女
              | NOUN
                | ADJ "未成年" .amod =>
                    model_word minor : ObjectId := ⟨"cn.constitution.art49.minor"⟩ =>
                      { explanation := "仅限定本分句的子女。", value := .term minor }
                | NOUN "子女" export_term childTerm =>
                    model_word child : ObjectId := ⟨"cn.constitution.art49.child"⟩ =>
                      { explanation := "子女由亲子关系确定，不等同于儿童。", value := .term child }
            | PART "的",
              { explanation := "两项行为均属义务内容。", value := .term familyCare.careSteps }
          | NOUN "义务" =>
              model_word raiseDuty : NKind := .duty =>
                { explanation := "本分句的法定义务。", value := .term raiseDuty }
      , { formalization := fun node =>
          model_phrase root_field raiseRule : (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus) (NKind × List ObjectId) FactStatus) :=
            { applies := fun (scope, kin, status) => scope.and (kin.and status)
              blocked := fun _ => .negated
              effect := (familyCare.raiseDuty, familyCare.careSteps) } =>
          model_phrase raiseAt :=
            (fun (event parentId childId : ObjectId) (scope : FactStatus)
                (kin : ObjectId → ObjectId → ObjectId → FactStatus)
                (age : ObjectId → ObjectId → ObjectId → FactStatus)
                (observed : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) =>
              let due := raiseRule.activeStatus (scope, kin event parentId childId, age event childId minor)
              raiseRule.effect.2.map fun step => (step, due, observed event parentId step childId)) => node }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜成年子女有赡养扶助父母的义务
    | VERB .conj
      -- AI 层级原文：名词短语｜成年子女
      | NOUN
        | ADJ "成年" .amod =>
            model_word adult : ObjectId := ⟨"cn.constitution.art49.adult"⟩ =>
              { explanation := "仅限定本分句的子女。", value := .term adult }
        | NOUN "子女" =>
            use_term familyCare.childTerm =>
              model_word adultChild : ObjectId := familyCare.child =>
                { explanation := "子女由亲子关系确定，不等同于儿童。", value := .term adultChild }
      -- AI 层级原文：动词短语｜有赡养扶助父母的义务
      | VERB
        | VERB "有",
          { explanation := "义务归于本分句主语。", value := .term familyCare.supportDuty }
        -- AI 层级原文：名词短语｜赡养扶助父母的义务
        | NOUN
          -- AI 层级原文：动词短语·修饰｜赡养扶助父母的
          | VERB .adjunction
            -- AI 层级原文：动词短语｜赡养扶助父母
            | VERB
              -- AI 层级原文：动词短语｜赡养扶助
              | VERB collect_selected supportSteps
                | VERB "赡养" =>
                    model_word maintain : ObjectId := ⟨"cn.constitution.art49.maintain"⟩ =>
                      { explanation := "赡养义务单独核对。", value := .term maintain }
                | VERB "扶助" .conj =>
                    model_word assist : ObjectId := ⟨"cn.constitution.art49.assist"⟩ =>
                      { explanation := "扶助义务单独核对。", value := .term assist }
              | NOUN "父母" =>
                  use_term familyCare.parentTerm =>
                    model_word recipient : ObjectId := familyCare.parent =>
                      { explanation := "以对应亲子关系确定父母。", value := .term recipient }
            | PART "的",
              { explanation := "两项行为均属义务内容。", value := .term familyCare.supportSteps }
          | NOUN "义务" =>
              model_word supportDuty : NKind := .duty =>
                { explanation := "本分句的法定义务。", value := .term supportDuty }
      , { formalization := fun node =>
          model_phrase root_field supportRule : (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus) (NKind × List ObjectId) FactStatus) :=
            { applies := fun (scope, kin, status) => scope.and (kin.and status)
              blocked := fun _ => .negated
              effect := (familyCare.supportDuty, familyCare.supportSteps) } =>
          model_phrase supportAt :=
            (fun (event childId parentId : ObjectId) (scope : FactStatus)
                (kin : ObjectId → ObjectId → ObjectId → FactStatus)
                (age : ObjectId → ObjectId → ObjectId → FactStatus)
                (observed : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) =>
              let due := supportRule.activeStatus (scope, kin event parentId childId, age event childId adult)
              supportRule.effect.2.map fun step => (step, due, observed event childId step parentId)) => node }
    | PUNCT "。"
  -- AI 层级原文：句子｜禁止破坏婚姻自由，禁止虐待老人、妇女和儿童。
  | S familyProhibitions source 49 "4"
    -- AI 层级原文：动词短语｜禁止破坏婚姻自由
    | VERB
      | VERB "禁止" =>
          model_word disruptBan : NKind := .prohibition =>
            { explanation := "仅支配后接的行为和对象。", value := .term disruptBan }
      -- AI 层级原文：动词短语｜破坏婚姻自由
      | VERB
        | VERB "破坏" =>
            model_word disrupt : ObjectId := ⟨"cn.constitution.art49.disrupt"⟩ =>
              { explanation := "由具体行为证据确定。", value := .term disrupt }
        -- AI 层级原文：名词短语｜婚姻自由
        | NOUN export_term marriageFreedomTerm
          | NOUN "婚姻" .nmod =>
              use_term protectFamily.marriageTerm =>
                model_word marriage : ObjectId := protectFamily.marriage =>
                  { explanation := "限定自由的领域。", value := .term marriage }
          | NOUN "自由" =>
              model_word marriageFreedom : ObjectId := ⟨"cn.constitution.art49.marriageFreedom"⟩ =>
                { explanation := "破坏行为的对象是婚姻自由。", value := .term marriageFreedom }
      , { formalization := fun node =>
          model_phrase root_field disruptRule : (CnLaw.RulePair.Rule (FactStatus × FactStatus) (NKind × ObjectId × List ObjectId) FactStatus) :=
            { applies := fun (scope, act) => scope.and act
              blocked := fun _ => .negated
              effect := (familyProhibitions.disruptBan, familyProhibitions.disrupt, [familyProhibitions.marriageFreedom]) } =>
          model_phrase disruptAt :=
            (fun (event actor target : ObjectId) (scope : FactStatus)
                (observed : ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) =>
              let (_, action, groups) := disruptRule.effect
              groups.map fun group =>
                (group, disruptRule.activeStatus (scope, observed event actor action target group))) => node }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜禁止虐待老人、妇女和儿童
    | VERB .conj
      | VERB "禁止" =>
          model_word abuseBan : NKind := .prohibition =>
            { explanation := "仅支配后接的行为和对象。", value := .term abuseBan }
      -- AI 层级原文：动词短语｜虐待老人、妇女和儿童
      | VERB
        | VERB "虐待" =>
            model_word abuse : ObjectId := ⟨"cn.constitution.art49.abuse"⟩ =>
              { explanation := "由具体行为证据确定。", value := .term abuse }
        -- AI 层级原文：名词短语｜老人、妇女和儿童
        | NOUN collect_selected victims
          | NOUN "老人" export_term elderlyTerm =>
              model_word elderly : ObjectId := ⟨"cn.constitution.art49.elderly"⟩ =>
                { explanation := "老人独立列举，不预设年龄界线。", value := .term elderly }
          | PUNCT "、"
          | NOUN "妇女" .conj =>
              use_term equalLifeRights.womenTerm =>
                model_word women : ObjectId := equalLifeRights.women =>
                  { explanation := "沿用第四十八条妇女。", value := .term women }
          | CCONJ "和" =>
              ClauseTree.word { explanation := "连接最后两项。", value := .term familyProhibitions.victims }
          | NOUN "儿童" .conj =>
              use_term protectFamily.childrenTerm =>
                model_word children : ObjectId := protectFamily.children =>
                  { explanation := "与首款儿童同义。", value := .term children }
      , { formalization := fun node =>
          model_phrase root_field abuseRule : (CnLaw.RulePair.Rule (FactStatus × FactStatus) (NKind × ObjectId × List ObjectId) FactStatus) :=
            { applies := fun (scope, act) => scope.and act
              blocked := fun _ => .negated
              effect := (familyProhibitions.abuseBan, familyProhibitions.abuse, familyProhibitions.victims) } =>
          model_phrase abuseAt :=
            (fun (event actor target : ObjectId) (scope : FactStatus)
                (observed : ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) =>
              let (_, action, groups) := abuseRule.effect
              groups.map fun group =>
                (group, abuseRule.activeStatus (scope, observed event actor action target group))) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.FamilyProtection

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«049-FamilyProtection»
import CnLawNational.N.Constitution.S001.Part001

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.FamilyProtection
private def sentences := article49.reviewProjection.sentences
#guard sentences.length == 24
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
open PopulationPolicy
open CnLawNational.N.Constitution.S001

#guard sentences.all fun row =>
  let groups := row.tree.subtrees.map fun n => n.children.map (String.join ∘ Tree.tokens)
  match row.source.provision.paragraph with
  | "1" => groups.contains ["婚姻","、","家庭","、","母亲","和","儿童"] &&
           groups.contains ["受","国家的保护"]
  | "2" => groups.contains ["夫妻","双方"] && groups.contains ["实行","计划生育"]
  | "3" => groups.contains ["父母","有抚养教育未成年子女的义务"] &&
           groups.contains ["成年子女","有赡养扶助父母的义务"] &&
           groups.contains ["抚养教育","未成年子女"] && groups.contains ["赡养扶助","父母"]
  | "4" => groups.contains ["破坏","婚姻自由"] && groups.contains ["虐待","老人、妇女和儿童"]
  | _ => false

private def national49 := i_113.rules ++ i_114.rules ++ i_115.rules ++ i_116.rules
#guard national49.map (·.kind) ==
  [protectFamily.model.expected.protectionRule.effect.1, spousalPlanning.model.expected.planningRule.effect.1,
   familyCare.model.expected.raiseRule.effect.1, familyCare.model.expected.supportRule.effect.1,
   familyProhibitions.model.expected.disruptRule.effect.1, familyProhibitions.model.expected.abuseRule.effect.1]
#guard [i_113.rules, i_114.rules, i_115.rules, i_116.rules].map
  (fun rs => String.intercalate "，" (rs.map (·.quote))) == (sentences.map (·.source.quotation)).eraseDups

private def event49 : ObjectId := ⟨"event"⟩
private def one49 : ObjectId := ⟨"person1"⟩
private def two49 : ObjectId := ⟨"person2"⟩
private def known49 (ok : Bool) : FactStatus := if ok then .established else .undetermined
private def statuses49 : List FactStatus := [.established,.undetermined,.negated]
private def state49 (org : OrgId) := known49 (org == GeneralPrinciple.stateNature.subject.id)
#guard protectFamily.protectedGroups ==
  [protectFamily.marriage,protectFamily.family,protectFamily.mother,EducationRights.cultivateFullDevelopment.children]
#guard protectFamily.protectionAt event49 .established state49
    (fun e s t => (state49 s).and (known49 (e == event49 && t == protectFamily.mother))) ==
  protectFamily.protectedGroups.map fun t => (t, .established, known49 (t == protectFamily.mother))
#guard (protectFamily.protectionAt event49 .established (fun _ => .negated)
    (fun _ _ _ => .undetermined)).all (·.2.1 == .negated)

#guard spousalPlanning.policy == populationPolicy.policy && spousalPlanning.practice != populationPolicy.promote
#guard populationPolicy.model.expected.modality == .purpose && spousalPlanning.planningDuty == .duty
private def planning49 (other action : ObjectId) :=
  spousalPlanning.planningAt event49 one49 other .established
    (fun e rel a b => known49 (e == event49 && rel == spousalPlanning.spouses && a == one49 && b == two49))
    (fun e who step obj => known49 (e == event49 && who == one49 && step == action && obj == populationPolicy.policy))
#guard planning49 two49 spousalPlanning.practice ==
  [(one49,.established,.established),(two49,.established,.undetermined)]
#guard (planning49 two49 populationPolicy.promote).all (·.2.2 == .undetermined)
#guard (planning49 one49 spousalPlanning.practice).all (·.2.1 == .negated)
#guard (planning49 event49 spousalPlanning.practice).all (·.2.1 == .undetermined)

private def kin49 (e p c : ObjectId) := known49 (e == event49 && p == one49 && c == two49)
private def age49 (key : ObjectId) (status : FactStatus) (e who criterion : ObjectId) :=
  if e == event49 && who == two49 && criterion == key then status else .undetermined
private def care49 (e actor step recipient : ObjectId) :=
  known49 (e == event49 && ((actor == one49 && step == familyCare.nurture && recipient == two49) ||
    (actor == two49 && step == familyCare.assist && recipient == one49)))
#guard familyCare.minor != familyCare.adult && familyCare.child == familyCare.adultChild &&
  familyCare.parent == familyCare.recipient && familyCare.child != protectFamily.children
#guard statuses49.all fun s =>
  familyCare.raiseAt event49 one49 two49 .established kin49 (age49 familyCare.minor s) care49 ==
    [(familyCare.nurture,s,.established),(familyCare.educate,s,.undetermined)] &&
  familyCare.supportAt event49 two49 one49 .established kin49 (age49 familyCare.adult s) care49 ==
    [(familyCare.maintain,s,.undetermined),(familyCare.assist,s,.established)]
#guard (familyCare.raiseAt event49 two49 one49 .established kin49
    (fun _ _ _ => .established) care49).all (·.2 == (.undetermined,.undetermined))
#guard (familyCare.supportAt event49 one49 two49 .established kin49
    (fun _ _ _ => .established) care49).all (·.2 == (.undetermined,.undetermined))
#guard (familyCare.raiseAt event49 one49 two49 .established kin49
    (age49 familyCare.adult .established) care49).all (·.2.1 == .undetermined)
#guard (familyCare.supportAt event49 two49 one49 .established kin49
    (age49 familyCare.minor .established) care49).all (·.2.1 == .undetermined)

private def harm49 (e actor act target group : ObjectId) :=
  known49 (e == event49 && actor == one49 && act == familyProhibitions.abuse &&
    target == two49 && group == EqualRights.equalLifeRights.women)
#guard familyProhibitions.abuseAt event49 one49 two49 .established harm49 ==
  [(familyProhibitions.elderly,.undetermined),(EqualRights.equalLifeRights.women,.established),
   (protectFamily.children,.undetermined)]
#guard (familyProhibitions.abuseAt event49 two49 one49 .established harm49).all (·.2 == .undetermined)
#guard familyProhibitions.disruptAt event49 one49 two49 .established harm49 ==
  [(familyProhibitions.marriageFreedom,.undetermined)]
#guard familyProhibitions.disruptAt event49 one49 two49 .established
  (fun e a step t k => known49 (e == event49 && a == one49 && step == familyProhibitions.disrupt &&
    t == two49 && k == familyProhibitions.marriageFreedom)) == [(familyProhibitions.marriageFreedom,.established)]
CNLAW-END-TESTS -/
