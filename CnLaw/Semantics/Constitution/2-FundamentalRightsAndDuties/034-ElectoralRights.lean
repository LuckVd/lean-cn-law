import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«033-CitizenshipAndRights»

/-!
# 宪法第二章：选举权和被选举权

年满十八周岁限定主体；不分各项属性修饰两种权利的享有。
分号后的依法剥夺政治权利是例外，不是另一项授权。
-/
namespace CnLaw.Semantics.Constitution.ElectoralRights

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.PrivateProperty (protectListedOwnership)
open CnLaw.Semantics.Constitution.CitizenshipAndRights
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)

formalized_article article34
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜中华人民共和国年满十八周岁的公民，不分民族、种族、性别、职业、家庭出身、宗教信仰、教育程度、财产状况、居住期限，都有选举权和被选举权；但是依照法律被剥夺政治权利的人除外。
  | S votingAndCandidacy source 34 "1"
    -- AI 层级原文：从句｜中华人民共和国年满十八周岁的公民，不分民族、种族、性别、职业、家庭出身、宗教信仰、教育程度、财产状况、居住期限，都有选举权和被选举权
    | S
      -- AI 层级原文：名词短语｜中华人民共和国年满十八周岁的公民
      | NOUN
        | PROPN "中华人民共和国" =>
            use_term stateNature.prcTerm =>
              model_word country : ObjectId := defineCitizenship.citizenshipState =>
                { explanation := "公民身份所属国家复用第三十三条。", value := .term country }
        -- AI 层级原文：动词短语·修饰｜年满十八周岁的
        | VERB .adjunction
          | VERB "年满" =>
              model_word ageReached : ObjectId := ⟨"cn.constitution.art34.ageReached"⟩ =>
                { explanation := "年满是达到边界，不要求超过十八岁。", value := .term ageReached }
          -- AI 层级原文：名词短语｜十八周岁
          | NOUN
            | NUM "十八" =>
                model_word minimumAge : Nat := 18 =>
                  { explanation := "最低年龄为十八周岁；不把居住期限当作年龄条件。", value := .term minimumAge }
            | NOUN "周岁" =>
                model_word fullYears : ObjectId := ⟨"cn.constitution.art34.completedYears"⟩ =>
                  { explanation := "年龄按整周岁，不以居住期限或其他时间替代。", value := .term fullYears }
          | PART "的",
            { explanation := "年满十八周岁限定公民。", value := .term votingAndCandidacy.ageReached }
        | NOUN "公民" =>
            use_term protectListedOwnership.citizenTerm =>
              model_word citizen : ObjectId := defineCitizenship.citizenClass =>
                { explanation := "身份类别复用前文；国籍定义在第三十三条。", value := .term citizen }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜不分民族、种族、性别、职业、家庭出身、宗教信仰、教育程度、财产状况、居住期限，都有选举权和被选举权
      | VERB
        -- AI 层级原文：动词短语·修饰｜不分民族、种族、性别、职业、家庭出身、宗教信仰、教育程度、财产状况、居住期限
        | VERB .adjunction
          | ADV "不" =>
              model_word noDistinction : (List ObjectId → ObjectId → FactStatus) :=
                (fun stated criterion => if stated.contains criterion then .negated else .undetermined) =>
                { explanation := "否定以所列属性区分资格；对未列属性不作允许判断。",
                  value := .term noDistinction }
          | VERB "分" =>
              model_word discriminate : ObjectId := ⟨"cn.constitution.art34.separateByAttribute"⟩ =>
                { explanation := "本句显式否定这种分类操作，所列属性不进入资格条件。", value := .term discriminate }
          -- AI 层级原文：名词短语｜民族、种族、性别、职业、家庭出身、宗教信仰、教育程度、财产状况、居住期限
          | NOUN
            | NOUN "民族" =>
                model_word ethnicity : ObjectId := ⟨"cn.constitution.art34.ethnicity"⟩ =>
                  { explanation := "不得据此区别本条两个权利的资格。", value := .term ethnicity }
            | PUNCT "、" []
            | NOUN "种族" .conj =>
                model_word race : ObjectId := ⟨"cn.constitution.art34.race"⟩ =>
                  { explanation := "不得据此区别本条两个权利的资格。", value := .term race }
            | PUNCT "、" []
            | NOUN "性别" .conj =>
                model_word sex : ObjectId := ⟨"cn.constitution.art34.sex"⟩ =>
                  { explanation := "不得据此区别本条两个权利的资格。", value := .term sex }
            | PUNCT "、" []
            | NOUN "职业" .conj =>
                model_word occupation : ObjectId := ⟨"cn.constitution.art34.occupation"⟩ =>
                  { explanation := "不得据此区别本条两个权利的资格。", value := .term occupation }
            | PUNCT "、" []
            -- AI 层级原文：名词短语｜家庭出身
            | NOUN .conj
              | NOUN "家庭" =>
                  model_word family : ObjectId := ⟨"cn.constitution.art34.family"⟩ =>
                    { explanation := "限定不得作为条件的是家庭出身。", value := .term family }
              | NOUN "出身" =>
                  model_word familyOrigin : ObjectId := ⟨"cn.constitution.art34.familyOrigin"⟩ =>
                    { explanation := "不得据此区别本条两个权利的资格。", value := .term familyOrigin }
            | PUNCT "、" []
            -- AI 层级原文：名词短语｜宗教信仰
            | NOUN .conj export_term religiousBeliefTerm
              | NOUN "宗教" =>
                  model_word religion : ObjectId := ⟨"cn.constitution.art34.religion"⟩ =>
                    { explanation := "限定此处列举信仰的类型，不用于判断选举资格。", value := .term religion }
              | NOUN "信仰" =>
                  model_word religiousBelief : ObjectId := ⟨"cn.constitution.religiousBelief"⟩ =>
                    { explanation := "宗教信仰是本条不应区分的属性，不是取得选举资格的条件。", value := .term religiousBelief }
            | PUNCT "、" []
            -- AI 层级原文：名词短语｜教育程度
            | NOUN .conj
              | NOUN "教育" =>
                  model_word education : ObjectId := ⟨"cn.constitution.art34.education"⟩ =>
                    { explanation := "教育程度不同不改变本条资格。", value := .term education }
              | NOUN "程度" =>
                  model_word educationLevel : ObjectId := ⟨"cn.constitution.art34.educationLevel"⟩ =>
                    { explanation := "不得据此区别本条两个权利的资格。", value := .term educationLevel }
            | PUNCT "、" []
            -- AI 层级原文：名词短语｜财产状况
            | NOUN .conj
              | NOUN "财产" =>
                  model_word property : ObjectId := ⟨"cn.constitution.art34.property"⟩ =>
                    { explanation := "财产状况不同不改变本条资格。", value := .term property }
              | NOUN "状况" =>
                  model_word propertyStatus : ObjectId := ⟨"cn.constitution.art34.propertyStatus"⟩ =>
                    { explanation := "不得据此区别本条两个权利的资格。", value := .term propertyStatus }
            | PUNCT "、" []
            -- AI 层级原文：名词短语｜居住期限
            | NOUN .conj
              | VERB "居住" =>
                  model_word residence : ObjectId := ⟨"cn.constitution.art34.residence"⟩ =>
                    { explanation := "居住期限不是年龄，也不是本条排除的依据。", value := .term residence }
              | NOUN "期限" =>
                  model_word residenceLength : ObjectId := ⟨"cn.constitution.art34.residenceLength"⟩ =>
                    { explanation := "不得据此区别本条两个权利的资格。", value := .term residenceLength }
        | PUNCT "，"
        | ADV "都" =>
            model_word allEligible : CnLaw.LegalModel.ScopeQuantifier := .universal =>
              { explanation := "符合本条条件的公民同受两项权利规则约束，仍须核对法定例外。",
                value := .term allEligible }
        | VERB "有" =>
            model_word entitled : NKind := .right =>
              { explanation := "有两项权利，不由本条确认已完成选举。", value := .term entitled }
        -- AI 层级原文：名词短语｜选举权和被选举权
        | NOUN
          -- AI 层级原文：名词短语｜选举权
          | NOUN export_term votingRightTerm
            | VERB "选举" =>
                model_word votes : ObjectId := ⟨"cn.constitution.art34.actOfVoting"⟩ =>
                  { explanation := "主动选举与被选举角色有别。", value := .term votes }
            | NOUN "权" =>
                model_word voteRight : ObjectId := ⟨"cn.constitution.rightToVote"⟩ =>
                  { explanation := "与被选举权是不同权利。", value := .term voteRight }
          | CCONJ "和",
            { explanation := "两项权利共用本条的资格和例外。", value := .term votingAndCandidacy.entitlement }
          -- AI 层级原文：名词短语｜被选举权
          | NOUN .conj export_term candidacyRightTerm
            | AUX "被" =>
                model_word electedAs : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) :=
                  (fun action right => ⟨right, action⟩) =>
                  { explanation := "标明被选举权所对应的是被选举角色，不能复用主动投票动作。",
                    value := .term electedAs }
            | VERB "选举" =>
                model_word standsForElection : ObjectId := ⟨"cn.constitution.art34.actOfBeingElected"⟩ =>
                  { explanation := "被选举权不等同于有选票或已经当选。", value := .term standsForElection }
            | NOUN "权" =>
                model_word candidacyRight : ObjectId := ⟨"cn.constitution.rightToStandForElection"⟩ =>
                  { explanation := "与选举权共用身份、周岁和法定例外条件。", value := .term candidacyRight }
      , { description := "两个权利适用同一年龄、身份和法定例外。列举的九项属性不属于资格条件；剥夺政治权利证据不明，不当作不存在例外。",
          formalization := fun node =>
            model_phrase root_field entitlement :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus × FactStatus)
                (CnLaw.Objects.ObjectId × CnLaw.Objects.ObjectId) FactStatus) :=
              { applies := fun (inScope, citizen, adult, _) =>
                  if votingAndCandidacy.allEligible == .universal then
                    inScope.and (citizen.and adult)
                  else .undetermined
                blocked := fun (_, _, _, lawfulDeprivation) => lawfulDeprivation
                effect := (votingAndCandidacy.voteRight, votingAndCandidacy.candidacyRight) } =>
            model_phrase root_field disregardedFacets : (List ObjectId) :=
              [votingAndCandidacy.ethnicity, votingAndCandidacy.race, votingAndCandidacy.sex,
                votingAndCandidacy.occupation, votingAndCandidacy.familyOrigin, votingAndCandidacy.religiousBelief,
                votingAndCandidacy.educationLevel, votingAndCandidacy.propertyStatus,
                votingAndCandidacy.residenceLength] =>
            model_phrase nonDiscrimination :
              (PropertyAttribution ObjectId (List ObjectId × List ObjectId)) :=
              ⟨votingAndCandidacy.discriminate, (disregardedFacets,
                [votingAndCandidacy.family, votingAndCandidacy.religion, votingAndCandidacy.education,
                 votingAndCandidacy.property, votingAndCandidacy.residence])⟩ =>
            model_phrase qualificationCriterionAllowed : (ObjectId → ObjectId → FactStatus) :=
              (fun right criterion =>
                if (votingAndCandidacy.roleForRight right).isSome then
                  votingAndCandidacy.noDistinction nonDiscrimination.property.1 criterion
                else .undetermined) =>
            model_phrase root_field roleForRight : (ObjectId → Option (NKind × ObjectId)) :=
              (fun id => if id == votingAndCandidacy.entitlement.effect.1 then some (votingAndCandidacy.entitled, votingAndCandidacy.votes)
                else if id == votingAndCandidacy.entitlement.effect.2 then
                  let passive := votingAndCandidacy.electedAs votingAndCandidacy.standsForElection
                    votingAndCandidacy.entitlement.effect.2
                  if passive.subject == id then some (votingAndCandidacy.entitled, passive.property) else none
                else none) => node }
    | PUNCT "；"
    -- AI 层级原文：从句｜但是依照法律被剥夺政治权利的人除外
    | S
      | CCONJ "但是",
        { explanation := "限定前面两项权利。", value := .term votingAndCandidacy.exception }
      -- AI 层级原文：名词短语｜依照法律被剥夺政治权利的人
      | NOUN
        -- AI 层级原文：动词短语·修饰｜依照法律被剥夺政治权利的
        | VERB .adjunction
          -- AI 层级原文：介词短语·修饰｜依照法律
          | ADP .adjunction
            | ADP "依照" =>
                model_word accordingTo : ((ObjectId → FactStatus) → ObjectId → FactStatus) :=
                  (fun evidence basis => evidence basis) =>
                  { explanation := "采用同一具体剥夺的法律依据证据，不凭存在一般法律认定例外。",
                    value := .term accordingTo }
            | NOUN "法律" =>
                use_term constitutionalSupremacy.nationalLawTerm =>
                  model_word deprivationBasis : ObjectId := ⟨"cn.constitution.art34.lawfulDeprivationBasis"⟩ =>
                    { explanation := "核对具体剥夺具有法律依据，并非证明某条法律存在即可。", value := .term deprivationBasis }
          | AUX "被" =>
              model_word deprivationPatient :
                (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) :=
                (fun individual lossAction => ⟨individual, lossAction⟩) =>
                { explanation := "被剥夺的是接受资格判断的这一个人，不是作出决定的主体或其他人。",
                  value := .term deprivationPatient }
          | VERB "剥夺" =>
              model_word deprivationAct : ObjectId := ⟨"cn.constitution.art34.actualDeprivation"⟩ =>
                { explanation := "应核实实际剥夺且仍适用，不能仅凭受到调查或处罚。", value := .term deprivationAct }
          -- AI 层级原文：名词短语｜政治权利
          | NOUN export_term politicalRightsTerm
            | NOUN "政治" =>
                model_word political : ObjectId := ⟨"cn.constitution.art34.politicalScope"⟩ =>
                  { explanation := "限定被依法剥夺的须是政治权利。", value := .term political }
            | NOUN "权利" =>
                model_word politicalRights : ObjectId := ⟨"cn.constitution.politicalRights"⟩ =>
                  { explanation := "例外的剥夺对象是政治权利，而非任何权利。", value := .term politicalRights }
          | PART "的",
            { explanation := "剥夺政治权利的受事是例外所指的人。", value := .term votingAndCandidacy.person }
        | NOUN "人" =>
            model_word person : ObjectId := ⟨"cn.constitution.art34.personFacingDeprivation"⟩ =>
              { explanation := "例外针对被依法剥夺权利的这个人，不从别人的情况推及。", value := .term person }
      | VERB "除外" =>
          model_word exception : (FactStatus → FactStatus → FactStatus → FactStatus) :=
            (fun basis actual target => basis.and (actual.and target)) =>
            { explanation := "法定、实际剥夺及其对象必须同时成立。", value := .term exception }
      , { formalization := fun node =>
            model_phrase root_field entitlementFor :
              (ObjectId → FactStatus → Option Nat → (ObjectId → FactStatus) → FactStatus) :=
              (fun right inScope years evidence =>
                if (votingAndCandidacy.roleForRight right).isSome then
                  votingAndCandidacy.entitlement.activeStatus
                    (inScope, evidence votingAndCandidacy.citizen,
                      (years.map (fun age => .ofBool (decide (votingAndCandidacy.minimumAge ≤ age)))).getD .undetermined,
                      votingAndCandidacy.exception
                        (votingAndCandidacy.accordingTo evidence votingAndCandidacy.deprivationBasis)
                        (evidence votingAndCandidacy.deprivationAct) (evidence votingAndCandidacy.politicalRights))
                else .negated) =>
            model_phrase eligibilityAt :
              ((Time : Type) → Time → ObjectId → ObjectId → FactStatus →
                (Time → ObjectId → ObjectId → FactStatus) →
                (Time → ObjectId → ObjectId → ObjectId → Option Nat) →
                (Time → ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                FactStatus) :=
              (fun _ instant individual requested scope identity years loss =>
                if (votingAndCandidacy.roleForRight requested).isSome then
                  let age := (years instant individual votingAndCandidacy.ageReached votingAndCandidacy.fullYears).map
                    (fun attained => FactStatus.ofBool (decide (votingAndCandidacy.minimumAge ≤ attained)))
                  let patient := votingAndCandidacy.deprivationPatient individual votingAndCandidacy.deprivationAct
                  let legalLoss := votingAndCandidacy.accordingTo
                    (fun basis => loss instant patient.subject basis patient.property
                      votingAndCandidacy.politicalRights votingAndCandidacy.political)
                    votingAndCandidacy.deprivationBasis
                  votingAndCandidacy.entitlement.activeStatus
                    (scope, identity instant individual votingAndCandidacy.citizen, age.getD .undetermined, legalLoss)
                else .negated) =>
            model_phrase qualificationAt :
              ((Time : Type) → Time → ObjectId → ObjectId → FactStatus →
                (Time → ObjectId → ObjectId → ObjectId → FactStatus) →
                (Time → ObjectId → ObjectId → ObjectId → Option Nat) →
                (Time → ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                FactStatus) :=
              (fun time instant individual right scope identity years loss =>
                eligibilityAt time instant individual right scope
                  (fun t who => identity t who votingAndCandidacy.country) years
                  (fun t who => loss t who votingAndCandidacy.person)) =>
            model_phrase actionAt :
              ((Time : Type) → Time → ObjectId → ObjectId →
                (Time → ObjectId → ObjectId → ObjectId → FactStatus) → Option FactStatus) :=
              (fun _ instant individual right evidence =>
                (votingAndCandidacy.roleForRight right).map fun role =>
                  evidence instant individual right role.2) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.ElectoralRights

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«034-ElectoralRights»

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitution.ElectoralRights

private def sentences := article34.reviewProjection.sentences
#guard sentences.length == 6
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6

private def rightRule := votingAndCandidacy.model.expected.entitlement
#guard rightRule.effect ==
  (⟨"cn.constitution.rightToVote"⟩, ⟨"cn.constitution.rightToStandForElection"⟩)
#guard rightRule.activeStatus (.established, .established, .established, .negated) == .established
#guard rightRule.activeStatus (.established, .established, .established, .established) == .negated
#guard rightRule.activeStatus (.established, .established, .established, .undetermined) == .undetermined
#guard rightRule.activeStatus (.established, .established, .negated, .negated) == .negated
#guard rightRule.activeStatus (.established, .undetermined, .established, .negated) == .undetermined
#guard rightRule.activeStatus (.negated, .established, .established, .negated) == .negated

open CnLaw.Objects

private def eligibility := votingAndCandidacy.model.expected.entitlementFor
private def ordinary (key : ObjectId) : FactStatus :=
  if key == votingAndCandidacy.citizen then .established else .negated

#guard eligibility votingAndCandidacy.voteRight .established (some 18) ordinary == .established
#guard eligibility votingAndCandidacy.candidacyRight .established (some 18) ordinary == .established
#guard eligibility votingAndCandidacy.voteRight .established (some 17) ordinary == .negated
#guard eligibility votingAndCandidacy.candidacyRight .established none ordinary == .undetermined
#guard eligibility votingAndCandidacy.voteRight .established (some 18)
  (fun _ => .established) == .negated
#guard eligibility votingAndCandidacy.candidacyRight .established (some 18) (fun key =>
  if key == votingAndCandidacy.deprivationBasis then .undetermined else .established) == .undetermined
#guard eligibility votingAndCandidacy.voteRight .established (some 18) (fun key =>
  if key == votingAndCandidacy.politicalRights then .negated else .established) == .established
#guard eligibility votingAndCandidacy.candidacyRight .established (some 18) (fun key =>
  if key == votingAndCandidacy.deprivationAct then .negated else .established) == .established
#guard eligibility ⟨"other-right"⟩ .established (some 18) ordinary == .negated
#guard votingAndCandidacy.termEntries.any (fun row => !row.declaresTerm && row.spelling == "公民")
#guard votingAndCandidacy.termEntries.any (fun row => row.declaresTerm && row.spelling == "被选举权")
#guard votingAndCandidacy.model.expected.disregardedFacets.eraseDups.length == 9
#guard votingAndCandidacy.model.expected.disregardedFacets.all (fun ignored =>
  eligibility votingAndCandidacy.voteRight .established (some 18)
    (fun key => if key == ignored then .established else ordinary key) == .established)

private def adultVoter : ObjectId := ⟨"case.citizen"⟩
private def anotherVoter : ObjectId := ⟨"case.another-citizen"⟩
private def eligibleWith (age : Nat) (recordHolder : ObjectId) (lossStatus : FactStatus) :=
  votingAndCandidacy.eligibilityAt Nat 2018 adultVoter votingAndCandidacy.voteRight .established
    (fun instant who role => if instant == 2018 && who == adultVoter && role == votingAndCandidacy.citizen
      then .established else .negated)
    (fun instant who act unit => if instant == 2018 && who == adultVoter &&
      act == votingAndCandidacy.ageReached && unit == votingAndCandidacy.fullYears then some age else none)
    (fun instant who basis act right facet =>
      if instant == 2018 && who == recordHolder && basis == votingAndCandidacy.deprivationBasis &&
        act == votingAndCandidacy.deprivationAct && right == votingAndCandidacy.politicalRights &&
        facet == votingAndCandidacy.political then lossStatus else .undetermined)
#guard eligibleWith 17 adultVoter .negated == .negated
#guard eligibleWith 18 adultVoter .negated == .established
#guard eligibleWith 18 adultVoter .established == .negated
#guard eligibleWith 18 anotherVoter .established == .undetermined
#guard votingAndCandidacy.roleForRight votingAndCandidacy.candidacyRight
  == some (.right, votingAndCandidacy.standsForElection)

#guard votingAndCandidacy.roleForRight votingAndCandidacy.voteRight
  == some (.right, votingAndCandidacy.votes)
#guard votingAndCandidacy.roleForRight votingAndCandidacy.votes == none
#guard votingAndCandidacy.roleForRight votingAndCandidacy.standsForElection == none

private def candidacyWithRecord (recordInstant : Nat) (basisKey : ObjectId) (lossStatus : FactStatus) :=
  votingAndCandidacy.eligibilityAt Nat 2018 adultVoter votingAndCandidacy.candidacyRight .established
    (fun _ _ _ => .established) (fun _ _ _ _ => some 18)
    (fun instant who basis act right facet =>
      if instant == recordInstant && who == adultVoter && basis == basisKey &&
        act == votingAndCandidacy.deprivationAct && right == votingAndCandidacy.politicalRights &&
        facet == votingAndCandidacy.political then lossStatus else .undetermined)

#guard candidacyWithRecord 2018 votingAndCandidacy.deprivationBasis .established == .negated
#guard candidacyWithRecord 2018 votingAndCandidacy.deprivationBasis .negated == .established
#guard candidacyWithRecord 2017 votingAndCandidacy.deprivationBasis .established == .undetermined
#guard candidacyWithRecord 2018 votingAndCandidacy.deprivationAct .established == .undetermined

private def criterionAllowed := votingAndCandidacy.qualificationCriterionAllowed
#guard [votingAndCandidacy.voteRight, votingAndCandidacy.candidacyRight].all (fun right =>
  votingAndCandidacy.disregardedFacets.all (fun criterion =>
    criterionAllowed right criterion == .negated))
#guard criterionAllowed votingAndCandidacy.voteRight ⟨"unlisted-criterion"⟩ == .undetermined
#guard criterionAllowed ⟨"different-right"⟩ votingAndCandidacy.residenceLength == .undetermined
#guard criterionAllowed votingAndCandidacy.candidacyRight votingAndCandidacy.ageReached == .undetermined

open CnLaw.Semantics.Constitution
open votingAndCandidacy in
#guard disregardedFacets == [
  ⟨"cn.constitution.art34.ethnicity"⟩, ⟨"cn.constitution.art34.race"⟩, ⟨"cn.constitution.art34.sex"⟩,
  ⟨"cn.constitution.art34.occupation"⟩, ⟨"cn.constitution.art34.familyOrigin"⟩,
  ⟨"cn.constitution.religiousBelief"⟩, ⟨"cn.constitution.art34.educationLevel"⟩,
  ⟨"cn.constitution.art34.propertyStatus"⟩, ⟨"cn.constitution.art34.residenceLength"⟩]

#guard sentences.all fun row =>
  let groups := row.tree.subtrees.map fun n => n.children.map (String.join ∘ CnLaw.Syntax.Tree.tokens)
  groups.contains ["中华人民共和国", "年满十八周岁的", "公民"] &&
  groups.contains ["民族", "、", "种族", "、", "性别", "、", "职业", "、", "家庭出身", "、",
    "宗教信仰", "、", "教育程度", "、", "财产状况", "、", "居住期限"] &&
  groups.contains ["不分民族、种族、性别、职业、家庭出身、宗教信仰、教育程度、财产状况、居住期限",
    "，", "都", "有", "选举权和被选举权"] &&
  groups.contains ["选举权", "和", "被选举权"] && groups.contains ["被", "选举", "权"] &&
  groups.contains ["依照法律", "被", "剥夺", "政治权利", "的"] &&
  groups.contains ["但是", "依照法律被剥夺政治权利的人", "除外"]

private def qualification (right voter : ObjectId) (age : Option Nat) (loss : FactStatus) :=
  votingAndCandidacy.qualificationAt Nat 2018 voter right .established
    (fun t who nation kind =>
      if t == 2018 && who == adultVoter && nation == GeneralPrinciple.stateNature.subject.id &&
        kind == CitizenshipAndRights.defineCitizenship.citizenClass then .established else .undetermined)
    (fun t who act unit =>
      if t == 2018 && who == adultVoter && act == votingAndCandidacy.ageReached &&
        unit == votingAndCandidacy.fullYears then age else none)
    (fun t who patient basis act target facet =>
      if t == 2018 && who == adultVoter && patient == votingAndCandidacy.person &&
        basis == votingAndCandidacy.deprivationBasis && act == votingAndCandidacy.deprivationAct &&
        target == votingAndCandidacy.politicalRights && facet == votingAndCandidacy.political
      then loss else .undetermined)

#guard [rightRule.effect.1, rightRule.effect.2].all fun right =>
  qualification right adultVoter (some 18) .negated == .established &&
  qualification right adultVoter (some 18) .established == .negated &&
  qualification right adultVoter (some 18) .undetermined == .undetermined &&
  qualification right adultVoter (some 17) .negated == .negated &&
  qualification right adultVoter none .negated == .undetermined &&
  qualification right anotherVoter (some 18) .established == .undetermined &&
  votingAndCandidacy.disregardedFacets.all fun facet =>
    eligibility right .established (some 18)
      (fun key => if key == facet then .undetermined else ordinary key) == .established

-- 资格不证明行为已经发生，也不能拿主动选举的记录证明被选举。
private def voteRecord (voter right : ObjectId) (status : FactStatus) :=
  votingAndCandidacy.actionAt Nat 2018 voter right fun t who key act =>
    if t == 2018 && who == adultVoter && key == rightRule.effect.1 &&
      act == ⟨"cn.constitution.art34.actOfVoting"⟩ then status else .undetermined
#guard [.established, .negated, .undetermined].all fun status =>
  voteRecord adultVoter rightRule.effect.1 status == some status &&
  voteRecord adultVoter rightRule.effect.2 status == some .undetermined
#guard voteRecord anotherVoter rightRule.effect.1 .established == some .undetermined
#guard voteRecord adultVoter votingAndCandidacy.politicalRights .established == none
#guard votingAndCandidacy.actionAt Nat 2018 adultVoter rightRule.effect.2
  (fun t who key act => .ofBool (t == 2018 && who == adultVoter && key == rightRule.effect.2 &&
    act == ⟨"cn.constitution.art34.actOfBeingElected"⟩)) == some .established
CNLAW-END-TESTS -/
