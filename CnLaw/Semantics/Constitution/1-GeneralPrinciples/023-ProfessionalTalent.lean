import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»

/-!
# 宪法总纲：专业人才与知识分子

培养对象的服务方向与知识分子在现代化建设中的作用分别落在原句各自层级。
「创造条件」和「发挥作用」有目的关联，不确认某人已作出贡献或已获任职资格。
-/
namespace CnLaw.Semantics.Constitution.ProfessionalTalent

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)

formalized_article article23
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜国家培养为社会主义服务的各种专业人才，扩大知识分子的队伍，创造条件，充分发挥他们在社会主义现代化建设中的作用。
  | S developTalent source 23 "1"
    | NOUN "国家" =>
        model_word root_field state : ObjectId := stateNature.subject.id =>
          { explanation := "培养、扩大队伍及创造条件均为国家层面的职责。",
            value := .term state }
    -- AI 层级原文：动词短语｜培养为社会主义服务的各种专业人才，扩大知识分子的队伍，创造条件，充分发挥他们在社会主义现代化建设中的作用
    | VERB
      -- AI 层级原文：动词短语｜培养为社会主义服务的各种专业人才
      | VERB
        | VERB "培养" =>
            model_word train : ObjectId := ⟨"cn.constitution.art23.train"⟩ =>
              { explanation := "以各种专业人才为培养对象。", value := .term train }
        -- AI 层级原文：名词短语｜为社会主义服务的各种专业人才
        | NOUN
          -- AI 层级原文：动词短语·修饰｜为社会主义服务的
          | VERB .adjunction
            -- AI 层级原文：介词短语·修饰｜为社会主义
            | ADP .adjunction
              | ADP "为",
                  { explanation := "引出服务的对象。", value := .term developTalent.serviceObject }
              | NOUN "社会主义" =>
                  model_word serviceObject : ObjectId := stateNature.ideology =>
                    { explanation := "作为培养对象的服务方向，不加在扩大队伍上。", value := .term serviceObject }
            | VERB "服务" =>
                model_word service : ObjectId := ⟨"cn.constitution.art23.service"⟩ =>
                  { explanation := "服务方向直接限定专业人才，不自动限定知识分子类别。", value := .term service }
            | PART "的",
                { explanation := "服务方向限定所培养的人才。", value := .term developTalent.service }
            , { description := "服务方向直接限定本项培养对象，不自动改写下文的知识分子类别。" }
          | DET "各种",
              { explanation := "对适用专业种类逐项考虑，不指定名额。", value := .term ScopeQuantifier.universal }
          -- AI 层级原文：名词短语｜专业人才
          | NOUN export_term professionalsTerm
            | ADJ "专业" =>
                model_word professionalCharacter : ObjectId := ⟨"cn.constitution.art23.professionalCharacter"⟩ =>
                  { explanation := "限定人才的专业性质，不把它和知识分子概念等同。", value := .term professionalCharacter }
            | NOUN "人才" =>
                model_word professionals : ObjectId := ⟨"cn.constitution.art23.professionals"⟩ =>
                  { explanation := "培养对象不因「各种」成为封闭专业名单，也不等同于知识分子队伍。",
                    value := .term professionals }
        , { description := "培养须与其服务方向相合；不把这个条件移到扩大队伍或发挥作用。"
            formalization := fun node =>
              model_phrase root_field trainingFor :
                (FactStatus → ObjectId → (ObjectId → FactStatus) → (ObjectId → FactStatus) →
                  FactStatus × ObjectId) :=
                (fun scope who category service =>
                  (if who == developTalent.state then
                    scope.and ((category developTalent.professionals).and (service developTalent.service))
                   else .negated, developTalent.train)) =>
              model_phrase trainingOn :
                (FactStatus → ObjectId → ObjectId → (ObjectId → ObjectId → ObjectId → FactStatus) →
                  (ObjectId → ObjectId → ObjectId → FactStatus) → FactStatus × ObjectId) :=
                (fun scope who trainee classify serves =>
                  trainingFor scope who
                    (fun category => classify trainee category developTalent.professionalCharacter)
                    (fun service => serves trainee service developTalent.serviceObject)) => node }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜扩大知识分子的队伍
      | VERB .conj
        | VERB "扩大" =>
            model_word expand : ObjectId := ⟨"cn.constitution.art23.expand"⟩ =>
              { explanation := "扩大知识分子队伍，不视为某人的任职资格。", value := .term expand }
        -- AI 层级原文：名词短语｜知识分子的队伍
        | NOUN
          -- AI 层级原文：名词短语·修饰｜知识分子的
          | NOUN .adjunction
            | NOUN "知识分子" export_term intellectualsTerm =>
                model_word root_field intellectuals : ObjectId := ⟨"cn.constitution.art23.intellectuals"⟩ =>
                  { explanation := "被扩大的队伍所指人员类别；不按某一个职业或学历自动认定身份。",
                    value := .term intellectuals }
            | PART "的",
                { explanation := "知识分子限定队伍的构成。", value := .term developTalent.intellectuals }
          | NOUN "队伍" =>
              model_word intellectualBody : ObjectId := ⟨"cn.constitution.art23.intellectualBody"⟩ =>
                { explanation := "扩大的是知识分子的整体队伍，而非提升某个个人的资格。", value := .term intellectualBody }
        , { formalization := fun node =>
              model_phrase root_field expansionRole : (ObjectId × ObjectId × ObjectId) :=
                (developTalent.expand, developTalent.intellectualBody, developTalent.intellectuals) => node }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜创造条件，充分发挥他们在社会主义现代化建设中的作用
      | VERB .conj
        -- AI 层级原文：动词短语｜创造条件
        | VERB
          | VERB "创造" =>
              model_word enable : ObjectId := ⟨"cn.constitution.art23.enable"⟩ =>
                { explanation := "创造条件与后项发挥作用有目的关系。", value := .term enable }
          | NOUN "条件" =>
              model_word conditions : ObjectId := ⟨"cn.constitution.art23.enablingConditions"⟩ =>
                { explanation := "为后项发挥作用创造条件；不由此确定给付、岗位或既有贡献。",
                  value := .term conditions }
        | PUNCT "，"
        -- AI 层级原文：动词短语｜充分发挥他们在社会主义现代化建设中的作用
        | VERB .conj
          | ADV "充分" =>
              model_word fully : ObjectId := ⟨"cn.constitution.art23.fully"⟩ =>
                { explanation := "仅修饰发挥，不把充分解释为培养人数或扩大规模的门槛。", value := .term fully }
          | VERB "发挥" =>
              model_word exercise : ObjectId := ⟨"cn.constitution.art23.exerciseRole"⟩ =>
                { explanation := "发挥作用是创造条件所支持的目标，不证明作用已经实现。", value := .term exercise }
          -- AI 层级原文：名词短语｜他们在社会主义现代化建设中的作用
          | NOUN
            -- AI 层级原文：动词短语·修饰｜他们在社会主义现代化建设中的
            | VERB .adjunction
              | PRON "他们" =>
                  model_word root_field referent : ObjectId := developTalent.intellectuals =>
                    { explanation := "默认就近回指知识分子；宽读另纳入前项人才，不能因此把两个类别等同。"
                      value := .term referent }
              -- AI 层级原文：介词短语｜在社会主义现代化建设中
              | ADP .adjunction
                | ADP "在",
                    { explanation := "与中共同引出发挥作用的场域。", value := .term developTalent.modernization }
                -- AI 层级原文：名词短语｜社会主义现代化建设
                | NOUN
                  | NOUN "社会主义" =>
                      model_word modernizationIdeology : ObjectId := stateNature.ideology =>
                        { explanation := "修饰建设语境，不能同前句服务对象混成一个条件。", value := .term modernizationIdeology }
                  | NOUN "现代化" =>
                      model_word modernizationGoal : ObjectId := ⟨"cn.constitution.art23.modernizationGoal"⟩ =>
                        { explanation := "限定建设的目标方面，与个人已完成的工作分开。", value := .term modernizationGoal }
                  | NOUN "建设" =>
                      model_word modernization : ObjectId := ⟨"cn.constitution.art23.modernization"⟩ =>
                        { explanation := "作用发生的社会主义现代化建设语境。", value := .term modernization }
                | ADP "中",
                    { explanation := "与在共同限定作用的场域。", value := .term developTalent.modernization }
              | PART "的",
                  { explanation := "限定所发挥的是谁的作用。", value := .term developTalent.referent }
              , { description := "「他们」默认承接知识分子的队伍；宽读同时涵盖前项专业人才。"
                  formalization := fun node =>
                    model_phrase root_field closestReferents : (List ObjectId) :=
                      [developTalent.referent] =>
                    model_phrase root_field broadReferents :
                      (SyntaxModelAlternative developTalent.closestReferents
                        (fun (actors : List ObjectId) (_ : Unit) => actors)) :=
                      { key := `professionalsAndIntellectuals
                        model := [developTalent.professionals, developTalent.intellectuals]
                        evidence := .different () (by decide) } => node }
            | NOUN "作用" =>
                model_word role : ObjectId := ⟨"cn.constitution.art23.modernizationRole"⟩ =>
                  { explanation := "发挥作用发生在社会主义现代化建设中的制度性目标。",
                    value := .term role }
      , { formalization := fun node =>
            model_phrase root_field modality : NKind := .duty =>
            model_phrase root_field enablingRole :
              (ObjectId × ObjectId × ObjectId × ObjectId) :=
              (developTalent.enable, developTalent.conditions, developTalent.exercise, developTalent.role) =>
            model_phrase modernizationScope :
              (PropertyAttribution ObjectId (ObjectId × ObjectId × ObjectId)) :=
              ⟨developTalent.role, (developTalent.modernization, developTalent.modernizationIdeology,
                developTalent.modernizationGoal)⟩ =>
            model_phrase talentRoleFor :
              (Option Lean.Name → (ObjectId → FactStatus) →
                Except SyntaxSelectionError (ObjectId × ObjectId × FactStatus)) :=
              (fun choice classify => do
                let alternative := developTalent.broadReferents
                let candidates ← match choice with
                  | none => pure developTalent.closestReferents
                  | some key => if key == alternative.key then pure alternative.model else throw .unknownCandidate
                return (developTalent.modernization, developTalent.role,
                  candidates.foldl (fun result actor => result.or (classify actor)) .negated)) =>
            model_phrase expansionOn :
              (ObjectId → (ObjectId → ObjectId → ObjectId → FactStatus) → FactStatus) :=
              (fun who evidence =>
                let (act, body, members) := developTalent.expansionRole
                if who == developTalent.state then evidence act body members else .negated) =>
            model_phrase conditionsFor :
              (ObjectId → Option Lean.Name → (ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → FactStatus) → Except SyntaxSelectionError FactStatus) :=
              (fun who choice classify supports scope => do
                let (context, role, eligible) ← talentRoleFor choice classify
                let (act, target, purpose, _) := developTalent.enablingRole
                if who != developTalent.state then return .negated
                let (_, ideology, goal) := modernizationScope.property
                return [eligible, supports act target purpose role, scope purpose role developTalent.fully,
                  scope role context ideology, scope role context goal].foldl FactStatus.and .established) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.ProfessionalTalent

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«023-ProfessionalTalent»

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.ProfessionalTalent

private def sentences := article23.reviewProjection.sentences
#guard sentences.length == 6
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard sentences.all (·.source.provision.paragraph == "1")

private def policy := developTalent.model.expected
#guard policy.modality == .duty
#guard policy.referent == policy.intellectuals
#guard policy.referent != developTalent.professionals
#guard developTalent.conditions != developTalent.role

private def onlyProfessional (id : ObjectId) : FactStatus :=
  if id == developTalent.professionals then .established else .negated

#guard (developTalent.talentRoleFor none onlyProfessional).toOption ==
  some (developTalent.modernization, developTalent.role, .negated)
#guard (developTalent.talentRoleFor (some `professionalsAndIntellectuals) onlyProfessional).toOption ==
  some (developTalent.modernization, developTalent.role, .established)
#guard (developTalent.talentRoleFor (some `unknown) onlyProfessional).toOption.isNone
#guard policy.trainingFor .established developTalent.state onlyProfessional
   (fun id => if id == developTalent.service then .undetermined else .negated)
  == (.undetermined, developTalent.train)
#guard ["专业人才", "知识分子"].all (fun word =>
  developTalent.termEntries.any (fun occ => occ.declaresTerm && occ.spelling == word))

#guard policy.enablingRole ==
  (developTalent.enable, developTalent.conditions, developTalent.exercise, developTalent.role)

private def trainedPerson : ObjectId := ⟨"case.professional"⟩
#guard developTalent.trainingOn .established developTalent.state trainedPerson
  (fun candidate category facet =>
    if candidate == trainedPerson && category == developTalent.professionals &&
      facet == developTalent.professionalCharacter then .established else .negated)
  (fun candidate action target =>
    if candidate == trainedPerson && action == developTalent.service &&
      target == developTalent.serviceObject then .undetermined else .negated)
  == (.undetermined, developTalent.train)
#guard developTalent.expansionRole.2.2 == developTalent.intellectuals
#guard developTalent.modernizationScope.subject == developTalent.role

#guard sentences.all fun row =>
  String.join (Tree.tokens row.tree) == row.source.quotation &&
  row.tree.subtrees.any fun node =>
    node.children.map (fun child => String.join (Tree.tokens child)) ==
      ["创造条件", "，", "充分发挥他们在社会主义现代化建设中的作用"]

open developTalent in
#guard expansionOn state (fun act body group =>
  if act == expand && body == intellectualBody && group == intellectuals then .undetermined else .negated)
    == .undetermined
open developTalent in
#guard expansionOn ⟨"other"⟩ (fun _ _ _ => .established) == .negated &&
  trainingFor .established ⟨"other"⟩ (fun _ => .established) (fun _ => .established) == (.negated, train)

open developTalent in
private def supported (issuer : OrgId) (choice : Option Lean.Name) (expected : ObjectId) (missing : ObjectId) :=
  (conditionsFor issuer choice onlyProfessional
    (fun act obj purpose target => if act == expected && obj == conditions &&
      purpose == exercise && target == role then .established else .negated)
    (fun act obj key =>
      if !((act == exercise && obj == role && key == fully) ||
           (act == role && obj == modernization && [modernizationIdeology, modernizationGoal].contains key))
      then .negated else if key == missing then .undetermined else .established)).toOption

open developTalent in
#guard
  let broad := some `professionalsAndIntellectuals
  supported state broad enable train == some .established &&
  supported state none enable train == some .negated &&
  supported state (some `unknown) enable train == none &&
  supported ⟨"other"⟩ broad enable train == some .negated &&
  [train, expand].all (fun act => supported state broad act train == some .negated) &&
  [fully, modernizationGoal, modernizationIdeology].all fun aspect =>
    supported state broad enable aspect == some .undetermined
CNLAW-END-TESTS -/
