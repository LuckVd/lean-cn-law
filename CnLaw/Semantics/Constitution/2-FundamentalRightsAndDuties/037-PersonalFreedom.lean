import CnLaw.Syntax.RuleConditions
import CnLaw.Syntax.SemanticCompleteness
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«033-CitizenshipAndRights»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»

/-!
# 宪法第二章：人身自由、逮捕程序与禁止非法拘禁、搜查

第三十七条自 1982 年宪法以来三款正文未改。第一款确认中华人民共和国公民的
人身自由不受侵犯；第二款规定任何公民非经人民检察院批准、决定或者人民法院
决定，并由公安机关执行，不受逮捕；第三款分别禁止非法拘禁、以其他方法非法
剥夺或者限制公民的人身自由，以及非法搜查公民的身体。

「非法」及批准、决定和执行等条件仍须依其他法源和事实核定；本条不认定
个案行为合法或应受处罚。1982 年前不同条号的有关规定不作本条沿革。
-/
namespace CnLaw.Semantics.Constitution.PersonalFreedom

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLaw.Semantics.Constitution.CitizenshipAndRights
open CnLaw.Semantics.Constitution.PrivateProperty (protectListedOwnership)

formalized_article article37
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜中华人民共和国公民的人身自由不受侵犯。
  | S personalFreedomInviolable source 37 "1"
    -- AI 层级原文：名词短语｜中华人民共和国公民的人身自由
    | NOUN
      -- AI 层级原文：名词短语·修饰｜中华人民共和国公民的
      | NOUN .adjunction
        -- AI 层级原文：名词短语｜中华人民共和国公民
        | NOUN
          | PROPN "中华人民共和国" =>
              use_term stateNature.prcTerm =>
                model_word country : ObjectId := defineCitizenship.citizenshipState =>
                  { explanation := "公民所属国家复用第三十三条。", value := .term country }
          | NOUN "公民" =>
              use_term protectListedOwnership.citizenTerm =>
                model_word root_field citizenForFreedom :
                  (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
                  defineCitizenship.model.expected.recognition =>
                  { explanation := "沿用第三十三条第一款的公民身份认定；缺证不作否定。",
                    value := .term citizenForFreedom }
        | PART "的",
          { explanation := "公民是人身自由的享有者。", value := .term personalFreedomInviolable.citizenForFreedom }
      -- AI 层级原文：名词短语｜人身自由
      | NOUN export_term personalFreedomTerm
        | NOUN "人身" =>
            model_word root_field personalSphere : ObjectId := ⟨"cn.constitution.art37.personalSphere"⟩ =>
              { explanation := "限定本款自由涉及人的人身，不泛指财产或其他自由。", value := .term personalSphere }
        | NOUN "自由" =>
            model_word root_field personalFreedom : ObjectId :=
              ⟨"cn.constitution.art37.personalFreedom"⟩ =>
              { explanation := "人身自由是本条保护的权利客体；具体范围和限制另依法源与事实核对。",
                value := .term personalFreedom }
    -- AI 层级原文：动词短语｜不受侵犯
    | VERB
      | ADV "不",
        { explanation := "否定侵犯。", value := .term personalFreedomInviolable.inviolability }
      | AUX "受",
        { explanation := "人身自由是受保护对象。", value := .term personalFreedomInviolable.personalFreedom }
      | VERB "侵犯" =>
          model_word inviolability : NKind := .right =>
            { explanation := "「不受侵犯」确认权利，不预先认定个案构成侵犯。", value := .term inviolability }
      , { description := "公民的人身自由受宪法保护；本句不认定具体行为是否构成侵犯或引致何种责任。",
          formalization := fun node =>
            model_phrase root_field entitlement :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus) (NKind × ObjectId) FactStatus) :=
              { applies := fun (inScope, citizen) => inScope.and citizen
                blocked := fun _ => .negated
                effect := (personalFreedomInviolable.inviolability, personalFreedomInviolable.personalFreedom) } =>
            model_phrase protectedSphere :
              (PropertyAttribution ObjectId ObjectId) :=
              ⟨personalFreedomInviolable.personalFreedom, personalFreedomInviolable.personalSphere⟩ =>
            model_phrase protectedFor :
              (ObjectId → FactStatus → (ObjectId → ObjectId → ObjectId → FactStatus) → FactStatus) :=
              (fun person scope identity =>
                entitlement.activeStatus (scope, identity person personalFreedomInviolable.country
                  defineCitizenship.citizenClass)) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜任何公民，非经人民检察院批准或者决定或者人民法院决定，并由公安机关执行，不受逮捕。
  | S arrestProtection source 37 "2"
    -- AI 层级原文：名词短语｜任何公民
    | NOUN
      | DET "任何" =>
          model_word root_field quantified : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "逐一覆盖任何公民；不把某一公民的经历当作全称规则。",
              value := .term quantified }
      | NOUN "公民" =>
          use_term protectListedOwnership.citizenTerm =>
            model_word root_field citizenForArrest :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
              defineCitizenship.model.expected.recognition =>
              { explanation := "沿用第三十三条第一款的公民身份认定；缺证不作否定。",
                value := .term citizenForArrest }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜非经人民检察院批准或者决定或者人民法院决定，并由公安机关执行，不受逮捕
    | VERB
      -- AI 层级原文：从句｜非经人民检察院批准或者决定或者人民法院决定，并由公安机关执行
      | S
        | ADP "非经"
          , { explanation := "「经」引出程序方式；「非」否定下列程序是否整体满足。",
              value := .term arrestProtection.arrestModality }
        -- AI 层级原文：从句｜人民检察院批准或者决定或者人民法院决定
        | S
          -- AI 层级原文：从句｜人民检察院批准或者决定
          | S
            | PROPN "人民检察院" =>
                model_word root_field procuratorateOrganization : OrgType :=
                  stateOrganAccountability.procuratorate =>
                  { explanation := "复用宪法第一百三十四条界定的人民检察院类别；具体机关层级另核。",
                    value := .term procuratorateOrganization }
            -- AI 层级原文：动词短语｜批准或者决定
            | VERB
              | VERB "批准" condition_input =>
                  model_word root_field procuratorateApproval : ObjectId :=
                    ⟨"cn.constitution.art37.procuratorateApproval"⟩ =>
                      { explanation := "人民检察院批准逮捕这一授权路径；具体批准行为另证。"
                        value := .term procuratorateApproval  }
              | CCONJ "或者",
                { explanation := "检察院的批准、决定择一。", value := .term arrestProtection.authorizationRoutes }
              | VERB "决定" .conj condition_input =>
                  model_word root_field procuratorateDecision : ObjectId :=
                    ⟨"cn.constitution.art37.procuratorateDecision"⟩ =>
                      { explanation := "人民检察院决定逮捕这一授权路径，与批准并列而非同一动作。"
                        value := .term procuratorateDecision  }
              , { description := "检察院批准和检察院决定择一。", conditionGrouping := some .any }
          | CCONJ "或者",
            { explanation := "检察院的两条路径与法院决定择一。", value := .term arrestProtection.authorizationRoutes }
          -- AI 层级原文：从句｜人民法院决定
          | S .conj
            | PROPN "人民法院" =>
                model_word root_field courtOrganization : OrgType := stateOrganAccountability.court =>
                  { explanation := "复用宪法第一百二十八条界定的人民法院类别；具体法院层级另核。",
                    value := .term courtOrganization }
            | VERB "决定" condition_input =>
                model_word root_field courtDecision : ObjectId :=
                  ⟨"cn.constitution.art37.courtDecision"⟩ =>
                    { explanation := "人民法院决定逮捕这一授权路径；不与其他两种路径混同。"
                      value := .term courtDecision  }
          , { description := "「或者」连接人民检察院批准、人民检察院决定与人民法院决定三条择一授权路径。",
              conditionGrouping := some .any,
              formalization := fun node =>
                model_phrase authorizationRoutes : List ObjectId :=
                  [arrestProtection.procuratorateApproval,
                    arrestProtection.procuratorateDecision,
                    arrestProtection.courtDecision] => node }
        | PUNCT "，"
        -- AI 层级原文：动词短语｜并由公安机关执行
        | VERB
          | ADV "并",
            { explanation := "执行条件与授权条件须共同满足。", value := .term arrestProtection.publicSecurityExecution }
          | ADP "由",
            { explanation := "指定执行机关。", value := .term arrestProtection.publicSecurityOrganization }
          | PROPN "公安机关" =>
              model_word root_field publicSecurityOrganization : OrgType := ⟨"prc.public_security_organ"⟩ =>
                { explanation := "复用宪法第一百四十条提到的公安机关类别；具体执行机关另核。",
                  value := .term publicSecurityOrganization }
          | VERB "执行" condition_input =>
              model_word root_field publicSecurityExecution : ObjectId :=
                ⟨"cn.constitution.art37.publicSecurityExecution"⟩ =>
                  { explanation := "公安机关执行逮捕这一要件，与授权路径共同构成前提。"
                    value := .term publicSecurityExecution  }
        , { description := "「非经」统摄授权路径，并与「并由公安机关执行」共同作为不受逮捕的例外前提。",
            scope := [("共同条件", "不论采用哪一种批准或决定路径，均须由公安机关执行。")],
            conditionGrouping := some .unlessAll }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜不受逮捕
      | VERB
        | ADV "不",
          { explanation := "欠缺法定程序时禁止逮捕。", value := .term arrestProtection.arrestModality }
        | AUX "受",
          { explanation := "受逮捕的对象是本句公民。", value := .term arrestProtection.arrest }
        | VERB "逮捕" =>
            model_word root_field arrest : ObjectId :=
              ⟨"cn.constitution.art37.arrest"⟩ =>
              { explanation := "逮捕是被规范判断的行为；是否实际发生及执行主体另证。",
                value := .term arrest }
        , { description := "没有合法的批准、决定路径或没有公安机关执行时，不得逮捕；不由此确定具体逮捕程序或责任。",
            formalization := fun node =>
              model_phrase root_field arrestModality : NKind := .prohibition =>
              model_phrase arrestInputs :
                (FactStatus → ObjectId → ObjectId → (ObjectId → ObjectId → FactStatus) →
                  (ObjectId → ObjectId → ObjectId → FactStatus) →
                  (ObjectId → ObjectId → OrgType → ObjectId → FactStatus) →
                  FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) :=
                (fun scope person event identity occurs procedure =>
                  let forCase := procedure person event
                  let procuratorate := forCase arrestProtection.procuratorateOrganization
                  (scope, identity person defineCitizenship.citizenClass,
                   occurs person event arrestProtection.arrest,
                   procuratorate arrestProtection.procuratorateApproval,
                   procuratorate arrestProtection.procuratorateDecision,
                   forCase arrestProtection.courtOrganization arrestProtection.courtDecision,
                   forCase arrestProtection.publicSecurityOrganization arrestProtection.publicSecurityExecution)) =>
              model_phrase arrestRuleFromTree :
                (Except ConditionError (CnLaw.RulePair.Rule
                  (FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus)
                  (NKind × ObjectId) FactStatus)) :=
                (do
                  let tree := arrestProtection.syntax
                  let procedure ← tree.compileCondition fun name =>
                    match name with
                    | `procuratorateApproval => some fun (_, _, _, approval, _, _, _) => approval
                    | `procuratorateDecision => some fun (_, _, _, _, decision, _, _) => decision
                    | `courtDecision => some fun (_, _, _, _, _, decision, _) => decision
                    | `publicSecurityExecution => some fun (_, _, _, _, _, _, execution) => execution
                    | _ => none
                  unless procedure.inputs ==
                      [`procuratorateApproval, `procuratorateDecision, `courtDecision, `publicSecurityExecution] do
                    throw .missingOperand
                  return {
                    applies := fun facts =>
                      let (inScope, citizen, arrest, _, _, _, _) := facts
                      inScope.and (citizen.and (arrest.and (procedure.evaluate facts)))
                    blocked := fun _ => .negated
                    effect := (arrestProtection.arrestModality, arrestProtection.arrest) }) =>
              model_phrase arrestStatusFromNationality :
                (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
                  FactStatus → FactStatus → Except ConditionError FactStatus) :=
                (fun inScope person prcNationality arrest approval decision court execution => do
                  let rule ← arrestProtection.arrestRuleFromTree
                  let citizenship := arrestProtection.citizenForArrest.activeStatus
                    (.established, person, prcNationality)
                  return rule.activeStatus (inScope, citizenship, arrest, approval, decision, court, execution)) =>
                node }
      , { formalization := fun node => node.withClauseLink .conditional (some 0) (some 2) }
    | PUNCT "。"

  -- AI 层级原文：句子｜禁止非法拘禁和以其他方法非法剥夺或者限制公民的人身自由，禁止非法搜查公民的身体。
  | S prohibitDetentionAndSearch source 37 "3"
    -- AI 层级原文：动词短语｜禁止非法拘禁和以其他方法非法剥夺或者限制公民的人身自由
    | VERB
      | VERB "禁止" =>
          model_word root_field detentionModality : NKind := .prohibition =>
            { explanation := "本分句的规范类型为禁止，不推出具体处罚。",
              value := .term detentionModality }
      -- AI 层级原文：动词短语｜非法拘禁和以其他方法非法剥夺或者限制公民的人身自由
      | VERB
        -- AI 层级原文：动词短语｜非法拘禁
        | VERB
          | ADV "非法" .advmod =>
              model_word unlawfulDetention : ObjectId := ⟨"cn.constitution.art37.unlawfulDetention"⟩ =>
                { explanation := "与拘禁证据独立；缺证不判为合法。", value := .term unlawfulDetention }
          | VERB "拘禁" condition_input =>
              model_word root_field detentionAction : ObjectId := ⟨"cn.constitution.art37.detention"⟩ =>
                { explanation := "拘禁行为；是否非法另由证据核定。", value := .term detentionAction }
        | CCONJ "和",
          { explanation := "连接两类独立禁止的行为。", value := .term prohibitDetentionAndSearch.detentionModality }
        -- AI 层级原文：动词短语｜以其他方法非法剥夺或者限制公民的人身自由
        | VERB .conj
          -- AI 层级原文：介词短语·修饰｜以其他方法
          | ADP .adjunction
            | ADP "以",
              { explanation := "引入方式限定。", value := .term prohibitDetentionAndSearch.otherMeans }
            -- AI 层级原文：名词短语｜其他方法
            | NOUN
              | ADJ "其他" =>
                  model_word otherCategory : ObjectId := ⟨"cn.constitution.art37.otherMethodsCharacter"⟩ =>
                    { explanation := "与上一分支的拘禁相区分；只限定所选句法树的修饰范围，不以此证明行为非法。",
                      value := .term otherCategory }
              | NOUN "方法" =>
                  model_word otherMeans : ObjectId := ⟨"cn.constitution.art37.otherMeans"⟩ =>
                    { explanation := "只限定备选句法树选定的动作范围；不取代非法性证据。", value := .term otherMeans }
            , { description := "「以其他方法」是方式修饰语，默认覆盖其后的「剥夺或者限制」。",
                syntaxRef := some `otherMethodPhrase }
          | ADV "非法" .advmod =>
              model_word unlawfulOther : ObjectId := ⟨"cn.constitution.art37.unlawfulOther"⟩ =>
                { explanation := "与剥夺或者限制的行为类别独立。", value := .term unlawfulOther }
          -- AI 层级原文：动词短语｜剥夺或者限制
          | VERB
            -- AI 层级原文：动词短语｜剥夺
            | VERB
              | VERB "剥夺" condition_input =>
                  model_word root_field deprivationAction : ObjectId := ⟨"cn.constitution.art37.deprivation"⟩ =>
                    { explanation := "剥夺公民的人身自由；其他方法与非法性另证。", value := .term deprivationAction }
              , { description := "「剥夺」是并列行为中的第一项，备选读法可只由此项承接「以其他方法」。",
                  syntaxRef := some `deprivationOnly }
            | CCONJ "或者",
              { explanation := "剥夺和限制择一，均以人身自由为对象。", value := .term prohibitDetentionAndSearch.libertyObject }
            -- AI 层级原文：动词短语｜限制
            | VERB .conj
              | VERB "限制" condition_input =>
                  model_word root_field restrictionAction : ObjectId := ⟨"cn.constitution.art37.restriction"⟩ =>
                    { explanation := "限制公民的人身自由；所需方式随选定读法而定。", value := .term restrictionAction }
            , { description := "默认修饰对象是两个行为的并列组。", syntaxRef := some `deprivationOrRestriction }
          -- AI 层级原文：名词短语｜公民的人身自由
          | NOUN
            -- AI 层级原文：名词短语·修饰｜公民的
            | NOUN .adjunction
              | NOUN "公民" =>
                  use_term protectListedOwnership.citizenTerm =>
                    model_word root_field citizenForDeprivation :
                      (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
                      defineCitizenship.model.expected.recognition =>
                      { explanation := "沿用第三十三条第一款的公民身份认定；缺证不作否定。",
                        value := .term citizenForDeprivation }
              | PART "的",
                { explanation := "公民的人身自由。", value := .term prohibitDetentionAndSearch.citizenForDeprivation }
            -- AI 层级原文：名词短语｜人身自由
            | NOUN
              | NOUN "人身" =>
                  model_word libertySphere : ObjectId := personalFreedomInviolable.personalSphere =>
                    { explanation := "复用第一款的人身范围，仍需核对同一公民是否遭受剥夺或限制。",
                      value := .term libertySphere }
              | NOUN "自由" =>
                  model_word libertyObject : ObjectId :=
                    personalFreedomInviolable.personalFreedom =>
                    { explanation := "复用第一款的人身自由概念；本款禁止对其非法剥夺或限制。",
                      value := .term libertyObject }
              , { formalization := fun node => use_term personalFreedomInviolable.personalFreedomTerm => node }
          , { description := "「非法拘禁」单列，不以已证公民身份为前提；「公民的人身自由」限定以其他方法剥夺或限制的一项。",
              syntaxCandidates := [{
                key := some `onlyDeprivation
                modifiers := [[`otherMethodPhrase]]
                fromTargets := [`deprivationOrRestriction]
                target := `deprivationOnly
                reason := "「以其他方法」也可只就近限定「剥夺」，不及于「限制」。只有明确选中这项才按该限定范围推理。" }],
              formalization := fun node =>
                model_phrase root_field personalFreedom : ObjectId :=
                  prohibitDetentionAndSearch.libertyObject =>
                model_phrase libertyScope :
                  (PropertyAttribution ObjectId ObjectId) :=
                  ⟨prohibitDetentionAndSearch.libertyObject, prohibitDetentionAndSearch.libertySphere⟩ =>
                model_phrase root_field freedomDeprivationBan :
                  (CnLaw.RulePair.Rule
                    (FactStatus × FactStatus × FactStatus × FactStatus ×
                      FactStatus × FactStatus × FactStatus × FactStatus)
                    (NKind × ObjectId) FactStatus) :=
                  { applies := fun (inScope, citizen, detention, unlawfulDetention,
                        otherMethod, deprivation, restriction, unlawfulOther) =>
                      inScope.and ((unlawfulDetention.and detention).or
                        (citizen.and (otherMethod.and (unlawfulOther.and
                          (deprivation.or restriction)))))
                    blocked := fun _ => .negated
                    effect := (prohibitDetentionAndSearch.detentionModality,
                      prohibitDetentionAndSearch.personalFreedom) } =>
                -- 备选挂接只改变「限制」是否要求「以其他方法」。
                model_phrase freedomRuleForSyntax :
                  (Option Lean.Name → Except SyntaxSelectionError (type_of% prohibitDetentionAndSearch.freedomDeprivationBan)) :=
                  (fun choice => do
                    let tree := prohibitDetentionAndSearch.syntax
                    let original := prohibitDetentionAndSearch.freedomDeprivationBan
                    let narrow := { original with applies := (fun facts =>
                      let (scope, citizen, _, _, _, _, restriction, unlawfulOther) := facts
                      (original.applies facts).or (scope.and (citizen.and (restriction.and unlawfulOther)))) }
                    let observe := fun (rule : type_of% prohibitDetentionAndSearch.freedomDeprivationBan) facts => rule.activeStatus facts
                    let alternative : SyntaxModelAlternative original observe :=
                      { key := `onlyDeprivation
                        model := narrow
                        evidence := .different
                          (.established, .established, .negated, .negated, .negated, .negated, .established, .established)
                          (by decide) }
                    if choice == some alternative.key && !tree.matchesSyntaxAttachment alternative.key
                        [["以其他方法"]] ["剥夺或者限制"] "剥夺" then
                      throw .invalidCandidateTree
                    tree.selectSyntaxModel choice original [alternative]) =>
                node }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜禁止非法搜查公民的身体
    | VERB .conj
      | VERB "禁止" =>
          model_word root_field searchModality : NKind := .prohibition =>
            { explanation := "本分句的规范类型为禁止，不推出具体处罚。",
              value := .term searchModality }
      -- AI 层级原文：动词短语｜非法搜查公民的身体
      | VERB
        | ADV "非法" .advmod =>
            model_word unlawfulSearch : ObjectId := ⟨"cn.constitution.art37.unlawfulSearch"⟩ =>
              { explanation := "只限定身体搜查，不与拘禁的合法性混用。", value := .term unlawfulSearch }
        | VERB "搜查" condition_input =>
            model_word root_field searchAction : ObjectId := ⟨"cn.constitution.art37.search"⟩ =>
              { explanation := "搜查公民身体；是否非法另由证据核定。", value := .term searchAction }
        -- AI 层级原文：名词短语｜公民的身体
        | NOUN
          -- AI 层级原文：名词短语·修饰｜公民的
          | NOUN .adjunction
            | NOUN "公民" =>
                use_term protectListedOwnership.citizenTerm =>
                  model_word root_field citizenForSearch :
                    (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
                    defineCitizenship.model.expected.recognition =>
                    { explanation := "沿用第三十三条第一款的公民身份认定；缺证不作否定。",
                      value := .term citizenForSearch }
            | PART "的",
              { explanation := "搜查对象为公民的身体。", value := .term prohibitDetentionAndSearch.citizenForSearch }
          | NOUN "身体" =>
              model_word searchObject : ObjectId :=
                ⟨"cn.constitution.art37.body"⟩ =>
                { explanation := "身体是搜查行为的对象；不由此认定任何具体检查程序。",
                  value := .term searchObject }
        , { description := "非法搜查公民身体的行为受禁止；合法性判断和个案证据仍须另核。",
            formalization := fun node =>
              model_phrase root_field body : ObjectId := prohibitDetentionAndSearch.searchObject =>
              model_phrase root_field bodySearchBan :
                (CnLaw.RulePair.Rule
                  (FactStatus × FactStatus × FactStatus × FactStatus)
                  (NKind × ObjectId) FactStatus) :=
                { applies := fun (inScope, citizen, search, unlawfulSearch) =>
                    inScope.and (citizen.and (search.and unlawfulSearch))
                  blocked := fun _ => .negated
                  effect := (prohibitDetentionAndSearch.searchModality,
                    prohibitDetentionAndSearch.body) } =>
              model_phrase evidenceFor :
                (ObjectId → ObjectId → (ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                  ObjectId → FactStatus) :=
                (fun person event evidence key =>
                  let lookup := evidence person event key
                  if key == prohibitDetentionAndSearch.searchAction ||
                     key == prohibitDetentionAndSearch.unlawfulSearch then lookup body
                  else if key == prohibitDetentionAndSearch.detentionAction ||
                          key == prohibitDetentionAndSearch.unlawfulDetention then lookup person
                  else if key == prohibitDetentionAndSearch.otherMeans then
                    lookup prohibitDetentionAndSearch.otherCategory
                  else if key == prohibitDetentionAndSearch.deprivationAction ||
                          key == prohibitDetentionAndSearch.restrictionAction ||
                          key == prohibitDetentionAndSearch.unlawfulOther then
                    lookup prohibitDetentionAndSearch.personalFreedom
                  else .undetermined) =>
              model_phrase article37ConductStatusForEvidence :
                (FactStatus → FactStatus → (ObjectId → FactStatus) → optParam (Option Lean.Name) none →
                  Except SyntaxSelectionError (FactStatus × FactStatus)) :=
                (fun inScope citizen evidence choice => do
                  let tree := prohibitDetentionAndSearch.syntax
                  unless [`detentionAction, `deprivationAction, `restrictionAction, `searchAction].all
                      (SemanticCompleteness.hasUniqueInputLeaf tree) do
                    throw .invalidCandidateTree
                  let rule ← prohibitDetentionAndSearch.freedomRuleForSyntax choice
                  return (rule.activeStatus (inScope, citizen,
                      evidence detentionAction, evidence unlawfulDetention, evidence otherMeans,
                      evidence deprivationAction, evidence restrictionAction, evidence unlawfulOther),
                    prohibitDetentionAndSearch.bodySearchBan.activeStatus (inScope, citizen,
                      evidence searchAction, evidence unlawfulSearch))) =>
              node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.PersonalFreedom

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«037-PersonalFreedom»
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

open CnLaw CnLaw.Organization CnLaw.Syntax
open CnLaw.Semantics.Constitution.PersonalFreedom
open CnLaw.Semantics.OrganizationAuthority
open arrestProtection (arrestRuleFromTree arrestStatusFromNationality)
open prohibitDetentionAndSearch (freedomRuleForSyntax article37ConductStatusForEvidence)

private abbrev ArrestFacts :=
  FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus

#guard prohibitDetentionAndSearch.syntax.matchesSyntaxAttachment `onlyDeprivation
  [["以其他方法"]] ["剥夺或者限制"] "剥夺"

private def sentences := article37.reviewProjection.sentences

private def editions :=
  ["1982-12-04", "1988-04-12", "1993-03-29", "1999-03-15", "2004-03-14", "2018-03-11"]

private def firstQuotation := "中华人民共和国公民的人身自由不受侵犯。"
private def secondQuotation :=
  "任何公民，非经人民检察院批准或者决定或者人民法院决定，并由公安机关执行，不受逮捕。"
private def thirdQuotation :=
  "禁止非法拘禁和以其他方法非法剥夺或者限制公民的人身自由，禁止非法搜查公民的身体。"

#guard sentences.length == 18
#guard (sentences.map (·.source.provision.edition)).eraseDups == editions
#guard editions.all fun edition =>
  (sentences.filter (·.source.provision.edition == edition)).map
      (fun row => (row.source.provision.paragraph, row.source.quotation)) ==
    [("1", firstQuotation), ("2", secondQuotation), ("3", thirdQuotation)]
#guard sentences.all fun row =>
  String.join row.tree.tokens == row.source.quotation

private def spanText (row : SentenceProjection) (bounds : Nat × Nat) : String :=
  ((row.source.quotation.drop bounds.1).take (bounds.2 - bounds.1)).toString

private def hasSpan (row : SentenceProjection) (text : String) : Bool :=
  row.tree.constituentSpans.any fun part => spanText row part.span == text

private def siblings (row : SentenceProjection) (a b : String) : Bool :=
  (row.tree.constituentSpans.filter (fun part => spanText row part.span == a)).any fun left =>
    left.parent.isSome &&
      (row.tree.constituentSpans.filter (fun part => spanText row part.span == b)).any fun right =>
        left.parent == right.parent

private def firstRows := sentences.filter (·.source.quotation == firstQuotation)

-- 「中华人民共和国公民的人身自由」是主语；「不受侵犯」是谓语。
#guard firstRows.all fun row =>
  hasSpan row "中华人民共和国公民" &&
  hasSpan row "人身自由" &&
  siblings row "中华人民共和国公民的" "人身自由" &&
  siblings row "中华人民共和国公民的人身自由" "不受侵犯" &&
  siblings row "人身" "自由"

private def secondRows := sentences.filter (·.source.quotation == secondQuotation)

-- 三条授权路径是人民检察院批准、人民检察院决定、人民法院决定；
-- 公安机关执行与授权路径同在「非经」条件层；「不受逮捕」是主句。
#guard secondRows.all fun row =>
  hasSpan row "人民检察院批准或者决定" &&
  hasSpan row "人民法院决定" &&
  hasSpan row "非经人民检察院批准或者决定或者人民法院决定，并由公安机关执行" &&
  hasSpan row "并由公安机关执行" &&
  siblings row "人民检察院批准或者决定" "人民法院决定" &&
  siblings row "非经" "人民检察院批准或者决定或者人民法院决定" &&
  siblings row "人民检察院批准或者决定或者人民法院决定" "并由公安机关执行" &&
  siblings row "任何公民"
    "非经人民检察院批准或者决定或者人民法院决定，并由公安机关执行，不受逮捕" &&
  siblings row "批准" "决定"

-- This clause has one checked tree retained unchanged in all six editions.
#guard arrestProtection.syntax.subtrees.any fun part =>
  match part.value.cat.link with
  | some (.conditional, some 0, some 2) =>
    part.children.map (fun child => String.join ((ClauseTree.components child).map (·.text))) ==
      ["非经人民检察院批准或者决定或者人民法院决定，并由公安机关执行", "，", "不受逮捕"]
  | _ => false

-- 第三款两个禁止分句并列；第一分句内部「非法拘禁」与「以其他方法非法剥夺或者限制」
-- 并列；「剥夺」与「限制」并列；「其他方法」的窄域读法作为句法候选保留。
private def thirdRows := sentences.filter (·.source.quotation == thirdQuotation)

#guard thirdRows.all fun row =>
  hasSpan row "禁止非法拘禁和以其他方法非法剥夺或者限制公民的人身自由" &&
  hasSpan row "禁止非法搜查公民的身体" &&
  siblings row "禁止非法拘禁和以其他方法非法剥夺或者限制公民的人身自由"
    "禁止非法搜查公民的身体" &&
  siblings row "非法拘禁" "以其他方法非法剥夺或者限制公民的人身自由" &&
  siblings row "剥夺" "限制" &&
  row.tree.subtrees.any fun part =>
    part.value.cat.review.any fun review =>
      review.scope.any fun entry => entry.1 == "句法候选（非默认）"

private def firstSentence := personalFreedomInviolable.model.expected
#guard firstSentence.personalFreedom ==
  (⟨"cn.constitution.art37.personalFreedom"⟩ : CnLaw.Objects.ObjectId)
#guard firstSentence.entitlement.effect ==
  (.right, firstSentence.personalFreedom)
#guard firstSentence.entitlement.activeStatus (.established, .established) == .established
#guard firstSentence.entitlement.activeStatus (.established, .negated) == .negated
#guard firstSentence.entitlement.activeStatus (.negated, .established) == .negated
#guard firstSentence.entitlement.activeStatus (.established, .undetermined) == .undetermined

private def secondSentence := arrestProtection.model.expected
#guard secondSentence.quantified == .universal
#guard secondSentence.procuratorateOrganization == peopleProcuratorateType
#guard secondSentence.courtOrganization == peopleCourtType
#guard secondSentence.publicSecurityOrganization == publicSecurityType
#guard secondSentence.procuratorateApproval ==
  (⟨"cn.constitution.art37.procuratorateApproval"⟩ : CnLaw.Objects.ObjectId)
#guard secondSentence.procuratorateDecision ==
  (⟨"cn.constitution.art37.procuratorateDecision"⟩ : CnLaw.Objects.ObjectId)
#guard secondSentence.courtDecision ==
  (⟨"cn.constitution.art37.courtDecision"⟩ : CnLaw.Objects.ObjectId)
#guard secondSentence.publicSecurityExecution ==
  (⟨"cn.constitution.art37.publicSecurityExecution"⟩ : CnLaw.Objects.ObjectId)
#guard secondSentence.arrest ==
  (⟨"cn.constitution.art37.arrest"⟩ : CnLaw.Objects.ObjectId)
#guard arrestProtection.authorizationRoutes ==
  [secondSentence.procuratorateApproval, secondSentence.procuratorateDecision,
    secondSentence.courtDecision]
#guard arrestRuleFromTree.toOption.any (fun rule => rule.effect == (.prohibition, secondSentence.arrest))

-- Each occurrence must resolve the Article 33 definition, not the spelling.
#guard firstSentence.citizenForFreedom.effect == .definition
#guard secondSentence.citizenForArrest.activeStatus
  (.established, .established, .undetermined) == .undetermined
#guard secondSentence.citizenForArrest.activeStatus
  (.established, .established, .established) == .established
#guard prohibitDetentionAndSearch.model.expected.citizenForDeprivation.effect == .definition
#guard prohibitDetentionAndSearch.model.expected.citizenForSearch.effect == .definition

private def arrestRule := arrestRuleFromTree.toOption.map (·.activeStatus)
#guard arrestRule.any fun active => active
  (.established, .established, .established, .negated, .negated, .negated, .negated)
  == .established
#guard arrestRule.any fun active => active
  (.established, .established, .established, .established, .negated, .negated, .established)
  == .negated
#guard arrestRule.any fun active => active
  (.established, .established, .established, .negated, .established, .negated, .established)
  == .negated
#guard arrestRule.any fun active => active
  (.established, .established, .established, .negated, .negated, .established, .established)
  == .negated
#guard arrestRule.any fun active => active
  (.established, .established, .established, .negated, .negated, .negated, .undetermined)
  == .established
#guard arrestRule.any fun active => active
  (.established, .established, .established, .established, .negated, .negated, .negated)
  == .established
#guard arrestRule.any fun active => active
  (.established, .established, .established, .established, .negated, .negated, .undetermined)
  == .undetermined
#guard arrestRule.any fun active => active
  (.established, .negated, .established, .negated, .negated, .negated, .negated)
  == .negated
#guard arrestRule.any fun active => active
  (.established, .established, .undetermined, .negated, .negated, .negated, .negated)
  == .undetermined
#guard arrestRule.any fun active => active
  (.negated, .established, .established, .negated, .negated, .negated, .negated)
  == .negated

-- The old explicit equation is an independent oracle only in the test.
-- Compare all 81 procedural assignments, including contradictory and absent evidence.
private def statuses : List FactStatus := [.established, .negated, .undetermined]
#guard arrestRule.any fun active =>
  statuses.all fun a => statuses.all fun b => statuses.all fun c => statuses.all fun execution =>
    active (.established, .established, .established, a, b, c, execution) ==
      ((a.or (b.or c)).and execution).not

-- Remove the condition marker from the realized tree but keep every original word.
private def removeConditionGrouping (tree : ClauseTree CnLaw.LegalModel.ReviewTypeBinding)
    (target : ConditionGrouping) : ClauseTree CnLaw.LegalModel.ReviewTypeBinding :=
  tree.fold fun label changed =>
    let update := fun cat : ClauseCategory CnLaw.LegalModel.ReviewTypeBinding =>
      { cat with note := cat.note.map fun note =>
        if note.conditionGrouping == some target then { note with conditionGrouping := none }
        else note }
    match label with
    | .terminal cat word => RoseTree.node (.terminal (update cat) word) changed
    | .phrase cat kind => RoseTree.node (.phrase (update cat) kind) changed
    | .trace name cat => RoseTree.node (.trace name (update cat)) changed
    | .bind name cat => RoseTree.node (.bind name (update cat)) changed

private def probeFact (key : Lean.Name) : Option (Unit → FactStatus) :=
  if [`procuratorateApproval, `procuratorateDecision, `courtDecision,
      `publicSecurityExecution].contains key then some (fun _ => .established) else none

private def missingArrestGrouping := removeConditionGrouping arrestProtection.syntax .unlessAll
#guard (missingArrestGrouping.components.map (·.text)) == (arrestProtection.syntax.components.map (·.text))
#guard match missingArrestGrouping.compileCondition probeFact with
  | .error .ungroupedOperands => true
  | _ => false

private def thirdSentence := prohibitDetentionAndSearch.model.expected
#guard thirdSentence.personalFreedom == firstSentence.personalFreedom
#guard thirdSentence.detentionModality == .prohibition
#guard thirdSentence.searchModality == .prohibition
#guard thirdSentence.freedomDeprivationBan.effect ==
  (.prohibition, thirdSentence.personalFreedom)
#guard thirdSentence.bodySearchBan.effect ==
  (.prohibition, thirdSentence.body)

private def freedomBan := thirdSentence.freedomDeprivationBan
#guard freedomBan.activeStatus
  (.established, .established, .established, .established, .negated, .negated, .negated, .negated)
  == .established
#guard freedomBan.activeStatus
  (.established, .established, .negated, .negated, .established, .established, .negated, .established)
  == .established
#guard freedomBan.activeStatus
  (.established, .established, .negated, .negated, .established, .negated, .established, .established)
  == .established
#guard freedomBan.activeStatus
  (.established, .established, .negated, .negated, .negated, .negated, .negated, .negated)
  == .negated
#guard freedomBan.activeStatus
  (.established, .established, .negated, .negated, .established, .undetermined, .negated, .established)
  == .undetermined
#guard freedomBan.activeStatus
  (.established, .negated, .established, .established, .negated, .negated, .negated, .negated)
  == .established
#guard freedomBan.activeStatus
  (.established, .undetermined, .established, .established, .negated, .negated, .negated, .negated)
  == .established
#guard freedomBan.activeStatus
  (.established, .negated, .negated, .negated, .established, .established, .negated, .established)
  == .negated
#guard freedomBan.activeStatus
  (.established, .undetermined, .negated, .negated, .established, .negated, .established, .established)
  == .undetermined
#guard freedomBan.activeStatus
  (.negated, .established, .established, .established, .negated, .negated, .negated, .negated)
  == .negated

private def searchBan := thirdSentence.bodySearchBan
#guard searchBan.activeStatus (.established, .established, .established, .established)
  == .established
#guard searchBan.activeStatus (.established, .established, .established, .negated)
  == .negated
#guard searchBan.activeStatus (.established, .established, .undetermined, .established)
  == .undetermined
#guard searchBan.activeStatus (.established, .negated, .established, .established)
  == .negated

-- 核三种禁止的外层范围，包含只删搜查适用前提的变异。
#guard statuses.all fun scope =>
  (article37ConductStatusForEvidence scope .established (fun _ => .established)).toOption ==
    some (scope, scope)
#guard statuses.all fun scope => statuses.all fun citizen =>
  statuses.all fun search => statuses.all fun unlawful =>
    searchBan.activeStatus (scope, citizen, search, unlawful) ==
      (scope.and citizen).and (search.and unlawful)

-- 以逐项析取独立核对两种读法。只有「限制」的方式要求随选择改变。
#guard [none, some `onlyDeprivation].all fun choice =>
  (freedomRuleForSyntax choice).toOption.any fun rule =>
    statuses.all fun scope => statuses.all fun citizen =>
    statuses.all fun detention => statuses.all fun illegal =>
    statuses.all fun method => statuses.all fun deprive =>
    statuses.all fun restrict => statuses.all fun unlawful =>
      let limited := if choice.isSome then restrict else restrict.and method
      let other := ((deprive.and method).or limited).and (citizen.and unlawful)
      rule.activeStatus (scope, citizen, detention, illegal, method, deprive, restrict, unlawful) ==
        scope.and ((detention.and illegal).or other)

-- Given the same facts, the materialized reading changes the result. A failed
-- choice cannot silently return the default rule.
#guard (freedomRuleForSyntax none).toOption.any fun rule =>
  rule.activeStatus
    (.established, .established, .negated, .negated, .negated, .negated, .established, .established) == .negated
#guard (freedomRuleForSyntax (some `onlyDeprivation)).toOption.any fun rule =>
  rule.activeStatus
    (.established, .established, .negated, .negated, .negated, .negated, .established, .established) == .established
#guard match freedomRuleForSyntax (some `absent) with
  | .error .unknownCandidate => true
  | _ => false

#guard personalFreedomInviolable.termEntries.any (fun row => row.declaresTerm && row.spelling == "人身自由")
#guard prohibitDetentionAndSearch.termEntries.any (fun row => !row.declaresTerm && row.spelling == "人身自由")
#guard arrestProtection.termEntries.any (fun row => !row.declaresTerm && row.spelling == "公民")

#guard (arrestStatusFromNationality .established .established .established .established
  .negated .negated .negated .negated).toOption == some .established
#guard (arrestStatusFromNationality .established .established .undetermined .established
  .negated .negated .negated .negated).toOption == some .undetermined
#guard (arrestStatusFromNationality .established .established .established .established
  .established .negated .negated .undetermined).toOption == some .undetermined

-- Sibling legal inputs do not substitute for unknown legality of a concrete act.
#guard (article37ConductStatusForEvidence .established .established
  (fun key => if key == thirdSentence.searchAction then .established
    else if key == prohibitDetentionAndSearch.unlawfulSearch then .undetermined
    else .negated)).toOption == some (.negated, .undetermined)
#guard (article37ConductStatusForEvidence .established .established
  (fun key => if key == thirdSentence.restrictionAction ||
    key == prohibitDetentionAndSearch.unlawfulOther then .established else .negated)).toOption ==
    some (.negated, .negated)
#guard (article37ConductStatusForEvidence .established .established
  (fun key => if key == thirdSentence.restrictionAction ||
    key == prohibitDetentionAndSearch.unlawfulOther then .established else .negated)
  (some `onlyDeprivation)).toOption == some (.established, .negated)

-- Each action must read its own identity and the correct legality evidence.
private def conductCases : List (CnLaw.Objects.ObjectId × CnLaw.Objects.ObjectId × Bool) :=
  [(thirdSentence.detentionAction, prohibitDetentionAndSearch.unlawfulDetention, false),
   (thirdSentence.deprivationAction, prohibitDetentionAndSearch.unlawfulOther, false),
   (thirdSentence.restrictionAction, prohibitDetentionAndSearch.unlawfulOther, false),
   (thirdSentence.searchAction, prohibitDetentionAndSearch.unlawfulSearch, true)]

private def conductStatuses : List FactStatus := [.established, .negated, .undetermined]
#guard (conductCases.map (·.1)).eraseDups.length == 4
#guard [prohibitDetentionAndSearch.unlawfulDetention, prohibitDetentionAndSearch.unlawfulOther,
    prohibitDetentionAndSearch.unlawfulSearch].eraseDups.length == 3
#guard conductCases.all (fun (action, legality, isSearch) =>
  conductStatuses.all (fun act =>
    conductStatuses.all (fun legal =>
      let status := act.and legal
      let result := if isSearch then (.negated, status) else (status, .negated)
      (article37ConductStatusForEvidence .established .established (fun key =>
        if key == action then act else if key == legality then legal
        else if key == prohibitDetentionAndSearch.otherMeans then .established
        else .negated)).toOption == some result)))

private def detentionVersusDeprivation (action : CnLaw.Objects.ObjectId) (method : FactStatus) :=
  (article37ConductStatusForEvidence .established .established (fun key =>
    if key == action || key == prohibitDetentionAndSearch.unlawfulDetention ||
      key == prohibitDetentionAndSearch.unlawfulOther then .established
    else if key == prohibitDetentionAndSearch.otherMeans then method
    else .negated)).toOption

#guard [.negated, .undetermined].all (fun method =>
  detentionVersusDeprivation thirdSentence.detentionAction method == some (.established, .negated) &&
  detentionVersusDeprivation thirdSentence.deprivationAction method == some (method, .negated))

#guard personalFreedomInviolable.protectedSphere.subject == personalFreedomInviolable.personalFreedom
#guard prohibitDetentionAndSearch.libertyScope.subject == personalFreedomInviolable.personalFreedom
#guard prohibitDetentionAndSearch.libertyScope.property == personalFreedomInviolable.personalSphere

-- 固定程序事实的 81 组仍保留。这里把外层效力、身份和逮捕事实全部放开，
-- 并用独立的右结合公式检查实际编译结果。失败的编译不可能等于 .ok。
private theorem authorizationAssoc (a b c : FactStatus) :
    (a.or b).or c = a.or (b.or c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem arrestAll (scope citizen arrest a b c execution : FactStatus) :
    (arrestRuleFromTree.map fun rule =>
      rule.activeStatus (scope, citizen, arrest, a, b, c, execution)) =
    .ok (scope.and (citizen.and (arrest.and ((a.or (b.or c)).and execution).not))) := by
  rw [← authorizationAssoc, ← FactStatus.and_established (scope.and _)]
  rfl

private theorem arrestNationalityAll (scope person nationality arrest a b c execution : FactStatus) :
    arrestStatusFromNationality scope person nationality arrest a b c execution =
    .ok (scope.and ((person.and nationality).and (arrest.and ((a.or (b.or c)).and execution).not))) := by
  have h : arrestProtection.model.expected.citizenForArrest.activeStatus
      (.established, person, nationality) = person.and nationality := by
    cases person <;> cases nationality <;> rfl
  rw [← h]
  exact arrestAll scope _ arrest a b c execution

-- 固定前三项后，程序四项可按「存在任一路径且公安执行」的三态归类。
-- 用同一证据状态的批准、否定的两项决定、肯定的执行作代表，不合并未知与否定。
private theorem arrestRepresentative (scope citizen arrest a b c execution : FactStatus) :
    let run := fun x y z w => arrestRuleFromTree.map fun rule =>
      rule.activeStatus (scope, citizen, arrest, x, y, z, w)
    let key := (a.or (b.or c)).and execution
    run a b c execution = run key .negated .negated .established := by
  dsimp only
  rw [arrestAll, arrestAll]
  generalize (a.or (b.or c)).and execution = key
  cases key <;> rfl

#print axioms arrestRepresentative
#print axioms arrestNationalityAll

open CnLaw.Objects CnLaw.Semantics.Constitution
private def person37 : ObjectId := ⟨"case.person"⟩
private def event37 : ObjectId := ⟨"case.arrest"⟩
#guard statuses.all fun status =>
  personalFreedomInviolable.protectedFor person37 .established
    (fun who country kind => if who == person37 && country == GeneralPrinciple.stateNature.subject.id &&
       kind == PrivateProperty.protectListedOwnership.citizen then status else .undetermined) == status

private def procedure37 (record : ObjectId) (issuer : OrgType) (act : ObjectId)
    (execution : FactStatus) : ArrestFacts :=
  arrestProtection.arrestInputs .established person37 event37
    (fun who kind => .ofBool (who == person37 && kind == PrivateProperty.protectListedOwnership.citizen))
    (fun who event key => .ofBool (who == person37 && event == event37 && key == secondSentence.arrest))
    (fun who event org key =>
      if who != person37 || event != record then .undetermined
      else if org == publicSecurityType && key == secondSentence.publicSecurityExecution then execution
      else .ofBool (org == issuer && key == act))

#guard procedure37 event37 peopleProcuratorateType secondSentence.procuratorateApproval .established ==
  (.established, .established, .established, .established, .negated, .negated, .established)
#guard procedure37 event37 peopleProcuratorateType secondSentence.procuratorateDecision .established ==
  (.established, .established, .established, .negated, .established, .negated, .established)
#guard procedure37 event37 peopleCourtType secondSentence.courtDecision .established ==
  (.established, .established, .established, .negated, .negated, .established, .established)
-- 此处肯定的是逮捕禁令适用，错误机关的行为不能满足程序条件。
#guard arrestRule.any fun active =>
  let check := fun org act => active (procedure37 event37 org act .established)
  check peopleCourtType secondSentence.procuratorateApproval == .established &&
  check peopleProcuratorateType secondSentence.courtDecision == .established &&
  check publicSecurityType secondSentence.procuratorateDecision == .established &&
  active (procedure37 person37 peopleCourtType secondSentence.courtDecision .established) == .undetermined &&
  statuses.all fun status =>
    active (procedure37 event37 peopleCourtType secondSentence.courtDecision status) == status.not

open prohibitDetentionAndSearch in
private def selected37 (action target record : ObjectId) (method : FactStatus)
    (choice : Option Lean.Name) :=
  article37ConductStatusForEvidence .established .established
    (evidenceFor person37 event37 fun who event key object =>
      if who != person37 || event != record then .undetermined
      else if key == otherMeans then
        if object == otherCategory then method else .undetermined
      else if key == action || key == unlawfulOther || key == unlawfulSearch || key == unlawfulDetention then
        if object == target then .established else .undetermined
      else .negated) choice

open prohibitDetentionAndSearch in
#guard statuses.all fun method =>
  let query := selected37 restrictionAction personalFreedom event37 method
  (query none).toOption == some (method, .negated) &&
  (query (some `onlyDeprivation)).toOption == some (.established, .negated) &&
  (selected37 deprivationAction personalFreedom event37 method (some `onlyDeprivation)).toOption ==
    some (method, .negated) &&
  (selected37 detentionAction person37 event37 method none).toOption == some (.established, .negated) &&
  (selected37 searchAction body event37 method (some `onlyDeprivation)).toOption == some (.negated, .established)
open prohibitDetentionAndSearch in
#guard (selected37 searchAction personalFreedom event37 .established none).toOption ==
  some (.negated, .undetermined)
open prohibitDetentionAndSearch in
#guard (selected37 searchAction body person37 .established none).toOption ==
  some (.undetermined, .undetermined)
open prohibitDetentionAndSearch in
#guard match selected37 restrictionAction personalFreedom event37 .negated (some `absent) with
  | .error .unknownCandidate => true
  | _ => false
CNLAW-END-TESTS -/
