import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«010-Land»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«012-PublicProperty»

/-!
# 宪法总纲：私有财产与继承

2004 年分别规定私有财产不可侵犯、依法保护财产权与继承权，以及依法征收征用并给予补偿。
旧版所有权保护和继承权的范围由各自原文确定；本条不代替具体权属、继承资格或征收程序的判断。
-/
namespace CnLaw.Semantics.Constitution.PrivateProperty

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.Land
open CnLaw.Semantics.Constitution.PublicProperty (inviolability)

formalized_article article13
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜国家保护公民的合法的收入、储蓄、房屋和其他合法财产的所有权。
  | S protectListedOwnership source 13 "1" retained_from .enacted1982 through .amended1999
    | NOUN "国家" =>
        model state : ObjectId := stateNature.subject.id =>
          { explanation := "此句只规定国家保护职责。", value := .term state }
    -- AI 层级原文：动词短语｜保护公民的合法的收入、储蓄、房屋和其他合法财产的所有权
    | VERB
      | VERB "保护" =>
          model protectionKind : NKind := .duty =>
            { explanation := "保护的是所有权，不由此直接移转财产。", value := .term protectionKind }
      -- AI 层级原文：名词短语｜公民的合法的收入、储蓄、房屋和其他合法财产的所有权
      | NOUN
        -- AI 层级原文：名词短语·修饰｜公民的合法的收入、储蓄、房屋和其他合法财产的
        | NOUN .adjunction
          -- AI 层级原文：名词短语·修饰｜公民的
          | NOUN .adjunction
            | NOUN "公民" export_term citizenTerm =>
                model root_field citizen : ObjectId := ⟨"cn.constitution.citizen"⟩ =>
                  { explanation := "本款使用公民身份作为适用条件，不在此另定国籍条件。"
                    value := .term citizen }
            | PART "的" =>
                model citizenHolder :
                  ((ObjectId → ObjectId → FactStatus) → ObjectId → ObjectId → FactStatus) :=
                  (fun classify holder category => classify holder category) =>
                    { explanation := "把公民条件接到所有权人，不能用财产身份替代。", value := .term citizenHolder }
          -- AI 层级原文：形容词短语·修饰｜合法的
          | ADJ .adjunction
            | ADJ "合法" =>
                model lawfulAsset : ObjectId := ⟨"cn.constitution.art13.historicalLawfulAsset"⟩ =>
                  { explanation := "收入、储蓄、房屋和其他财产均须核对合法性。", value := .term lawfulAsset }
            | PART "的" =>
                model qualifiedAsset :
                  ((ObjectId → ObjectId → FactStatus) → ObjectId → ObjectId → FactStatus) :=
                  protectListedOwnership.citizenHolder =>
                    { explanation := "将合法性应用于受保护的财产，各类别均适用。", value := .term qualifiedAsset }
          -- AI 层级原文：名词短语｜收入、储蓄、房屋和其他合法财产
          | NOUN
            | NOUN "收入" =>
                model income : ObjectId := ⟨"cn.constitution.art13.historicalIncome"⟩ =>
                  { explanation := "收入是列举的一项，不须同时是房屋。", value := .term income }
            | PUNCT "、"
            | NOUN "储蓄" .conj =>
                model savings : ObjectId := ⟨"cn.constitution.art13.historicalSavings"⟩ =>
                  { explanation := "储蓄有自己的分类证据。", value := .term savings }
            | PUNCT "、"
            | NOUN "房屋" .conj =>
                model house : ObjectId := ⟨"cn.constitution.art13.historicalHouse"⟩ =>
                  { explanation := "房屋是并列分支，不与收入或储蓄累加。", value := .term house }
            | CCONJ "和" =>
                model listedAlternatives :
                  (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
                  (fun income savings house other => income.or (savings.or (house.or other))) =>
                    { explanation := "同一财产可凭任一列举类别或其他合法财产分支取证。", value := .term listedAlternatives }
            -- AI 层级原文：名词短语｜其他合法财产
            | NOUN .conj
              | ADJ "其他" =>
                  model openCategory : ObjectId := ⟨"cn.constitution.art13.historicalOtherAsset"⟩ =>
                    { explanation := "原文保留列举外的财产分支，不以前三类穷尽。", value := .term openCategory }
              | ADJ "合法" =>
                  model otherLawfulAsset : ObjectId := protectListedOwnership.lawfulAsset =>
                    { explanation := "对其他财产再次明示合法，指的是同一对象，不另外证明另一笔财产。", value := .term otherLawfulAsset }
              | NOUN "财产" =>
                  model assetDomain : ObjectId := inviolability.propertyDomain =>
                    { explanation := "复用第十二条的财产中心概念，不把公共权属带入。", value := .term assetDomain }
          | PART "的" =>
              model ownershipOfAsset :
                ((ObjectId → ObjectId → ObjectId → FactStatus) →
                  ObjectId → ObjectId → ObjectId → FactStatus) :=
                (fun claim holder asset ownership => claim holder asset ownership) =>
                  { explanation := "把前列财产作为所有权客体，同时保留具体权利人。", value := .term ownershipOfAsset }
        | NOUN "所有权" =>
            model ownership : ObjectId := ⟨"cn.constitution.art13.historicalOwnership"⟩ =>
              { explanation := "所有权是本句保护的权利，需要单独查明财产与权利人的关系。", value := .term ownership }
      , { description := "旧版保护列举财产及其他合法财产的所有权；四类不必同时成立，归属与合法性仍须查明。",
          formalization := fun node =>
            model root_field protection :
              (CnLaw.RulePair.Rule
                (FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus)
                NKind FactStatus) :=
              { applies := fun (inScope, citizenOwner, lawful, income, savings, house, otherAsset) =>
                  inScope.and ((citizenOwner.and lawful).and
                    (protectListedOwnership.listedAlternatives income savings house otherAsset))
                blocked := fun _ => .negated
                effect := protectListedOwnership.protectionKind } =>
            model protectionForAsset :
              (FactStatus → ObjectId → ObjectId → ObjectId → (ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → FactStatus) → FactStatus × NKind × ObjectId) :=
              (fun inScope actor holder asset personClass assetClass claim =>
                let status := if actor == protectListedOwnership.state then inScope else .negated
                let lawful := protectListedOwnership.qualifiedAsset assetClass asset protectListedOwnership.lawfulAsset
                let other := (assetClass asset protectListedOwnership.assetDomain).and
                  ((assetClass asset protectListedOwnership.openCategory).and
                    (assetClass asset protectListedOwnership.otherLawfulAsset))
                (protection.activeStatus
                  (status, protectListedOwnership.citizenHolder personClass holder protectListedOwnership.citizen, lawful,
                   assetClass asset protectListedOwnership.income, assetClass asset protectListedOwnership.savings,
                   assetClass asset protectListedOwnership.house, other) |>.and
                    (protectListedOwnership.ownershipOfAsset claim holder asset protectListedOwnership.ownership),
                 protection.effect, protectListedOwnership.ownership)) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜公民的合法的私有财产不受侵犯。
  | S privatePropertyRight source 13 "1" retained_from .amended2004
    -- AI 层级原文：名词短语｜公民的合法的私有财产
    | NOUN
      -- AI 层级原文：名词短语·修饰｜公民的
      | NOUN .adjunction
        | NOUN "公民" =>
            use_term protectListedOwnership.citizenTerm =>
              model citizenScope : ObjectId := protectListedOwnership.citizen =>
                { explanation := "此处复用公民身份，和财产权属要分别查。", value := .term citizenScope }
        | PART "的" =>
            model root_field titleOf :
              ((ObjectId → ObjectId → ObjectId → FactStatus) → ObjectId → ObjectId → ObjectId → FactStatus) :=
              (fun title holder asset nature => title holder asset nature) =>
                { explanation := "公民与同一财产之间须有权属依据。", value := .term titleOf }
      -- AI 层级原文：形容词短语·修饰｜合法的
      | ADJ .adjunction
        | ADJ "合法" =>
            model lawfulness : ObjectId := ⟨"cn.constitution.art13.lawfulPrivateProperty"⟩ =>
              { explanation := "只保护合法私有财产，不用公民身份代替财产合法性。", value := .term lawfulness }
        | PART "的" =>
            model lawfulObject :
              ((ObjectId → ObjectId → FactStatus) → ObjectId → ObjectId → FactStatus) :=
              (fun legal asset key => legal asset key) =>
                { explanation := "合法性限定该项财产，不以公民身份替代。", value := .term lawfulObject }
      -- AI 层级原文：名词短语｜私有财产
      | NOUN
        | ADJ "私有" =>
            model root_field privateCharacter : ObjectId := ⟨"cn.constitution.art13.privateCharacter"⟩ =>
              { explanation := "限定权属性质；不把公共财产带入本款。", value := .term privateCharacter }
        | NOUN "财产" =>
            model root_field property : ObjectId :=
              ⟨"cn.constitution.art13.privatePropertyOfCitizens"⟩ =>
                { explanation := "本款保障的是公民的合法私有财产；具体财产和权利人须查证。",
                  value := .term property }
    -- AI 层级原文：动词短语｜不受侵犯
    | VERB
      | ADV "不" =>
          model negate : (Bool → Bool) := Bool.not =>
            { explanation := "否定受侵犯的可容许性，不证明现实中没有侵犯。", value := .term negate }
      -- AI 层级原文：动词短语｜受侵犯
      | VERB
        | AUX "受" =>
            model patientOf : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) :=
              PropertyAttribution.mk =>
                { explanation := "财产为受事，未指定侵害人。", value := .term patientOf }
        | VERB "侵犯" =>
            model infringement : ObjectId := ⟨"cn.constitution.art13.privatePropertyInfringement"⟩ =>
              { explanation := "原则不等于认定一次行为已经侵犯财产，也不自动推出处罚。",
                value := .term infringement }
      , { description := "确认保护范围，不先认定某次妨害已构成侵犯或可以处罚。",
          formalization := fun node =>
            model root_field protection :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
              { applies := fun (inScope, citizen, privateAsset, lawful) =>
                  inScope.and ((citizen.and privateAsset).and lawful)
                blocked := fun _ => .negated
                effect := .right } =>
            model protectionInContext :
              (FactStatus → ObjectId → ObjectId → (ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → FactStatus) → FactStatus × NKind) :=
              (fun inScope holder asset person ownership lawful =>
                (privatePropertyRight.protection.activeStatus
                  (inScope, person holder privatePropertyRight.citizenScope,
                    privatePropertyRight.titleOf ownership holder asset privatePropertyRight.privateCharacter,
                    privatePropertyRight.lawfulObject lawful asset privatePropertyRight.lawfulness), privatePropertyRight.protection.effect)) =>
            model inviolabilityRelation : (PropertyAttribution ObjectId ObjectId) :=
              (privatePropertyRight.patientOf privatePropertyRight.property privatePropertyRight.infringement) =>
            model permitsInfringement : (ObjectId → ObjectId → Option Bool) :=
              (fun asset act =>
                if asset == (inviolabilityRelation).subject && act == (inviolabilityRelation).property
                then some (privatePropertyRight.negate true) else none) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家依照法律规定保护公民的私有财产的继承权。
  | S protectInheritance source 13 "2"
      ({ conclusion := "国家依法保护公民财产相关的权利。旧版此句专指继承权，新版并列私有财产权与继承权。",
         scopeNote := "旧版私有财产限定继承权，新版它只在财产权一支内。不据本款决定具体继承人或份额。",
         value := protectedRights.map (fun evaluate => evaluate state) })
    | NOUN "国家" =>
        model state : ObjectId := stateNature.subject.id =>
          { explanation := "保护义务的主体，不指定受理个案的机关。", value := .term state }
    -- AI 层级原文：动词短语｜依照法律规定保护公民的私有财产的继承权
    | VERB bind_selected protectedRights :=
        (match earlier, later with
         | some ((asset, nature), propertyClaim, (inherited, action)), none
         | none, some ((asset, nature), propertyClaim, (inherited, action)) =>
           if nature == privatePropertyRight.privateCharacter && action == protectInheritance.inheritanceAction then
             some (protection asset propertyClaim inherited citizenScope ruleSource.property belongsTo)
           else none
         | _, _ => none)
      -- AI 层级原文：介词短语·修饰｜依照法律规定
      | ADP .adjunction bind_selected ruleSource := (accordingTo statute law)
        | ADP "依照" =>
            model accordingTo : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) :=
              PropertyAttribution.mk =>
                { explanation := "法律规定约束整个保护行为。", value := .term accordingTo }
        -- AI 层级原文：名词短语｜法律规定
        | NOUN
          | NOUN "法律" =>
              model statute : ObjectId := ⟨"cn.constitution.art13.statuteForProtectedClaims"⟩ =>
                  { explanation := "法律是依据的来源，须有适用规定，不只是提到某部法律。", value := .term statute }
          | NOUN "规定" =>
              model law : ObjectId := ⟨"cn.constitution.art13.protectionLegalBasis"⟩ =>
                  { explanation := "两项保护共用法律依据，不能从存在一项权利推出另一项。"
                    value := .term law }
      | VERB "保护" =>
          model protection :
            (ObjectId → Option ObjectId → ObjectId → ObjectId → ObjectId →
              ((ObjectId → FactStatus) → ObjectId → FactStatus) → ObjectId →
              ((FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus →
                FactStatus × FactStatus) ×
                (FactStatus → ObjectId → (ObjectId → FactStatus) → (ObjectId → FactStatus) →
                  (ObjectId → FactStatus) → FactStatus × FactStatus))) :=
            (fun asset propertyClaim inherited citizenCategory basis belongsTo state =>
              let assess := fun (inScope, citizen, privateAsset, legalBasis, propertyAtIssue, inheritanceAtIssue) =>
                let applies := inScope.and ((citizen.and privateAsset).and legalBasis)
                (if propertyClaim.isSome then applies.and propertyAtIssue else .negated,
                  applies.and inheritanceAtIssue)
              (assess, fun force who classify legal claim =>
                let privateAsset := classify asset
                -- In the revised printing only the separate property-right branch
                -- depends on evidence concerning this private asset.
                let commonAsset := if propertyClaim.isSome then .established else privateAsset
                assess (if who == state then force else .negated, belongsTo classify citizenCategory,
                  commonAsset, legal basis, (propertyClaim.elim .negated claim).and privateAsset, claim inherited))) =>
              { explanation := "财产权与继承权各自需要证据。新版的私有财产限定财产权，旧版则限定继承权。",
                value := .term protection }
      -- AI 层级原文：名词短语｜公民的私有财产的继承权
      | NOUN
        -- AI 层级原文：名词短语·修饰｜公民的
        | NOUN .adjunction
          | NOUN "公民" =>
              use_term protectListedOwnership.citizenTerm =>
                model citizenScope : ObjectId := protectListedOwnership.citizen =>
                    { explanation := "历版共有的公民身份范围。", value := .term citizenScope }
          | PART "的" =>
              model belongsTo : ((ObjectId → FactStatus) → ObjectId → FactStatus) :=
                (fun classify holder => classify holder) =>
                  { explanation := "权利主体为公民，新版两项共用。", value := .term belongsTo }
        -- AI 层级原文：名词短语｜私有财产的继承权
        | NOUN through .amended1999 bind_selected earlier :=
            (inheritanceOf (historicalAsset, historicalPrivateCharacter) (historicalInheritance, inheritanceAction))
          -- AI 层级原文：名词短语·修饰｜私有财产的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜私有财产
            | NOUN
              | ADJ "私有" =>
                  model historicalPrivateCharacter : ObjectId := privatePropertyRight.privateCharacter =>
                    { explanation := "修饰财产，继承权以此类财产为对象。", value := .term historicalPrivateCharacter }
              | NOUN "财产" =>
                  model historicalAsset : ObjectId := privatePropertyRight.property =>
                      { explanation := "这是旧句继承权所关涉的私有财产。", value := .term historicalAsset }
            | PART "的" =>
                model inheritanceOf :
                  (ObjectId × ObjectId → ObjectId × ObjectId →
                    (ObjectId × ObjectId) × Option ObjectId × (ObjectId × ObjectId)) :=
                  (fun asset right => (asset, none, right)) =>
                    { explanation := "私有财产是本句继承权的对象。", value := .term inheritanceOf }
          -- AI 层级原文：名词短语｜继承权
          | NOUN
            | VERB "继承" =>
                model inheritanceAction : ObjectId := ⟨"cn.constitution.art13.inheritanceAction"⟩ =>
                  { explanation := "描述权利所关涉的承继行为，不决定继承人或份额。", value := .term inheritanceAction }
            | NOUN "权" =>
                model historicalInheritance : ObjectId := ⟨"cn.constitution.art13.inheritanceRight"⟩ =>
                    { explanation := "旧版只单列此项；它的对象是私有财产。"
                      value := .term historicalInheritance }
        -- AI 层级原文：名词短语｜私有财产权和继承权
        | NOUN retained_from .amended2004 bind_selected later :=
            (pairedClaims (currentAsset, currentPrivateCharacter) propertyRights
              (currentInheritance, currentInheritanceAction))
          -- AI 层级原文：名词短语｜私有财产权
          | NOUN
            | ADJ "私有" =>
                model currentPrivateCharacter : ObjectId := privatePropertyRight.privateCharacter =>
                  { explanation := "新版首支的私有性质不修饰并列的继承权一词。",
                    value := .term currentPrivateCharacter }
            | NOUN "财产" =>
                model currentAsset : ObjectId := privatePropertyRight.property =>
                    { explanation := "挂在新版首项财产权，不补写原文未作的修饰。", value := .term currentAsset }
            | NOUN "权" =>
                model propertyRights : ObjectId := ⟨"cn.constitution.art13.privatePropertyRight"⟩ =>
                    { explanation := "新版独立列为受保护的权利，不充当「继承权」的修饰语。",
                      value := .term propertyRights }
          | CCONJ "和" =>
              model pairedClaims :
                (ObjectId × ObjectId → ObjectId → ObjectId × ObjectId →
                  (ObjectId × ObjectId) × Option ObjectId × (ObjectId × ObjectId)) :=
                (fun asset right inherited => (asset, some right, inherited)) =>
                  { explanation := "私有财产权与继承权并列，前项不充当后项的条件。", value := .term pairedClaims }
          -- AI 层级原文：名词短语｜继承权
          | NOUN .conj
            | VERB "继承" =>
                model currentInheritanceAction : ObjectId := protectInheritance.inheritanceAction =>
                  { explanation := "沿用旧版继承的行为含义，句法上已与财产权并列。",
                    value := .term currentInheritanceAction }
            | NOUN "权" =>
                model currentInheritance : ObjectId := protectInheritance.historicalInheritance =>
                    { explanation := "继承权仍受保护；不把并列的财产权读成其前置条件。"
                      value := .term currentInheritance }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家为了公共利益的需要，可以依照法律规定对公民的私有财产实行征收或者征用并给予补偿。
  | S acquirePrivateProperty source 13 "3" retained_from .amended2004
    | NOUN "国家" =>
        model state : ObjectId := stateNature.subject.id =>
          { explanation := "本款授予国家有条件的权力，不由此指定具体执行机关。", value := .term state }
    -- AI 层级原文：动词短语｜为了公共利益的需要，可以依照法律规定对公民的私有财产实行征收或者征用并给予补偿
    | VERB
      -- AI 层级原文：介词短语·修饰｜为了公共利益的需要
      | ADP .adjunction
        | ADP "为了" =>
            model forPublicNeed :
              ((ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                ObjectId → PropertyAttribution ObjectId ObjectId → ObjectId → FactStatus) :=
              (fun evidence asset purpose need =>
                evidence asset purpose.subject purpose.property need) =>
              { explanation := "本次措施必须对应这一财产的公共利益需要，不能用另一财产的需要替代。",
                value := .term forPublicNeed }
        -- AI 层级原文：名词短语｜公共利益的需要
        | NOUN
          -- AI 层级原文：名词短语·修饰｜公共利益的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜公共利益
            | NOUN
              | ADJ "公共" =>
                  model publicPurpose : ObjectId := acquireLand.publicQualifier =>
                    { explanation := "此处的目的也必须是公共的，不以执行者自己的利益代替。", value := .term publicPurpose }
              | NOUN "利益" =>
                  model interest : ObjectId := acquireLand.interestHead =>
                    { explanation := "复用第十条公共利益，但仍须核对本次措施的具体需要。", value := .term interest }
              , { formalization := fun node => use_term acquireLand.publicInterestTerm => node }
            | PART "的" =>
                model publicNeedOf : (PropertyAttribution ObjectId ObjectId) :=
                  ⟨acquirePrivateProperty.interest, acquirePrivateProperty.publicPurpose⟩ =>
                    { explanation := "需要指向公共利益，不能借用其他目的。", value := .term publicNeedOf }
          | NOUN "需要" =>
              model need : ObjectId := ⟨"cn.constitution.art13.publicInterestNeed"⟩ =>
                { explanation := "公共利益的实际需要；并不由某个行动名称证成。", value := .term need }
      | PUNCT "，"
      | AUX "可以" =>
          model acquisitionModality : NKind := .power =>
            { explanation := "条件成立才有权力；有权本身不是已行使。", value := .term acquisitionModality }
      -- AI 层级原文：介词短语·修饰｜依照法律规定
      | ADP .adjunction
        | ADP "依照" =>
            model inAccordance :
              ((ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) :=
              (fun evidence asset act statute provision => evidence asset act statute provision) =>
              { explanation := "须核对同一财产、同一措施及具体适用规定；不能借用另一措施的依据。",
                value := .term inAccordance }
        -- AI 层级原文：名词短语｜法律规定
        | NOUN
          | NOUN "法律" =>
              model statute : ObjectId := ⟨"cn.constitution.art13.statuteForAcquisition"⟩ =>
                { explanation := "须为本次征收或征用适用的法律，不得从土地规则自动转用。", value := .term statute }
          | NOUN "规定" =>
              model basis : ObjectId := ⟨"cn.constitution.art13.acquisitionLegalBasis"⟩ =>
                { explanation := "两种取得方式都须另有法律依据。", value := .term basis }
      -- AI 层级原文：介词短语·修饰｜对公民的私有财产
      | ADP .adjunction
        | ADP "对" =>
            model directedAt :
              ((ObjectId → ObjectId → FactStatus) → (ObjectId → ObjectId → ObjectId → FactStatus) →
                ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) :=
              (fun identity title owner asset citizen privateClass =>
                (identity owner citizen).and (privatePropertyRight.titleOf title owner asset privateClass)) =>
              { explanation := "公民身份和私有权属必须指向这一权利人和这一财产。",
                value := .term directedAt }
        -- AI 层级原文：名词短语｜公民的私有财产
        | NOUN
          -- AI 层级原文：名词短语·修饰｜公民的
          | NOUN .adjunction
            | NOUN "公民" =>
                use_term protectListedOwnership.citizenTerm =>
                  model citizenScope : ObjectId := protectListedOwnership.citizen =>
                    { explanation := "核对同一财产的权利人是否为公民。", value := .term citizenScope }
            | PART "的",
                { explanation := "公民与财产之间的私有权属。", value := .term privatePropertyRight.titleOf }
          -- AI 层级原文：名词短语｜私有财产
          | NOUN
            | ADJ "私有" =>
                model privateCharacter : ObjectId := privatePropertyRight.privateCharacter =>
                  { explanation := "连接本条的私有权属条件，不从公民身份推定所有权。", value := .term privateCharacter }
            | NOUN "财产" =>
                model property : ObjectId := privatePropertyRight.property =>
                  { explanation := "复用所指财产概念；本款的适用条件以本款法源证据为准。",
                    value := .term property }
      -- AI 层级原文：动词短语｜实行征收或者征用并给予补偿
      | VERB
        | VERB "实行" =>
            model implementation : ObjectId := ⟨"cn.constitution.art13.implementation"⟩ =>
              { explanation := "补偿依附于已实行的行为，而不是仅有权实行。", value := .term implementation }
        -- AI 层级原文：动词短语｜征收或者征用
        | VERB
          | VERB "征收" =>
              model taking : ObjectId := ⟨"cn.constitution.art13.expropriation"⟩ =>
                { explanation := "私有财产征收；不从土地征收的个案事实推断。", value := .term taking }
          | CCONJ "或者" =>
              model alternatives : (FactStatus → FactStatus → FactStatus) := FactStatus.or =>
                { explanation := "征收、征用各自成立即可，不要求同时具备。",
                  value := .term alternatives }
          | VERB "征用" .conj =>
              model requisition : ObjectId := ⟨"cn.constitution.art13.requisition"⟩ =>
                { explanation := "私有财产征用；与征收分别核证。", value := .term requisition }
        | ADV "并" =>
            model compensationFollows :
              (FactStatus → FactStatus → FactStatus) := FactStatus.and =>
              { explanation := "补偿职责跟随有权且实际实行的同一种措施；权力本身不使补偿职责成立。",
                value := .term compensationFollows }
        -- AI 层级原文：动词短语｜给予补偿
        | VERB
          | VERB "给予" =>
              model grant : ObjectId := ⟨"cn.constitution.art13.grantCompensation"⟩ =>
                { explanation := "在已实行的一支上产生给予补偿的职责，不表示已支付。", value := .term grant }
          | NOUN "补偿" =>
              model compensation : ObjectId := ⟨"cn.constitution.art13.compensation"⟩ =>
                { explanation := "补偿附随于实际依法实行的那一支，不限于征用。", value := .term compensation }
      , { description := "补偿附随于依法实行征收或征用，不限于后者；权力成立不表示措施已经实施。",
          formalization := fun node =>
            -- occurred 只表示所选措施已实施，不得先合并两项实施证据。
            -- 按措施查询用 acquisitionFor，核对具体财产用 acquisitionForAsset。
            model root_field acquisition :
              (FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus ×
                FactStatus → FactStatus × FactStatus) :=
              (fun (inScope, citizen, privateAsset, publicNeed, legalBasis, takes, requisitions, occurred) =>
                let power := inScope.and ((citizen.and privateAsset).and
                  (publicNeed.and (legalBasis.and
                    (acquirePrivateProperty.alternatives takes requisitions))))
                (power, acquirePrivateProperty.compensationFollows power occurred)) =>
            model root_field acquisitionFor :
              (FactStatus → ObjectId → (ObjectId → FactStatus) → (ObjectId → FactStatus) →
                (ObjectId → FactStatus) → (ObjectId → FactStatus) →
                ((NKind × FactStatus) × (NKind × ObjectId × FactStatus))) :=
              (fun inScope actor classify condition authorized exercised =>
                let scope := if actor == acquirePrivateProperty.state then inScope else .negated
                let citizen := classify acquirePrivateProperty.citizenScope
                let asset := classify acquirePrivateProperty.property
                let need := condition acquirePrivateProperty.need
                let basis := condition acquirePrivateProperty.basis
                let taking := authorized acquirePrivateProperty.taking
                let requisition := authorized acquirePrivateProperty.requisition
                let rule := acquirePrivateProperty.acquisition
                let assess := fun taking requisition occurred =>
                  rule (scope, citizen, asset, need, basis, taking, requisition, occurred)
                let (power, _) := assess taking requisition .negated
                let (_, takingCompensation) := assess taking .negated (exercised acquirePrivateProperty.taking)
                let (_, requisitionCompensation) := assess .negated requisition
                  (exercised acquirePrivateProperty.requisition)
                ((acquirePrivateProperty.acquisitionModality, power),
                  (.duty, acquirePrivateProperty.compensation,
                    acquirePrivateProperty.alternatives takingCompensation requisitionCompensation))) =>
            model compensationAction : (PropertyAttribution ObjectId ObjectId) :=
              ⟨acquirePrivateProperty.compensation, acquirePrivateProperty.grant⟩ =>
            model acquisitionForAsset :
              (FactStatus → ObjectId → ObjectId → ObjectId →
                (ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → FactStatus) →
                ((NKind × FactStatus) × (NKind × ObjectId × FactStatus))) :=
              (fun inScope actor owner asset identity hasPrivateTitle purpose legal authorizes exercises =>
                let scope := if actor == acquirePrivateProperty.state then inScope else .negated
                let qualifyingTitle := acquirePrivateProperty.directedAt identity hasPrivateTitle owner asset
                  acquirePrivateProperty.citizenScope acquirePrivateProperty.privateCharacter
                let needed := acquirePrivateProperty.forPublicNeed purpose asset
                  acquirePrivateProperty.publicNeedOf acquirePrivateProperty.need
                let each := fun act =>
                  let allowed := (scope.and qualifyingTitle).and (needed.and
                    ((acquirePrivateProperty.inAccordance legal asset act
                      acquirePrivateProperty.statute acquirePrivateProperty.basis).and
                      (authorizes owner asset act)))
                  (allowed, acquirePrivateProperty.compensationFollows allowed
                    (exercises asset acquirePrivateProperty.implementation act))
                let (takePower, takeDuty) := each acquirePrivateProperty.taking
                let (requestPower, requestDuty) := each acquirePrivateProperty.requisition
                ((acquirePrivateProperty.acquisitionModality, acquirePrivateProperty.alternatives takePower requestPower),
                 (.duty, acquirePrivateProperty.compensation, acquirePrivateProperty.alternatives takeDuty requestDuty))) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.PrivateProperty

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.LegalModel CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.PrivateProperty

private def sentences := article13.reviewProjection.sentences
#guard sentences.length == 14
#guard (sentences.filter (·.source.provision.paragraph == "3")).map (·.source.provision.edition)
  == ["2004-03-14", "2018-03-11"]
#guard (sentences.filter (·.legacyDeclarationKey == `protectInheritance)).length == 6

private def old := protectListedOwnership.model.expected.protection
#guard old.effect == .duty
#guard old.activeStatus (.established, .established, .established, .negated, .negated, .established, .negated)
  == .established
#guard old.activeStatus (.established, .established, .undetermined, .established, .negated, .negated, .negated)
  == .undetermined

private def inviolable := privatePropertyRight.model.expected.protection
#guard inviolable.effect == .right
#guard inviolable.activeStatus (.established, .established, .established, .negated) == .negated

#guard (protectInheritance.modelAt .amended1999).any (fun m =>
  m.expected.1 (.established, .established, .established, .established, .established, .established)
    == (.negated, .established))
#guard (protectInheritance.modelAt .amended2004).any (fun m =>
  m.expected.1 (.established, .established, .established, .established, .established, .negated)
    == (.established, .negated))
#guard (protectInheritance.modelAt .amended2018).any (fun m =>
  m.expected.1 (.established, .established, .established, .established, .undetermined, .established)
    == (.undetermined, .established))

-- 固定同一组已核的适用事实，底层判断保持继承保护。各版实际采用的客体范围由查询另核。
set_option maxRecDepth 8192 in
example (facts : FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) :
    (protectInheritance.modelAt .amended1999).map (fun m => (m.expected.1 facts).2) =
      (protectInheritance.modelAt .amended2004).map (fun m => (m.expected.1 facts).2) := rfl

private def acquisition := acquirePrivateProperty.model.expected.acquisition
#guard acquirePrivateProperty.property == privatePropertyRight.model.expected.property
#guard acquisition
  (.established, .established, .established, .established, .established, .established, .negated, .established)
    == (.established, .established)
#guard acquisition
  (.established, .established, .established, .established, .established, .negated, .established, .established)
    == (.established, .established)
#guard acquisition
  (.established, .established, .established, .established, .established, .negated, .established, .negated)
    == (.established, .negated)
#guard acquisition
  (.established, .established, .established, .established, .undetermined, .negated, .established, .established)
    == (.undetermined, .undetermined)

#guard protectListedOwnership.termEntries.any (fun e =>
  e.declaresTerm && e.spelling == "公民" && e.source.provision.edition == "1982-12-04")

#guard protectInheritance.historicalInheritance == protectInheritance.currentInheritance

private def protectionClaims (e : Edition) (property inherited : FactStatus) :=
  (protectInheritance.modelAt e).map fun m =>
    m.expected.2 .established protectInheritance.state
      (fun id => if id == protectListedOwnership.citizen || id == privatePropertyRight.property
        then .established else .negated)
      (fun key => if key == protectInheritance.law then .established else .negated)
      (fun key => if key == protectInheritance.propertyRights then property
        else if key == protectInheritance.historicalInheritance then inherited else .negated)

#guard protectionClaims .amended1999 .established .established == some (.negated, .established)
#guard protectionClaims .amended2004 .established .negated == some (.established, .negated)
#guard protectionClaims .amended2018 .undetermined .established == some (.undetermined, .established)

private def removeRightsMarker (tree : ClauseTree ReviewTypeBinding) : ClauseTree ReviewTypeBinding :=
  tree.fold fun tag children =>
    let updated := match tag with
      | .terminal category token =>
        if token.text == "权" then
          .terminal { category with tokenLayout := .token, anchor := none } token
        else tag
      | _ => tag
    RoseTree.node updated children

#guard ([.amended1999, .amended2004] : List Edition).all fun e =>
  ((protectInheritance.retainedSyntax e).join).any fun tree =>
    let bad := removeRightsMarker tree
    (bad.components.map (·.text)) == (tree.components.map (·.text)) &&
    (protectInheritance.retainedSource.evaluate e bad).isNone

private def acquisitions (authorized exercised : ObjectId → FactStatus) :=
  acquirePrivateProperty.model.expected.acquisitionFor .established acquirePrivateProperty.state
    (fun key => if key == protectListedOwnership.citizen || key == privatePropertyRight.property
      then .established else .negated)
    (fun key => if key == acquirePrivateProperty.need || key == acquirePrivateProperty.basis
      then .established else .negated)
    authorized exercised

private def only (target : ObjectId) (key : ObjectId) : FactStatus :=
  if key == target then .established else .negated

#guard acquisitions (only acquirePrivateProperty.taking) (only acquirePrivateProperty.taking)
  == ((.power, .established), (.duty, acquirePrivateProperty.compensation, .established))
#guard acquisitions (only acquirePrivateProperty.requisition) (only acquirePrivateProperty.requisition)
  == ((.power, .established), (.duty, acquirePrivateProperty.compensation, .established))
-- An established exercise of the other, unproven action is not evidence that
-- this action was ever exercised. It cannot trigger its compensation duty.
#guard acquisitions (only acquirePrivateProperty.taking) (only acquirePrivateProperty.requisition)
  == ((.power, .established), (.duty, acquirePrivateProperty.compensation, .negated))
#guard acquisitions (only acquirePrivateProperty.requisition) (fun _ => .undetermined)
  == ((.power, .established), (.duty, acquirePrivateProperty.compensation, .undetermined))

private def childrenHave (row : SentenceProjection) (whole : String) (parts : List String) : Bool :=
  row.tree.subtrees.any (fun node => String.join (Tree.tokens node) == whole &&
    parts.all (fun part => node.children.any (fun child => String.join (Tree.tokens child) == part)))

#guard (sentences.filter (·.legacyDeclarationKey == `protectInheritance)).all fun row =>
  if row.source.quotation.endsWith "私有财产权和继承权。" then
    childrenHave row "私有财产权和继承权" ["私有财产权", "和", "继承权"]
  else
    childrenHave row "私有财产的继承权" ["私有财产的", "继承权"]

#guard (sentences.filter (·.legacyDeclarationKey == `acquirePrivateProperty)).all fun row =>
  childrenHave row "实行征收或者征用并给予补偿" ["实行", "征收或者征用", "并", "给予补偿"]

#guard privatePropertyRight.termEntries.any (fun e =>
  !e.declaresTerm && e.spelling == "公民" &&
  e.recordedWindows.any (fun w => w.1 == "2018-03-11"))

private def olderOwner : ObjectId := ⟨"facts.citizen"⟩
private def olderHome : ObjectId := ⟨"facts.home"⟩
private def otherHome : ObjectId := ⟨"facts.otherHome"⟩

private def listedProtection (owned : ObjectId) (evidence : FactStatus) :=
  protectListedOwnership.protectionForAsset .established protectListedOwnership.state olderOwner olderHome
    (fun id cls => if id == olderOwner && cls == protectListedOwnership.citizen then .established else .negated)
    (fun obj cls => if obj == olderHome &&
      (cls == protectListedOwnership.house || cls == protectListedOwnership.lawfulAsset)
      then .established else .negated)
    (fun id asset right => if id == olderOwner && asset == owned &&
      right == protectListedOwnership.ownership then evidence else .negated)

#guard listedProtection olderHome .established == (.established, .duty, protectListedOwnership.ownership)
#guard listedProtection olderHome .undetermined == (.undetermined, .duty, protectListedOwnership.ownership)
#guard listedProtection otherHome .established == (.negated, .duty, protectListedOwnership.ownership)

private def modernProtection (owned : ObjectId) (valid : FactStatus) :=
  privatePropertyRight.protectionInContext .established olderOwner olderHome
    (fun who cls => if who == olderOwner && cls == protectListedOwnership.citizen
      then .established else .negated)
    (fun who asset cls => if who == olderOwner && asset == owned && cls == privatePropertyRight.privateCharacter
      then .established else .negated)
    (fun asset law => if asset == olderHome && law == privatePropertyRight.lawfulness then valid else .negated)

#guard modernProtection olderHome .established == (.established, .right)
#guard modernProtection olderHome .undetermined == (.undetermined, .right)
#guard modernProtection otherHome .established == (.negated, .right)

open acquirePrivateProperty in
private def modernAcquisition (lawfulAction exercisedAction exercisedAsset : ObjectId) :=
  acquisitionForAsset .established state olderOwner olderHome
    (fun owner id => if owner == olderOwner && id == citizenScope then .established else .negated)
    (fun owner asset cls => if owner == olderOwner && asset == olderHome && cls == privateCharacter
      then .established else .negated)
    (fun asset reason qual needId => if asset == olderHome && reason == interest && qual == publicPurpose &&
      needId == need then .established else .negated)
    (fun asset act law rule => if asset == olderHome && act == lawfulAction && law == statute && rule == basis
      then .established else .negated)
    (fun _ _ _ => .established)
    (fun asset scope act => if asset == exercisedAsset && scope == implementation && act == exercisedAction
      then .established else .negated)

#guard modernAcquisition acquirePrivateProperty.taking acquirePrivateProperty.taking olderHome
  == ((.power, .established), (.duty, acquirePrivateProperty.compensation, .established))
#guard modernAcquisition acquirePrivateProperty.taking acquirePrivateProperty.requisition olderHome
  == ((.power, .established), (.duty, acquirePrivateProperty.compensation, .negated))
#guard modernAcquisition acquirePrivateProperty.taking acquirePrivateProperty.taking otherHome
  == ((.power, .established), (.duty, acquirePrivateProperty.compensation, .negated))
open acquirePrivateProperty in
private def assetSourceCheck (titleAsset purposeAsset basisAsset : ObjectId) :=
  acquisitionForAsset .established state olderOwner olderHome
    (fun owner kind => if owner == olderOwner && kind == citizenScope then .established else .negated)
    (fun owner asset kind => if owner == olderOwner && asset == titleAsset && kind == privateCharacter
      then .established else .negated)
    (fun asset obj qual needId =>
      if asset == purposeAsset && obj == interest && qual == publicPurpose && needId == need
        then .established else .negated)
    (fun asset act law rule => if asset == basisAsset && act == taking && law == statute && rule == basis
      then .established else .negated)
    (fun _ _ _ => .established)
    (fun _ _ _ => .established)

#guard (assetSourceCheck olderHome olderHome olderHome).1 == (.power, .established)
#guard (assetSourceCheck otherHome olderHome olderHome).1 == (.power, .negated)
#guard (assetSourceCheck olderHome otherHome olderHome).1 == (.power, .negated)
#guard (assetSourceCheck olderHome olderHome otherHome).1 == (.power, .negated)

private def editions13 := [Edition.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018]
private def revised13 (e : Edition) := [Edition.amended2004, .amended2018].contains e
private def states13 := [FactStatus.established, .negated, .undetermined]

#guard editions13.all fun e =>
  ((protectInheritance.retainedSyntax e).join).any fun tree =>
    let rights := (PhraseStructure.Tree.terminals tree).filterMap fun (cat, word) =>
      if word.text == "权" then cat.anchor.map (·.slot) else none
    rights == (if revised13 e then [`propertyRights, `currentInheritance] else [`historicalInheritance]) &&
    (protectInheritance.retainedSource.evaluate e (removeRightsMarker tree)).isNone &&
    editions13.all fun v =>
      (protectInheritance.retainedSource.evaluate v tree).isSome == (revised13 e == revised13 v)

#guard editions13.all fun e =>
  (protectInheritance.modelAt e).any fun m =>
    let assess := fun actor citizen asset basis property inherited =>
      m.expected.2 .established actor
        (fun key => if key == protectListedOwnership.citizen then citizen
          else if key == privatePropertyRight.property then asset else .negated)
        (fun key => if key == protectInheritance.law then basis else .negated)
        (fun key => if key.key == "cn.constitution.art13.privatePropertyRight" then property
          else if key.key == "cn.constitution.art13.inheritanceRight" then inherited else .negated)
    assess ⟨"other"⟩ .established .established .established .established .established == (.negated, .negated) &&
    states13.all fun citizen => states13.all fun asset => states13.all fun basis =>
      states13.all fun property => states13.all fun inherited =>
        let common := citizen.and basis
        assess CnLaw.Semantics.Constitution.GeneralPrinciple.stateNature.subject.id citizen asset basis property inherited ==
          (if revised13 e then common.and (asset.and property) else .negated,
           if revised13 e then common.and inherited else common.and (asset.and inherited))

-- The same evidence gives different inheritance results on either side of the 2004 revision.
#guard [Edition.amended1999, .amended2004].all fun edition =>
  (protectInheritance.modelAt edition).any fun model =>
    model.expected.2 .established
      CnLaw.Semantics.Constitution.GeneralPrinciple.stateNature.subject.id
      (fun category => if category == protectListedOwnership.citizen then .established else .negated)
      (fun provision => if provision == protectInheritance.law then .established else .negated)
      (fun right => if right.key == "cn.constitution.art13.inheritanceRight" then .established else .negated) ==
    (.negated, if edition == .amended2004 then .established else .negated)

-- Editing the attached role must invalidate evaluation even with identical source text.
#guard [Edition.amended1999, .amended2004].all fun edition =>
  ((protectInheritance.retainedSyntax edition).join).any fun tree =>
    let slot := if edition == .amended1999 then `historicalInheritance else `currentInheritance
    let wrong := RoseTree.map (fun label => match label with
      | .terminal category token =>
        let anchor := category.anchor.map fun anchor =>
          if anchor.slot == slot then { anchor with role := .sentence } else anchor
        .terminal { category with anchor := anchor } token
      | _ => label) tree
    (PhraseStructure.Tree.terminals wrong).map (·.2.text) ==
      (PhraseStructure.Tree.terminals tree).map (·.2.text) &&
      (protectInheritance.retainedSource.evaluate edition tree).isSome &&
      (protectInheritance.retainedSource.evaluate edition wrong).isNone

#guard privatePropertyRight.permitsInfringement privatePropertyRight.property privatePropertyRight.infringement == some false
#guard privatePropertyRight.permitsInfringement otherHome privatePropertyRight.infringement == none

open acquirePrivateProperty in
#guard [taking, requisition].all fun act =>
  [taking, requisition].all fun done =>
    states13.all fun evidence =>
      let result := acquisitions (only act) (fun key => if key == done then evidence else .negated)
      result == ((.power, .established), (.duty, compensation, if act == done then evidence else .negated))

open acquirePrivateProperty in
#guard [olderOwner, otherHome].all fun authorizedOwner =>
  [olderHome, otherHome].all fun authorizedAsset =>
    [taking, requisition].all fun authorizedAct =>
      [taking, requisition].all fun actualAct =>
        states13.all fun proof =>
          let result := acquisitionForAsset .established state olderOwner olderHome
            (fun _ _ => .established) (fun _ _ _ => .established) (fun _ _ _ _ => .established)
            (fun _ _ _ _ => .established)
            (fun owner asset act => if owner == authorizedOwner && asset == authorizedAsset && act == authorizedAct
              then proof else .negated)
            (fun asset scope act => if asset == olderHome && scope == implementation && act == actualAct
              then .established else .negated)
          let power := if authorizedOwner == olderOwner && authorizedAsset == olderHome then proof else .negated
          result == ((.power, power), (.duty, compensation, if authorizedAct == actualAct then power else .negated))

-- 分别固定权利词、连词、修饰及同一主体下的位置，保留字面而移除并列也必须失败。
private def attached13 (row : SentenceProjection) (whole : String) (parts : List String)
    (modifiers conjuncts : List Nat) : Bool :=
  row.tree.subtrees.any fun t =>
    String.join (Tree.tokens t) == whole && t.children.map (String.join ∘ Tree.tokens) == parts &&
    t.children.zipIdx.all fun (child, i) =>
      ((match child.value with | .phrase _ .adjunction => true | _ => false) == modifiers.contains i) &&
      ((child.value.cat.dependency == some .conj) == conjuncts.contains i)

#guard sentences.all fun row =>
  match row.legacyDeclarationKey with
  | `protectInheritance =>
    if row.source.quotation.endsWith "私有财产权和继承权。" then
      attached13 row "公民的私有财产权和继承权" ["公民的", "私有财产权和继承权"] [0] [] &&
      attached13 row "私有财产权和继承权" ["私有财产权", "和", "继承权"] [] [2]
    else attached13 row "私有财产的继承权" ["私有财产的", "继承权"] [0] []
  | `privatePropertyRight =>
    attached13 row "公民的合法的私有财产" ["公民的", "合法的", "私有财产"] [0, 1] [] &&
    attached13 row "不受侵犯" ["不", "受侵犯"] [] []
  | `acquirePrivateProperty =>
    attached13 row "征收或者征用" ["征收", "或者", "征用"] [] [2] &&
    childrenHave row "为了公共利益的需要" ["为了", "公共利益的需要"] &&
    childrenHave row "依照法律规定" ["依照", "法律规定"] &&
    childrenHave row "对公民的私有财产" ["对", "公民的私有财产"]
  | `protectListedOwnership =>
    childrenHave row "收入、储蓄、房屋和其他合法财产" ["收入", "、", "储蓄", "房屋", "和", "其他合法财产"]
  | _ => false
CNLAW-END-TESTS -/
