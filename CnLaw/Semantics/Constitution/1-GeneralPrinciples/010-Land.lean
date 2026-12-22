import CnLaw.Kernel.LegalModel.NormProjection
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«008-CollectiveEconomy»

/-!
# 宪法总纲：土地归属、征收征用与利用

1988 年变更第四款并增设使用权转让句；2004 年变更第三款并明定补偿。
区分所有权、使用权和行使征收征用权；不凭条文名称或法源版别确认个案权属、批准或处罚。
-/
namespace CnLaw.Semantics.Constitution.Land

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature prohibitUndermine)
open CnLaw.Semantics.Constitution.CollectiveEconomy (boundedRuralRights)

formalized_article article10
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜城市的土地属于国家所有。
  | S urbanLand source 10 "1"
    -- AI 层级原文：名词短语｜城市的土地
    | NOUN
      -- AI 层级原文：名词短语·修饰｜城市的
      | NOUN .adjunction
        | NOUN "城市" =>
            model root_field city : ObjectId := ⟨"cn.constitution.art10.urbanArea"⟩ =>
              { explanation := "限制本款所指土地的地域类别，实际区位另核。"
                value := .term city }
        | PART "的" =>
            model inCity : (FactStatus → FactStatus → FactStatus) :=
              FactStatus.and =>
              { explanation := "城市区位和土地类别须同时成立。", value := .term inCity }
      | NOUN "土地" export_term landTerm =>
          model root_field land : ObjectId := ⟨"cn.constitution.art10.land"⟩ =>
            { explanation := "土地为所有权的客体；不是所有权本身，也不是使用权。", value := .term land }
    -- AI 层级原文：动词短语｜属于国家所有
    | VERB
      | VERB "属于" =>
          model root_field holdingRelation : ObjectId := ⟨"cn.constitution.art10.urbanLandHolding"⟩ =>
            { explanation := "表达城市土地的一般归属，不把土地使用权当作所有权。", value := .term holdingRelation }
      -- AI 层级原文：名词短语｜国家所有
      | NOUN
        | NOUN "国家" =>
            model root_field state : ObjectId := stateNature.subject.id =>
              { explanation := "该类土地的所有者；城市类别的个案事实另核。", value := .term state }
        | NOUN "所有" =>
            model root_field holdingMode : ObjectId := ⟨"cn.constitution.art10.stateLandOwnership"⟩ =>
              { explanation := "中心词是所有权，而非管理或利用。", value := .term holdingMode }
      , { formalization := fun node =>
            model root_field applies : (FactStatus → FactStatus → FactStatus) :=
              FactStatus.and =>
            model normEffect : CnLaw.LegalModel.RelationalNormEffect := ⟨.definition, none⟩ =>
            model urbanHoldingCharacter :
              (PropertyAttribution ObjectId (ObjectId × ObjectId)) :=
              ⟨urbanLand.state, (urbanLand.holdingRelation, urbanLand.holdingMode)⟩ =>
            model ownershipFor :
              (FactStatus → (ObjectId → FactStatus) → FactStatus × Option ObjectId) :=
              (fun force classify =>
                let status := applies force (urbanLand.inCity (classify urbanLand.land) (classify urbanLand.city))
                (status, if status == .established then some urbanLand.state else none)) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜农村和城市郊区的土地，除由法律规定属于国家所有的以外，属于集体所有；宅基地和自留地、自留山，也属于集体所有。
  | S collectiveLand source 10 "2"
    -- AI 层级原文：从句｜农村和城市郊区的土地，除由法律规定属于国家所有的以外，属于集体所有
    | S
      -- AI 层级原文：名词短语｜农村和城市郊区的土地
      | NOUN
        -- AI 层级原文：名词短语·修饰｜农村和城市郊区的
        | NOUN .adjunction
          -- AI 层级原文：名词短语｜农村和城市郊区
          | NOUN
            | NOUN "农村" =>
                model root_field ruralArea : ObjectId := ⟨"cn.constitution.art10.ruralArea"⟩ =>
                  { explanation := "与城市郊区并列；两类同受依法国家所有的例外限制。"
                    value := .term ruralArea }
            | CCONJ "和" =>
                model eitherArea : (FactStatus → FactStatus → FactStatus) :=
                  FactStatus.or =>
                  { explanation := "就具体土地，农村或城市郊区任一区位即可。", value := .term eitherArea }
            -- AI 层级原文：名词短语｜城市郊区
            | NOUN .conj export_term suburbTerm
              | NOUN "城市" =>
                  model cityForSuburb : ObjectId := urbanLand.city =>
                    { explanation := "说明与城市的地理联系；不是把郊区当作城市本身。", value := .term cityForSuburb }
              | NOUN "郊区" =>
                  model suburbHead : ObjectId := ⟨"cn.constitution.art10.suburbanArea"⟩ =>
                    { explanation := "中心词与农村并列，仍须另外证实具体区位。", value := .term suburbHead }
              , { description := "城市郊区是与农村并列的地域类别，不等同于城市全部土地。"
                  formalization := fun node =>
                    model root_field suburbanArea : ObjectId := collectiveLand.suburbHead =>
                    model suburbIdentity :
                      (PropertyAttribution ObjectId ObjectId) :=
                      ⟨suburbanArea, collectiveLand.cityForSuburb⟩ => node }
          | PART "的" =>
              model inArea : (FactStatus → FactStatus → FactStatus) :=
                FactStatus.and =>
                { explanation := "两类区位共同修饰土地，另需确认客体属于土地。", value := .term inArea }
        | NOUN "土地" =>
            use_term urbanLand.landTerm =>
              model root_field ruralLand : ObjectId := urbanLand.land =>
                { explanation := "复用前款的土地客体；此处另有相应的地域和权属条件。"
                  value := .term ruralLand }
      | PUNCT "，"
      -- AI 层级原文：介词短语·修饰｜除由法律规定属于国家所有的以外
      | ADP .adjunction
        | ADP "除" =>
            model exceptState : (FactStatus → FactStatus) :=
              FactStatus.not =>
              { explanation := "与「以外」共同排除依法国家所有的土地，未定仍未定。", value := .term exceptState }
        -- AI 层级原文：从句｜由法律规定属于国家所有的
        | S
          -- AI 层级原文：介词短语·修饰｜由法律
          | ADP .adjunction
            | ADP "由" =>
                model byStatute : ((ObjectId → ObjectId → FactStatus) → ObjectId → ObjectId → FactStatus) :=
                  (fun proof law provision => proof law provision) =>
                  { explanation := "核对规定国家所有的法律和具体规定。", value := .term byStatute }
            | NOUN "法律" =>
                model exceptionLaw : ObjectId := ⟨"cn.constitution.art10.stateLandExceptionLaw"⟩ =>
                  { explanation := "该宗地的例外须有对其适用的法律依据。", value := .term exceptionLaw }
          | VERB "规定" =>
              model exceptionProvision : ObjectId := ⟨"cn.constitution.art10.stateLandExceptionPrescription"⟩ =>
                { explanation := "须有明确的法律规定，不以管理行为推定国家所有。", value := .term exceptionProvision }
          -- AI 层级原文：动词短语｜属于国家所有
          | VERB
            | VERB "属于" =>
                model exceptionOwnership : ObjectId := urbanLand.holdingRelation =>
                  { explanation := "明确例外指所有权，不是土地用途改变。", value := .term exceptionOwnership }
            -- AI 层级原文：名词短语｜国家所有
            | NOUN
              | NOUN "国家" =>
                  model exceptionOwner : ObjectId := urbanLand.state =>
                    { explanation := "同一国家是法定例外可能的权属主体，不从区位推断。", value := .term exceptionOwner }
              | NOUN "所有" =>
                  model stateOwnershipHead : ObjectId := ⟨"cn.constitution.art10.stateOwnershipByLaw"⟩ =>
                    { explanation := "该国家所有须在本例外明确有法律规定。", value := .term stateOwnershipHead }
              , { description := "依法国家所有是例外，不从土地名称直接认定权属。"
                  formalization := fun node =>
                    model root_field stateOwnershipException : ObjectId := collectiveLand.stateOwnershipHead =>
                    model stateExceptionCharacter :
                      (PropertyAttribution ObjectId (ObjectId × ObjectId × ObjectId)) :=
                      ⟨collectiveLand.exceptionOwner, (collectiveLand.exceptionOwnership,
                        collectiveLand.exceptionLaw, collectiveLand.exceptionProvision)⟩ => node }
          | PART "的" =>
              model establishException : (FactStatus → FactStatus → FactStatus) :=
                FactStatus.and =>
                { explanation := "例外需法律依据和相应国家所有权证据。", value := .term establishException }
        | ADP "以外"
          , { explanation := "闭合前面的除外范围，不再次取反。", value := .term collectiveLand.exceptState }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜属于集体所有
      | VERB
        | VERB "属于" =>
            model ruralCollectiveRelation : ObjectId := ⟨"cn.constitution.art10.collectiveLandHolding"⟩ =>
              { explanation := "表示集体所有的默认归属，不覆盖已证的国家例外。", value := .term ruralCollectiveRelation }
        -- AI 层级原文：名词短语｜集体所有
        | NOUN
          | NOUN "集体" =>
              model ruralCollectiveHolder : ObjectId := ⟨"cn.constitution.art10.collectiveHolder"⟩ =>
                { explanation := "表示所有者类别，个案是哪一集体另行核实。", value := .term ruralCollectiveHolder }
          | NOUN "所有" =>
              model collectiveOwnerHead : ObjectId := ⟨"cn.constitution.art10.collectiveLandOwner"⟩ =>
                { explanation := "权利类型为所有权，不同于使用权。", value := .term collectiveOwnerHead }
          , { description := "集体是所有者类别，不据此认定一个具体集体。"
              formalization := fun node =>
                model root_field collectiveOwner : ObjectId := collectiveLand.collectiveOwnerHead =>
                model ruralHoldingCharacter :
                  (PropertyAttribution ObjectId (ObjectId × ObjectId)) :=
                  ⟨collectiveLand.ruralCollectiveHolder, (collectiveLand.ruralCollectiveRelation,
                    collectiveOwner)⟩ => node }
        , { description := "依法国家所有是农村与城市郊区两类的例外；不知道是否有此例外时，不推定集体所有。",
            formalization := fun node =>
              model root_field rural :
                (FactStatus × FactStatus × FactStatus × FactStatus → FactStatus) :=
                (fun (inScope, rural, suburban, stateByLaw) =>
                  collectiveLand.inArea inScope
                    ((collectiveLand.eitherArea rural suburban).and (collectiveLand.exceptState stateByLaw))) =>
              model ruralOwnershipFor :
                (FactStatus → (ObjectId → FactStatus) → (ObjectId → FactStatus) → FactStatus) :=
                (fun force classify rights =>
                  rural (force.and (classify collectiveLand.ruralLand), classify collectiveLand.ruralArea,
                    classify collectiveLand.suburbanArea, rights collectiveLand.stateOwnershipException)) =>
              model ruralOwnershipFromLegalEvidence :
                (FactStatus → (ObjectId → FactStatus) → (ObjectId → ObjectId → FactStatus) →
                  (ObjectId → FactStatus) → FactStatus) :=
                (fun force classify proveLaw rights =>
                  ruralOwnershipFor force classify fun kind =>
                    collectiveLand.establishException
                      (collectiveLand.byStatute proveLaw collectiveLand.exceptionLaw collectiveLand.exceptionProvision)
                      (rights kind)) =>
              model ruralHolding :
                (FactStatus → (ObjectId → FactStatus) → (ObjectId → FactStatus) →
                  FactStatus × Option ObjectId) :=
                (fun force classify rights =>
                  let status := ruralOwnershipFor force classify rights
                  (status, if status == .established then some collectiveLand.collectiveOwner else none)) => node }
    | PUNCT "；"
    -- AI 层级原文：从句｜宅基地和自留地、自留山，也属于集体所有
    | S
      -- AI 层级原文：名词短语｜宅基地和自留地、自留山
      | NOUN
        | NOUN "宅基地" export_term homesteadTerm =>
            model root_field homestead : ObjectId := ⟨"cn.constitution.art10.homestead"⟩ =>
              { explanation := "独立列示的土地类别，不从本句确认个案资格或使用范围。"
                value := .term homestead }
        | CCONJ "和" =>
            model listedKind : (FactStatus → FactStatus → FactStatus) :=
              FactStatus.or =>
              { explanation := "宅基地、自留地、自留山各自可成立，不要求同一宗地兼具三种身份。", value := .term listedKind }
        -- AI 层级原文：名词短语｜自留地、自留山
        | NOUN .conj
          | NOUN "自留地" =>
              use_term boundedRuralRights.retainedPlotTerm =>
                model root_field reservedPlot : ObjectId := boundedRuralRights.land =>
                  { explanation := "复用第八条的资源术语；这里说明归属而非经营权。"
                    value := .term reservedPlot }
          | PUNCT "、"
          | NOUN "自留山" .conj =>
              use_term boundedRuralRights.retainedHillTerm =>
                model root_field reservedHill : ObjectId := boundedRuralRights.hill =>
                  { explanation := "复用第八条的资源术语；这里说明归属而非经营权。"
                    value := .term reservedHill }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜也属于集体所有
      | VERB
        | ADV "也"
          , { explanation := "承接前分句集体所有的关系，不承接国家所有的除外条件。", value := .term collectiveLand.ruralHoldingCharacter }
        | VERB "属于" =>
            model reservedCollectiveRelation : ObjectId := collectiveLand.ruralCollectiveRelation =>
              { explanation := "依据后分句，另列土地也属于集体所有。", value := .term reservedCollectiveRelation }
        -- AI 层级原文：名词短语｜集体所有
        | NOUN
          | NOUN "集体" =>
              model reservedCollectiveHolder : ObjectId := collectiveLand.ruralCollectiveHolder =>
                { explanation := "沿用前句所有者类别，不指定一个实际集体。", value := .term reservedCollectiveHolder }
          | NOUN "所有" =>
              model reservedOwnershipMode : ObjectId := collectiveLand.collectiveOwner =>
                { explanation := "沿用集体土地所有权，不把使用、承包视作所有。", value := .term reservedOwnershipMode }
          , { description := "沿用前一分句的所有者类别，不搬来前一分句的除外条件。"
              formalization := fun node =>
                model root_field listedOwner : ObjectId := collectiveLand.reservedOwnershipMode =>
                model listedHoldingCharacter :
                  (PropertyAttribution ObjectId (ObjectId × ObjectId)) :=
                  ⟨collectiveLand.reservedCollectiveHolder, (collectiveLand.reservedCollectiveRelation, listedOwner)⟩ =>
                  node }
        , { description := "分号后明确列出的三类；不把前一分句的除外状语自动带到这三个词上。",
            formalization := fun node =>
              model root_field listed :
                (FactStatus × FactStatus × FactStatus × FactStatus → FactStatus) :=
                (fun (inScope, homestead, reservedPlot, reservedHill) =>
                  inScope.and (collectiveLand.listedKind homestead (reservedPlot.or reservedHill))) =>
              model listedOwnershipFor :
                (FactStatus → (ObjectId → FactStatus) → FactStatus) :=
                (fun force classify =>
                  listed (force, classify collectiveLand.homestead, classify collectiveLand.reservedPlot,
                    classify collectiveLand.reservedHill)) =>
              model listedHolding :
                (FactStatus → (ObjectId → FactStatus) → FactStatus × Option ObjectId) :=
                (fun force classify =>
                  let status := listedOwnershipFor force classify
                  (status, if status == .established then some collectiveLand.listedOwner else none)) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家为了公共利益的需要，可以依照法律规定对土地实行征用。
  | S acquireLand source 10 "3"
      ({ conclusion := "国家为公共利益需要，可以依法对土地实行当版列明的取得方式。",
         scopeNote := "2004 年版起须给予补偿；不从本款推断具体主管机关、程序完成或补偿数额。",
         value := do
           guard (power == .power && targetsLand land)
           let (modes, duty) ← match singleMode, compensatedModes with
             | some mode, none => some (mode, none)
             | none, some (both, payment) => some (both, some payment)
             | _, _ => none
           return fun (facts : FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) =>
             match facts with
             | (scope, need, basis, take, use, occurred) =>
               exercise acquisitionPurpose governedBy modes duty scope need basis occurred
                 (fun id => if id == acquireLand.earlierRequisition then use
                   else if id == acquireLand.taking then take else .undetermined)
                 (fun act target required =>
                   if act == acquireLand.provideCompensation && target == acquireLand.compensation
                   then required else .undetermined) })
    | NOUN "国家" =>
        model state : ObjectId := stateNature.subject.id =>
          { explanation := "本款的权力主体，不等同于已确定具体执行机关。", value := .term state }
    -- AI 层级原文：动词短语｜为了公共利益的需要，可以依照法律规定对土地实行征用
    | VERB
      -- AI 层级原文：介词短语·修饰｜为了公共利益的需要
      | ADP .adjunction
        | ADP "为了" =>
            model acquisitionPurpose : (FactStatus → FactStatus → FactStatus) :=
              (fun applicable publicNeed => applicable.and publicNeed) =>
                { explanation := "公共利益需要是两种取得方式共同的目的要件，不能由法律依据或补偿事实替代。",
                  value := .term acquisitionPurpose }
        -- AI 层级原文：名词短语｜公共利益的需要
        | NOUN
          -- AI 层级原文：名词短语·修饰｜公共利益的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜公共利益
            | NOUN export_term publicInterestTerm
              | ADJ "公共" =>
                  model publicQualifier : ObjectId := ⟨"cn.constitution.art10.publicCharacter"⟩ =>
                    { explanation := "限定利益为公共利益，不能以单方利益代替。", value := .term publicQualifier }
              | NOUN "利益" =>
                  model interestHead : ObjectId := ⟨"cn.constitution.art10.publicInterest"⟩ =>
                    { explanation := "利益与对该利益的实际需要分开核对。", value := .term interestHead }
            | PART "的" =>
                model publicNeedOf : (PropertyAttribution ObjectId ObjectId) :=
                  ⟨acquireLand.interestHead, acquireLand.publicQualifier⟩ =>
                  { explanation := "需要所指的利益具有公共属性。", value := .term publicNeedOf }
          | NOUN "需要" =>
              model publicInterestNeed : ObjectId := ⟨"cn.constitution.art10.publicInterestNeed"⟩ =>
                  { explanation := "共同限定征收或征用的目的，不以公共利益抽象表述代替实际需要。"
                    value := .term publicInterestNeed }
      | PUNCT "，"
      | AUX "可以" =>
          model power : NKind := .power =>
            { explanation := "在条件成立时的权力，不是个案批准或已行使事实。"
              value := .term power }
      -- AI 层级原文：介词短语·修饰｜依照法律规定
      | ADP .adjunction
        | ADP "依照" =>
            model governedBy : (FactStatus → FactStatus → FactStatus) :=
              (fun legalBasis authorizedMode => legalBasis.and authorizedMode) =>
                { explanation := "征收或征用都必须有相应的法律依据；仅有目的或列举名称均不够。",
                  value := .term governedBy }
        -- AI 层级原文：名词短语｜法律规定
        | NOUN
          | NOUN "法律" =>
              model acquisitionLaw : ObjectId := ⟨"cn.constitution.art10.applicableAcquisitionLaw"⟩ =>
                { explanation := "法律须适用于具体征收或征用，不等同于政策目的。", value := .term acquisitionLaw }
          | NOUN "规定" =>
              model legalBasis : ObjectId := ⟨"cn.constitution.art10.acquisitionLegalBasis"⟩ =>
                  { explanation := "对两种取得方式都要求有实际法律依据。"
                    value := .term legalBasis }
      -- AI 层级原文：介词短语·修饰｜对土地
      | ADP .adjunction
        | ADP "对" =>
            model targetsLand : (ObjectId → Bool) :=
              (fun object => object == urbanLand.land) =>
              { explanation := "把本款所列取得方式限定于土地，排除下一款的使用权。", value := .term targetsLand }
        | NOUN "土地" =>
            use_term urbanLand.landTerm =>
              model land : ObjectId := urbanLand.land =>
                { explanation := "征收或征用的客体是土地，不把客体身份本身当成权力依据。"
                  value := .term land }
      -- AI 层级原文：动词短语｜实行征用
      | VERB
        | VERB "实行" =>
            model exercise :
              ((FactStatus → FactStatus → FactStatus) → (FactStatus → FactStatus → FactStatus) →
                ((ObjectId → FactStatus) → FactStatus) →
                Option (ObjectId × ObjectId × (FactStatus → FactStatus → FactStatus)) →
                FactStatus → FactStatus → FactStatus → FactStatus →
                (ObjectId → FactStatus) → (ObjectId → ObjectId → FactStatus → FactStatus) →
                FactStatus × FactStatus) :=
              (fun purpose law modes duty scope need basis occurred evidence assess =>
                let authority := FactStatus.all [purpose scope need, law basis (modes evidence)]
                (authority, match duty with
                  | none => .negated
                  | some (act, target, trigger) => assess act target (trigger authority occurred))) =>
                { explanation := "依范围、公共利益和法律依据判断权力；依法行使后另判断本版列明的补偿义务。",
                  value := .term exercise }
        -- AI 层级原文：动词短语｜征用
        | VERB through .amended1999 model singleMode :=
            (fun (evidence : ObjectId → FactStatus) => evidence earlierRequisition)
          | VERB "征用" =>
              model earlierRequisition : ObjectId := ⟨"cn.constitution.art10.requisition"⟩ =>
                  { explanation := "2004 年以前本款只列征用；不把另一版新增的征收或补偿倒填。"
                    value := .term earlierRequisition }
        -- AI 层级原文：动词短语｜征收或者征用并给予补偿
        | VERB retained_from .amended2004 model compensatedModes :=
            ((fun (evidence : ObjectId → FactStatus) => eitherMode (evidence taking) (evidence requisition)),
             (provideCompensation, compensation, compensationWhenExercised))
          -- AI 层级原文：动词短语｜征收或者征用
          | VERB
            | VERB "征收" =>
                model taking : ObjectId := ⟨"cn.constitution.art10.expropriation"⟩ =>
                    { explanation := "2004 年进入本款的独立方式，不与「征用」同一建模。",
                      value := .term taking }
            | CCONJ "或者" =>
                model eitherMode : (FactStatus → FactStatus → FactStatus) :=
                  FactStatus.or =>
                  { explanation := "权力可依征收或征用任一方式判断。", value := .term eitherMode }
            | VERB "征用" .conj =>
                model requisition : ObjectId := acquireLand.earlierRequisition =>
                    { explanation := "沿用此前的征用；2004 年起与征收为两个独立选项。"
                      value := .term requisition }
          | ADV "并" =>
              model compensationWhenExercised : (FactStatus → FactStatus → FactStatus) :=
                FactStatus.and =>
                { explanation := "任一方式依法实施后才触发本款补偿判断。", value := .term compensationWhenExercised }
          -- AI 层级原文：动词短语｜给予补偿
          | VERB
            | VERB "给予" =>
                model provideCompensation : ObjectId := ⟨"cn.constitution.art10.provideCompensation"⟩ =>
                  { explanation := "是取得后并列附随的动作，不把给付事实视为征收或征用权力本身。", value := .term provideCompensation }
            | NOUN "补偿" =>
                model compensation : ObjectId := ⟨"cn.constitution.art10.compensation"⟩ =>
                    { explanation := "补偿附随于前面的整个析取，不只配最近的「征用」。",
                      value := .term compensation }
    | PUNCT "。"

  -- AI 层级原文：句子｜任何组织或者个人不得侵占、买卖、出租或者以其他形式非法转让土地。
  | S prohibitLandTransfer source 10 "4"
      ({ conclusion := "禁止侵占、买卖及其他形式的非法土地转让；1982 年版另列出租。",
         scopeNote := "删去单列出租不等于授权所有出租；使用权转让与土地出售有别。",
         value := do
           guard (anyone == .universal && ![encroach, sell].contains otherMeans.subject)
           return rule listedRental.isSome })
    -- AI 层级原文：名词短语｜任何组织或者个人
    | NOUN
      | DET "任何" .det =>
          model anyone : CnLaw.LegalModel.ScopeQuantifier := .universal =>
              { explanation := "两类主体均不预先排除。", value := .term anyone }
      -- AI 层级原文：名词短语｜组织或者个人
      | NOUN
        | NOUN "组织" =>
            use_term prohibitUndermine.organizationTerm =>
              model organization : ObjectId := ⟨"cn.constitution.art10.organizationTransferActor"⟩ =>
                  { explanation := "组织是一个独立主体分支，不以个人条件代替。"
                    value := .term organization }
        | CCONJ "或者" =>
            model eitherActor : (FactStatus → FactStatus → FactStatus) :=
              FactStatus.or =>
              { explanation := "组织和个人独立适用禁令。", value := .term eitherActor }
        | NOUN "个人" .conj =>
            use_term prohibitUndermine.personTerm =>
              model person : ObjectId := ⟨"cn.constitution.art10.personTransferActor"⟩ =>
                  { explanation := "个人是另一个独立分支，不复制第一条的个案判断。"
                    value := .term person }
    -- AI 层级原文：动词短语｜不得侵占、买卖、出租或者以其他形式非法转让土地
    | VERB
      | AUX "不得" =>
          model rule :
            (Bool → CnLaw.RulePair.Rule
              (FactStatus × FactStatus × FactStatus × FactStatus × FactStatus ×
                FactStatus × FactStatus × FactStatus × FactStatus)
              NKind FactStatus) :=
            (fun hasRental =>
              { applies := fun (inScope, organization, person, encroaches, trades, rents, transfers, unlawful, land) =>
                  let acts := encroaches.or (trades.or ((if hasRental then rents else .negated).or
                    (transfers.and unlawful)))
                  inScope.and ((prohibitLandTransfer.eitherActor organization person).and (acts.and land))
                blocked := fun _ => .negated
                effect := .prohibition }) =>
              { explanation := "非法限定末项转让；主体、行为、土地对象和法源范围分别用已核证据。",
                value := .term rule }
      -- AI 层级原文：动词短语｜侵占、买卖、出租或者以其他形式非法转让
      | VERB
        | VERB "侵占" =>
            model encroach : ObjectId := ⟨"cn.constitution.art10.encroachLand"⟩ =>
                { explanation := "这是一条独立的行为分支，不用其它违法行为代替。"
                  value := .term encroach }
        | PUNCT "、" []
          , { explanation := "分隔同一并列中的侵占与买卖。" }
        | VERB "买卖" .conj =>
            model sell : ObjectId := ⟨"cn.constitution.art10.tradeLand"⟩ =>
                { explanation := "对象是土地，不把下一句有条件的使用权转让并入此项。"
                  value := .term sell }
        -- AI 层级原文：动词短语｜、出租
        | VERB .conj through .enacted1982 model listedRental := rental
          | PUNCT "、"
          | VERB "出租" =>
              model rental : ObjectId := ⟨"cn.constitution.art10.rental"⟩ =>
                  { explanation := "旧版在禁止动作中另列出租；新版不在此单列。", value := .term rental }
        | CCONJ "或者" =>
            model eitherConduct : (FactStatus → FactStatus → FactStatus) :=
              FactStatus.or =>
              { explanation := "任一被禁止行为均可满足行为条件，末项另须非法。", value := .term eitherConduct }
        -- AI 层级原文：动词短语｜以其他形式非法转让
        | VERB .conj model otherMeans := (mannerOf alternativeManner mannerHead transfer)
          -- AI 层级原文：介词短语·修饰｜以其他形式
          | ADP .adjunction
            | ADP "以" =>
                model mannerOf : (ObjectId → ObjectId → ObjectId → PropertyAttribution ObjectId (ObjectId × ObjectId)) :=
                  (fun other manner act => ⟨act, (other, manner)⟩) =>
                  { explanation := "其他形式只限定转让。", value := .term mannerOf }
            -- AI 层级原文：名词短语｜其他形式
            | NOUN
              | ADJ "其他" =>
                  model alternativeManner : ObjectId := ⟨"cn.constitution.art10.otherTransferManner"⟩ =>
                    { explanation := "表示其他方式的开放限定，不另加出租禁令。", value := .term alternativeManner }
              | NOUN "形式" =>
                  model mannerHead : ObjectId := ⟨"cn.constitution.art10.transferManner"⟩ =>
                    { explanation := "中心词只限定「非法转让」分支，不约束前面的侵占和买卖。", value := .term mannerHead }
          | ADV "非法" .advmod =>
              model unlawful : ObjectId := ⟨"cn.constitution.art10.unlawfulTransfer"⟩ =>
                  { explanation := "只限定末项转让；不从转让本身推定违法。"
                    value := .term unlawful }
          | VERB "转让" =>
              model transfer : ObjectId := ⟨"cn.constitution.art10.transferLand"⟩ =>
                  { explanation := "须与同层违法限定一起核对。", value := .term transfer }
      | NOUN "土地" =>
          use_term urbanLand.landTerm =>
            model objectLand : ObjectId := urbanLand.land =>
                { explanation := "上述行为共同指向土地；不把所有权、使用权和土地本体混为一谈。"
                  value := .term objectLand }
    | PUNCT "。"

  -- AI 层级原文：句子｜土地的使用权可以依照法律的规定转让。
  | S transferLandUse source 10 "4" retained_from .amended1988
    -- AI 层级原文：名词短语｜土地的使用权
    | NOUN export_term landUseRightTerm
      -- AI 层级原文：名词短语·修饰｜土地的
      | NOUN .adjunction
        | NOUN "土地" =>
            use_term urbanLand.landTerm =>
              model landObject : ObjectId := urbanLand.land =>
                { explanation := "复用土地术语，但在这里限定使用权的客体。", value := .term landObject }
        | PART "的" =>
            model useOf : (ObjectId → ObjectId → ObjectId → PropertyAttribution ObjectId (ObjectId × ObjectId)) :=
              (fun parcel action right => ⟨right, (parcel, action)⟩) =>
              { explanation := "使用权指向土地，转让对象仍是权利。", value := .term useOf }
      -- AI 层级原文：名词短语｜使用权
      | NOUN
        | VERB "使用" =>
            model landUseAction : ObjectId := ⟨"cn.constitution.art10.landUse"⟩ =>
              { explanation := "是被赋权的使用行为，并非获得土地所有权。", value := .term landUseAction }
        | NOUN "权" =>
            model landUseHead : ObjectId := ⟨"cn.constitution.art10.landUseRight"⟩ =>
              { explanation := "权利客体是使用权本身，不能替换成土地。", value := .term landUseHead }
      , { description := "依法可转让的是土地使用权，不是土地本体或所有权。"
          formalization := fun node =>
            model root_field landUse : ObjectId := transferLandUse.landUseHead =>
            model landUseCharacter : (PropertyAttribution ObjectId (ObjectId × ObjectId)) :=
              (transferLandUse.useOf transferLandUse.landObject transferLandUse.landUseAction landUse) => node }
    -- AI 层级原文：动词短语｜可以依照法律的规定转让
    | VERB
      | AUX "可以" =>
          model root_field modality : NKind := .permission =>
            { explanation := "有法律依据时的允许，并非所有转让都已获批准。"
              value := .term modality }
      -- AI 层级原文：介词短语·修饰｜依照法律的规定
      | ADP .adjunction
        | ADP "依照" =>
            model conformingTo :
              ((ObjectId → ObjectId → FactStatus) → ObjectId → ObjectId → FactStatus) :=
              (fun evidence law provision => evidence law provision) =>
              { explanation := "查明适用的法律及该项规定对所问使用权转让的约束，不以土地权属事实替代。",
                value := .term conformingTo }
        -- AI 层级原文：名词短语｜法律的规定
        | NOUN
          -- AI 层级原文：名词短语·修饰｜法律的
          | NOUN .adjunction
            | NOUN "法律" =>
                model transferLaw : ObjectId := ⟨"cn.constitution.art10.applicableLandUseTransferLaw"⟩ =>
                  { explanation := "指对使用权转让适用的法源，不以已有使用权代替。", value := .term transferLaw }
            | PART "的" =>
                model provisionOf : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) :=
                  (fun law provision => ⟨provision, law⟩) =>
                  { explanation := "规定须出自该项适用法律。", value := .term provisionOf }
          | NOUN "规定" =>
              model root_field legalBasis : ObjectId := ⟨"cn.constitution.art10.landUseTransferLegalBasis"⟩ =>
                { explanation := "对使用权转让适用的法律依据，不能用存在使用权代替。"
                  value := .term legalBasis }
          , { formalization := fun node =>
                model transferBasisCharacter : (PropertyAttribution ObjectId ObjectId) :=
                  (transferLandUse.provisionOf transferLandUse.transferLaw transferLandUse.legalBasis) => node }
      | VERB "转让" =>
          model root_field action : ObjectId := ⟨"cn.constitution.art10.transferLandUseRight"⟩ =>
            { explanation := "区别于前句对土地本身的非法转让。", value := .term action }
      , { formalization := fun node =>
            model root_field rule :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
              { applies := fun (inScope, landUseRight, legalBasis) =>
                  inScope.and (landUseRight.and legalBasis)
                blocked := fun _ => .negated
                effect := .permission } =>
            model transferStatus :
              (FactStatus → (ObjectId → ObjectId → FactStatus) → (ObjectId → FactStatus) → FactStatus) :=
              (fun force action basis =>
                if transferLandUse.modality == .permission then
                  rule.activeStatus (force, action transferLandUse.action transferLandUse.landUse,
                    basis transferLandUse.legalBasis)
                else .undetermined) =>
            model transferStatusFromSource :
              (FactStatus → (ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → FactStatus) → FactStatus) :=
              (fun force action sourced =>
                transferStatus force action (fun provision =>
                  transferLandUse.conformingTo sourced transferLandUse.transferLaw provision)) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜一切使用土地的组织和个人必须合理地利用土地。
  | S useLandReasonably source 10 "5"
    -- AI 层级原文：名词短语｜一切使用土地的组织和个人
    | NOUN
      | DET "一切" .det =>
          model root_field anyone : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "对所有经核实的土地使用者适用。", value := .term anyone }
      -- AI 层级原文：动词短语·修饰｜使用土地的
      | VERB .adjunction
        | VERB "使用" =>
            model root_field uses : ObjectId := ⟨"cn.constitution.art10.usesLand"⟩ =>
              { explanation := "先核实际使用关系，不以土地所有权代替。", value := .term uses }
        | NOUN "土地" =>
            use_term urbanLand.landTerm =>
              model root_field parcel : ObjectId := urbanLand.land =>
                { explanation := "使用活动所指客体沿用本条土地对象。", value := .term parcel }
        | PART "的" =>
            model userScope : (FactStatus → FactStatus → FactStatus) :=
              FactStatus.and =>
              { explanation := "实际使用土地这一条件同时限制组织和个人。", value := .term userScope }
      -- AI 层级原文：名词短语｜组织和个人
      | NOUN
        | NOUN "组织" =>
            use_term prohibitUndermine.organizationTerm =>
              model root_field organization : ObjectId := ⟨"cn.constitution.art10.organizationLandUser"⟩ =>
                { explanation := "属于组织的使用者照样受义务约束。", value := .term organization }
        | CCONJ "和" =>
            model userKind : (FactStatus → FactStatus → FactStatus) :=
              prohibitLandTransfer.eitherActor =>
              { explanation := "组织和个人各自承担义务，不要求共同用地。", value := .term userKind }
        | NOUN "个人" .conj =>
            use_term prohibitUndermine.personTerm =>
              model root_field person : ObjectId := ⟨"cn.constitution.art10.personLandUser"⟩ =>
                { explanation := "个人使用者独立适用，不要求组织共同使用。", value := .term person }
    -- AI 层级原文：动词短语｜必须合理地利用土地
    | VERB
      | AUX "必须" =>
          model root_field modality : NKind := .duty =>
            { explanation := "依法定条件触发现行义务，不预断用地已合理。", value := .term modality }
      -- AI 层级原文：ADV·修饰｜合理地
      | ADV .adjunction
        | ADV "合理" =>
            model root_field reasonable : ObjectId := ⟨"cn.constitution.art10.reasonableLandUse"⟩ =>
              { explanation := "限定利用方式，是义务内容而不是对实际行为合规的判断。"
                value := .term reasonable }
        | PART "地" =>
            model manner : (PropertyAttribution ObjectId ObjectId) :=
              ⟨useLandReasonably.useAction, useLandReasonably.reasonable⟩ =>
              { explanation := "合理修饰利用行为，不修饰主体。", value := .term manner }
      | VERB "利用" =>
          model root_field useAction : ObjectId := ⟨"cn.constitution.art10.utilizeLand"⟩ =>
            { explanation := "义务所约束的是实际利用行为，不改变土地归属。"
              value := .term useAction }
      | NOUN "土地" =>
          use_term urbanLand.landTerm =>
            model root_field dutyParcel : ObjectId := urbanLand.land =>
              { explanation := "合理利用的对象是前面的同一类土地。", value := .term dutyParcel }
      , { description := "土地使用者负有合理利用义务；并非要求组织和个人共同使用才受约束。",
          formalization := fun node =>
            model root_field rule :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
              { applies := fun (inScope, organization, person, usesLand) =>
                  inScope.and (useLandReasonably.userScope (useLandReasonably.userKind organization person) usesLand)
                blocked := fun _ => .negated
                effect := .duty } =>
            model dutyFor :
              (FactStatus → (ObjectId → FactStatus) → (ObjectId → ObjectId → FactStatus) →
                FactStatus × Option (NKind × ObjectId × ObjectId × ObjectId)) :=
              (fun force classified used =>
                let status :=
                  if useLandReasonably.anyone == .universal && useLandReasonably.parcel == useLandReasonably.dutyParcel &&
                     useLandReasonably.modality == .duty then
                    rule.activeStatus (force, classified useLandReasonably.organization,
                      classified useLandReasonably.person, used useLandReasonably.uses useLandReasonably.parcel)
                  else .undetermined
                (status, if status == .established then
                  some (useLandReasonably.modality, useLandReasonably.manner.subject,
                    useLandReasonably.manner.property, useLandReasonably.dutyParcel)
                else none)) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.Land

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionLand
import CnLawNational.N.Constitution.S001
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«010-Land»

open CnLaw CnLaw.Organization CnLaw.Syntax CnLaw.LegalModel CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.Land

private def rows := article10.reviewProjection.sentences
#guard rows.length == 35
#guard (rows.filter (·.source.provision.paragraph == "4")).length == 11
#guard (rows.filter (·.legacyDeclarationKey == `transferLandUse)).length == 5
#guard (rows.filter (·.legacyDeclarationKey == `transferLandUse)).all
  (·.source.provision.paragraph == "4")

#guard urbanLand.model.expected.applies .established .undetermined == .undetermined
#guard collectiveLand.model.expected.rural (.established, .negated, .established, .negated) == .established
#guard collectiveLand.model.expected.rural (.established, .negated, .established, .established) == .negated
#guard collectiveLand.model.expected.rural (.established, .established, .negated, .undetermined) == .undetermined
#guard collectiveLand.model.expected.listed (.established, .negated, .established, .negated) == .established

-- The returned statuses are power under this paragraph and the accompanying
-- compensation duty stated here, not actual compensation or duties under other laws.
#guard (acquireLand.modelAt .amended1999).any (fun m =>
  m.expected (.established, .established, .established, .established, .negated, .established)
    == (.negated, .negated))
#guard (acquireLand.modelAt .amended1999).any (fun m =>
  m.expected (.established, .established, .established, .negated, .established, .established)
    == (.established, .negated))
#guard (acquireLand.modelAt .amended2004).any (fun m =>
  m.expected (.established, .established, .established, .established, .negated, .established)
    == (.established, .established))
#guard (acquireLand.modelAt .amended2018).any (fun m =>
  m.expected (.established, .established, .established, .negated, .established, .established)
    == (.established, .established))
#guard (acquireLand.modelAt .amended2018).any (fun m =>
  m.expected (.established, .established, .undetermined, .negated, .established, .established)
    == (.undetermined, .undetermined))
#guard (acquireLand.modelAt .amended2018).any (fun m =>
  m.expected (.established, .established, .established, .negated, .established, .negated)
    == (.established, .negated))

private def rentalOnly : FactStatus × FactStatus × FactStatus × FactStatus × FactStatus ×
    FactStatus × FactStatus × FactStatus × FactStatus :=
  (.established, .negated, .established, .negated, .negated, .established, .negated, .undetermined, .established)
#guard (prohibitLandTransfer.modelAt .enacted1982).any
  (fun m => m.expected.activeStatus rentalOnly == .established)
#guard (prohibitLandTransfer.modelAt .amended1988).any
  (fun m => m.expected.activeStatus rentalOnly == .negated)
#guard (prohibitLandTransfer.modelAt .amended2018).any (fun m =>
  m.expected.activeStatus
    (.established, .established, .negated, .negated, .negated, .negated, .established, .undetermined, .established)
    == .undetermined)

#guard transferLandUse.model.expected.rule.effect == .permission
#guard transferLandUse.model.expected.rule.activeStatus (.established, .negated, .established) == .negated
#guard transferLandUse.model.expected.rule.activeStatus (.established, .established, .undetermined) == .undetermined
#guard useLandReasonably.model.expected.rule.effect == .duty
#guard useLandReasonably.model.expected.rule.activeStatus (.established, .negated, .established, .established)
  == .established

-- 只改变原词的锚点，保留全部词面和句界。
private def changeGrounds (tree : ClauseTree ReviewTypeBinding) (drop : Option String) :
    ClauseTree ReviewTypeBinding :=
  tree.fold fun tag children =>
    let label := match tag with
      | .terminal category token =>
        if drop == some token.text then
          .terminal { category with tokenLayout := .token, anchor := none } token
        else if drop.isNone && (token.text == "为了" || token.text == "依照") then
          let swapped : Anchor :=
            ⟨if token.text == "为了" then `governedBy else `acquisitionPurpose, .modifier⟩
          .terminal { category with tokenLayout := .anchored swapped, anchor := some swapped } token
        else tag
      | _ => tag
    RoseTree.node label children

private def printings10 :=
  [Edition.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018]

#guard printings10.all fun e =>
  ((acquireLand.retainedSyntax e).join).any fun tree =>
    [some "为了", some "依照", none].all fun drop =>
      let bad := changeGrounds tree drop
      bad.components.map (·.text) == tree.components.map (·.text) &&
        (acquireLand.retainedSource.evaluate e bad).isNone

-- The separator inherits its direct coordination in every printing,
-- while the 1982 rental branch belongs only to that printing.
#guard printings10.all fun edition =>
  (prohibitLandTransfer.retainedSyntax edition).join.any fun tree =>
    tree.subtrees.any fun parent =>
      let parts := parent.children.map (fun child => String.join ((ClauseTree.components child).map (·.text)))
      parts.take 3 == ["侵占", "、", "买卖"] &&
        parts.contains "、出租" == (edition == .enacted1982) &&
        (parent.children[1]?.any fun comma =>
          (ClauseTree.components comma).any (·.explanation == "分隔同一并列中的侵占与买卖。"))

-- 相同印文可复用，两个版次界限不能相互借用。
#guard printings10.all fun e =>
  ((acquireLand.retainedSyntax e).join).any fun acquisition =>
  ((prohibitLandTransfer.retainedSyntax e).join).any fun ban =>
    let revised := fun v => [Edition.amended2004, .amended2018].contains v
    printings10.all fun other =>
      (acquireLand.retainedSource.evaluate other acquisition).isSome == (revised e == revised other) &&
      (prohibitLandTransfer.retainedSource.evaluate other ban).isSome ==
        ((e == .enacted1982) == (other == .enacted1982))

-- 旧版不能以征收代征用；新版任一方式均须目的和法律依据，补偿另核实施。
example : acquireLand.eitherMode = FactStatus.or := rfl
example : acquireLand.compensationWhenExercised = FactStatus.and := rfl
example : prohibitLandTransfer.eitherConduct = FactStatus.or := rfl

private def states10 := [FactStatus.established, .negated, .undetermined]
#guard printings10.all fun e =>
  (acquireLand.modelAt e).any fun model =>
    let revised := [Edition.amended2004, .amended2018].contains e
    states10.all fun scope => states10.all fun purpose => states10.all fun law =>
    states10.all fun taking => states10.all fun requisition => states10.all fun occurred =>
      let action := if revised then taking.or requisition else requisition
      let authority := FactStatus.all [scope, purpose, law, action]
      model.expected (scope, purpose, law, taking, requisition, occurred) ==
        (authority, if revised then authority.and occurred else .negated)

-- 「非法」只限定末项。删除单列「出租」不推出出租合法。
#guard printings10.all fun e =>
  (prohibitLandTransfer.modelAt e).any fun model =>
    states10.all fun rents => states10.all fun transfers => states10.all fun unlawful =>
      let rent := if e == .enacted1982 then rents else .negated
      model.expected.activeStatus
        (.established, .negated, .established, .negated, .negated, rents, transfers, unlawful, .established)
        == rent.or (transfers.and unlawful) &&
      model.expected.activeStatus
        (.established, .established, .negated, .negated, .established, rents, transfers, unlawful, .established)
        == .established

private def rewriteRequisition (tree : ClauseTree ReviewTypeBinding) (move : Bool) :
    ClauseTree ReviewTypeBinding :=
  tree.fold fun tag children =>
    let label := match tag with
      | .terminal category token =>
        if token.text == "征用" then
          .terminal { category with tokenLayout := .token, anchor := none } token
        else if move && token.text == "征收" then
          let wrong : Anchor := ⟨`requisition, .coordination⟩
          .terminal { category with tokenLayout := .anchored wrong, anchor := some wrong } token
        else tag
      | _ => tag
    RoseTree.node label children

private def rejectsMissingOrMovedRequisition (e : Edition) (move : Bool) : Bool :=
  ((acquireLand.retainedSyntax e).join).any fun input =>
    let bad := rewriteRequisition input move
    (bad.components.map (·.text)) == (input.components.map (·.text)) &&
    (acquireLand.retainedSource.evaluate e bad).isNone

#guard rejectsMissingOrMovedRequisition .amended1999 false
#guard rejectsMissingOrMovedRequisition .amended2004 false
#guard rejectsMissingOrMovedRequisition .amended2004 true
#guard ((acquireLand.retainedSyntax .amended2004).join).any fun tree =>
  ((rewriteRequisition tree true).boundWordValueAt ⟨`requisition, .coordination⟩
    "征用" acquireLand.requisition).isNone
#guard acquireLand.requisition == acquireLand.earlierRequisition
#guard acquireLand.taking != acquireLand.requisition

-- 末项是行使事实。没有输入付款凭证，第二个结果只判断本款义务是否触发。
#guard [Edition.amended2004, .amended2018].all fun e =>
  (acquireLand.modelAt e).any fun m =>
    let query := fun (occurred : FactStatus) =>
      m.expected (.established, .established, .established, .established, .negated, occurred)
    query .established == (.established, .established) &&
    query .negated == (.established, .negated) &&
    query .undetermined == (.established, .undetermined)

#guard urbanLand.ownershipFor .established
  (fun key => if key == urbanLand.city || key == urbanLand.land then .established else .negated) ==
  (.established, some urbanLand.state)
#guard urbanLand.ownershipFor .established
  (fun key => if key == urbanLand.land then .established else .undetermined) == (.undetermined, none)
#guard [collectiveLand.ruralArea, collectiveLand.suburbanArea].all fun area =>
  let classify := fun key =>
    if key == collectiveLand.ruralLand || key == area then .established else .negated
  collectiveLand.ruralOwnershipFor .established classify (fun _ => .negated) == .established &&
  collectiveLand.ruralOwnershipFor .established classify (fun _ => .established) == .negated &&
  collectiveLand.ruralOwnershipFor .established classify (fun _ => .undetermined) == .undetermined
#guard [collectiveLand.homestead, collectiveLand.reservedPlot, collectiveLand.reservedHill].all fun kind =>
  collectiveLand.listedOwnershipFor .established
    (fun key => if key == kind then .established else .negated) == .established
#guard (acquireLand.modelAt .amended2004).any (fun m =>
  m.expected (.established, .established, .established, .established, .negated, .negated)
    == (.established, .negated))
#guard (acquireLand.modelAt .amended2004).any (fun m =>
  m.expected (.established, .established, .established, .negated, .established, .undetermined)
    == (.established, .undetermined))

#guard transferLandUse.landUse != urbanLand.land
#guard transferLandUse.transferStatus .established
  (fun action target =>
    if action == transferLandUse.action && target == transferLandUse.landUse
    then .established else .negated)
  (fun key => if key == transferLandUse.legalBasis then .established else .undetermined)
  == .established
#guard transferLandUse.transferStatus .established
  (fun _ target => if target == urbanLand.land then .established else .negated)
  (fun _ => .established) == .negated
#guard transferLandUse.transferStatus .established
  (fun _ _ => .established) (fun _ => .undetermined) == .undetermined

#guard [useLandReasonably.organization, useLandReasonably.person].all fun subject =>
  useLandReasonably.dutyFor .established
    (fun key => if key == subject then .established else .negated)
    (fun action target => if action == useLandReasonably.uses && target == urbanLand.land
      then .established else .undetermined) ==
    (.established, some (.duty, useLandReasonably.useAction, useLandReasonably.reasonable, urbanLand.land))
#guard useLandReasonably.dutyFor .established (fun _ => .established)
  (fun _ _ => .undetermined) == (.undetermined, none)

private def dependencyWords (row : SentenceProjection) (relation : UD.DepRel) :=
  (row.tree.subtrees.filter (·.value.cat.dependency == some relation)).map fun t =>
    String.join ((PhraseStructure.Tree.terminals t).map (·.2))

private def childrenHave (row : SentenceProjection) (whole : String) (parts : List String) : Bool :=
  let spell := fun node => String.join ((PhraseStructure.Tree.terminals node).map (·.2))
  row.tree.subtrees.any (fun node => spell node == whole &&
    parts.all (fun part => node.children.any (fun child => spell child == part)))

-- 各角色的对象同一性和修饰范围独立于自动生成的词位。
#guard [collectiveLand.ruralLand, acquireLand.land, prohibitLandTransfer.objectLand,
        transferLandUse.landObject, useLandReasonably.parcel, useLandReasonably.dutyParcel].all
  (· == urbanLand.land)
#guard acquireLand.state == CnLaw.Semantics.Constitution.GeneralPrinciple.stateNature.subject.id
#guard acquireLand.publicNeedOf.subject == acquireLand.interestHead &&
  acquireLand.publicNeedOf.property == acquireLand.publicQualifier
open prohibitLandTransfer in
#guard let relation := mannerOf alternativeManner mannerHead transfer
       relation.subject == transfer && relation.property == (alternativeManner, mannerHead)
#guard acquireLand.compensation != acquireLand.provideCompensation
#guard prohibitLandTransfer.organization != prohibitLandTransfer.person
#guard [prohibitLandTransfer.encroach, prohibitLandTransfer.sell,
        prohibitLandTransfer.rental, prohibitLandTransfer.transfer].eraseDups.length == 4

#guard rows.all fun row =>
  match row.legacyDeclarationKey with
  | `urbanLand => childrenHave row "城市的土地" ["城市的", "土地"]
  | `collectiveLand =>
    childrenHave row "农村和城市郊区的土地" ["农村和城市郊区的", "土地"] &&
    childrenHave row "农村和城市郊区" ["农村", "和", "城市郊区"] &&
    childrenHave row "农村和城市郊区的土地，除由法律规定属于国家所有的以外，属于集体所有"
      ["农村和城市郊区的土地", "除由法律规定属于国家所有的以外", "属于集体所有"] &&
    childrenHave row "宅基地和自留地、自留山，也属于集体所有" ["宅基地和自留地、自留山", "也属于集体所有"]
  | `acquireLand =>
    childrenHave row "为了公共利益的需要" ["为了", "公共利益的需要"] &&
    childrenHave row "依照法律规定" ["依照", "法律规定"] &&
    childrenHave row "对土地" ["对", "土地"] &&
    dependencyWords row .conj ==
      (if row.source.quotation.endsWith "并给予补偿。" then ["征用"] else [])
  | `prohibitLandTransfer =>
    childrenHave row "任何组织或者个人" ["任何", "组织或者个人"] &&
    dependencyWords row .advmod == ["非法"]
  | `transferLandUse => childrenHave row "可以依照法律的规定转让" ["可以", "依照法律的规定", "转让"]
  | `useLandReasonably =>
    childrenHave row "一切使用土地的组织和个人" ["一切", "使用土地的", "组织和个人"] &&
    childrenHave row "必须合理地利用土地" ["必须", "合理地", "利用", "土地"]
  | _ => false

#guard (rows.filter (·.legacyDeclarationKey == `prohibitLandTransfer)).all fun row =>
  childrenHave row "以其他形式非法转让" ["以其他形式", "非法", "转让"]
#guard (rows.filter (fun row => row.legacyDeclarationKey == `acquireLand &&
  row.source.quotation.endsWith "并给予补偿。")).all fun row =>
  childrenHave row "征收或者征用并给予补偿" ["征收或者征用", "并", "给予补偿"]
#guard transferLandUse.termEntries.any (fun occurrence =>
  occurrence.declaresTerm && occurrence.spelling == "土地的使用权" &&
    occurrence.source.provision.edition == "1988-04-12" &&
    !(occurrence.recordedWindows.any (fun window => window.1 == "1982-12-04")))

#guard collectiveLand.ruralHolding .established
  (fun key => if key == collectiveLand.ruralLand || key == collectiveLand.ruralArea
    then .established else .negated) (fun _ => .undetermined) == (.undetermined, none)
#guard collectiveLand.listedHolding .established
  (fun key => if key == collectiveLand.homestead then .established else .negated) ==
    (.established, some collectiveLand.collectiveOwner)

private def suburbanLandEvidence (id : CnLaw.Objects.ObjectId) : FactStatus :=
  if id == collectiveLand.ruralLand || id == collectiveLand.suburbanArea then .established else .negated

#guard urbanLand.urbanHoldingCharacter.subject == urbanLand.state
#guard collectiveLand.suburbIdentity.subject == collectiveLand.suburbanArea
#guard collectiveLand.suburbIdentity.property == urbanLand.city
#guard collectiveLand.suburbanArea != urbanLand.city
#guard collectiveLand.ruralOwnershipFromLegalEvidence .established suburbanLandEvidence
  (fun _ _ => .undetermined) (fun _ => .established) == .undetermined
#guard collectiveLand.ruralOwnershipFromLegalEvidence .established suburbanLandEvidence
  (fun statute rule =>
    if statute == collectiveLand.exceptionLaw && rule == collectiveLand.exceptionProvision
    then .established else .negated)
  (fun id => if id == collectiveLand.stateOwnershipException then .established else .negated) == .negated
#guard collectiveLand.listedHoldingCharacter == collectiveLand.ruralHoldingCharacter

-- 直接检查原词与作用域的对应，不能用同一个函数的自比较替代。
#guard printings10.all fun e =>
  ((acquireLand.retainedSyntax e).join).any fun tree =>
    let actual := (PhraseStructure.Tree.terminals tree).filterMap fun (cat, word) =>
      if ["或者", "并"].contains word.text then some (word.text, cat.anchor.map (·.slot)) else none
    actual == if [Edition.amended2004, .amended2018].contains e then
      [("或者", some `eitherMode), ("并", some `compensationWhenExercised)] else []

-- 只有侵占证据变化，买卖等其他行为不能代答。
#guard printings10.all fun e =>
  (prohibitLandTransfer.modelAt e).any fun model =>
    states10.all fun status =>
      model.expected.activeStatus
        (.established, .established, .negated, status, .negated, .negated, .negated, .negated, .established)
        == status

private def hasCompensationAction (edition : Edition) : Bool :=
  ((acquireLand.retainedSyntax edition).join).any fun tree =>
    ((tree.boundWordValueAt ⟨`provideCompensation, .predicate⟩ "给予" acquireLand.provideCompensation).join).isSome

#guard [Edition.enacted1982, .amended1988, .amended1993, .amended1999].all
  (fun e => !hasCompensationAction e)
#guard [Edition.amended2004, .amended2018].all hasCompensationAction
#guard transferLandUse.landUseCharacter.subject == transferLandUse.landUse
#guard transferLandUse.landUseCharacter.property.1 == urbanLand.land
#guard transferLandUse.landUse != urbanLand.land
#guard transferLandUse.transferBasisCharacter.subject == transferLandUse.legalBasis

private def transferWithSource (object law provision : CnLaw.Objects.ObjectId)
    (effect : Organization.FactStatus) :=
  transferLandUse.transferStatusFromSource .established
    (fun action target =>
      if action == transferLandUse.action && target == object then .established else .negated)
    (fun statute rule =>
      if statute == law && rule == provision then effect else .undetermined)

#guard transferWithSource transferLandUse.landUse transferLandUse.transferLaw
  transferLandUse.legalBasis .established == .established
#guard transferWithSource transferLandUse.landUse transferLandUse.transferLaw
  transferLandUse.legalBasis .negated == .negated
#guard transferWithSource transferLandUse.landUse transferLandUse.transferLaw
  transferLandUse.legalBasis .undetermined == .undetermined
#guard transferWithSource transferLandUse.landUse ⟨"case.unrelated-statute"⟩
  transferLandUse.legalBasis .established == .undetermined
#guard transferWithSource transferLandUse.landUse transferLandUse.transferLaw
  ⟨"case.unrelated-provision"⟩ .established == .undetermined
#guard transferWithSource urbanLand.land transferLandUse.transferLaw
  transferLandUse.legalBasis .established == .negated

#guard [Edition.amended2004, .amended2018].all (fun edition =>
  (acquireLand.modelAt edition).any fun m =>
    [(FactStatus.established, FactStatus.negated), (.negated, .established)].all fun (taking, requisition) =>
      m.expected (.established, .negated, .established, taking, requisition, .established) ==
        (.negated, .negated) &&
      m.expected (.established, .established, .established, taking, requisition, .undetermined) ==
        (.established, .undetermined))

namespace UrbanOwnershipChecks
open CnLawNormVerify.ArticleAlignment CnLaw.Objects NormSemanticsPilot
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)

-- 任意其他键的事实不能改变所有权判断。保留独立 Norm 和替换查询的反例。
example (force : FactStatus) (facts : ObjectId → FactStatus) :
    urbanLand.ownershipFor force facts =
      (let status := FactStatus.all [force, facts urbanLand.land, facts urbanLand.city]
       (status, if status == .established then some stateNature.subject.id else none)) := by
  unfold urbanLand.ownershipFor
  cases force <;> cases facts urbanLand.land <;> cases facts urbanLand.city <;> rfl

open transferLandUse in
example (force : FactStatus) (action evidence : ObjectId → ObjectId → FactStatus) :
    transferStatusFromSource force action evidence =
      transferStatus force action (evidence transferLaw) := rfl

open collectiveLand in
example (force : FactStatus) (classify rights : ObjectId → FactStatus)
    (statute : ObjectId → ObjectId → FactStatus) :
    ruralOwnershipFromLegalEvidence force classify statute rights =
      (force.and (classify ruralLand)).and
        (((classify ruralArea).or (classify suburbanArea)).and
          ((statute exceptionLaw exceptionProvision).and (rights stateOwnershipException)).not) := rfl

open collectiveLand in
example (force : FactStatus) (classify : ObjectId → FactStatus) :
    listedOwnershipFor force classify =
      force.and ((classify homestead).or ((classify reservedPlot).or (classify reservedHill))) := rfl

open CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionLand
private def statute := CnLawNational.S.Constitution.S001.statute
private def snapshot : Snapshot :=
  { law := statute.id, edition := statute.effectiveDate,
    items := CnLawNational.N.Constitution.S001.items }
#guard snapshotMatchesSource snapshot statute current.provision.edition

private def effects : List CompiledRelation := normverify_relational_effects

private def verdict (base : Snapshot) (bindings : List CompiledRelation)
    (query : OwnershipQuery := urbanLand.ownershipFor) :=
  (compareOwnership base bindings query).filterMap fun (source, result) =>
    if source == current.reading.source then some result else none

#guard verdict snapshot effects == [.agrees]
#guard CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionLand.results snapshot == compareOwnership snapshot effects
#guard verdict snapshot (effects.map fun row =>
  { row with declaration := ``urbanLand.ownershipFor }) == [.unavailable]
#guard (compareOwnership snapshot effects) ==
  (rows.filter (·.source.provision.edition == snapshot.edition)).map fun row =>
    (row.source, if row.source == current.reading.source then .agrees else .unavailable)
#guard verdict snapshot [] == [.unavailable]
#guard verdict snapshot (effects ++ effects) == [.unavailable]
#guard verdict { snapshot with items := [] } effects == [.unavailable]
#guard verdict { snapshot with items := snapshot.items ++ snapshot.items } effects == [.unavailable]
#guard
  let earlier := compareOwnership { snapshot with edition := "2004-03-14" } effects
  !earlier.isEmpty && earlier.all (·.2 == .unavailable)
#guard verdict { snapshot with items := snapshot.items.map fun item =>
    { item with rules := item.rules.map fun r => { r with who := r.what, what := r.who } } }
  effects == [.differs]
#guard verdict snapshot (effects.map fun row =>
  { row with effect := { row.effect with kind := .power } }) == [.differs]

-- A query that substitutes parcel evidence for location incorrectly awards
-- ownership outside the city. Its wording and modality are unchanged.
#guard verdict snapshot effects (fun force classify =>
  urbanLand.ownershipFor force fun key =>
    classify (if key == urbanLand.city then urbanLand.land else key)) == [.unavailable]

end UrbanOwnershipChecks
CNLAW-END-TESTS -/
