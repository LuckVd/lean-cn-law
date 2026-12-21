import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»

/-!
# 公民依法纳税的义务

税项、期间和法律规定由具体案件提供。本条不设税目、税率或罚则。
缴纳事实可独立记录，只有同一主体在该期间的该项税确有法律依据且适用，
才能结合相应缴纳证据认定履行。
-/

namespace CnLaw.Semantics.Constitution.TaxDuty

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.PrivateProperty (protectListedOwnership)
open CnLaw.Semantics.Constitution.RuleOfLaw

formalized_article article56
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜中华人民共和国公民有依照法律纳税的义务。
  | S taxation source 56 "1"
    -- AI 层级原文：名词短语｜中华人民共和国公民
    | NOUN
      | PROPN "中华人民共和国" =>
          use_term stateNature.prcTerm =>
            model_word country : ObjectId := stateNature.subject.id =>
              { explanation := "限定公民身份。", value := .term country }
      | NOUN "公民" =>
          use_term protectListedOwnership.citizenTerm =>
            model_word citizen : ObjectId := protectListedOwnership.citizen =>
              { explanation := "本条的一般义务主体。", value := .term citizen }
    -- AI 层级原文：动词短语｜有依照法律纳税的义务
    | VERB
      | VERB "有",
        { explanation := "将义务归于公民。", value := .term taxation.obligation }
      -- AI 层级原文：名词短语｜依照法律纳税的义务
      | NOUN
        -- AI 层级原文：动词短语·修饰｜依照法律纳税的
        | VERB .adjunction
          -- AI 层级原文：动词短语｜依照法律纳税
          | VERB
            -- AI 层级原文：介词短语·修饰｜依照法律
            | ADP .adjunction
              | ADP "依照",
                { explanation := "限定纳税所依据的规范。", value := .term taxation.law }
              | NOUN "法律" =>
                  use_term constitutionalSupremacy.nationalLawTerm =>
                    model_word law : ObjectId := constitutionalSupremacy.nationalLaw =>
                      { explanation := "具体税项须有相应法律规定。", value := .term law }
            | VERB "纳税" export_term payTaxTerm =>
                model_word payTax : ObjectId := ⟨"cn.constitution.art56.payTax"⟩ =>
                  { explanation := "按税项和期间核对缴纳行为。", value := .term payTax }
          | PART "的",
            { explanation := "依法纳税整体限定义务内容。", value := .term taxation.payTax }
        | NOUN "义务" =>
            model_word obligation : NKind := .duty =>
              { explanation := "义务成立不证明已经缴纳。", value := .term obligation }
      , { formalization := fun node =>
          model_phrase root_field taxRule :
            (CnLaw.RulePair.Rule (FactStatus × FactStatus)
              (NKind × ObjectId × ObjectId) FactStatus) :=
            { applies := fun (scope, member) => scope.and member
              blocked := fun _ => .negated
              effect := (taxation.obligation, taxation.law, taxation.payTax) } =>
          model_phrase taxAt :=
            (fun (person tax period provision : ObjectId) (scope : FactStatus)
                (identity : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
                (authority : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
                (applicable paid : ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) =>
              let (kind, basis, action) := taxRule.effect
              let general := taxRule.activeStatus (scope, identity person period country citizen)
              let lawful := authority basis provision tax period
              let due := (general.and lawful).and (applicable person action tax period provision)
              let actual := paid person action tax period provision
              (kind, general, due, actual, due.and actual)) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.TaxDuty

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«056-TaxDuty»
import CnLawNational.N.Constitution.S001.Part001

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.TaxDuty
private def sentences := article56.reviewProjection.sentences
#guard sentences.length == 6
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
open taxation

private def national56 := CnLawNational.N.Constitution.S001.i_124.rules
#guard (sentences.map (·.source.quotation)).eraseDups == national56.map (·.quote)
#guard national56.map (fun r => (r.kind,r.who,r.what)) ==
  [(taxation.model.expected.taxRule.effect.1,"中华人民共和国公民","依照法律纳税")]
#guard sentences.all fun row =>
  let parts := row.tree.subtrees.map fun n => n.children.map (String.join ∘ Tree.tokens)
  parts.contains ["中华人民共和国公民","有依照法律纳税的义务","。"] &&
  parts.contains ["中华人民共和国","公民"] &&
  parts.contains ["有","依照法律纳税的义务"] && parts.contains ["依照法律纳税的","义务"] &&
  parts.contains ["依照法律纳税","的"] && parts.contains ["依照法律","纳税"] &&
  parts.contains ["依照","法律"]

private def payer : ObjectId := ⟨"payer"⟩
private def levy : ObjectId := ⟨"tax"⟩
private def year : ObjectId := ⟨"period"⟩
private def basis56 : ObjectId := ⟨"article"⟩
private def other56 : ObjectId := ⟨"other"⟩
private def action56 : ObjectId := ⟨"cn.constitution.art56.payTax"⟩
private def states56 : List FactStatus := [.established,.negated,.undetermined]
private def identity56 (s : FactStatus) (person period : ObjectId) (org : OrgId) (group : ObjectId) :=
  if person == payer && period == year && org == GeneralPrinciple.stateNature.subject.id &&
    group == PrivateProperty.protectListedOwnership.citizen then s else .undetermined
private def authority56 (s : FactStatus) (l r t y : ObjectId) :=
  if (l,r,t,y) == (RuleOfLaw.constitutionalSupremacy.nationalLaw,basis56,levy,year)
  then s else .undetermined
private def case56 (p a t y r : ObjectId) (s : FactStatus)
    (person act tax period ref : ObjectId) :=
  if (person,act,tax,period,ref) == (p,a,t,y,r) then s else .undetermined
private def right56 := case56 payer action56 levy year basis56

-- 实际缴纳可查，不能反推法律依据、适用事实或公民身份。
#guard states56.all fun member => states56.all fun statute =>
  states56.all fun applicable => states56.all fun payment =>
    let due := (member.and statute).and applicable
    taxAt payer levy year basis56 .established (identity56 member)
      (authority56 statute) (right56 applicable) (right56 payment) ==
      (.duty, member, due, payment, due.and payment)

#guard [(other56,action56,levy,year,basis56),(payer,other56,levy,year,basis56),
  (payer,action56,other56,year,basis56),(payer,action56,levy,other56,basis56),
  (payer,action56,levy,year,other56)].all fun (p,a,t,y,r) =>
    let wrong := case56 p a t y r .established
    let right := right56 .established
    let query := taxAt payer levy year basis56 .established
      (identity56 .established) (authority56 .established)
    query wrong right == (.duty,.established,.undetermined,.established,.undetermined) &&
    query right wrong == (.duty,.established,.established,.undetermined,.undetermined)
#guard taxAt payer levy year basis56 .negated (identity56 .established)
    (authority56 .established) (right56 .established) (right56 .established) ==
  (.duty,.negated,.negated,.established,.negated)
CNLAW-END-TESTS -/
