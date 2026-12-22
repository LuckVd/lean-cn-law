import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.PowerVocabulary
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«031-SpecialAdministrativeRegions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»

/-! 第六十二条逐项读取正式句树的语义输入及其分句层级。 -/

namespace CnLaw.Semantics.Constitution.StateInstitution

open CnLaw CnLaw.Syntax

@[legal_auxiliary "Project the action and detail types from the existing numbered authority."]
private def legacyOperandTypes {Action Detail Open : Type}
    (_ : Edition → Option (LegalModel (NumberedAuthority NKind Action Detail Open))) :
    Type × Type := (Action, Detail)

@[legal_auxiliary "Use the action type of the formal numbered authority."]
private abbrev PowerAction := (legacyOperandTypes powers.modelAt).1

@[legal_auxiliary "Use the detail type of the formal numbered authority."]
private abbrev PowerDetail := (legacyOperandTypes powers.modelAt).2

@[deprecated "Use the action type of powers.modelAt." (since := "2026-12-21")]
abbrev CongressActions := PowerAction

@[deprecated "Use the detail type of powers.modelAt." (since := "2026-12-21")]
abbrev CongressDetails := PowerDetail

end CnLaw.Semantics.Constitution.StateInstitution

namespace CnLaw.Semantics.Constitution.CongressPowerSelection

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.CongressStatus (highest standing)
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.GeneralPrinciple (divisionOutline establishSpecialRegion powerOrgans)
open CnLaw.Semantics.Constitution.StateInstitution (PowerAction PowerDetail)

@[legal_auxiliary "为旧接口读取正式树已分类的对象与条件"]
private inductive Operand where
  | lawClass (target : LegislativePowers.BasicLawClass)
  | office (value : Personnel.Office)
  | nominator (value : Personnel.Nominator)
  | organ (value : ObjectRef)
  | subject (value : ListedPowers.Subject)
  | constraint (evaluate : FactStatus → FactStatus)
  | qualifier (value : ResidualQualifier)
  | object (value : ObjectId)

private def detail : PowerDetail → Option Operand
  | .inl item => (LegislativePowers.BasicLawClass.ofClauseKey item).map .lawClass
  | .inr (.inl item) => (Personnel.Office.ofClauseKey item).map .office
  | .inr (.inr (.inl item)) => (Personnel.Nominator.ofClauseKey item).map .nominator
  | .inr (.inr (.inr (.inl item))) => some (.organ item)
  | .inr (.inr (.inr (.inr (.inl item)))) => (ListedPowers.Subject.ofClauseKey item).map .subject
  | .inr (.inr (.inr (.inr (.inr (.inl item))))) => some (.constraint item)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl item)))))) =>
    some (.qualifier (match item with
      | .inl rank => .rank rank.id
      | .inr (.inl domain) => .domain domain.id
      | .inr (.inr kind) => .category kind.id))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr item)))))) => some (.object item)

private def details (tree : RoseTree (SelectedNode PowerDetail)) :
    Option (RoseTree (SelectedNode Operand)) :=
  tree.fold fun node branches => do
    let binding ← match node.binding with
      | none => pure none
      | some value => pure (some (← detail value))
    return .node { node with binding } (← branches.mapM id)

@[legal_auxiliary "逐项片段保留原字和已选中词值"]
private abbrev ItemTree := RoseTree (SelectedNode Operand)

@[legal_auxiliary "读取已选中的词值及其原文"]
private def fields (tree : ItemTree) : List (String × Operand) :=
  tree.values.filterMap fun node => node.binding.map (node.spelling, ·)

@[legal_auxiliary "区分同一条的立法、人事和明列事项的动作"]
private inductive GoverningAction where
  | legislation (action : LegislativePowers.Function)
  | personnel (action : Personnel.Action)
  | listed (action : ListedPowers.Action)

@[legal_auxiliary "按句法分句保持行为、对象与条件的共同作用域"]
private inductive ItemEffect where
  | constitutional (action : LegislativePowers.Function)
  | basicLaw (routes : List (LegislativePowers.Function × LegislativePowers.BasicLawClass))
  | personnel (routes : List Personnel.Power)
  | listed (routes : List (ListedPowers.Action × ListedPowers.Subject))
      (check : Option (FactStatus → FactStatus))
  | residual (basis : ListedPowers.ResidualPowerBasis)

private def actionKind : PowerAction → Option GoverningAction
  | .inl action => (LegislativePowers.Function.ofClauseKey action).map .legislation
  | .inr (.inl action) => (Personnel.Action.ofClauseKey action).map .personnel
  | .inr (.inr action) => (ListedPowers.Action.ofClauseKey action).map .listed

@[legal_auxiliary "用已登记的提名角色核对该分句的原文身份"]
private def nominatorText : Personnel.Nominator → String
  | .president => "中华人民共和国主席"
  | .premier => "国务院总理"
  | .militaryChair => "中央军事委员会主席"

@[legal_auxiliary "同一人事分句内检查动词、提名条件和实际支配的职务"]
private def personnelClause (actor : CnLaw.Objects.ObjectId) (action : Personnel.Action)
    (modifiers : List ItemTree) (target : ItemTree) :
    Option ItemEffect := do
  let conditions := modifiers.flatMap fields
  let nominators := conditions.filterMap fun (word, value) => match value with
    | .nominator role => some (word, role)
    | _ => none
  let nomination ← match action, nominators with
    | .elect, [] => some none
    | .decideNominee, [(word, role)] =>
      if word == nominatorText role && modifiers.any (fun modifier =>
        ((modifier.values.find? (fun node => !node.spelling.isEmpty)).map SelectedNode.spelling == some "根据") &&
          (fields modifier).any (·.1 == "提名")) then some (some role) else none
    | _, _ => none
  guard ((fields target).all fun (_, operand) => match operand with
    | .nominator _ => false
    | _ => true)
  let officesTree : RoseTree (SelectedNode (ObjectId ⊕ Personnel.Office)) := target.map fun node =>
    { spelling := node.spelling
      binding := match node.binding with
        | some (.office office) => some (.inr office)
        | some (.object identity) => some (.inl identity)
        | _ => none
      isModifier := node.isModifier
      sourceAddress := node.sourceAddress }
  let offices ← Personnel.scopedOffices officesTree
  guard (!offices.isEmpty)
  return .personnel (offices.map fun office => ⟨actor, action, office, nomination⟩)

@[legal_auxiliary "保持直接事项与报告中的基础事项分离"]
private def listedSubjects (target : ItemTree) : Option (List ListedPowers.Subject) := do
  let project (operand : Option Operand)
      (children : List (Option (Option ListedPowers.Subject × List ListedPowers.Subject))) :
      Option (Option ListedPowers.Subject × List ListedPowers.Subject) := do
    let members ← children.mapM id
    let nested := members.flatMap Prod.snd
    match operand with
    | some (.subject subject) => return (some subject, [subject])
    | _ =>
      let direct := members.filterMap Prod.fst
      -- A report directly names its own subject. Its modifier must carry
      -- the matching underlying matter, which is not a separate target here.
      match direct with
      | [.planExecutionReport] =>
        if nested == [.developmentPlan, .planExecutionReport] then some (none, direct) else none
      | [.budgetExecutionReport] =>
        if nested == [.stateBudget, .budgetExecutionReport] then some (none, direct) else none
      | _ => return (none, nested)
  return (← target.fold (fun node => project node.binding)).2

@[legal_auxiliary "读取各分句的实际动词和同句的适用条件"]
private def clauseEffect (actor : CnLaw.Objects.ObjectId)
    (clause : GovernedClause PowerAction PowerDetail) : Option ItemEffect := do
  let before ← clause.conditions.mapM details
  let target ← details clause.target
  let targetFields := fields target
  match ← clause.actions.mapM actionKind with
  | [.personnel action] => personnelClause actor action before target
  | [.legislation action] =>
    guard ([.amendConstitution, .superviseImplementation].contains action)
    guard (targetFields.any fun (_, value) => match value with
      | .object id => id == constitutionalSupremacy.constitution
      | _ => false)
    return .constitutional action
  | .legislation first :: rest =>
    let kinds ← (first :: (← rest.mapM fun act => match act with
      | .legislation action => some action
      | _ => none)).mapM fun action =>
        if [.enactBasicLaw, .amendBasicLaw].contains action then some action else none
    let classes := targetFields.filterMap fun (_, value) => match value with
      | .lawClass category => some category
      | _ => none
    guard (!classes.isEmpty && kinds.eraseDups.length == kinds.length &&
      classes.eraseDups.length == classes.length)
    return .basicLaw (classes.flatMap fun category => kinds.map (·, category))
  | .listed first :: rest =>
    let next ← rest.mapM fun act => match act with
      | .listed action => some action
      | _ => none
    let subjects ← listedSubjects target
    let checks := targetFields.filterMap fun (_, value) => match value with
      | .constraint check => some check
      | _ => none
    let check ← match subjects, checks with
      | [.standingCommitteeDecision], [check] =>
        if targetFields.any (fun (_, value) => match value with
          | .organ maker => maker == standing.committee
          | _ => false) then some (some check) else none
      | _, [] =>
        if subjects.contains .standingCommitteeDecision then none else some none
      | _, _ => none
    guard (!subjects.isEmpty && subjects.eraseDups.length == subjects.length)
    if subjects.any (fun subject => [.sarEstablishment, .sarSystem].contains subject) then
      guard (targetFields.any fun (_, value) => match value with
        | .organ ref => ref == .category divisionOutline.system establishSpecialRegion.region
        | _ => false)
    return .listed (subjects.flatMap fun subject => (first :: next).map (·, subject)) check
  | _ => none

@[legal_auxiliary "保留每个法律项，不把项内分句合并为一个条件域"]
private def itemEffect (actor : CnLaw.Objects.ObjectId) (exercise : ObjectId) :
    GovernedItem PowerAction PowerDetail (ClauseKey `delegation) → Option ItemEffect
  | .openClause basis context => do
    let basis ← ListedPowers.ResidualPowerBasis.ofClauseKey basis
    let operands := fields (← details context)
    let qualifiers := operands.filterMap fun (_, value) => match value with
      | .qualifier value => some value
      | _ => none
    let exerciseBound := operands.filterMap fun (_, value) => match value with
      | .object id => some id
      | _ => none
    guard (qualifiers == [.rank highest.rank, .domain highest.power, .category highest.category] &&
      exerciseBound == [exercise] && highest.holds (.organization actor))
    return .residual basis
  | .governed clauses => do
    let effects ← clauses.mapM (clauseEffect actor)
    match effects with
    | [one] => return one
    | first :: rest =>
      let routes ← (first :: rest).mapM fun effect => match effect with
        | .personnel routes => some routes
        | _ => none
      return .personnel routes.flatten
    | [] => none

private abbrev PowerModel :=
  CnLaw.Objects.ObjectId × NKind × LegislativePowers.Function × LegislativePowers.Function ×
      List (LegislativePowers.Function × LegislativePowers.BasicLawClass) ×
      List (List Personnel.Power) × List (List (ListedPowers.Action × ListedPowers.Subject)) ×
      ListedPowers.ResidualPowerBasis ×
      (CnLaw.Objects.ObjectId → ListedPowers.Action → ListedPowers.Subject → FactStatus → FactStatus)

/-- 从每版真实编号项和统领句导出兼容查询。 -/
@[legal_auxiliary "依直接支配关系生成权能，不断言实际行权",
  deprecated "Read the numbered authority from powers.modelAt." (since := "2026-12-20")]
def derive (scope : NumberedAuthority NKind PowerAction PowerDetail (ClauseKey `delegation)) :
    Option PowerModel := do
  let ⟨identity, exercise, mode, items⟩ := scope
  guard (identity == powerOrgans.npcInstitution.id && mode == .power)
  let effects ← items.mapM (itemEffect identity exercise ∘ Prod.snd)
  let constitutional : List LegislativePowers.Function := effects.filterMap fun effect => match effect with
    | .constitutional action => some action
    | _ => none
  let [amendment, oversight] := constitutional | none
  guard (amendment == .amendConstitution && oversight == .superviseImplementation)
  let [legislation] := effects.filterMap (fun effect => match effect with
    | .basicLaw routes => some routes
    | _ => none) | none
  let selection := effects.filterMap (fun effect => match effect with
    | .personnel routes => some routes
    | _ => none)
  let listed := effects.filterMap (fun effect => match effect with
    | .listed routes check => some (routes, check)
    | _ => none)
  let [residual] := effects.filterMap (fun effect => match effect with
    | .residual basis => some basis
    | _ => none) | none
  let query := fun requester action target evidence =>
    if requester != identity then .negated
    else match listed.find? (fun (routes, _) => routes.contains (action, target)) with
      | some (_, check) => check.elim .established (· evidence)
      | none => .negated
  return (identity, mode, amendment, oversight, legislation,
    selection, listed.map Prod.fst, residual, query)

end CnLaw.Semantics.Constitution.CongressPowerSelection
