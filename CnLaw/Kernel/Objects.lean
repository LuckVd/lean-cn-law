import CnLaw.Kernel.LegalModel
import CnLaw.Kernel.ObjectId
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# 法律对象、人员与性质

只提供通用类型；具体身份、成员资格、对象分类和法律性质须由调用模块解释并绑定法源。
-/

namespace CnLaw.OfficeHolding

/-- 旧任职接口的名称，使用统一的对象标识。人员身份由记录确定。 -/
@[deprecated CnLaw.Objects.ObjectId (since := "2026-12-21")]
abbrev PersonId := CnLaw.Objects.ObjectId

namespace PersonId
@[deprecated CnLaw.Objects.ObjectId.ofString (since := "2026-12-21")]
abbrev mk := CnLaw.Objects.ObjectId.ofString
@[deprecated CnLaw.Objects.ObjectId.key (since := "2026-12-21")]
abbrev key (id : PersonId) : String := CnLaw.Objects.ObjectId.key id
end PersonId

end CnLaw.OfficeHolding

namespace CnLaw.Objects

universe u v w

/-- 与既有任职接口共用同一个人员身份类型。 -/
@[deprecated CnLaw.Objects.ObjectId (since := "2026-12-21")]
abbrev PersonId := CnLaw.Objects.ObjectId

/-- 指定某个对象的分类和性质。分类不同于身份，性质的含义由调用方决定。 -/
structure ObjectProfile (Identity : Type u) (Classification : Type v) (Property : Type w) where
  subject : Identity
  classification : Classification
  properties : List Property

/-- 将一个有类型的性质指向它所修饰的对象，不自动推出事实或法律效果。 -/
structure PropertyAttribution (Identity : Type u) (Property : Type v) where
  subject : Identity
  property : Property
  deriving DecidableEq

/-- 同一对象的两项并列性质，保留原文顺序，不强加逻辑运算或优先顺位。 -/
structure PropertyCoordination (Identity : Type u) (Property : Type v)
    (Next : Type v := Property) where
  subject : Identity
  previous : Property
  next : Next
  deriving DecidableEq

/-- AI: Source-ordered additional fields may have different types. -/
def PropertyTail : List Type → Type
  | [] => Unit
  | first :: rest => first × PropertyTail rest

/-- AI: An ordered group of at least two properties of one subject.
This records coordination only; it does not choose AND, OR or another legal effect. -/
structure PropertyCoordinationGroup (Identity First Second : Type)
    (Rest : List Type := []) where
  subject : Identity
  first : First
  second : Second
  rest : PropertyTail Rest

/-- AI: An observed relation names the roles of participants without typing
those participants as persons, institutions, or legal categories. Those
classifications must be established separately. Properties concern the relation,
not any individual participant. -/
structure ObjectRelation (Role : Type u) (Identity : Type v)
    (Property : Type w) where
  participants : Role → Identity
  property : Property

/-- AI: Evaluate a temporal relation property at the supplied instant. -/
def ObjectRelation.validAt {Role : Type u} {Identity : Type v} {Instant : Type w}
    (relation : ObjectRelation Role Identity (Instant → Prop))
    (instant : Instant) : Prop :=
  relation.property instant

/-- AI: A relation can itself be an identified temporal object. The roles
link neutral identities; source-bound classifications and changing relation
properties are separate from the identity of each endpoint. -/
structure TemporalObjectRelation (Instant Role Identity RelationId Key Value Source : Type) where
  participants : Role → Identity
  history : CnLaw.LegalModel.TemporalObject Instant RelationId Key Value Source

/-- Match the requested roles independently of their order and number. -/
def TemporalObjectRelation.matchesRoles [BEq Identity]
    (relation : TemporalObjectRelation Instant Role (Option Identity) RelationId Key Value Source)
    (required : List (Role × Identity)) : Bool :=
  required.all fun (role, identity) => relation.participants role == some identity

private def TemporalObjectRelation.attributeValuesFor [BEq Identity] [DecidableEq RelationId]
    [DecidableEq Key] [DecidableEq Value]
    (relations : List (TemporalObjectRelation Instant Role (Option Identity) RelationId Key Value Source))
    (required : List (Role × Identity))
    (readingApplies : CnLaw.Interpretation.Reading Source → Instant → Bool)
    (key : Key) (instant : Instant) : List Value :=
  ((relations.filter (·.matchesRoles required)).flatMap fun relation =>
    (relation.history.attributesAt readingApplies key instant).map (·.value)).eraseDups

/-- Compare all applicable observations for the requested roles. Conflicting
values and missing evidence both leave the property unresolved. -/
def TemporalObjectRelation.uniqueAttributeAtFor [BEq Identity] [DecidableEq RelationId]
    [DecidableEq Key] [DecidableEq Value]
    (relations : List (TemporalObjectRelation Instant Role (Option Identity) RelationId Key Value Source))
    (required : List (Role × Identity))
    (readingApplies : CnLaw.Interpretation.Reading Source → Instant → Bool)
    (key : Key) (instant : Instant) : Option Value :=
  match TemporalObjectRelation.attributeValuesFor relations required readingApplies key instant with
  | [value] => some value
  | _ => none

namespace RelationClaims

/-- Dated evidence whose endpoints are identified by their roles. -/
abbrev DatedClaim (Instant Source : Type) :=
  TemporalObjectRelation Instant ObjectId (Option ObjectId) ObjectId ObjectId Bool Source

def classificationKey : ObjectId := ⟨"relation.classification"⟩
private def existenceKey : ObjectId := ⟨"relation.existence"⟩
private def subcategoryKey : ObjectId := ⟨"relation.subcategory"⟩

/-- The classification system used for general identity requirements. -/
def identitySystem : ObjectId := ⟨"classification.identity"⟩

/- Reusable category identifiers. Membership and hierarchy still require
dated evidence from the selected system. -/
namespace Category

def person : ObjectId := ⟨"category.person"⟩
def organization : ObjectId := ⟨"category.organization"⟩
def socialClass : ObjectId := ⟨"category.social-class"⟩

end Category

private def systemRole : ObjectId := ⟨"role.classification-system"⟩
private def subjectRole : ObjectId := ⟨"role.subject"⟩
private def categoryRole : ObjectId := ⟨"role.category"⟩
private def subcategoryRole : ObjectId := ⟨"role.subcategory"⟩
private def supercategoryRole : ObjectId := ⟨"role.supercategory"⟩

def classificationRoles (system object category : ObjectId) : List (ObjectId × ObjectId) :=
  [(systemRole, system), (subjectRole, object), (categoryRole, category)]

def existenceAt (claims : List (DatedClaim Instant Source))
    (readingApplies : CnLaw.Interpretation.Reading Source → Instant → Bool)
    (object : ObjectId) (instant : Instant) : Option Bool :=
  TemporalObjectRelation.uniqueAttributeAtFor claims [(subjectRole, object)]
    readingApplies existenceKey instant

/-- Collect one answer per role pair. An explicit conflict is kept distinct
from an absent pair while aggregating later evidence. -/
private def answersByPair (claims : List (DatedClaim Instant Source))
    (readingApplies : CnLaw.Interpretation.Reading Source → Instant → Bool)
    (key leftRole rightRole : ObjectId) (instant : Instant) :
    Std.HashMap (ObjectId × ObjectId) (Option Bool) := Id.run do
  let mut answers : Std.HashMap (ObjectId × ObjectId) (Option Bool) := {}
  for claim in claims do
    if let (some left, some right) := (claim.participants leftRole, claim.participants rightRole) then
      for fact in claim.history.attributesAt readingApplies key instant do
        let answer := match answers[(left, right)]? with
          | none => some fact.value
          | some (some former) => if former == fact.value then some former else none
          | some none => none
        answers := answers.insert (left, right) answer
  return answers

-- Each positively supported edge is enqueued at most once, when its source
-- vertex is first visited. The bound includes the initial category seeds.
private def reaches (edges : Std.HashMap ObjectId (List ObjectId)) (target : ObjectId) :
    Nat → List ObjectId → Std.HashSet ObjectId → Bool
  | 0, _, _ | _, [], _ => false
  | fuel + 1, next :: rest, seen =>
    if next == target then true
    else if seen.contains next then reaches edges target fuel rest seen
    else reaches edges target fuel (edges[next]?.getD [] ++ rest) (seen.insert next)

/-- Classification needs evidence that the subject exists at the query
instant. Direct facts and affirmative upward edges use the specified system. An explicit
negative classification still conflicts with an inferred positive answer. -/
def classificationAt (claims : List (DatedClaim Instant Source))
    (readingApplies : CnLaw.Interpretation.Reading Source → Instant → Bool)
    (system object category : ObjectId) (instant : Instant) : Option Bool :=
  match existenceAt claims readingApplies object instant with
  | none => none
  | some false => some false
  | some true =>
    let values := TemporalObjectRelation.attributeValuesFor claims (classificationRoles system object category)
      readingApplies classificationKey instant
    match values with
    | [true] => some true
    | [false] | [] =>
      let systemClaims := claims.filter (fun claim => claim.participants systemRole == some system)
      let hierarchy := answersByPair systemClaims readingApplies subcategoryKey subcategoryRole supercategoryRole instant
      if hierarchy.isEmpty then values.head? else
        let direct := answersByPair (systemClaims.filter (fun claim => claim.participants subjectRole == some object))
          readingApplies classificationKey subjectRole categoryRole instant
        let seeds := direct.toList.filterMap fun ((_, kind), status) =>
          if status == some true then some kind else none
        let edges := hierarchy.toList.foldl
          (fun (edges : Std.HashMap ObjectId (List ObjectId)) ((sub, sup), status) =>
            if status == some true then edges.insert sub (sup :: edges[sub]?.getD []) else edges) {}
        if reaches edges category (hierarchy.size + seeds.length) seeds {} then
          if values.isEmpty then some true else none
        else values.head?
    | _ => none

private def record (relation key : ObjectId) (roles : List (ObjectId × ObjectId))
    (period : CnLaw.LegalModel.PropertyPeriod Instant) (basis : CnLaw.LegalModel.PropertyBasis Source)
    (answer : Bool) : DatedClaim Instant Source :=
  ⟨fun role => (roles.find? (·.1 == role)).map Prod.snd,
    ⟨relation, [], [⟨relation, key, answer, period, basis⟩]⟩⟩

/-- A lifecycle observation supplies its own source and time window. The
source can record a natural event or a constitutive legal act. -/
def existenceRecord (relation object : ObjectId)
    (period : CnLaw.LegalModel.PropertyPeriod Instant) (basis : CnLaw.LegalModel.PropertyBasis Source)
    (answer : Bool) : DatedClaim Instant Source :=
  record relation existenceKey [(subjectRole, object)] period basis answer

def classificationRecord (relation system object category : ObjectId)
    (period : CnLaw.LegalModel.PropertyPeriod Instant) (basis : CnLaw.LegalModel.PropertyBasis Source)
    (answer : Bool) : DatedClaim Instant Source :=
  record relation classificationKey (classificationRoles system object category) period basis answer

def subcategoryRecord (relation system sub super : ObjectId)
    (period : CnLaw.LegalModel.PropertyPeriod Instant) (basis : CnLaw.LegalModel.PropertyBasis Source)
    (answer : Bool) : DatedClaim Instant Source :=
  record relation subcategoryKey
    [(systemRole, system), (subcategoryRole, sub), (supercategoryRole, super)] period basis answer

end RelationClaims

/-- Resolve a reference at the requested instant and under the requested reading. -/
def ObjectRef.matchesAt (ref : ObjectRef) (object : ObjectId)
    (claims : List (RelationClaims.DatedClaim Instant Source))
    (readingApplies : CnLaw.Interpretation.Reading Source → Instant → Bool)
    (instant : Instant) : Option Bool :=
  match ref with
  | .object expected =>
    if expected == object then RelationClaims.existenceAt claims readingApplies object instant
    else some false
  | .category system categoryId =>
    RelationClaims.classificationAt claims readingApplies system object categoryId instant
  | .unidentified => none

/-- AI：一个可引用的行为事实。参与者按角色连接中立对象；缺少某个角色
不证明没有该参与者。动作保留自己的标识，由查询选用的解释按实际时点判读。
发生时间是集合式的谓词；既可只是一个时点，也可连续或间断，不必补齐首尾间的空白。 -/
structure Occurrence (Instant Role Identity EventId ActionId : Type) where
  id : EventId
  participants : Role → Option Identity
  action : ActionId
  occursAt : Instant → Prop

/-- AI：同一个事实可在不同的时点由不同的动作解释来判断，不改写行为记录。 -/
def Occurrence.matchesAt (event : Occurrence Instant Role Identity EventId ActionId)
    (interpret : Instant → ActionId → Action → Prop) (action : Action) (instant : Instant) : Prop :=
  event.occursAt instant ∧ interpret instant event.action action

/-- AI：真正的持续行为须覆盖区间内每个时点，不能只凭首尾两个记录。
半开区间是本函数的含义；其他时间边界可由条文选择自己的区间条件。 -/
def Occurrence.continuesOn [LE Instant] [LT Instant] (event : Occurrence Instant Role Identity EventId ActionId)
    (start stop : Instant) : Prop :=
  start < stop ∧ ∀ t, start ≤ t → t < stop → event.occursAt t

/-- AI：严格先后比较两个已知行为的全部发生时点；重叠不算严格先后。
如果只知道零星时点，还须核实发生范围，不能把未知部分假定为空。 -/
def Occurrence.strictlyBefore [LT Instant] (earlier later : Occurrence Instant Role Identity EventId ActionId) :
    Prop :=
  ∀ t₁ t₂, earlier.occursAt t₁ → later.occursAt t₂ → t₁ < t₂

/-- AI：同一序列可为禁令、嘉奖条件等所引用；它本身不规定任何后果。
逐步要求有发生事实，因此空序列或没有发生证据的步骤不能靠空真通过。 -/
def Occurrence.inSequence [LT Instant] (steps : List (Occurrence Instant Role Identity EventId ActionId)) :
    Prop :=
  steps ≠ [] ∧ (∀ event ∈ steps, ∃ t, event.occursAt t) ∧ steps.Pairwise Occurrence.strictlyBefore

end CnLaw.Objects
