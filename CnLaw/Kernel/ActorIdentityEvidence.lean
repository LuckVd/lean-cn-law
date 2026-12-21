import CnLaw.Kernel.Objects
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.TemporalQuery

/-! 国籍、组织注册是不同的关系。不给出任何国家的归属或登记认定规则。 -/
namespace CnLaw.Semantics.Shared.LegalIdentityRelations

@[legal_auxiliary "人员与国家之间的国籍关系；不预设单一国籍"]
abbrev Nationality := CnLaw.Objects.ObjectId → CnLaw.Objects.ObjectId → Prop

@[legal_auxiliary "组织与登记辖域之间的关系；不推定组织身份、注册地或管辖权"]
abbrev OrganizationRegistration := CnLaw.Objects.ObjectId → CnLaw.Objects.ObjectId → Prop

open CnLaw.LegalModel
open CnLaw.Organization (FactStatus)
open CnLaw.Objects

/-- 具体待核事实；它们可出现在条件性结论，不由调用方改写为任意命题。 -/
@[legal_auxiliary "条件结论可引用的身份事实种类；不判定任何主体满足该事实"]
inductive IdentityRequirement where
  | classification (object category : ObjectId)
  | organizationRegistration (organization jurisdiction : ObjectId)
  | nationality (person : ObjectId) (country : ObjectId)
  deriving DecidableEq

@[legal_auxiliary "把待核事实交给调用者提供的事实关系；不补造国籍或登记结论"]
def IdentityRequirement.holds (registration : OrganizationRegistration) (nationality : Nationality)
    (classification : ObjectId → ObjectId → Prop) : IdentityRequirement → Prop
  | .classification object category => classification object category
  | .organizationRegistration organization jurisdiction => registration organization jurisdiction
  | .nationality person country => nationality person country

/-- 记录是对一个主体、一个辖域和一段时间的证据。
    不同国家的国籍记录独立，不推定国籍唯一。 -/
@[legal_auxiliary "个人国籍与组织登记各自保留按时点的肯定、否定及证据"]
structure IdentityHistory (Instant Source : Type) where
  nationality : List (TemporalRelation Instant ObjectId Unit ObjectId Source)
  registration : List (TemporalRelation Instant ObjectId Unit ObjectId Source)
  classifications : List (RelationClaims.DatedClaim Instant Source) := []

@[legal_auxiliary "缺项或冲突都不能替代明确否定"]
def identityFactStatus : Option Bool → FactStatus
  | some true => .established
  | some false => .negated
  | none => .undetermined

@[legal_auxiliary "国籍查询直接核对时变关系；按个人、国家和事实时间核对"]
def IdentityHistory.nationalityAt (history : IdentityHistory Instant Source)
    (readingApplies : CnLaw.Interpretation.Reading Source → Instant → Bool)
    (person : ObjectId) (country : ObjectId) (instant : Instant) : FactStatus :=
  identityFactStatus (TemporalRelation.uniqueTruthAt history.nationality readingApplies person () country instant)

@[legal_auxiliary "登记查询直接核对时变关系；按组织、登记辖域和事实时间核对"]
def IdentityHistory.registrationAt (history : IdentityHistory Instant Source)
    (readingApplies : CnLaw.Interpretation.Reading Source → Instant → Bool)
    (org : ObjectId) (jurisdiction : ObjectId) (instant : Instant) : FactStatus :=
  identityFactStatus
    (TemporalRelation.uniqueTruthAt history.registration readingApplies org () jurisdiction instant)

/-- AI: Independent optional registration and nationality conditions.
An omitted condition does not impose a territorial or jurisdictional restriction. -/
@[legal_auxiliary "AI: Reusable input describing optional identity tests, without assigning them to a legal rule."]
structure ActorIdentityScope where
  registrationIn : Option ObjectId := none
  nationalityOf : Option ObjectId := none

/-- The category and any narrower identities all need their own evidence. -/
@[legal_auxiliary "AI: Lists the required identities for this reading of the actual actor."]
def ActorIdentityScope.requirements (scope : ActorIdentityScope) (actor category : ObjectId) :
    List IdentityRequirement :=
  [.classification actor category] ++
    (scope.registrationIn.map (.organizationRegistration actor)).toList ++
    (scope.nationalityOf.map (.nationality actor)).toList

@[legal_auxiliary "AI: Apply the supplied classification, registration and nationality relations."]
def ActorIdentityScope.eligible (scope : ActorIdentityScope)
    (registration : OrganizationRegistration) (nationality : Nationality)
    (classification : ObjectId → ObjectId → Prop) (actor category : ObjectId) : Prop :=
  ∀ fact ∈ scope.requirements actor category, fact.holds registration nationality classification

/-- Evaluate every required fact at the same instant. An explicit negative
excludes the case; otherwise preserve the full set of unresolved requirements. -/
@[legal_auxiliary "AI: Evaluate dated evidence for the required category and identity relations."]
def ActorIdentityScope.conditionAtInstant (scope : ActorIdentityScope)
    (history : IdentityHistory Instant Source)
    (readingApplies : CnLaw.Interpretation.Reading Source → Instant → Bool)
    (instant : Instant) (actor category : ObjectId) : ScopeCondition (List IdentityRequirement) :=
  let status : IdentityRequirement → FactStatus
    | .classification object category =>
      identityFactStatus (RelationClaims.classificationAt
        history.classifications readingApplies RelationClaims.identitySystem object category instant)
    | .organizationRegistration org jurisdiction => history.registrationAt readingApplies org jurisdiction instant
    | .nationality person country => history.nationalityAt readingApplies person country instant
  let assessed := (scope.requirements actor category).map fun fact => (fact, status fact)
  if assessed.any (fun entry => entry.2 == .negated) then .excluded else
    match assessed.filterMap (fun (fact, result) =>
        if result == .undetermined then some fact else none) with
    | [] => .established
    | pending => .requires pending

/-- AI: Both recorded and interpretive evidence must have an admissible source
at the queried instant. Missing or excluded evidence stays undetermined. -/
@[legal_auxiliary "AI: Check the source of a recorded registration or nationality as well as interpretive evidence."]
def ActorIdentityScope.verifiedConditionAt (scope : ActorIdentityScope)
    (history : IdentityHistory Instant Source) (sourceValid : Source → Instant → Bool)
    (instant : Instant) (actor category : ObjectId) : ScopeCondition (List IdentityRequirement) :=
  let sourceAllowed := fun basis : PropertyBasis Source =>
    match basis with
    | .recorded source => sourceValid source instant
    | .interpreted _ => true
  scope.conditionAtInstant
    { nationality := history.nationality.filter (sourceAllowed ∘ TemporalRelation.basis)
      registration := history.registration.filter (sourceAllowed ∘ TemporalRelation.basis)
      classifications := history.classifications.map fun claim =>
        { claim with history := { claim.history with
            relations := claim.history.relations.filter (sourceAllowed ∘ TemporalFactRelation.basis) } } }
    (fun reading t => sourceValid reading.source t) instant actor category

/-- AI: Evidence for a subject in an observed event. The source and time constrain
the assessment; the event itself is supplied by the law's caller. -/
@[legal_auxiliary "AI: Generic subject evidence, not a statutory act or legal conclusion"]
structure DatedActorObservation (Instant Event Source : Type) where
  actor : ObjectId
  event : Event
  instant : Instant
  clock : CnLaw.TemporalValidity.EditionClock Instant
  history : IdentityHistory Instant Source
  sourceValid : Source → Instant → Bool

def DatedActorObservation.condition (observation : DatedActorObservation Instant Event Source)
    (scope : ActorIdentityScope) (category : ObjectId) : ScopeCondition (List IdentityRequirement) :=
  scope.verifiedConditionAt observation.history observation.sourceValid observation.instant observation.actor category

end CnLaw.Semantics.Shared.LegalIdentityRelations
