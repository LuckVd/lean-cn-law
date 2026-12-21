import CnLaw.Kernel.Organization
import CnLaw.Kernel.Objects
import CnLaw.Kernel.LegalModel.TemporalQuery
import Lean

namespace CnLaw.Organization
open CnLaw.LegalModel
open CnLaw.Objects (ObjectId)

/-- 组织的稳定身份；各法源通过时间化记录描述它，不另建身份。 -/
structure TemporalOrganization where
  id : ObjectId
  deriving DecidableEq

/-- Compatibility accessor for callers using the neutral object identity. -/
@[deprecated TemporalOrganization.id (since := "2026-12-21")]
abbrev TemporalOrganization.objectId (organization : TemporalOrganization) : ObjectId :=
  organization.id

/-- AI: Register the exact discovery spelling once, at the shared identity.
It is not evidence about the legal history of the organization's name. -/
syntax (name := indexed_organization_name) "indexed_organization_name " str : attr

open Lean in
initialize indexedOrganizationName : ParametricAttribute String ←
  registerParametricAttribute {
    name := `indexed_organization_name
    descr := "Register a shared organization's exact discovery name"
    getParam := fun decl stx => do
      let info ← getConstInfo decl
      unless info.type.isConstOf ``TemporalOrganization do
        throwError "expected a shared TemporalOrganization definition: {decl}"
      match stx with
      | `(attr| indexed_organization_name $name:str) =>
        if name.getString.trimAscii.isEmpty then throwError "expected a nonempty organization name"
        else pure name.getString
      | _ => throwError "expected an organization name"
  }

/-- 取得特定法源及属性类型下的查询视图；时间粒度由该记录决定。 -/
def TemporalOrganization.withEvidence (organization : TemporalOrganization)
    (readings : List (CnLaw.Interpretation.Reading Source))
    (relations : List (TemporalFactRelation Instant ObjectId Key Value Source)) :
    TemporalObject Instant ObjectId Key Value Source :=
  ⟨organization.id, readings, relations⟩

/-- Stable category key, with source-bound meanings that can vary over time. -/
abbrev OrganizationCategory := TemporalConcept OrgType

/-- Positive or negative classification of the same organization at a time. -/
abbrev OrganizationCategoryRecord (Instant : Type) :=
  TemporalFactRelation Instant ObjectId OrgType Bool CnLaw.LawSource.SourceText

/-- A criterion is not a category label. Its source must explicitly use the selected meaning. -/
structure OrganizationCategoryCriterion (Instant : Type) (category : OrgType) (meaning : ConceptReading) where
  model : LegalModel (Instant → ObjectId → Prop)
  basis : model.reading.source = meaning.source ∨
    ∃ support ∈ model.reading.supporting, support.source = meaning.source

/-- The facts and criterion are evaluated at the actual instant; the legal calendar
    is used only to check the sources. This does not adjudicate which reading to adopt. -/
def TemporalOrganization.satisfiesCategoryAt (organization : TemporalOrganization)
    (category : OrganizationCategory)
    (choice : SelectedReading (OrganizationCategoryCriterion Instant category.id))
    (clock : CnLaw.TemporalValidity.EditionClock Instant)
    (validity : CnLaw.LawSource.Provision → Option CnLaw.TemporalValidity.ProvisionWindow)
    (instant : Instant) : Prop :=
  let day := clock.legalDay instant
  choice.reading ∈ category.meaningAt validity day ∧
    sourceInForce validity day choice.classification.model.reading.source = true ∧
    choice.classification.model.expected instant organization.id

/-- Directly recorded and interpretive classifications both require an active source.
     A missing record or unresolved contradictory values does not mean non-membership. -/
def TemporalOrganization.categoryStatusAt (organization : TemporalOrganization)
    (records : List (OrganizationCategoryRecord Instant))
    (sourceValid : CnLaw.LawSource.SourceText → Instant → Bool)
    (category : OrgType) (instant : Instant) : FactStatus :=
  let found := Facts.verifiedAt records sourceValid organization.id category instant
  match found.any (·.value), found.any (fun entry => !entry.value) with
  | true, false => .established
  | false, true => .negated
  | _, _ => .undetermined

/-- AI: Read a positive organization category attributed in a source-bound model.
Missing or out-of-force evidence remains undetermined. -/
def TemporalOrganization.recordedCategoryAt (organization : TemporalOrganization)
    (subject : ObjectId) (category : OrganizationCategory) (period : PropertyPeriod Instant)
    (sourceValid : CnLaw.LawSource.SourceText → Instant → Bool) (instant : Instant) : FactStatus :=
  organization.categoryStatusAt
    (category.readings.map fun reading => ⟨subject, category.id, true, period, .recorded reading.source⟩)
    sourceValid category.id instant

/-- AI: Read the attributed category using the caller's instant and the article's
registered source windows. Missing or conflicting evidence is never a negative judgment. -/
def TemporalOrganization.establishesClauseCategoryAt
    (assertion : Assertion) (subject : Assertion → TemporalOrganization)
    (field : ClauseField Assertion OrgType) (category : OrganizationCategory)
    (validity : Assertion → CnLaw.TemporalValidity.ProvisionWindow)
    (readings : List ConceptReading)
    (sourceWindow : CnLaw.LawSource.Provision → Option CnLaw.TemporalValidity.ProvisionWindow)
    (clock : CnLaw.TemporalValidity.EditionClock Instant) (organization : TemporalOrganization)
    (instant : Instant) : Prop :=
  let period := fun a =>
    (⟨fun t => (validity a).statusAtInstant clock t = .inForce⟩ : PropertyPeriod Instant)
  let current := sourceEvidenceAt sourceWindow clock
  let stated := subject assertion
  organization.id = stated.id ∧
    (Facts.recordedClausePropertyAt organization.id field instant
      (fun t => if stated.recordedCategoryAt stated.id category (period assertion) current t = .established
        then some assertion else none)
      (fun a => (subject a).id) period readings current).isSome = true

example (org : TemporalOrganization) (category : OrgType) (source : CnLaw.LawSource.SourceText) :
    let clock := fun (_ : CnLaw.LawSource.SourceText) (_ : Nat × Nat) => true
    let morning : OrganizationCategoryRecord (Nat × Nat) :=
      ⟨org.id, category, true, ⟨fun t => t.2 == 9⟩, .recorded source⟩
    let noon : OrganizationCategoryRecord (Nat × Nat) :=
      ⟨org.id, category, false, ⟨fun t => t.2 == 12⟩, .recorded source⟩
    org.categoryStatusAt [morning, noon] clock category (1, 9) = .established ∧
    org.categoryStatusAt [morning, noon] clock category (1, 12) = .negated ∧
    org.categoryStatusAt [morning, noon] clock category (1, 13) = .undetermined ∧
    org.categoryStatusAt [morning] (fun _ _ => false) category (1, 9) = .undetermined ∧
    org.categoryStatusAt [morning, {morning with value := false}] clock category (1, 9) = .undetermined :=
  by
    simp [TemporalOrganization.categoryStatusAt, Facts.verifiedAt,
      TemporalFactRelation.entriesAt, PropertyBasis.isApplicable]

example (org : TemporalOrganization) (category : OrganizationCategory)
    (choice : SelectedReading (OrganizationCategoryCriterion Instant category.id))
    (clock : CnLaw.TemporalValidity.EditionClock Instant)
    (instant : Instant) :
    ¬ org.satisfiesCategoryAt category choice clock (fun _ => none) instant := by
  simp [TemporalOrganization.satisfiesCategoryAt, sourceInForce]

example (org : TemporalOrganization) (category : OrganizationCategory)
    (choice : SelectedReading (OrganizationCategoryCriterion Instant category.id))
    (clock : CnLaw.TemporalValidity.EditionClock Instant)
    (validity : CnLaw.LawSource.Provision → Option CnLaw.TemporalValidity.ProvisionWindow)
    (instant : Instant)
    (inactive : sourceInForce validity (clock.legalDay instant) choice.classification.model.reading.source = false) :
    ¬ org.satisfiesCategoryAt category choice clock validity instant := by
  simp [TemporalOrganization.satisfiesCategoryAt, inactive]

end CnLaw.Organization
