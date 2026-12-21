import CnLaw.Kernel.ActorIdentityEvidence

namespace CnLaw.Semantics.Shared.LegalIdentityRelations

open CnLaw.LegalModel CnLaw.Organization CnLaw.Objects

inductive PersonStatusKind where
  | worker | peasant
  deriving DecidableEq

abbrev TemporalPersonStatus := TemporalConcept PersonStatusKind

/-- 身份证据关联人与身份类别，不单独证明其与群体的参与关系。 -/
@[deprecated "Use TemporalRelation for the selected identity evidence." (since := "2026-12-21")]
abbrev PersonStatusRecord (Instant : Type) :=
  TemporalRelation Instant ObjectId Unit PersonStatusKind

@[deprecated "Use identityFactStatus on the selected TemporalRelation." (since := "2026-12-21")]
def TemporalPersonStatus.statusAt (status : TemporalPersonStatus)
    (records : List (PersonStatusRecord Instant))
    (readingApplies : ConceptReading → Instant → Bool)
    (person : ObjectId) (instant : Instant) : FactStatus :=
  identityFactStatus (TemporalRelation.uniqueTruthAt records readingApplies person () status.id instant)

attribute [deprecated "Use an ObjectId in dated identity evidence." (since := "2026-12-21")] PersonStatusKind
attribute [deprecated "Use a TemporalRelation with the person and the identity property." (since := "2026-12-21")] TemporalPersonStatus

-- 合成回归数据，不断言任何现实身份或国籍。
example :
    let identityHistoryFixture : IdentityHistory CnLaw.TemporalValidity.Day Nat :=
      let older := PropertyPeriod.ofDays 20000101 (some 20010101)
      let newer := PropertyPeriod.ofDays 20010101 (some 20020101)
      { nationality := [
          ⟨⟨"person"⟩, (), ⟨"country"⟩, older, .recorded 1, true⟩,
          ⟨⟨"person"⟩, (), ⟨"country"⟩, newer, .recorded 2, false⟩]
        registration := [
          ⟨⟨"org"⟩, (), ⟨"country"⟩, older, .recorded 3, false⟩,
          ⟨⟨"org"⟩, (), ⟨"country"⟩, newer, .recorded 4, true⟩] }
    let nationalityAt := identityHistoryFixture.nationalityAt (fun _ _ => false) ⟨"person"⟩ ⟨"country"⟩
    let registrationAt := identityHistoryFixture.registrationAt (fun _ _ => false) ⟨"org"⟩
    let conflict := { identityHistoryFixture with nationality :=
      ⟨⟨"person"⟩, (), ⟨"country"⟩, PropertyPeriod.ofDays 20000101 none, .recorded 5, false⟩ ::
        identityHistoryFixture.nationality }
    nationalityAt 20000101 = .established ∧
    nationalityAt 20010101 = .negated ∧
    nationalityAt 20020101 = .undetermined ∧
    registrationAt ⟨"country"⟩ 20000101 = .negated ∧
    registrationAt ⟨"country"⟩ 20010101 = .established ∧
    registrationAt ⟨"country"⟩ 19991231 = .undetermined ∧
    registrationAt ⟨"other-jurisdiction"⟩ 20010101 = .undetermined ∧
    conflict.nationalityAt (fun _ _ => false) ⟨"person"⟩ ⟨"country"⟩ 20000101 = .undetermined :=
  by decide

end CnLaw.Semantics.Shared.LegalIdentityRelations
