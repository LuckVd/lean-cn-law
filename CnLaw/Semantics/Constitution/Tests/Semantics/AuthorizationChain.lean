-- @audit-tag authorization
import CnLaw.Kernel.Authorization
import CnLaw.Kernel.OfficeHolding.Temporal
import CnLaw.Kernel.Organization.ArchiveAt
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitutional.Legislation.Promulgation

/-! Synthetic exercises of the sourced model; not evidence of actual holding or decisions. -/
namespace CnLaw.AuthorizationChecks

open CnLaw CnLaw.Authorization CnLaw.Organization CnLaw.Objects CnLaw.LawSource
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitutional.Legislation.Promulgation CnLaw.Semantics.OrganizationAuthority

private def person : ObjectId := ⟨"fixture-holder"⟩

private def pass : ObjectId → Bool → Nat → FactStatus :=
  fun _ instant document =>
    if document != 7 then .negated else if instant then .established else .undetermined

private def applicable (_ : SourceText) (_ : Bool) : FactStatus := .established
private def credential (_ : Bool) (_ : ObjectId)
    (_ : CnLaw.OfficeHolding.OfficeId) : FactStatus := .established

/-- The order-specific power origin is kept apart from the office's competence.
The two legislature routes are conditions of the national signing rule, not
transfers of legislative power from NPC or NPCSC to the President. -/
private def promulgationAuthorityChain {Instant Instrument : Type}
    (issuer : ObjectId)
    (decisionFor : ObjectId → Instant → Instrument → FactStatus) :
    CnLaw.Authorization.Chain Instant String String
      (Unit ⊕ CnLaw.OfficeHolding.OfficeId) Instrument :=
  { origin := ⟨"CN", "人民",
        (GeneralPrinciple.popularSovereigntyHistory.ruleAt ⟨.amended2018, by decide⟩).reading.source⟩
    first := .inl ()
    startingSource := Presidency.presidentialActionsModelBinding.reading.source
    starts := fun instant instrument =>
      Presidency.exercise .president .promulgate issuer (fun organ _ => decisionFor organ instant instrument)
    steps := [{
      grantor := .inl ()
      grantee := .inr Presidency.presidentOffice.expected
      source := if issuer = npcOrgId then (show CnLaw.LegalModel (List (_ × ObjectId)) from plenaryStages).reading.source else (show CnLaw.LegalModel (List (_ × ObjectId)) from committeeStages).reading.source
      permits := fun _ _ => .established }] }

/-- Check authorization for the presidential order concerning the same
instrument used by the passage/decision evidence. Office evidence is a
separate relation at the supplied instant. This does not say that an
order was signed or that the law has been published. -/
private def signAuthorizedAt {Instant Instrument : Type}
    (sourceInForce : CnLaw.LawSource.SourceText → Instant → FactStatus)
    (decisionFor : ObjectId → Instant → Instrument → FactStatus)
    (holdingAt : Instant → ObjectId → CnLaw.OfficeHolding.OfficeId → FactStatus)
    (person : ObjectId) (issuer : ObjectId) (instant : Instant) (instrument : Instrument) :
    FactStatus :=
  (promulgationAuthorityChain issuer decisionFor).assess "CN" sourceInForce instant
    (.inr Presidency.presidentOffice.expected) instrument (holdingAt instant person Presidency.presidentOffice.expected)

/-- Use the precise office relation without converting the query to a civil day.
Day-precision archives can be imported separately with an explicit boundary map. -/
private def signAuthorizedForHoldingAt {Instant Instrument : Type} [Ord Instant]
    (rows : List (CnLaw.OfficeHolding.Temporal.Holding Instant))
    (sourceInForce : CnLaw.LawSource.SourceText → Instant → FactStatus)
    (decisionFor : ObjectId → Instant → Instrument → FactStatus)
    (person : ObjectId) (issuer : ObjectId) (instant : Instant) (instrument : Instrument) :
    FactStatus :=
  signAuthorizedAt sourceInForce decisionFor
    (fun atInstant actor office => CnLaw.OfficeHolding.Temporal.credentialAt rows actor office atInstant)
    person issuer instant instrument

example : signAuthorizedAt applicable pass credential person npcOrgId true 7 = .established := rfl
example : signAuthorizedAt applicable pass credential person npcscOrgId true 7 = .established := rfl
example : signAuthorizedAt applicable pass credential person npcOrgId true 9 = .negated := rfl
example : signAuthorizedAt applicable pass credential person npcOrgId false 7 = .undetermined := rfl
example : signAuthorizedAt applicable pass (fun _ _ _ => .undetermined) person npcOrgId true 7 =
    .undetermined := rfl
example : signAuthorizedAt applicable pass credential person ⟨"non-competent-fixture"⟩ true 7 =
    .negated := rfl

-- Two instants in one caller-defined legal day. No statute is being deemed
-- effective merely because the presidential order would be authorized.
private def office := CnLaw.Semantics.Constitution.Presidency.presidentOffice.expected

private def postHandoff : CnLaw.OfficeHolding.Temporal.Holding Nat :=
  ⟨person, office, 3, none, (show CnLaw.LegalModel (List (_ × ObjectId)) from plenaryStages).reading.source, .established⟩

private def prior : CnLaw.OfficeHolding.Temporal.Holding Nat :=
  ⟨⟨"fixture-prior"⟩, office, 1, some 3, (show CnLaw.LegalModel (List (_ × ObjectId)) from plenaryStages).reading.source, .established⟩

private def decisionAtIndex (_ : ObjectId) (_ : Nat) (instrument : Nat) : FactStatus :=
  FactStatus.ofBool (instrument == 7)

example : signAuthorizedForHoldingAt [prior, postHandoff] (fun _ _ => .established)
    decisionAtIndex person npcOrgId 2 7 = .negated := rfl
example : signAuthorizedForHoldingAt [prior, postHandoff] (fun _ _ => .established)
    decisionAtIndex person npcOrgId 3 7 = .established := rfl

private def genericChain (origin : String) : Chain Bool String String Nat Nat :=
  { origin := ⟨"order", origin, (show CnLaw.LegalModel (List (_ × ObjectId)) from plenaryStages).reading.source⟩
    first := 0
    startingSource := (show CnLaw.LegalModel (List (_ × ObjectId)) from plenaryStages).reading.source
    starts := fun _ _ => .established
    steps := [
      ⟨0, 1, (show CnLaw.LegalModel (List (_ × ObjectId)) from plenaryStages).reading.source, fun _ n => FactStatus.ofBool (n < 5)⟩,
      ⟨1, 2, (show CnLaw.LegalModel (List (_ × ObjectId)) from committeeStages).reading.source, fun instant _ =>
        if instant then .established else .undetermined⟩] }

example : (genericChain "population").assess "order" applicable true 2 3 .established =
    .established := rfl
example : (genericChain "different-root").assess "order" applicable true 2 6 .established =
    .negated := rfl
example : (genericChain "population").assess "other-order" applicable true 2 3 .established =
    .negated := rfl
example : (genericChain "population").assess "order" applicable false 2 3 .established =
    .undetermined := rfl

-- Across the same civil day, the archive identity is the same; case facts
-- retain their own instant and can give different authorization outcomes.
private def archiveClock : CnLaw.TemporalValidity.EditionClock (Nat × Nat) := ⟨Prod.fst⟩

example : ArchiveAt.organization archiveClock (10, 6) [] npcOrgId =
    ArchiveAt.organization archiveClock (10, 19) [] npcOrgId := rfl

private def grant : AuthorityGrant :=
  { grantId := "fixture", source := .statutorySubstantive, grantor := none, grantee := npcOrgId,
    allowedGranteeTypes := [], matters := ["fixture"], territory := .dynamicDivision ⟨"fixture"⟩,
    begins := 10, ending := none, basis := ⟨"fixture", "fixture", none, "fixture"⟩ }

private def exactFacts (instant : Nat × Nat) : AuthorityRequest :=
  ⟨npcOrgId, "fixture", 0, .established, FactStatus.ofBool (5 < instant.2), .negated, false⟩

example : ArchiveAt.authority archiveClock (10, 4) [] grant exactFacts =
    evaluateAuthority [] grant { exactFacts (10, 4) with day := 10 } := rfl

end CnLaw.AuthorizationChecks
