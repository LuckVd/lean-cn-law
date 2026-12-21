import CnLaw.Syntax.Projection
import CnLaw.Kernel.TemporalOrganization

/-! AI: Shared legal object names for the generic syntax review projection. -/
namespace CnLaw.Syntax

open CnLaw.Semantics.Shared

instance : CnLaw.Syntax.ReviewDomain CnLaw.Organization.TemporalOrganization :=
  ⟨"organization", "组织", "Organization", none⟩

instance {Subject Value : Type} :
    CnLaw.Syntax.ReviewDomain (CnLaw.Objects.PropertyAttribution Subject Value) :=
  ⟨"modification", "属性归属", "Property attribution", some .relation⟩

instance {Subject Left Right : Type} :
    CnLaw.Syntax.ReviewDomain (CnLaw.Objects.PropertyCoordination Subject Left Right) :=
  ⟨"coordination", "属性并列", "Property coordination", some .relation⟩

instance : CnLaw.Syntax.ReviewDomain CnLaw.Organization.OrganizationCategory :=
  ⟨"organizationType", "组织类别", "Organization category", some .propertyCategory⟩

instance {Subject First Second : Type} {Rest : List Type} :
    CnLaw.Syntax.ReviewDomain (CnLaw.Objects.PropertyCoordinationGroup Subject First Second Rest) :=
  ⟨"coordination", "属性并列", "Property coordination", some .relation⟩

/-- AI: One author-written account of a candidate, shared by review and discovery. -/
structure ActorScopeReading where
  scope : LegalIdentityRelations.ActorIdentityScope := {}
  title : String
  explanation : String

def ActorScopeReading.proposal (reading : ActorScopeReading) : String :=
  reading.title ++ "：" ++ reading.explanation

/-- AI: The same source check and case domain apply to both readings. Each
candidate supplies only its own identity condition and explanation. -/
def actorScopeWord {Instant Event : Type}
    (reading : CnLaw.LegalModel.ConceptReading)
    (basis : CnLaw.Interpretation.AuthorityBasis)
    (inForce : CnLaw.LawSource.SourceText →
      LegalIdentityRelations.DatedActorObservation Instant Event CnLaw.LawSource.SourceText → Prop)
    (domain :
      LegalIdentityRelations.DatedActorObservation Instant Event CnLaw.LawSource.SourceText → Prop)
    (text meaning : String) (category : CnLaw.Objects.ObjectId)
    (alternatives : CnLaw.Syntax.NodeCompetition.Alternatives
      (String × ActorScopeReading))
    (facets : List CnLaw.LegalModel.ReviewScopeFacet) :
    CnLaw.Syntax.ClauseTree CnLaw.LegalModel.ReviewTypeBinding :=
  let candidate (entry : String × ActorScopeReading) :=
    let scope := entry.2.scope
    let narrow := scope.registrationIn.isSome || scope.nationalityOf.isSome
    CnLaw.LegalModel.unverifiedScopeReading
      { reading with
        conclusion := entry.2.title
        scopeNote := entry.2.explanation
        scopeEffect := if narrow then some .restricted else reading.scopeEffect
        methods := if narrow then [.literal, .systematic] else reading.methods
        assumptions := ["竞合候选，未由有权解释确认；仅审查变化的这一维度。"] }
      entry.1 [.literal, .systematic] basis
      (fun facts => (facts.condition scope category).establishedP)
      domain
  CnLaw.Syntax.ClauseTree.retainedCandidates
    (CnLaw.Syntax.ClauseTree.word
      { text
        category := ""
        explanation := meaning
        value := .alternativePolymorphicTerm ``LegalIdentityRelations.ActorIdentityScope.conditionAtInstant
        scopeFacets := facets })
    inForce (candidate alternatives.first) (candidate alternatives.second)

end CnLaw.Syntax
