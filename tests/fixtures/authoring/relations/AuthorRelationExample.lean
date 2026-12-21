import CnLaw.Syntax.Article
import CnLaw.Syntax.EditionRegistry
import CnLaw.Kernel.Organization
import CnLaw.Kernel.LegalModel.TemporalQuery

/-! Executable example for the author guide. The rule and sources are synthetic. -/
namespace CnLaw.AuthorRelationExample

open CnLaw.Organization CnLaw.LegalModel CnLaw.Objects CnLaw.TemporalValidity

edition_family for registered "fixture-author-relation" titled "作者建模示例" where
  enacted ("2020-01-01", 20200101)

formalized_article exampleArticle retained_from .enacted2020 where
  | S acceptApplication source 1 "1"
    | VERB
      | S
        | NOUN "凭证"
        | ADJ "齐备"
        | CCONJ "且"
        | ADP "在"
        | NOUN "有效期"
        | NOUN "内"
      | PUNCT "，"
      | S
        | NOUN "机关" =>
            model_word root_field office : ObjectId := ⟨"example.office"⟩ =>
              { explanation := "", value := .term office }
        | VERB "受理" =>
            model_word root_field process : ObjectId := ⟨"example.process"⟩ =>
              { explanation := "", value := .term process }
        | NOUN "申请" =>
            model_word root_field application : ObjectId := ⟨"example.application"⟩ =>
              { explanation := "", value := .term application }
        , { description := "绑定受理的主体、行为和对象，不认定实际已发生。"
            formalization := fun node =>
              model_phrase scope : (Instant : Type) → EditionClock Instant →
                TemporalRelation Instant ObjectId ObjectId ObjectId :=
                (fun _ clock => ⟨office, process, application,
                  ⟨fun instant => exampleArticle.retainedWindow.statusAtInstant
                    clock instant == .inForce⟩, .interpreted acceptApplication.reading, true⟩) => node }
      , { description := "把齐备和在有效期内都作为受理条件。"
          formalization := fun node =>
            model_phrase root_field conditions : FactStatus → FactStatus → FactStatus :=
              FactStatus.and => node }
    | PUNCT "。"

#guard acceptApplication.model.quotation == "凭证齐备且在有效期内，机关受理申请。"
#guard acceptApplication.model.expected.conditions .established .established == .established
#guard acceptApplication.model.expected.conditions .negated .established == .negated
#guard acceptApplication.model.expected.conditions .established .negated == .negated
#guard acceptApplication.model.expected.conditions .established .undetermined == .undetermined
#guard acceptApplication.model.expected.conditions .undetermined .established == .undetermined

-- Bind the three coordinates in one query. The clock is provided by the caller.
private def query (who action what : ObjectId) (inside : Bool) : Option Bool :=
  let scope := acceptApplication.scope Bool ⟨fun t => if t then 20200101 else 20191231⟩
  TemporalRelation.uniqueTruthAt [scope] (fun _ _ => true) who action what inside

#guard query acceptApplication.office acceptApplication.process acceptApplication.application true == some true
#guard query ⟨"other.office"⟩ acceptApplication.process acceptApplication.application true == none
#guard query acceptApplication.office ⟨"other.action"⟩ acceptApplication.application true == none
#guard query acceptApplication.office acceptApplication.process ⟨"other.object"⟩ true == none
#guard query acceptApplication.office acceptApplication.process acceptApplication.application false == none

/-- Check the actual query, not just the condition function or the annotation.
None means the coordinates or legal window do not match this rule. -/
private def acceptance (who : ObjectId) (inside : Bool)
    (ready valid : FactStatus) : Option FactStatus := do
  let applies ← query who ⟨"example.process"⟩ ⟨"example.application"⟩ inside
  if applies then some (acceptApplication.model.expected.conditions ready valid) else none

-- The expected results are written from the sentence, not from the model.
#guard acceptance ⟨"example.office"⟩ true .established .established == some .established
#guard acceptance ⟨"example.office"⟩ true .negated .established == some .negated
#guard acceptance ⟨"example.office"⟩ true .established .negated == some .negated
#guard acceptance ⟨"example.office"⟩ true .undetermined .established == some .undetermined
#guard acceptance ⟨"example.office"⟩ true .established .undetermined == some .undetermined
#guard acceptance ⟨"other.office"⟩ true .established .established == none
#guard acceptance ⟨"example.office"⟩ false .established .established == none

end CnLaw.AuthorRelationExample


namespace CnLaw.AuthorRelationExample.Lifecycle
open CnLaw.Objects CnLaw.Objects.RelationClaims CnLaw.LegalModel

private def legalSystem : ObjectId := ⟨"fixture.system.legal"⟩
private def registrySystem : ObjectId := ⟨"fixture.system.registry"⟩
private def subject : ObjectId := ⟨"fixture.object"⟩
private def corporation : ObjectId := ⟨"fixture.category.corporation"⟩
private def company : ObjectId := ⟨"fixture.category.company"⟩
private def organization : ObjectId := ⟨"fixture.category.organization"⟩

private def facts : List (DatedClaim Nat String) :=
  [existenceRecord ⟨"fixture.exists"⟩ subject ⟨fun t => 2 ≤ t && t < 5⟩
      (.recorded "synthetic constitutive act") true,
   existenceRecord ⟨"fixture.terminated"⟩ subject ⟨fun t => 5 ≤ t⟩
      (.recorded "synthetic terminating event") false,
   classificationRecord ⟨"fixture.classification"⟩ legalSystem subject corporation ⟨fun _ => true⟩
      (.recorded "synthetic classification evidence") true,
   subcategoryRecord ⟨"fixture.corporation-company"⟩ legalSystem corporation company ⟨fun _ => true⟩
      (.recorded "synthetic hierarchy source") true,
   subcategoryRecord ⟨"fixture.company-organization"⟩ legalSystem company organization ⟨fun t => t < 4⟩
      (.recorded "synthetic hierarchy source") true]

private def classify (category : ObjectId) (instant : Nat) :=
  classificationAt facts (fun _ _ => false) legalSystem subject category instant

#guard classify organization 1 == none
#guard classify organization 2 == some true
#guard classify company 4 == some true
#guard classify organization 4 == none
#guard classify company 5 == some false

-- An applicable hierarchy with no evidence of the object's life or its own
-- category cannot create those facts.
#guard (classificationAt (facts.drop 2) (fun _ _ => false) legalSystem subject organization 2) == none
#guard (classificationAt (facts.take 1 ++ facts.drop 3) (fun _ _ => false) legalSystem subject organization 2) == none

-- A positive inference and an explicit negative remain a conflict.
#guard (classificationAt
  (classificationRecord ⟨"fixture.denial"⟩ legalSystem subject organization ⟨fun _ => true⟩
    (.recorded "synthetic contrary evidence") false :: facts)
  (fun _ _ => false) legalSystem subject organization 2) == none

-- One object and identical category keys at the same instant. Registry
-- evidence neither negates a legal inference nor borrows its missing edge.
private def mixedFacts : List (DatedClaim Nat String) :=
  facts ++
    [classificationRecord ⟨"fixture.registry.company"⟩ registrySystem subject corporation
       ⟨fun _ => true⟩ (.recorded "synthetic registry classification") true,
     classificationRecord ⟨"fixture.registry.denial"⟩ registrySystem subject organization
       ⟨fun _ => true⟩ (.recorded "synthetic registry denial") false,
     subcategoryRecord ⟨"fixture.registry.edge"⟩ registrySystem company organization
       ⟨fun _ => true⟩ (.recorded "synthetic registry hierarchy") true]

#guard classificationAt mixedFacts (fun _ _ => false) legalSystem subject organization 2 == some true
#guard classificationAt mixedFacts (fun _ _ => false) registrySystem subject organization 2 == some false
#guard classificationAt mixedFacts (fun _ _ => false) registrySystem subject company 2 == none
#guard classificationAt mixedFacts (fun _ _ => false) legalSystem subject organization 4 == none

private def resolve (ref : ObjectRef) (instant : Nat) : Option Bool :=
  ref.matchesAt subject mixedFacts (fun _ _ => false) instant

#guard resolve (.object subject) 2 == some true
#guard resolve (.object subject) 1 == none
#guard resolve (.object subject) 5 == some false
#guard resolve (.object corporation) 2 == some false
#guard resolve (.category legalSystem organization) 2 == some true
#guard resolve (.category registrySystem organization) 2 == some false
#guard resolve (.category registrySystem company) 2 == none
#guard resolve (.category legalSystem organization) 4 == none
#guard resolve .unidentified 2 == none

end CnLaw.AuthorRelationExample.Lifecycle
