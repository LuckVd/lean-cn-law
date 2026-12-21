-- @audit-tag norm-projections
import CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionResources
import CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionCollective
import CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionEconomy
import CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionOrganization
import CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionEthnicRelations
import CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionRuleOfLaw
import CnLawNormVerify.Adapter
import CnLaw.Semantics.Constitution.GeneralPrinciples.StateOrgans
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«006-EconomicSystem»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«007-StateOwnershipEconomy»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«008-CollectiveEconomy»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«009-NaturalResources»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«010-Land»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«011-NonPublicEconomy»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«012-PublicProperty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«014-EconomicDevelopment»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«015-EconomicOrder»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«016-StateEnterprise»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«017-CollectiveEnterprise»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«018-ForeignInvestment»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«019-Education»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«020-ScienceAndTechnology»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«021-HealthAndSports»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«022-CultureAndHeritage»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«023-ProfessionalTalent»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«024-CivicEducation»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«025-PopulationPolicy»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«026-Environment»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«027-PublicService»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«028-PublicOrder»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«029-NationalDefense»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«031-SpecialAdministrativeRegions»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«032-ForeignPersons»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«033-CitizenshipAndRights»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«034-ElectoralRights»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«037-PersonalFreedom»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«035-PoliticalFreedoms»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«036-ReligiousFreedom»
import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers
import CnLawNational.N.Constitution.S001
import CnLawNational.S.Constitution.S001

/-! Test the Article 3 projections against the independent national snapshot,
not a second extraction from the author tree. -/
namespace CnLawNormVerify.ConstitutionProjectionTests

open CnLaw.Semantics.Constitution.Tests.Adapters

open CnLaw.LegalModel
open CnLaw.Semantics.Constitution.GeneralPrinciple CnLaw.Semantics.Constitution.StateInstitutions
open CnLaw.Semantics.OrganizationAuthority

private def source : Snapshot :=
  { law := "cn_01_001", edition := "2018-03-11", items := CnLawNational.N.Constitution.S001.items }

private def passes {α : Type} [DecidableEq α] (model : CnLaw.LegalModel (List α))
    (projection : EnumerationProjection model) : Bool :=
  let results := enumerationProjectionRegressions model projection source
  !results.isEmpty && results.all id

#guard snapshotMatchesSource source CnLawNational.S.Constitution.S001.statute "2018-03-11"

open ConstitutionOrganization in
#guard passes _ (classes.compare classes.mapping)
open ConstitutionOrganization in
#guard passes _ (duties.compare duties.mapping)

-- The three Article 3 relations are not interchangeable even on this one source.
open ConstitutionOrganization in
#guard
  let projection := duties.compare duties.mapping
  !passes ⟨accountability.reading, duties.select accountability.expected⟩ { projection with
    decode := fun text => (projection.decode text).map
      (List.map (fun _ => stateOrganAccountability.accountability)) }

-- Article 4: the seven exact independent records have the expected text-level
-- effects. The extracted "who" of the prohibition is its protected target,
-- not evidence identifying the person or authority committing the conduct.
open CnLaw.Semantics.Constitution.EthnicRelations in
private def article4Texts :=
  (article4.reviewProjection.sentences.filter
    (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)

private def article4National := source.items.filter fun row =>
  row.loc.sec.articleId == .ordinary 4 && row.read && row.loc.valid

private def article4Records := article4National.flatMap (·.rules)

#guard article4National.map (·.loc.path) == ["1", "2", "3", "4"]
#guard article4Records.map (·.quote) == article4Texts
#guard article4Records.map (·.kind) ==
  [.purpose, .duty, .prohibition, .duty, .power, .definition, .right]
#guard (article4Records.find? (·.kind == .prohibition)).any (·.who == "任何民族")
#guard (article4Records.find? (·.kind == .right)).any (·.who == "各民族")

-- Keep unsupported sentences visible, even with absent or ambiguous input.
section
open CnLawNormVerify.ArticleAlignment CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionEthnicRelations
open CnLaw.Semantics.Constitution.EthnicRelations

private def compiled4 : List CompiledArticle :=
  (normverify_compiled_articles).filter
    (·.ownerNamespace == `CnLaw.Semantics.Constitution.EthnicRelations)
private def modalities4 : List CompiledModality := normverify_modalities
private def verdicts4 (base : Snapshot) (articles : List CompiledArticle) :=
  (compareArticle base articles modalities4).map Prod.snd

-- The protected group is the target of discrimination and oppression.
-- The place of settlement is a territorial topic. Neither names an actor.
#guard
  let ban := ethnicConductBansHistory.ruleAt ⟨.amended2018, by decide⟩
  match align source [article4.reviewProjection] ban.reading.source with
  | .aligned [r] =>
    r == ({ kind := .prohibition, who := "任何民族",
            what := ban.quotation.dropEnd 1 |>.toString, quote := ban.quotation } : CnLaw.Norm) &&
    ban.expected.targetScope == .universal &&
    ethnicConductBans.targets.map (·.subject) == [ban.expected.protectedCommunity, ban.expected.protectedCommunity]
  | _ => false

#guard
  let territory := regionalAutonomyHistory.ruleAt ⟨.amended2018, by decide⟩
  match align source [article4.reviewProjection] territory.reading.source with
  | .aligned [r] =>
    let m := territory.expected
    r == ({ kind := .power, who := "各少数民族聚居的地方",
            what := "实行区域自治，设立自治机关，行使自治权", quote := territory.quotation } : CnLaw.Norm) &&
    m.settlement.participants false == m.place &&
    m.exerciseByRole.any fun role =>
      role.participants true == .inl m.organRole && role.participants false == .inr m.autonomyPower
  | _ => false

private def firstFive : List Result := [.agrees, .agrees, .unavailable, .agrees, .unavailable]
private def expected4 := firstFive ++ [.agrees, .agrees]

#guard verdicts4 source compiled4 == firstFive ++ [.agrees, .agrees]
#guard (compareArticle source compiled4 []).all (·.2 == .unavailable)
#guard (compareArticle source compiled4 (modalities4 ++ modalities4)).all (·.2 == .unavailable)
-- Even a matching count and kind cannot substitute one branch for the other.
private def repeatedBranch (name : Lean.Name) (count : Nat) :=
  let others := modalities4.filter (·.sentence != name.getPrefix)
  let branch := modalities4.filter (·.declaration == name)
  (compareArticle source compiled4 (others ++ (List.replicate count branch).flatten)).map Prod.snd

#guard [``culturalFreedoms.languageModality, ``culturalFreedoms.customsModality].all fun name =>
  [1, 2, 3].all fun n => repeatedBranch name n ==
    firstFive ++ [.agrees, .unavailable]
#guard (compareArticle source compiled4 modalities4.reverse).map Prod.snd ==
  firstFive ++ [.agrees, .agrees]

#guard verdicts4 source [] == List.replicate 7 .unavailable
#guard verdicts4 source (compiled4 ++ compiled4) == List.replicate 7 .unavailable
#guard verdicts4 { source with edition := "2004-03-14" } compiled4 == List.replicate 7 .unavailable
#guard article4.reviewProjection.sentences.filter (·.source.provision.edition != source.edition)
  |>.all fun row => align source [article4.reviewProjection] row.source == .positionUnavailable .unavailableEdition

private def changeRecord4 (quote : String) (alter : CnLaw.Norm → List CnLaw.Norm) : Snapshot :=
  { source with items := source.items.map fun item =>
      if item.loc.sec.articleId == .ordinary 4 then
        { item with rules := item.rules.flatMap fun rule => if rule.quote == quote then alter rule else [rule] }
      else item }

#guard verdicts4 (changeRecord4 areas.quotation (fun r => [r, r])) compiled4 ==
  firstFive ++ [.unavailable, .agrees]
#guard verdicts4 (changeRecord4 freedoms.quotation (fun _ => [])) compiled4 ==
  firstFive ++ [.agrees, .unavailable]
#guard verdicts4 (changeRecord4 freedoms.quotation (fun r => [{ r with kind := .duty }])) compiled4 ==
  firstFive ++ [.agrees, .differs]
#guard verdicts4 (changeRecord4 areas.quotation (fun r => [{ r with who := "自治机关" }])) compiled4 ==
  firstFive ++ [.differs, .agrees]

#guard verdicts4 (changeRecord4 equality.quotation (fun r => [{ r with kind := .permission }])) compiled4 ==
  expected4.set 0 .differs
#guard verdicts4 (changeRecord4 protection.quotation (fun r => [{ r with who := "各少数民族" }])) compiled4 ==
  expected4.set 1 .differs
#guard verdicts4 (changeRecord4 assistance.quotation (fun r =>
  [{ r with what := r.what.replace "少数民族地区" "民族自治地方" }])) compiled4 == expected4.set 3 .differs
#guard verdicts4 (changeRecord4 assistance.quotation (fun r =>
  [{ r with cond := ["特点和需要"] }])) compiled4 == expected4.set 3 .differs
#guard verdicts4 (changeRecord4 protection.quotation (fun _ => [])) compiled4 ==
  expected4.set 1 .unavailable
#guard [(``ethnicEquality.principle, 0), (``protectionAndRelations.responsibility, 1),
    (``minorityDevelopment.responsibility, 3)].all fun (key, i) =>
  let without := modalities4.filter (·.declaration != key)
  (compareArticle source compiled4 without).map Prod.snd == expected4.set i .unavailable

-- Selection uses the reader's own bounded list. A neighboring edition
-- cannot supply the changed 2018 clause, even with the same state actor.
#guard (protectionAndRelations.modelInEdition ⟨.amended2004, by decide⟩).quotation !=
  protection.quotation

end

-- Article 5: compare the actual archived paragraph locations and source text.
-- Extraction calls the accountability clause a penalty; the reviewed model
-- emits only the duty to pursue responsibility, with no sanction supplied.
open CnLaw.Semantics.Constitution.RuleOfLaw in
private def article5Texts :=
  (article5.reviewProjection.sentences.filter (·.source.provision.edition == "2018-03-11")).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article5National := source.items.filter fun row =>
  row.loc.sec.articleId == .ordinary 5 && row.read && row.loc.valid

private def article5Records := article5National.flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article5National.map (·.loc.path) == ["1", "2", "3", "4", "5"]
#guard article5Records.map (fun (p, rule) => (p, rule.quote)) == article5Texts
#guard article5Records.map (·.2.kind) ==
  [.purpose, .duty, .prohibition, .duty, .penalty, .prohibition]

#guard match CnLaw.Semantics.Constitution.RuleOfLaw.accountability.model.expected.rule.conclusion
    (.established, .negated, .established) with
  | .ok .duty => true
  | _ => false

section
open CnLawNormVerify.ArticleAlignment CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionRuleOfLaw
open CnLaw.Semantics.Constitution.RuleOfLaw

private def compiled5 : List CompiledArticle :=
  (normverify_compiled_articles).filter (·.ownerNamespace == `CnLaw.Semantics.Constitution.RuleOfLaw)
private def modalities5 : List CompiledModality := normverify_modalities
private def answers5 (base : Snapshot) (articles := compiled5) (effects := modalities5) :=
  (compareArticle base articles effects).map Prod.snd
private def expected5 : List Result := [.agrees, .agrees, .agrees, .agrees, .differs, .agrees]
private def change5 (quote : String) (alter : CnLaw.Norm → List CnLaw.Norm) : Snapshot :=
  { source with items := source.items.map fun item =>
      if item.loc.sec.articleId == .ordinary 5 then
        { item with rules := item.rules.flatMap fun rule => if rule.quote == quote then alter rule else [rule] }
      else item }

#guard answers5 source == expected5
#guard (answers5 { source with edition := "2004-03-14" }) == List.replicate 6 .unavailable
#guard answers5 source [] == List.replicate 6 .unavailable
#guard answers5 source (compiled5 ++ compiled5) == List.replicate 6 .unavailable
#guard answers5 (change5 compliance.quotation (fun r => [{ r with who := "个人" }])) ==
  expected5.set 3 .differs
#guard answers5 (change5 privilege.quotation (fun r => [{ r with kind := .permission }])) ==
  expected5.set 5 .differs
#guard answers5 (change5 supremacy.quotation (fun r => [{ r with what := "不得同法律相抵触" }])) ==
  expected5.set 2 .differs
#guard answers5 (change5 governance.quotation (fun _ => [])) == expected5.set 0 .unavailable
#guard answers5 (change5 unity.quotation (fun r => [r,r])) == expected5.set 1 .unavailable
#guard answers5 source compiled5 (modalities5.filter (·.declaration != ``complianceDuty.modality)) ==
  expected5.set 3 .unavailable

-- Preserve both differences, including the quantifier in the actual subject.
#guard pursuit.expected.modality == .duty && (evidence pursuit.reading.source source).isEmpty
#guard answers5 (change5 pursuit.quotation (fun r => [{ r with kind := .duty }])) == expected5
#guard answers5 (change5 pursuit.quotation (fun r => [{ r with who := "一切违反宪法和法律的行为" }])) == expected5
#guard answers5 (change5 pursuit.quotation (fun r =>
  [{ r with kind := .duty, who := "一切违反宪法和法律的行为" }])) == expected5.set 4 .agrees

end

open CnLaw.Semantics.Constitution.EconomicSystem in
private def article6Texts :=
  (article6.reviewProjection.sentences.filter (·.source.provision.edition == "2018-03-11")).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article6National := source.items.filter fun row =>
  row.loc.sec.articleId == .ordinary 6 && row.read && row.loc.valid

private def article6Records := article6National.flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article6National.map (·.loc.path) == ["1", "2"]
#guard article6Records.map (fun (p, rule) => (p, rule.quote)) == article6Texts
#guard article6Records.map (·.2.kind) == [.definition, .purpose, .purpose]
#guard article6Records.map (·.2.cond) == [[], [], ["在社会主义初级阶段"]]

open CnLaw.Semantics.Constitution.StateOwnershipEconomy in
private def article7Texts :=
  (article7.reviewProjection.sentences.filter (·.source.provision.edition == "2018-03-11")).map
    (·.source.quotation)

private def article7National := source.items.filter fun row =>
  row.loc.sec.articleId == .ordinary 7 && row.read && row.loc.valid

#guard article7National.map (·.loc.path) == ["1"]
#guard (article7National.flatMap (·.rules)).map (·.quote) == article7Texts
#guard (article7National.flatMap (·.rules)).map (·.kind) == [.definition, .duty]
#guard (article7National.flatMap (·.rules)).map (·.who) == ["国有经济", "国家"]

open CnLaw.Semantics.Constitution.CollectiveEconomy in
private def article8Texts :=
  (article8.reviewProjection.sentences.filter (·.source.provision.edition == "2018-03-11")).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article8National := source.items.filter fun row =>
  row.loc.sec.articleId == .ordinary 8 && row.read && row.loc.valid

private def article8Records := article8National.flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article8Records.map (fun (p, rule) => (p, rule.quote)) == article8Texts
#guard article8Records.map (·.2.kind) == [.definition, .definition, .right, .definition, .duty]
#guard article8Records.map (·.2.cond) == [[], [], ["在法律规定的范围内"], [], []]

open CnLaw.Semantics.Constitution.NaturalResources in
private def article9Texts :=
  (article9.reviewProjection.sentences.filter (·.source.provision.edition == "2018-03-11")).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article9National := source.items.filter fun row =>
  row.loc.sec.articleId == .ordinary 9 && row.read && row.loc.valid

private def article9Records := article9National.flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article9Records.map (fun (p, rule) => (p, rule.quote)) == article9Texts
#guard article9Records.map (·.2.kind) == [.definition, .duty, .prohibition]
#guard article9Records.all (·.2.cond.isEmpty)
#guard (article9Records.find? (·.2.kind == .prohibition)).any
  (·.2.who == "任何组织或者个人")

open CnLaw.Semantics.Constitution.Land in
private def article10Texts :=
  (article10.reviewProjection.sentences.filter (·.source.provision.edition == "2018-03-11")).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article10Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 10 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article10Records.map (fun (p, rule) => (p, rule.quote)) == article10Texts
#guard article10Records.map (·.2.kind) ==
  [.definition, .definition, .power, .prohibition, .permission, .duty]
#guard article10Records.map (·.2.cond) ==
  [[], [], ["为了公共利益的需要", "依照法律规定"], [], ["依照法律的规定"], []]

open CnLaw.Semantics.Constitution.NonPublicEconomy in
private def article11Texts :=
  (article11.reviewProjection.sentences.filter (·.source.provision.edition == "2018-03-11")).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article11Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 11 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article11Records.map (fun (p, rule) => (p, rule.quote)) == article11Texts
#guard article11Records.map (·.2.kind) == [.definition, .duty, .duty]
#guard article11Records.map (·.2.cond) == [["在法律规定范围内"], [], []]

open CnLaw.Semantics.Constitution.PublicProperty in
private def article12Texts :=
  (article12.reviewProjection.sentences.filter (·.source.provision.edition == "2018-03-11")).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article12Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 12 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article12Records.map (fun (p, rule) => (p, rule.quote)) == article12Texts
#guard article12Records.map (·.2.kind) == [.purpose, .duty, .prohibition]
#guard article12Records.all (·.2.cond.isEmpty)
#guard (article12Records.find? (·.2.kind == .prohibition)).any (·.2.who == "任何组织或者个人")

open CnLaw.Semantics.Constitution.PrivateProperty in
private def article13Texts :=
  (article13.reviewProjection.sentences.filter (·.source.provision.edition == "2018-03-11")).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article13Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 13 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article13Records.map (fun (p, rule) => (p, rule.quote)) == article13Texts
#guard article13Records.map (·.2.kind) == [.right, .duty, .power]
-- The raw extraction retains the legal-basis words in the quoted duties/power,
-- but lists only public need as a separate condition. The model checks both.
#guard article13Records.map (·.2.cond) == [[], [], ["为了公共利益的需要"]]

open CnLaw.Semantics.Constitution.EconomicDevelopment in
private def article14Texts :=
  (article14.reviewProjection.sentences.filter (·.source.provision.edition == "2018-03-11")).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article14Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 14 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article14Records.map (fun (p, rule) => (p, rule.quote)) == article14Texts
#guard article14Records.map (·.2.kind) == [.purpose, .purpose, .purpose, .duty]
#guard article14Records.all (·.2.cond.isEmpty)

open CnLaw.Semantics.Constitution.EconomicOrder in
private def article15Texts :=
  (article15.reviewProjection.sentences.filter (·.source.provision.edition == "2018-03-11")).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article15Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 15 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article15Records.map (fun (p, rule) => (p, rule.quote)) == article15Texts
#guard article15Records.map (·.2.kind) == [.purpose, .duty, .prohibition]
#guard article15Records.all (·.2.cond.isEmpty)
#guard (article15Records.find? (·.2.kind == .prohibition)).any (·.2.who == "任何组织或者个人")

open CnLaw.Semantics.Constitution.StateEnterprise in
private def article16Texts :=
  (article16.reviewProjection.sentences.filter (·.source.provision.edition == "2018-03-11")).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article16Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 16 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article16Records.map (fun (p, rule) => (p, rule.quote)) == article16Texts
#guard article16Records.map (·.2.kind) == [.right, .duty]
#guard article16Records.map (·.2.cond) == [["在法律规定的范围内"], ["依照法律规定"]]
#guard article16Records.all (·.2.who == "国有企业")

open CnLaw.Semantics.Constitution.CollectiveEnterprise in
private def article17Texts :=
  (article17.reviewProjection.sentences.filter (·.source.provision.edition == "2018-03-11")).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article17Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 17 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article17Records.map (fun (p, rule) => (p, rule.quote)) == article17Texts
#guard article17Records.map (·.2.kind) == [.right, .duty]
#guard article17Records.map (·.2.cond) == [["在遵守有关法律的前提下"], []]
#guard article17Records.all (·.2.who == "集体经济组织")

open CnLaw.Semantics.Constitution.ForeignInvestment in
private def article18Texts :=
  (article18.reviewProjection.sentences.filter (·.source.provision.edition == "2018-03-11")).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article18Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 18 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article18Records.map (fun (p, rule) => (p, rule.quote)) == article18Texts
#guard article18Records.map (·.2.kind) == [.permission, .duty, .right]
#guard article18Records.map (·.2.cond) == [["依照中华人民共和国法律的规定"], [], []]
#guard (article18Records.find? (·.2.kind == .duty)).map (·.2.who) ==
  (article18Records.find? (·.2.kind == .right)).map (·.2.who)

open CnLaw.Semantics.Constitution.Education in
private def article19Texts :=
  (article19.reviewProjection.sentences.filter (·.source.provision.edition == "2018-03-11")).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article19Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 19 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article19Records.map (fun (p, rule) => (p, rule.quote)) == article19Texts
#guard article19Records.map (·.2.kind) == [.duty, .duty, .duty, .permission, .duty]
#guard article19Records.map (·.2.cond) == [[], [], [], ["依照法律规定"], []]
-- Extraction calls the encouragement a permission. The typed model preserves
-- the state's support and the legal-basis condition without granting a license.
#guard CnLaw.Semantics.Constitution.Education.encourageSocialEducation.model.expected.support.effect == .purpose

open CnLaw.Semantics.Constitution.ScienceAndTechnology in
private def article20Texts :=
  (article20.reviewProjection.sentences.filter (·.source.provision.edition == "2018-03-11")).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article20Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 20 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article20Records.map (fun (p, rule) => (p, rule.quote)) == article20Texts
#guard article20Records.map (·.2.kind) == [.duty]
#guard article20Records.all (fun r => r.2.cond.isEmpty && r.2.who == "国家")

open CnLaw.Semantics.Constitution.HealthAndSports in
private def article21Texts :=
  (article21.reviewProjection.sentences.filter (·.source.provision.edition == "2018-03-11")).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article21Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 21 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article21Records.map (fun (p, rule) => (p, rule.quote)) == article21Texts
#guard article21Records.map (·.2.kind) == [.duty, .duty]
#guard article21Records.all (fun r => r.2.cond.isEmpty && r.2.who == "国家")

open CnLaw.Semantics.Constitution.CultureAndHeritage in
private def article22Texts :=
  (article22.reviewProjection.sentences.filter (·.source.provision.edition == "2018-03-11")).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article22Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 22 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article22Records.map (fun (p, rule) => (p, rule.quote)) == article22Texts
#guard article22Records.map (·.2.kind) == [.duty, .duty]
#guard article22Records.all (fun r => r.2.cond.isEmpty && r.2.who == "国家")

open CnLaw.Semantics.Constitution.ProfessionalTalent in
private def article23Texts :=
  (article23.reviewProjection.sentences.filter (·.source.provision.edition == "2018-03-11")).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article23Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 23 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article23Records.map (fun (p, rule) => (p, rule.quote)) == article23Texts
#guard article23Records.map (·.2.kind) == [.duty]
#guard article23Records.all (fun r => r.2.cond.isEmpty && r.2.who == "国家")

open CnLaw.Semantics.Constitution.CivicEducation in
private def article24Texts :=
  (article24.reviewProjection.sentences.filter (·.source.provision.edition == "2018-03-11")).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article24Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 24 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article24Records.map (fun (p, rule) => (p, rule.quote)) == article24Texts
#guard article24Records.map (·.2.kind) == [.duty, .duty]
#guard article24Records.all (fun r => r.2.cond.isEmpty && r.2.who == "国家")

open CnLaw.Semantics.Constitution.PopulationPolicy in
private def article25Texts :=
  (article25.reviewProjection.sentences.filter (·.source.provision.edition == "2018-03-11")).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article25Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 25 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article25Records.map (fun (p, rule) => (p, rule.quote)) == article25Texts
#guard article25Records.map (·.2.kind) == [.purpose]
#guard article25Records.all (fun r => r.2.cond.isEmpty && r.2.who == "国家")

open CnLaw.Semantics.Constitution.Environment in
private def article26Texts :=
  (article26.reviewProjection.sentences.filter (·.source.provision.edition == "2018-03-11")).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article26Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 26 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article26Records.map (fun (p, rule) => (p, rule.quote)) == article26Texts
#guard article26Records.map (·.2.kind) == [.duty, .duty]
#guard article26Records.all (fun r => r.2.cond.isEmpty && r.2.who == "国家")

open CnLaw.Semantics.Constitution.PublicService in
private def article27Texts :=
  (article27.reviewProjection.sentences.filter (·.source.provision.edition == "2018-03-11")).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article27Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 27 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article27Records.map (fun (p, rule) => (p, rule.quote)) == article27Texts
#guard article27Records.all (·.2.kind == .duty)
#guard article27Records.map (·.2.cond) == [[], [], ["就职时"]]

open CnLaw.Semantics.Constitution.PublicOrder in
private def article28Texts :=
  (article28.reviewProjection.sentences.filter (·.source.provision.edition == "2018-03-11")).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article28Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 28 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article28Records.map (fun (p, rule) => (p, rule.quote)) == article28Texts
#guard article28Records.map (·.2.kind) == [.duty]
#guard article28Records.all (fun r => r.2.cond.isEmpty && r.2.who == "国家")

open CnLaw.Semantics.Constitution.NationalDefense in
private def article29Texts :=
  let rows := article29.reviewProjection.sentences.filter (·.source.provision.edition == "2018-03-11")
  ["1", "2"].map fun p =>
    (p, String.join ((rows.filter (·.source.provision.paragraph == p)).map (·.source.quotation)))

private def article29Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 29 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

-- The independent record quotes both first-paragraph sentences as one purpose.
#guard article29Records.map (fun (p, rule) => (p, rule.quote)) == article29Texts
#guard article29Records.map (·.2.kind) == [.purpose, .duty]
#guard article29Records.all (·.2.cond.isEmpty)

section Article30
open CnLaw.Objects

@[legal_auxiliary "第30条 Norm 与正式树的引句对照"]
private def article30Texts :=
  let rows := article30.reviewProjection.sentences.filter (·.source.provision.edition == "2018-03-11")
  ["1", "2", "3"].map fun p =>
    (p, String.join ((rows.filter (fun r =>
      r.source.provision.paragraph == p || r.source.provision.paragraph.startsWith (p ++ "."))).map
        (·.source.quotation)))

@[legal_auxiliary "查找第30条已读且定位有效的独立 Norm 记录"]
private def article30Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 30 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article30Records.map (fun (p, rule) => (p, rule.quote)) == article30Texts
#guard article30Records.map (·.2.kind) == [.definition, .definition, .definition]

-- This vocabulary belongs to the independent decoder. It must not read the
-- identifiers from the formal tree it checks.
@[legal_auxiliary "将第30条独立 Norm 词项解码为带体系的分类引用"]
private def divisionCategory (key : String) : ObjectRef :=
  .category ⟨"cn.classification.administrative-division"⟩
    (ObjectId.ofString ("cn.category.administrative-division." ++ key))

@[legal_auxiliary "解码第30条首款与次款列明的区划名称"]
private def decodeDivisionName (word : String) : Option ObjectRef :=
  let names := [("省", "province"), ("自治区", "autonomous-region"), ("直辖市", "municipality"),
    ("自治州", "autonomous-prefecture"), ("县", "county"), ("自治县", "autonomous-county"),
    ("市", "city"), ("乡", "township"), ("民族乡", "ethnic-township"), ("镇", "town"),
    ("区", "municipal-district")]
  (names.lookup word).map divisionCategory

@[legal_auxiliary "保留第30条首款的印刷项号、父类与子类"]
private def decodeNumberedDivisions (text : String) :
    Option (List (Nat × Option ObjectRef × ObjectRef)) := do
  let body ← text.dropPrefix? "行政区域划分如下："
  let numbered ← (body.toString.splitOn "；").mapM fun group => do
    let markers : List (String × Nat) := [("（一）", 1), ("（二）", 2), ("（三）", 3)]
    let (mark, number) ← markers.find? (fun mark => group.startsWith mark.1)
    let [parentsText, childrenText] := (group.drop mark.length).toString.splitOn "分为" | none
    let parents ← if parentsText == "全国" then some [none]
      else (parentsText.splitOn "、").mapM (fun word => (decodeDivisionName word).map some)
    let children ← (childrenText.splitOn "、").mapM decodeDivisionName
    return (number, parents.flatMap (fun parent => children.map (fun child => (number, parent, child))))
  guard (numbered.map Prod.fst == [1, 2, 3])
  return numbered.flatMap Prod.snd

@[legal_auxiliary "从第30条首款三个正式节点提取项号及上下级类别"]
private def numberedDivisions (system : ObjectId) : List (Nat × Option ObjectRef × ObjectRef) :=
  let category := ObjectRef.category system
  let (nationalNumber, _, _, national) := divisionOutline.nationalPartition
  let (provinceNumber, _, provinces, provinceChildren) := divisionOutline.provincialPartition
  let (countyNumber, _, counties, countyChildren) := divisionOutline.countyPartition
  let edges := fun number parents children =>
    parents.flatMap fun parent => children.map fun child =>
      (number, some (category parent), category child)
  national.map (fun child => (nationalNumber, none, category child)) ++
    edges provinceNumber provinces provinceChildren ++ edges countyNumber counties countyChildren

#guard Id.run do
  let [("1", first), _, _] := article30Records | return false
  let compare := fun (record : CnLaw.Norm) system =>
    compareEnumeratedRecord record .definition "中华人民共和国" [] []
      decodeNumberedDivisions (numberedDivisions system)
  let system := divisionOutline.system
  let edit := fun change => { first with what := change first.what }
  return compare first system == some true &&
    compare first ⟨"fixture.other-system"⟩ == some false &&
    compare (edit (fun text => ((text.replace "（一）" "（临）").replace "（二）" "（一）").replace "（临）" "（二）")) system == none &&
    compare (edit (fun text => text.replace "省、自治区分为" "县、自治区分为")) system == some false &&
    compare (edit (fun text => text.replace "自治州、县、自治县、市" "县、自治州、自治县、市")) system == some true &&
    compare (edit (fun text => text.replace "民族乡" "未知地区")) system == none &&
    compare { first with who := "国务院" } system == some false &&
    compare { first with scope := "未知范围" } system == none

@[legal_auxiliary "解码第30条次款的父类、较大市限定及子类"]
private def decodeMunicipalDivisions (text : String) :
    Option (List (ObjectRef × Option ObjectId × ObjectRef)) :=
  decodeCoveredClauses "。" (fun clause => do
    let [parentsText, childrenText] := clause.splitOn "分为" | none
    let parents ← match parentsText with
      | "直辖市和较大的市" => some [(divisionCategory "municipality", none),
          (divisionCategory "city", some ⟨"cn.constitution.art30.legallyLargerCity"⟩)]
      | "自治州" => some [(divisionCategory "autonomous-prefecture", none)]
      | _ => none
    let children ← (childrenText.splitOn "、").mapM decodeDivisionName
    return parents.flatMap fun (parent, qualification) =>
      children.map fun child => (parent, qualification, child)) text

#guard Id.run do
  let [_, ("2", second), _] := article30Records | return false
  let category := ObjectRef.category divisionOutline.system
  let cityEdges := cityDivision.parents.flatMap fun parent =>
    cityDivision.municipalRule.2.map fun child =>
      (category parent, if parent == cityDivision.cityKind then some cityDivision.qualifiedCity else none,
        category child)
  let prefectureEdges := prefectureDivision.prefectureRule.2.2.map fun child =>
    (category prefectureDivision.prefectureRule.2.1, none, category child)
  let compare := fun (r : CnLaw.Norm) =>
    compareEnumeratedRecord r .definition "直辖市和较大的市、自治州" [] []
      decodeMunicipalDivisions (cityEdges ++ prefectureEdges)
  return compare second == some true &&
    compare { second with what := second.what.replace "较大的市" "市" } == none &&
    compare { second with what := second.what.replace "分为区、县" "分为区、自治县" } == some false

#guard Id.run do
  let [_, _, ("3", third)] := article30Records | return false
  let category := ObjectRef.category divisionOutline.system
  let actual := autonomousAreas.units.filterMap fun child =>
    (autonomousAreas.classificationFor child).map fun relation =>
      (category child, category relation.subject)
  let independentParent := ObjectRef.category ⟨"cn.classification.administrative-division"⟩
    ⟨"cn.constitution.art30.ethnicAutonomousLocality"⟩
  let decode := fun text => do
    guard (text == "都是民族自治地方")
    return ["autonomous-region", "autonomous-prefecture", "autonomous-county"].map
      fun key => (divisionCategory key, independentParent)
  return compareEnumeratedRecord third .definition "自治区、自治州、自治县" [] [] decode actual == some true &&
    compareEnumeratedRecord { third with who := "自治区、自治州、民族乡" }
      .definition "自治区、自治州、自治县" [] [] decode actual == some false &&
    (autonomousAreas.classificationFor divisionOutline.kindEthnicTownship).isNone

end Article30

open CnLaw.Semantics.Constitution.GeneralPrinciple in
private def article31Text :=
  String.join ((article31.reviewProjection.sentences.filter
    (·.source.provision.edition == "2018-03-11")).map (·.source.quotation))

private def article31Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 31 && row.read && row.loc.valid).flatMap (·.rules)

#guard article31Records.map (·.quote) == [article31Text]
#guard article31Records.map (·.kind) == [.power]
#guard article31Records.map (·.cond) == [["必要时"]]
open CnLaw.Semantics.Constitution in
#guard passes specialRegionEstablishmentRule specialRegionEstablishmentProjection
open CnLaw.Semantics.Constitution in
#guard passes specialRegionProcedure specialRegionProcedureProjection

open CnLaw.Semantics.Constitution.ForeignPersons in
private def article32Texts :=
  (article32.reviewProjection.sentences.filter (·.source.provision.edition == "2018-03-11")).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article32Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 32 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

-- The first native record covers the compound sentence, and its second record
-- extracts the compliance subclause of that same sentence, not a new source.
#guard article32Records.map (·.2.kind) == [.right, .duty, .permission]
#guard article32Records.map (·.2.cond) == [[], [], ["因为政治原因要求避难"]]
#guard article32Records.length == 3
#guard article32Records[0]?.any (fun r => some (r.1, r.2.quote) == article32Texts[0]?)
#guard article32Records[1]?.any (fun r =>
  r.1 == "1" && (article32Texts[0]?.map (·.2.endsWith r.2.quote)).getD false)
#guard article32Records[2]?.any (fun r => some (r.1, r.2.quote) == article32Texts[1]?)

open CnLaw.Semantics.Constitution.CitizenshipAndRights in
private def article33Texts :=
  (article33.reviewProjection.sentences.filter (·.source.provision.edition == "2018-03-11")).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article33Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 33 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard (article33Records.map (fun (p, rule) => (p, rule.quote))).eraseDups == article33Texts
#guard article33Records.map (·.2.kind) == [.definition, .right, .duty, .right, .duty]
#guard article33Records.map (·.2.cond) == [["具有中华人民共和国国籍"], [], [], [], []]

open CnLaw.Semantics.Constitution.ElectoralRights in
private def article34Texts :=
  (article34.reviewProjection.sentences.filter (·.source.provision.edition == "2018-03-11")).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article34Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 34 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article34Records.map (fun (p, rule) => (p, rule.quote)) == article34Texts
#guard article34Records.map (·.2.kind) == [.right]
#guard article34Records.map (·.2.cond) ==
  [["年满十八周岁", "不分民族、种族、性别、职业、家庭出身、宗教信仰、教育程度、财产状况、居住期限"]]

-- Check the independent exception and its subject even when the quotation is
-- unchanged. This is a field alignment check, not evidence of individual loss.
open CnLaw.Semantics.Constitution.ElectoralRights in
private def electoralFieldsMatch (who what : String) (conditions exceptions : List String) : Bool :=
  match conditions, exceptions with
  | [age, disregard], [loss] =>
    let body := who ++ "，" ++ disregard ++ "，" ++ what ++ "；但是" ++ loss ++ "。"
    article34Texts == [("1", body)] &&
      article34.reviewProjection.sentences.all fun row =>
        let groups := row.tree.subtrees.map fun n => n.children.map (String.join ∘ CnLaw.Syntax.Tree.tokens)
        groups.contains ["中华人民共和国", age ++ "的", "公民"] &&
        groups.any fun
          | ["但是", subject, "除外"] => loss == subject ++ "除外"
          | _ => false
  | _, _ => false

#guard article34Records.any fun (_, rule) =>
  electoralFieldsMatch rule.who rule.what rule.cond rule.exc &&
  !electoralFieldsMatch rule.who rule.what rule.cond [] &&
  !electoralFieldsMatch rule.who rule.what rule.cond ["被剥夺政治权利的人除外"] &&
  !electoralFieldsMatch rule.who "都有选举权" rule.cond rule.exc

open CnLaw.Semantics.Constitution.PoliticalFreedoms in
private def article35Texts :=
  (article35.reviewProjection.sentences.filter (·.source.provision.edition == "2018-03-11")).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article35Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 35 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article35Records.map (fun (p, rule) => (p, rule.quote)) == article35Texts
#guard article35Records.map (·.2.kind) == [.right]
#guard article35Records.all (·.2.cond.isEmpty)

open CnLaw.Semantics.Constitution.ReligiousFreedom in
private def article36Texts :=
  (article36.reviewProjection.sentences.filter (·.source.provision.edition == "2018-03-11")).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article36Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 36 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

-- 独立快照按四个款抽取为五条：第一款权利、第二款一条合并禁令、第三款
-- 保护义务与滥用禁令、第四款独立地位。本模型在第二款内部再分强制与歧视，
-- 故这里比对逐句文本、主体与规范类型，不把模型内部规则条数当作 Norm 字段。
#guard (article36Records.map (fun (p, rule) => (p, rule.quote))).eraseDups == article36Texts
#guard article36Records.map (·.2.kind) == [.right, .prohibition, .duty, .prohibition, .prohibition]
#guard article36Records.map (·.2.who) ==
  ["中华人民共和国公民", "任何国家机关、社会团体和个人", "国家", "任何人", "宗教团体和宗教事务"]
#guard article36Records.all (·.2.cond.isEmpty)

open CnLaw.Semantics.Constitution.PersonalFreedom in
private def article37Texts :=
  (article37.reviewProjection.sentences.filter (·.source.provision.edition == "2018-03-11")).map
    (fun row => (row.source.provision.paragraph, row.source.quotation))

private def article37Norms := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 37 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article37Norms.map (fun (p, rule) => (p, rule.quote)) == article37Texts
#guard article37Norms.map (·.2.kind) == [.right, .prohibition, .prohibition]
#guard article37Norms.map (·.2.who) == ["中华人民共和国公民", "任何公民", "任何组织或个人"]
#guard article37Norms.map (·.2.cond) ==
  [[], ["非经人民检察院批准或者决定或者人民法院决定，并由公安机关执行"], []]

section
open CnLawNormVerify.ArticleAlignment CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionEconomy
open CnLaw.Semantics.Constitution.StateOwnershipEconomy
private def duty : CompiledModality := ⟨``protectEconomy.guarantee, .duty⟩
private def compareGuarantee (payloads : List CompiledModality) (snapshot : Snapshot := source) :=
  (compareArticle snapshot normverify_compiled_articles payloads).map (·.2)
#guard (results source).map (·.2) == [.unavailable, .agrees]
#guard compareGuarantee [] == [.unavailable, .unavailable]
#guard compareGuarantee [duty, duty] == [.unavailable, .unavailable]
#guard compareGuarantee [{ duty with declaration := ``protectEconomy.secure }] == [.unavailable, .unavailable]
#guard compareGuarantee [{ duty with effect := .power }] == [.unavailable, .unavailable]
#guard compareGuarantee [duty] { source with edition := "1988-04-12" } == [.unavailable, .unavailable]
#guard compareGuarantee [duty] { source with items := [] } == [.unavailable, .unavailable]
#guard compareGuarantee [duty] { source with items := source.items.map fun item =>
  { item with rules := item.rules.map fun rule => { rule with who := "其他" } } } == [.unavailable, .differs]
#guard (CheckedSentence.regressions guarantee source evidence).all id
end

section
open CnLawNormVerify.ArticleAlignment CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionCollective
open CnLaw.Semantics.Constitution.CollectiveEconomy
private def collectiveVerdicts (snapshot : Snapshot) :=
  (ConstitutionCollective.results snapshot).map (·.2)

#guard collectiveVerdicts source == [.unavailable, .agrees, .agrees, .agrees, .agrees]
#guard collectiveVerdicts { source with edition := "2004-03-14" } == List.replicate 5 .unavailable
#guard collectiveVerdicts { source with items := [] } == List.replicate 5 .unavailable

private def rightsVerdict (change : List CnLaw.Norm → List CnLaw.Norm) :=
  collectiveVerdicts { source with items := source.items.map fun item =>
    if item.loc.sec.articleId == rights.provision.article && item.loc.path == rights.provision.paragraph
    then { item with rules := change item.rules } else item }
private def editRight (change : CnLaw.Norm → CnLaw.Norm) :=
  rightsVerdict (List.map fun rule => if rule.quote == rights.quotation then change rule else rule)
private def missingRight : List Result := [.unavailable, .agrees, .unavailable, .agrees, .agrees]
private def differentRight : List Result := [.unavailable, .agrees, .differs, .agrees, .agrees]
#guard rightsVerdict (List.filter fun rule => rule.quote != rights.quotation) == missingRight
#guard rightsVerdict (List.flatMap fun rule =>
  if rule.quote == rights.quotation then [rule,rule] else [rule]) == missingRight
#guard editRight (fun rule => { rule with cond := [] }) == differentRight
#guard editRight (fun rule => { rule with who := "农村集体经济组织" }) == differentRight
#guard editRight (fun rule => { rule with kind := .power }) == differentRight

private def withoutRight := (normverify_modalities : List CompiledModality).filter
  (·.declaration != ``boundedRuralRights.modality)
private def withRight (added : List CompiledModality) :=
  (ConstitutionCollective.compareArticle source normverify_compiled_articles
    (added ++ withoutRight)).map (·.2)
#guard withRight [] == missingRight
#guard withRight (List.replicate 2 ⟨``boundedRuralRights.modality, .right⟩) == missingRight
#guard withRight [⟨``boundedRuralRights.modality, .duty⟩] == missingRight
#guard withRight [⟨``boundedRuralRights.holder, .right⟩] == missingRight
end

section
open CnLawNormVerify.ArticleAlignment CnLaw.Semantics.Constitution.NaturalResources
private def resourceResults (snapshot : Snapshot) :=
  (ConstitutionResources.results snapshot).map (·.2)
#guard resourceResults source == [.agrees, .agrees, .agrees]
#guard resourceResults { source with edition := "2004-03-14" } == List.replicate 3 .unavailable
#guard resourceResults { source with items := [] } == List.replicate 3 .unavailable
#guard resourceResults { source with items := source.items.map fun item =>
  { item with rules := item.rules.map fun rule => { rule with exc := [] } } } ==
    [.differs, .agrees, .agrees]
#guard resourceResults { source with items := source.items.map fun item =>
  { item with rules := item.rules.map fun rule =>
    if rule.quote == ConstitutionResources.ban.quotation then { rule with who := "个人" } else rule } } ==
    [.agrees, .agrees, .differs]

private def dutiesPayloads (replacement : List CompiledModality) :=
  let rest := (normverify_modalities : List CompiledModality).filter
    (·.sentence != (``protectResources.guarantee).getPrefix)
  (ConstitutionResources.compareArticle source normverify_compiled_articles (replacement ++ rest)).map (·.2)
private def firstDuty : CompiledModality := ⟨``protectResources.guarantee, .duty⟩
private def secondDuty : CompiledModality := ⟨``protectResources.protection, .duty⟩
#guard dutiesPayloads [secondDuty, firstDuty] == [.agrees, .agrees, .agrees]
#guard [[firstDuty], [secondDuty], [firstDuty, firstDuty], [secondDuty, secondDuty],
  [firstDuty, secondDuty, firstDuty], [firstDuty, { secondDuty with effect := .right }]].all fun payloads =>
    dutiesPayloads payloads == [.agrees, .unavailable, .agrees]
end

end CnLawNormVerify.ConstitutionProjectionTests
