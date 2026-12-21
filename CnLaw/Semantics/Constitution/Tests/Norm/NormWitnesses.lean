-- @audit-tag norm-witnesses
import CnLawNormVerify.Adapter
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.StandingCommitteeTerm
import CnLaw.Semantics.Constitution.StateInstitutions.SupervisionCommissions
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.LocalLegislation
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.DeputiesAndPowers
import CnLaw.Semantics.Constitution.StateInstitutions.StateCouncil.CouncilAdministration
import CnLaw.Semantics.Constitution.StateInstitutions.StateCouncil.CouncilFunctions
import CnLaw.Semantics.Constitution.StateInstitutions.Presidency
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeLists
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteePersonnel
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeWork
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Congress
import CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionLegislativePowers
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.ListedPowers
import CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionCongressPersonnel
import CnLawNational.N.Constitution.S001

/-! 宪法核验见证。下列缩写供单独编译使用，生成器逐项核对登记的模型和档案来源。 -/
private abbrev provincialLegislationScopeSource := (CnLaw.Semantics.Constitution.LocalOrgans.LocalLegislation.provincialLegislationScope.reading.source)
private abbrev cityLegislationScopeSource := (CnLaw.Semantics.Constitution.LocalOrgans.LocalLegislation.cityLegislationScope.reading.source)
private abbrev legislationCityCompetence := (CnLaw.LegalModel.supportingSource CnLaw.Semantics.Constitution.LocalOrgans.LocalLegislation.ordinaryLocalLawBridgeModelBinding ⟨.registered "cn_02_035", "2023-03-13", ⟨81,0⟩, "1"⟩)
private abbrev historicalPersonnelText := (include_str "../../../../../corpus/constitution-history/edition-2004.txt")
private abbrev currentPersonnelText := (include_str "../../../../../corpus/constitution-history/edition-2018.txt")
private abbrev congressVotingArchiveText := (include_str "../../../../../corpus/constitution-history/edition-2018.txt")

section
namespace CnLaw.Semantics.Constitution.LocalOrgans.DeputiesAndPowers
open CnLaw CnLaw.Organization
/-! ## 原文术语映射 -/
private def districtFromText : String → Option District
  | "省" => some .province
  | "直辖市" => some .municipality
  | "设区的市" => some .dividedCity
  | "县" => some .county
  | "不设区的市" => some .undividedCity
  | "市辖区" => some .municipalDistrict
  | "乡" => some .township
  | "民族乡" => some .ethnicTownship
  | "镇" => some .town
  | _ => none

/-! ## Norm–Semantics 对照接口 -/
private def compareElection (r : Norm) : Option Bool := do
  guard (r.kind == .procedure && r.cond.isEmpty && r.exc.isEmpty && r.scope.isEmpty &&
    r.when.isEmpty && r.amt.isEmpty && r.refs.isEmpty && r.who.endsWith "的人民代表大会代表")
  let method ← match r.what with
    | "由下一级的人民代表大会选举" => some Election.lowerCongress
    | "由选民直接选举" => some .direct
    | _ => none
  let tokens := (r.who.dropEnd "的人民代表大会代表".length).toString.splitOn "、"
  let binding ← if r.quote == indirectElectionScope.quotation then some (indirectElectionScope, Election.lowerCongress)
    else if r.quote == directElectionScope.quotation then some (directElectionScope, Election.direct) else none
  let agrees ← CnLawNormVerify.compareEnumeration tokens districtFromText binding.1.expected
  return method == binding.2 && agrees

private def compareElectionMatters (r : Norm) : Option Bool := do
  guard (r.kind == .other && r.who == "地方各级人民代表大会代表" && r.cond.isEmpty &&
    r.exc.isEmpty && r.scope.isEmpty && r.when.isEmpty && r.amt.isEmpty && r.refs.isEmpty)
  let matters ← match r.what with
    | "代表名额和代表产生办法由法律规定" => some [ElectionMatter.allocation,.method]
    | "代表名额由法律规定" => some [.allocation]
    | _ => none
  guard (r.quote == electionMattersScope.quotation)
  return decide (matters.Perm electionMattersScope.expected)

private def termTemplate : Norm :=
  {kind := .other, who := "地方各级人民代表大会", what := "每届任期五年",
    when := "每届任期五年", amt := "五年", quote := "地方各级人民代表大会每届任期五年。"}

/-- 届期对照：独立核定的数量和法定期间表述。 -/
def currentTermBindingReview (model : CnLaw.LegalModel Nat)
    (source : CnLawNormVerify.Snapshot) : List Bool :=
  let binding := model
  let input := CnLawNormVerify.lookup binding.provision source
  let compare (r : Norm) : Option Bool := do
    let comparison ← CnLawNormVerify.compareReviewedValue binding
      [⟨termTemplate,5⟩,
       ⟨{termTemplate with what := "每届任期三年", when := "每届任期三年", amt := "三年"},3⟩]
      (.found [r])
    return comparison && (directDistricts ++ indirectDistricts).all fun d =>
      termYears (CnLaw.Edition.select .amended2018) d == binding.expected
  let edit (f : Norm → Norm) : Option Bool := do
    let rs ← input.decode some
    let r ← rs[0]?
    compare (f r)
  [edit id == some true,
   CnLawNormVerify.compareReviewedValue binding [⟨termTemplate,5⟩] input == some true,
   CnLawNormVerify.compareReviewedValue binding [⟨termTemplate,5⟩]
     (CnLawNormVerify.lookup binding.provision {source with items := []}) == none,
   edit (fun r => {r with what := "每届任期三年", when := "每届任期三年", amt := "三年"}) == some false,
   edit (fun r => {r with amt := ""}) == none,
   CnLawNormVerify.compareReviewedValue binding [⟨termTemplate,5⟩]
     (CnLawNormVerify.lookup binding.provision {source with edition := "missing-edition"}) == none,
   binding.readingCompleteness == some true,
   ({binding with reading := {binding.reading with methods := []}}).readingCompleteness == some false,
   CnLawNormVerify.compareReviewedValue binding [⟨termTemplate,5⟩]
     (CnLawNormVerify.lookup {binding.provision with edition := "2004-03-14"} source) == none,
   decide (currentTermScope.expected.Perm [.province,.municipality,.dividedCity,.county,.undividedCity,.municipalDistrict,.township,.ethnicTownship,.town])]

/-- 第99条第二款的审查批准权限。以各层级、地域输入核验范围。 -/
private def compareBudgetScope (r : Norm) : Option Bool := do
  guard (r.quote == budgetScope.quotation && r.kind == .power && r.what == "审查和批准本行政区域内的国民经济和社会发展计划、预算以及它们的执行情况的报告" &&
    r.cond.isEmpty && r.exc.isEmpty && r.when.isEmpty && r.amt.isEmpty && r.refs.isEmpty)
  let levels ← match r.who with
    | "县级以上的地方各级人民代表大会" => some [Level.county,.aboveCounty]
    | "地方各级人民代表大会" => some [.belowCounty,.county,.aboveCounty]
    | "高于县级的地方各级人民代表大会" => some [.aboveCounty]
    | _ => none
  let regional ← match r.scope with
    | "本行政区域内" => some true
    | "" => some false
    | _ => none
  return decide (levels.Perm budgetScope.expected) && [Level.belowCounty,.county,.aboveCounty].all fun l => [true,false].all fun inside =>
    [Function.reviewDevelopmentPlan,.approveDevelopmentPlan,.reviewBudget,.approveBudget,.reviewExecutionReport,.approveExecutionReport].all fun f =>
      competence f (some l) none (.ofBool inside) .undetermined .undetermined .undetermined .undetermined ==
        .ofBool (levels.contains l && (!regional || inside))

/-- 第99条第一款和第三款的限定，按实际被修饰的权限核验。 -/
private def compareConditionalPower (r : Norm) : Option Bool := do
  guard (r.exc.isEmpty && r.when.isEmpty && r.amt.isEmpty && r.refs.isEmpty)
  let (functions, district, condition, fact) ←
    match r.kind,r.who,r.what with
    | .duty,"地方各级人民代表大会","保证宪法、法律、行政法规的遵守和执行" =>
      some ([Function.ensureCompliance],none,"在本行政区域内",true)
    | .power,"地方各级人民代表大会","通过和发布决议，审查和决定地方的经济建设、文化建设和公共事业建设的计划" =>
      some ([Function.passResolution,.publishResolution,.reviewLocalPlan,.decideLocalPlan],none,"依照法律规定的权限",false)
    | .permission,"民族乡的人民代表大会","采取适合民族特点的具体措施" =>
      some ([Function.ethnicMeasure],some District.ethnicTownship,"依照法律规定的权限",false)
    | _,_,_ => none
  guard (r.scope == (if fact then "本行政区域内" else "") && (r.cond == [condition] || r.cond.isEmpty))
  return [true,false].all fun b => functions.all fun f =>
    competence f (some .county) district (.ofBool b) (.ofBool b) .undetermined .undetermined .established ==
      .ofBool (r.cond.isEmpty || b)

/-- 本级与不适当两项事实须分别具备。 -/
private def compareCommitteeReview (r : Norm) : Option Bool := do
  guard (r.kind == .power && r.who == "县级以上的地方各级人民代表大会" &&
    r.cond.isEmpty && r.exc.isEmpty && r.when.isEmpty && r.amt.isEmpty && r.scope.isEmpty && r.refs.isEmpty)
  let same ← match r.what with
    | "改变或者撤销本级人民代表大会常务委员会不适当的决定" => some true
    | "改变或者撤销人民代表大会常务委员会不适当的决定" => some false
    | _ => none
  return [true,false].all fun sameLevel => [true,false].all fun bad =>
    [Function.alterCommitteeDecision,.revokeCommitteeDecision].all fun f =>
      competence f (some .county) none .undetermined .undetermined (.ofBool sameLevel) (.ofBool bad) .undetermined ==
        .ofBool ((!same || sameLevel) && bad)

/-! ## 真实抽取回归（参数化） -/
open NormSemanticsPilot (lookup)

def deputiesRegressions (constitution : CnLawNormVerify.Snapshot)
    (edition_1982 edition_2004 edition_2018 amendment_1993 amendment_2004 : String) : List Bool :=
  let rows (a : Nat) (p : String) :=
    (lookup ⟨.registered constitution.law,constitution.edition,⟨a,0⟩,p⟩ constitution).decode some
  let check (a : Nat) (p : String) (i : Nat) (f : Norm → Option Bool) (edit : Norm → Norm) : Option Bool := do
    let rs ← rows a p
    let r ← rs[i]?
    f (edit r)
  let anchored (text sep term : String) := Id.run do
    let mut expected := []
    for (a,p,h) in [(97,"1","第九十七条"),(97,"2",""),(98,"1","第九十八条"),(99,"1","第九十九条"),(99,"2",""),(99,"3","")] do
      let some rs := rows a p | return false
      expected := expected ++ [(if h.isEmpty then "" else h ++ sep) ++ (if a == 98 then term else String.join (rs.map Norm.quote))]
    return ((text.splitOn "\n").dropWhile (!·.startsWith "第九十七条")).take 6 == expected
  let original := "省、直辖市、设区的市的人民代表大会每届任期五年。县、不设区的市、市辖区、乡、民族乡、镇的人民代表大会每届任期三年。"
  let middle := "省、直辖市、县、市、市辖区的人民代表大会每届任期五年。乡、民族乡、镇的人民代表大会每届任期三年。"
  let current := "地方各级人民代表大会每届任期五年。"
  [(rows 97 "1").map List.length == some 2,
   check 97 "1" 0 compareElection id == some true,
   check 97 "1" 1 compareElection id == some true,
   check 97 "1" 0 compareElection (fun r => {r with who := "设区的市、省、直辖市的人民代表大会代表"}) == some true,
   check 97 "1" 0 compareElection (fun r => {r with who := r.who.replace "设区的市" "不设区的市"}) == some false,
   check 97 "1" 0 compareElection (fun r => {r with what := "由选民直接选举"}) == some false,
   check 97 "1" 1 compareElection (fun r => {r with who := r.who.replace "民族乡、" ""}) == some false,
   check 97 "1" 1 compareElection (fun r => {r with who := "待核层级的人民代表大会代表"}) == none,
   check 97 "2" 0 compareElectionMatters id == some true,
   check 97 "2" 0 compareElectionMatters (fun r => {r with what := "代表名额由法律规定"}) == some false,
   (rows 99 "1").map List.length == some 2 && (rows 99 "2").map List.length == some 2,
   check 99 "1" 0 compareConditionalPower id == some true,
   check 99 "1" 1 compareConditionalPower id == some true,
   check 99 "1" 1 compareConditionalPower (fun r => {r with cond := []}) == some false,
   check 99 "2" 0 compareBudgetScope id == some true,
   check 99 "2" 0 compareBudgetScope (fun r => {r with who := "地方各级人民代表大会"}) == some false,
   check 99 "2" 0 compareBudgetScope (fun r => {r with who := "高于县级的地方各级人民代表大会"}) == some false,
   check 99 "2" 0 compareBudgetScope (fun r => {r with scope := ""}) == some false,
   check 99 "2" 1 compareCommitteeReview id == some true,
   check 99 "2" 1 compareCommitteeReview (fun r => {r with what := r.what.replace "本级" ""}) == some false,
   check 99 "3" 0 compareConditionalPower id == some true,
   check 99 "3" 0 compareConditionalPower (fun r => {r with cond := []}) == some false,
   anchored edition_1982 "　" enactedTermBinding.quotation,
   anchored edition_2004 " " amended2004TermBinding.quotation,
   anchored edition_2018 "　" currentTermBinding.quotation,
   enactedTermBinding.quotation == original,
   amended1993TermBinding.quotation == middle,
   amended2004TermBinding.quotation == current,
   currentTermBinding.quotation == current,
   enactedTermBinding.provision.edition == "1982-12-04",
   amended1993TermBinding.provision.edition == "1993-03-29",
   amended2004TermBinding.provision.edition == "2004-03-14",
   currentTermBinding.provision.edition == "2018-03-11",
   -- 逐行政层级核对正文所列届期，不调用选举方式或模型的五年范围作为预期。
   [District.province,.municipality,.dividedCity].all (fun d => enactedTermBinding.expected d == 5 && amended1993TermBinding.expected d == 5),
   [District.county,.undividedCity,.municipalDistrict].all (fun d => enactedTermBinding.expected d == 3 && amended1993TermBinding.expected d == 5),
   [District.township,.ethnicTownship,.town].all (fun d => enactedTermBinding.expected d == 3 && amended1993TermBinding.expected d == 3),
   [District.province,.municipality,.dividedCity,.county,.undividedCity,.municipalDistrict,.township,.ethnicTownship,.town].all
     (fun d => amended2004TermBinding.expected d == 5 && termYears (CnLaw.Edition.select .amended2018) d == 5),
   decide (enactedTermScope.expected.Perm [.province,.municipality,.dividedCity]),
   decide (amended1993TermScope.expected.Perm [.province,.municipality,.dividedCity,.county,.undividedCity,.municipalDistrict]),
   decide (amended2004TermScope.expected.Perm [.province,.municipality,.dividedCity,.county,.undividedCity,.municipalDistrict,.township,.ethnicTownship,.town]),
   enactedTermScope.provision.edition == "1982-12-04",
   amended1993TermScope.provision.edition == "1993-03-29",
   amended2004TermScope.provision.edition == "2004-03-14",
   enactedTermScope.readingCompleteness == some true && amended1993TermScope.readingCompleteness == some true &&
     amended2004TermScope.readingCompleteness == some true,
   lookup enactedTermBinding.provision constitution == .unavailableEdition,
   lookup amended1993TermBinding.provision constitution == .unavailableEdition,
   lookup amended2004TermBinding.provision constitution == .unavailableEdition,
   amendment_1993.contains (original ++ "\"修改为：\"" ++ middle),
   amendment_2004.contains (middle ++ "\"修改为：\"" ++ current),
   lookup ⟨.registered constitution.law,"2004-03-14",⟨98,0⟩,"1"⟩ constitution == .unavailableEdition]

end CnLaw.Semantics.Constitution.LocalOrgans.DeputiesAndPowers
end

section
namespace CnLaw.Semantics.Constitution.LocalOrgans.LocalLegislation
open CnLaw CnLaw.Organization
open DeputiesAndPowers (Edition)
/-! ## 原文术语映射 -/
private def sourceFromText : String → Option HigherSource
  | "宪法" => some .constitution
  | "法律" => some .statute
  | "行政法规" => some .administrativeRegulation
  | "本省、自治区的地方性法规" => some .provincialRegulation
  | _ => none

/-! ## Norm–Semantics 对照接口 -/
private def compare (expected : Procedure) (r : Norm) : Option Bool := do
  guard (r.kind == .permission && r.exc.isEmpty && r.when.isEmpty && r.amt.isEmpty &&
    r.scope.isEmpty && r.refs.isEmpty)
  let (regions,bodies) ← match r.who with
    | "省、直辖市的人民代表大会和它们的常务委员会" => some ([Region.province,.municipality],[Body.congress,.standingCommittee])
    | "设区的市的人民代表大会和它们的常务委员会" => some ([Region.dividedCity],[Body.congress,.standingCommittee])
    | "设区的市的人民代表大会" => some ([Region.dividedCity],[Body.congress])
    | _ => none
  let procedure ← match r.what with
    | "制定地方性法规，报全国人民代表大会常务委员会备案" => some Procedure.fileWithNationalSC
    | "依照法律规定制定地方性法规，报本省、自治区人民代表大会常务委员会批准后施行" => some .provincialApprovalBeforeEffect
    | _ => none
  let sources ← match r.cond with
    | ["在不同宪法、法律、行政法规相抵触的前提下"] => ["宪法","法律","行政法规"].mapM sourceFromText
    | ["在不同宪法、法律、行政法规和本省、自治区的地方性法规相抵触的前提下"] =>
      ["宪法","法律","行政法规","本省、自治区的地方性法规"].mapM sourceFromText
    | ["在不同法律、宪法、行政法规和本省、自治区的地方性法规相抵触的前提下"] =>
      ["法律","宪法","行政法规","本省、自治区的地方性法规"].mapM sourceFromText
    | _ => none
  let binding := if expected == .fileWithNationalSC then provincialLegislationScope else cityLegislationScope
  guard (r.quote == binding.quotation)
  let expectedRegions := binding.expected
  return procedure == expected && decide (regions.Perm expectedRegions) && decide (bodies.Perm expressBodies) &&
    regions.all (fun a => decide (sources.Perm (superiorSources a)))

/-! ## 真实抽取回归（参数化） -/
open NormSemanticsPilot (lookup)

def localLegislationRegressions (constitution : CnLawNormVerify.Snapshot)
    (edition_1982 edition_2004 edition_2018 amendment_2018 : String) : List Bool :=
  let lookupRow (p : String) :=
    (lookup ⟨.registered constitution.law,constitution.edition,⟨100,0⟩,p⟩ constitution).decode some
  let trial (p : String) (expected : Procedure) (edit : Norm → Norm) : Option Bool := do
    let [r] ← lookupRow p | none
    let changed := edit r
    guard (changed.quote == r.quote)
    compare expected changed
  let firstQuote := (lookupRow "1").bind fun rs => (rs.head?).map Norm.quote
  let secondQuote := (lookupRow "2").bind fun rs => (rs.head?).map Norm.quote
  let lines (text : String) :=
    (text.splitOn "\n").dropWhile (!·.startsWith "第一百条")
  [trial "1" .fileWithNationalSC id == some true,
   trial "2" .provincialApprovalBeforeEffect id == some true,
   trial "2" .provincialApprovalBeforeEffect (fun r => {r with cond := ["在不同法律、宪法、行政法规和本省、自治区的地方性法规相抵触的前提下"]}) == some true,
   trial "2" .provincialApprovalBeforeEffect (fun r => {r with who := "设区的市的人民代表大会"}) == some false,
   trial "2" .provincialApprovalBeforeEffect (fun r => {r with cond := ["在不同宪法、法律、行政法规相抵触的前提下"]}) == some false,
   trial "2" .provincialApprovalBeforeEffect (fun r => {r with what := "制定地方性法规，报全国人民代表大会常务委员会备案"}) == some false,
   trial "2" .provincialApprovalBeforeEffect (fun r => {r with cond := []}) == none,
   (lookup cityLegislationScope.provision {constitution with items := []}).decode (fun rs => do
     let [r] := rs | none
     compare .provincialApprovalBeforeEffect r) == none,
   competence (CnLaw.Edition.select .amended2018) .dividedCity .congress (fun s => if s == .provincialRegulation then .negated else .established) .established == .negated,
   ((lines edition_1982).head?).map (fun s => (s.drop "第一百条　".length).toString) == firstQuote,
   ((lines edition_2004).head?).map (fun s => (s.drop "第一百条 ".length).toString) == firstQuote,
   ((lines edition_2018)[1]?) == secondQuote,
   secondQuote.any (fun q => amendment_2018.contains q),
   ((lines edition_2004)[1]?).any (·.startsWith "第一百零一条")]


/-- 真实两法证据，与已核定的布尔事实输入分离。仅核验命名的立法权限方面，不认定实际授权。 -/
def ordinaryLocalLawBridgeModelBindingReview
    (binding : CnLaw.LegalModel (Region → CnLaw.Semantics.Legislation.LocalLegislation.LocalFacts → Bool))
    (constitution legislation : CnLawNormVerify.Snapshot) : List Bool :=
  let find (source : CnLaw.LawSource.SourceText) (snapshot : CnLawNormVerify.Snapshot) : Option Norm := do
    let rs ← (lookup source.provision snapshot).decode some
    let [r] := rs.filter (fun r => r.quote == source.quotation) | none
    return r
  let combined (edit : Norm → Norm) (snapshot : CnLawNormVerify.Snapshot) : Option Bool := do
    let c ← find cityLegislationScopeSource constitution
    let p ← find provincialLegislationScopeSource constitution
    let l ← find legislationCityCompetence snapshot
    let l := edit l
    let first ← compare .fileWithNationalSC p
    let second ← compare .provincialApprovalBeforeEffect c
    guard (l.kind == .power && l.quote == legislationCityCompetence.quotation &&
      l.who == "设区的市的人民代表大会及其常务委员会" &&
      l.what == "对城乡建设与管理、生态文明建设、历史文化保护、基层治理等方面的事项制定地方性法规" &&
      l.cond == ["根据本市的具体情况和实际需要","在不同宪法、法律、行政法规和本省、自治区的地方性法规相抵触的前提下"] &&
      l.exc == ["法律对设区的市制定地方性法规的事项另有规定的，从其规定"])
    return first && second
  let facts : CnLaw.Semantics.Legislation.LocalLegislation.LocalFacts :=
    { actualLocalNeed := true, compatibleWithConstitutionLawAdmin := true,
      compatibleWithProvincialLegislation := true, cityMatter := true, specialStatute := none,
      startAuthorized := true, implementsNationalNormForLocalConditions := false,
      localAffairRequiringLegislation := true, art11Reserved := false,
      nationalLawOrAdminAlreadyMade := true }
  let supports (m : CnLaw.LegalModel (Region → CnLaw.Semantics.Legislation.LocalLegislation.LocalFacts → Bool)) :=
    m.supporting.length == 8 && m.supporting.all (fun source => (find source
      (if source.provision.law == .registered constitution.law then constitution else legislation)).isSome)
  [binding.readingCompleteness == some true,
   !supports {binding with reading := {binding.reading with supporting := []}},
   binding.supporting.length == 8,
   supports binding,
   combined id legislation == some true,
   combined (fun r => {r with exc := []}) legislation == none,
   combined (fun r => {r with cond := r.cond.take 1}) legislation == none,
   combined id {legislation with items := []} == none,
   combined id {legislation with edition := "wrong-edition"} == none,
   binding.expected .dividedCity facts,
   !(binding.expected .dividedCity {facts with startAuthorized := false}),
   !(binding.expected .dividedCity {facts with specialStatute := some false}),
   !(binding.expected .dividedCity {facts with art11Reserved := true}),
   !(binding.expected .dividedCity {facts with compatibleWithProvincialLegislation := false}),
   -- 已确定机关及全部兼容条件，并不能填补未知的依法权限。
   (combined id legislation == some true &&
    competence (CnLaw.Edition.select .amended2018) .dividedCity .congress (fun _ => .established) .undetermined == .undetermined),
   competence (CnLaw.Edition.select .amended2018) .dividedCity .congress (fun _ => .established) .negated == .negated,
   competence (CnLaw.Edition.select .amended2018) .dividedCity .congress (fun _ => .established) .established == .established]

end CnLaw.Semantics.Constitution.LocalOrgans.LocalLegislation
end

section
namespace CnLaw.Semantics.Constitution.CouncilAdministration
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
/-! ## 真实抽取回归（参数化） -/
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.CouncilAdministration
open NormSemanticsPilot (lookup)


def councilAdministrationNormRegressions (constitution : CnLawNormVerify.Snapshot)
    (edition_2018 edition_2004 edition_1982 amendment_2004 : String) : List Bool :=
  let lines89 (text : String) :=
    (((text.splitOn "\n").dropWhile (!·.startsWith "第八十九条")).drop 13).take 5
  let current := lines89 edition_2018
  let old := "（十六）决定省、自治区、直辖市的范围内部分地区的戒严"
  let modern := "（十六）依照法律规定决定省、自治区、直辖市的范围内部分地区进入紧急状态"
  let row (i : Nat) (edit : Norm → Norm) : Option Norm := do
    let quote ← current[i]?
    let rs ← (lookup ⟨.registered constitution.law,constitution.edition,⟨89,0⟩,"1"⟩ constitution).decode some
    let [base] := rs.filter (·.quote == quote) | none
    let r := edit base
    guard (r == {base with what := r.what, cond := r.cond} && r.kind == .power && r.who == "国务院")
    return r
  let oversight (localOrg : Bool) (edit : Norm → Norm) : Option Bool := do
    let r ← row (if localOrg then 1 else 0) edit
    guard r.cond.isEmpty
    let prefixText := if localOrg then "改变或者撤销地方各级国家行政机关的不适当的" else "改变或者撤销各部、各委员会发布的不适当的"
    guard (r.what.startsWith prefixText)
    let docs ← match (r.what.drop prefixText.length).toString with
      | "命令、指示和规章" => some [Instrument.order,.instruction,.rule]
      | "决定和命令" | "命令和决定" => some [.decision,.order]
      | _ => none
    let issuers := if localOrg then [Issuer.localAdministrativeOrgan] else [.ministry,.commission]
    return issuers.all fun issuer => [ReviewAction.alter,.revoke].all fun a =>
      [Instrument.order,.instruction,.rule,.decision].all fun doc =>
        review stateCouncilOrgId a issuer doc .established == .ofBool (docs.contains doc)
  let division (edit : Norm → Norm) : Option Bool := do
    let r ← row 2 edit
    guard (r.cond.isEmpty && r.quote == provincialDivisionBinding.quotation)
    let [upper,lower] := r.what.splitOn "，" | none
    guard (lower == "批准自治州、县、自治县、市的建置和区域划分")
    let establish ← if upper == "批准省、自治区、直辖市的区域划分" then some false else
      if upper == "批准省、自治区、直辖市的建置和区域划分" then some true else none
    return decide (provincialDivisionBinding.expected.1.Perm [Division.province,.municipality,.autonomousRegion,.autonomousPrefecture,.county,.autonomousCounty,.city]) &&
      [Division.province,.autonomousRegion,.municipality].all (fun u =>
      approves stateCouncilOrgId .establishment u == establish && approves stateCouncilOrgId .territorialDivision u) &&
      [Division.autonomousPrefecture,.county,.autonomousCounty,.city].all (fun u =>
        approves stateCouncilOrgId .establishment u && approves stateCouncilOrgId .territorialDivision u)
  let emergencyArea (edit : Norm → Norm) : Option Bool := do
    let r ← row 3 edit
    guard (r.cond == ["依照法律规定"])
    let area ← match r.what with
      | "依照法律规定决定省、自治区、直辖市的范围内部分地区进入紧急状态" => some CommitteeDecisions.Area.subprovincial
      | "依照法律规定决定全国进入紧急状态" => some .nationwide
      | _ => none
    return emergency stateCouncilOrgId (some area) .established == .established &&
      CommitteeDecisions.authority npcscOrgId (.emergency area) .undetermined .undetermined .undetermined == .negated
  let personnelScope (edit : Norm → Norm) : Option Bool := do
    let r ← row 4 edit
    guard (r.cond.isEmpty || r.cond == ["依照法律规定"])
    let [staff,people] := r.what.splitOn "，" | none
    guard (staff == "审定行政机构的编制")
    let qualified ← match people with
      | "依照法律规定任免、培训、考核和奖惩行政人员" => some true
      | "无需法律依据即可任免、培训、考核和奖惩行政人员" => some false
      | _ => none
    guard (r.cond == (if qualified then ["依照法律规定"] else []))
    return approvesStaffing stateCouncilOrgId .established == .established &&
      [PersonnelAction.appoint,.remove,.train,.assess,.reward,.discipline].all fun a =>
        personnel stateCouncilOrgId a .established (fun _ => .undetermined) ==
          (if qualified then .undetermined else .established)
  [current[3]? == some (modern ++ "；"),
   lines89 edition_2004 == current,
   lines89 edition_1982 == current.set 3 (old ++ "；"),
   amendment_2004.contains ("第十六项\"" ++ old ++ "\"修改为\"" ++ modern ++ "\""),
   namedRegime (CnLaw.Edition.select .enacted1982) == .martialLaw && namedRegime (CnLaw.Edition.select .amended2004) == .emergency,
   oversight false id == some true && oversight true id == some true,
   oversight true (fun r => {r with what := r.what.replace "决定和命令" "命令和决定"}) == some true,
   oversight false (fun r => {r with what := r.what.replace "命令、指示和规章" "决定和命令"}) == some false,
   review stateCouncilOrgId .revoke .commission .rule .undetermined == .undetermined,
   division id == some true,
   division (fun r => {r with what := r.what.replace "直辖市的区域" "直辖市的建置和区域"}) == some false,
   emergencyArea id == some true,
   emergencyArea (fun r => {r with what := "依照法律规定决定全国进入紧急状态"}) == some false,
   emergencyArea (fun r => {r with cond := []}) == none,
   emergency stateCouncilOrgId (some .subprovincial) .undetermined == .undetermined,
   emergency stateCouncilOrgId none .established == .undetermined,
   emergency stateCouncilOrgId (some .individualProvince) .established == .negated,
   CommitteeDecisions.authority npcscOrgId (.emergency .individualProvince) .undetermined .undetermined .undetermined == .established,
   personnelScope id == some true,
   personnelScope (fun r => {r with what := r.what.replace "依照法律规定" ""}) == none,
   personnelScope (fun r => {r with what := r.what.replace "依照法律规定" "无需法律依据即可", cond := []}) == some false,
   personnelScope (fun r => {r with cond := []}) == none,
   personnel stateCouncilOrgId .assess .established (fun a => if a == .train then .established else .undetermined) == .undetermined]

/-- 同一法源的列举与批准行为联合核验。 -/
def provincialDivisionBindingReview
    (model : CnLaw.LegalModel (List Division × (CnLaw.Objects.ObjectId → Approval → Division → Bool)))
    (snapshot : CnLawNormVerify.Snapshot) : List Bool :=
  let decode : String → Option Division
    | "省" => some .province | "自治区" => some .autonomousRegion | "直辖市" => some .municipality
    | "自治州" => some .autonomousPrefecture | "县" => some .county | "自治县" => some .autonomousCounty
    | "市" => some .city | _ => none
  let compare (data : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Bool := do
    let rs ← (lookup model.provision data).decode some
    let [n] := rs.filter (·.quote == model.quotation) | none
    let r := edit n
    guard (r == {n with what := r.what, who := r.who} && r.kind == .power && r.cond.isEmpty)
    let actor : CnLaw.Objects.ObjectId ← if r.who == "国务院" then some stateCouncilOrgId
      else if r.who == "全国人民代表大会" then some npcOrgId else none
    let [upper,lower] := r.what.splitOn "，" | none
    let parse (clause : String) : Option (List Division × Bool) := do
      guard (clause.startsWith "批准")
      let suffix ← if clause.endsWith "的建置和区域划分" then some ("的建置和区域划分",true)
        else if clause.endsWith "的区域划分" then some ("的区域划分",false) else none
      let names := ((clause.drop 2 |>.dropEnd suffix.1.length).toString).splitOn "、"
      return (← names.mapM decode, suffix.2)
    let (a,ae) ← parse upper
    let (b,be) ← parse lower
    let units := [Division.province,.autonomousRegion,.municipality,.autonomousPrefecture,.county,.autonomousCounty,.city]
    let actors : List CnLaw.Objects.ObjectId := [stateCouncilOrgId,npcOrgId]
    return decide ((a ++ b).Perm model.expected.1) && actors.all fun who =>
      units.all fun d => [Approval.territorialDivision,.establishment].all fun action =>
        model.expected.2 who action d == (who == actor &&
          ((a.contains d && (action == .territorialDivision || ae)) ||
           (b.contains d && (action == .territorialDivision || be))))
  let check := compare snapshot
  [check id == some true,
   check (fun r => {r with what := r.what.replace "省、自治区、直辖市" "直辖市、省、自治区"}) == some true,
   check (fun r => {r with what := r.what.replace "自治州、县、自治县、市" "自治州、县、市"}) == some false,
   check (fun r => {r with what := r.what.replace "自治州、县、自治县、市" "自治州、县、县、市"}) == some false,
   check (fun r => {r with what := r.what.replace "省、自治区、直辖市的区域划分" "省、自治区、直辖市的建置和区域划分"}) == some false,
   check (fun r => {r with who := "全国人民代表大会"}) == some false,
   check (fun r => {r with what := ""}) == none,
   compare {snapshot with items := []} id == none,
   compare {snapshot with edition := "2004-03-14"} id == none]

end CnLaw.Semantics.Constitution.CouncilAdministration
end

section
namespace CnLaw.Semantics.Constitution.Presidency
/-! 审核侧真实抽取回归。 -/
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.Presidency
open NormSemanticsPilot (lookup)
-- 同一届数下，由正文独立给出预期；注入沿用旧限额的模型应在新版失配。

def presidencyNormRegressions (constitution : CnLawNormVerify.Snapshot)
    (edition_1982 edition_2004 edition_2018 amendment_2018 : String) : List Bool :=
  let src (edition : String) (a : Nat) (p : String) :=
    lookup ⟨.registered constitution.law,edition,⟨a,0⟩,p⟩ constitution
  let row (a : Nat) (p : String) (edit : Norm → Norm) : Option Norm := do
    let [n] ← (src constitution.edition a p).decode some | none
    let r := edit n
    guard (r.quote == n.quote && r.scope.isEmpty && r.exc.isEmpty && (a == 83 || r.when.isEmpty) && r.refs.isEmpty)
    return r
  let term := "中华人民共和国主席、副主席每届任期同全国人民代表大会每届任期相同"
  let previous := term ++ "，连续任职不得超过两届。"
  let termLine (text : String) :=
    (((text.splitOn "\n").dropWhile (!·.startsWith "第七十九条"))[2]?)
  let termAmendment (evaluate : Edition → Nat → Option Bool) (edition : Edition)
      (text : String) (terms : Nat) : Option Bool := do
    let clause ← termLine text
    let expected : Option Bool ← if clause == previous then some (some (decide (terms ≤ 2)))
      else if clause == term ++ "。" then some none else none
    return evaluate edition terms == expected
  let eligibility (edit : Norm → Norm) : Option Bool := do
    let r ← row 79 "2" edit
    guard (r.quote == eligibilityBinding.quotation && r.kind == .permission && r.who == "有选举权和被选举权的年满四十五周岁的中华人民共和国公民" &&
      r.what == "可以被选为中华人民共和国主席、副主席" && r.amt == "年满四十五周岁")
    let conditions := ["有选举权和被选举权","年满四十五周岁","中华人民共和国公民"]
    let alternatives ← if decide (r.cond.Perm conditions) then some false
      else if decide (r.cond.Perm ["有选举权或者被选举权","年满四十五周岁","中华人民共和国公民"]) then some true else none
    return [true,false].all fun citizen => [true,false].all fun vote => [true,false].all fun stand =>
      [44,45,46].all fun age => eligibilityBinding.expected.holds age == (age ≥ 45) && candidate (.ofBool citizen) (.ofBool vote) (.ofBool stand) (some age) ==
        .ofBool (citizen && (if alternatives then vote || stand else vote && stand) && age ≥ 45)
  let actText := "公布法律，任免国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长，授予国家的勋章和荣誉称号，发布特赦令，宣布进入紧急状态，宣布战争状态，发布动员令"
  let basis := "根据全国人民代表大会的决定和全国人民代表大会常务委员会的决定"
  let promulgation (edit : Norm → Norm) : Option Bool := do
    let r ← row 80 "1" edit
    guard (r.kind == .power && r.who == "中华人民共和国主席" && r.what == actText && r.amt.isEmpty)
    let independent ← if r.cond == [basis] then some false else if r.cond == ["主席自行决定"] then some true else none
    return [npcOrgId,npcscOrgId].all fun org => [false,true].all fun evidence =>
      exercise .president .promulgate org (fun _ _ => .ofBool evidence) == .ofBool (independent || evidence)
  let historical (text sep third : String) := Id.run do
    let ls := ((text.splitOn "\n").dropWhile (!·.startsWith "第七十九条")).take 4
    return ls == ["第七十九条" ++ sep ++ "中华人民共和国主席、副主席由全国人民代表大会选举。",
      "有选举权和被选举权的年满四十五周岁的中华人民共和国公民可以被选为中华人民共和国主席、副主席。",
      third, "第八十条" ++ sep ++ "中华人民共和国主席" ++ basis ++ "，" ++ actText ++ "。"]
  let institutional : Option Bool := do
    let e ← row 79 "1" id
    let t ← row 79 "3" id
    guard (e.kind == .procedure && e.what == "选举中华人民共和国主席、副主席" && e.cond.isEmpty &&
      t.kind == .other && t.who == "中华人民共和国主席、副主席" && t.cond.isEmpty &&
      t.what == "每届任期同全国人民代表大会每届任期相同" && t.quote == termCeilingBinding.quotation && termCeilingBinding.expected == none)
    return e.who == "全国人民代表大会" && [Personnel.Office.president,.vicePresident].all fun o =>
      (Personnel.selectionForOffice o).actor == npcOrgId && (Personnel.selectionForOffice o).action == .elect
  let continuingText (text sep : String) := Id.run do
    let paths := [(81,"1","第八十一条"),(82,"1","第八十二条"),(82,"2",""),(83,"1","第八十三条"),
      (84,"1","第八十四条"),(84,"2",""),(84,"3","")]
    let ls := ((text.splitOn "\n").dropWhile (!·.startsWith "第八十一条")).take paths.length
    return ls.length == paths.length && (ls.zip paths).all fun (line,(a,p,h)) =>
      ((src constitution.edition a p).decode fun rs =>
        if a == 84 && p == "3" then (rs.head?).map Norm.quote else some (String.join (rs.map Norm.quote))).any fun q =>
        line == (if h.isEmpty then "" else h ++ sep) ++ q
  let foreignScope (edit : Norm → Norm) : Option Bool := do
    let r ← row 81 "1" edit
    guard (r.kind == .power && r.who == "中华人民共和国主席" &&
      r.what == "代表中华人民共和国，进行国事活动，接受外国使节；派遣和召回驻外全权代表，批准和废除同外国缔结的条约和重要协定")
    let whole ← if r.cond == ["根据全国人民代表大会常务委员会的决定（派遣和召回驻外全权代表、批准和废除条约和重要协定）"] then some false
      else if r.cond == ["所有行为均须根据全国人民代表大会常务委员会的决定"] then some true else none
    return [true,false].all fun d =>
      foreignPower .president .receiveEnvoy (.ofBool d) .established .established .established == .ofBool (!whole || d) &&
      foreignPower .president .dispatchEnvoy (.ofBool d) .established .established .established == .ofBool d
  let deputy (edit : Norm → Norm) : Option Bool := do
    let assistance ← row 82 "1" id
    let r ← row 82 "2" edit
    guard (assistance.kind == .duty && assistance.what == "协助主席工作" && assistance.cond.isEmpty &&
      r.kind == .permission && r.who == assistance.who && r.who == "中华人民共和国副主席" && r.cond == ["受主席的委托"])
    let limited ← if r.what == "代行主席的部分职权" then some true else if r.what == "代行主席的全部职权" then some false else none
    return assistsPresident .vicePresident .president && [true,false].all fun inside => entrustedExercise .vicePresident .president .established (.ofBool inside) ==
      .ofBool (!limited || inside)
  let continuity (edit : Norm → Norm) : Option Bool := do
    let r ← row 83 "1" edit
    guard (r.kind == .other && r.who == "中华人民共和国主席、副主席" && r.cond.isEmpty &&
      r.what == "行使职权到下届全国人民代表大会选出的主席、副主席就职为止")
    let inauguration ← if r.when == "到下届全国人民代表大会选出的主席、副主席就职为止" then some true
      else if r.when == "到选出继任者时为止" then some false else none
    return [true,false].all fun sworn => continuesUntilInauguration (.ofBool sworn) == .ofBool (inauguration && !sworn)
  let vacancies (editChair : Norm → Norm) : Option Bool := do
    let v ← row 84 "1" id
    let n ← row 84 "2" id
    let [both,original] ← (src constitution.edition 84 "3").decode some | none
    let chair := editChair original
    guard ([v,n,both,chair].all (·.kind == .procedure) && v.who == "中华人民共和国副主席" &&
      v.what == "继任主席的职位" && v.cond == ["中华人民共和国主席缺位"] &&
      n.who == "全国人民代表大会" && n.what == "补选副主席" && n.cond == ["中华人民共和国副主席缺位"] &&
      both.who == n.who && both.what == "补选主席、副主席" && both.cond == ["中华人民共和国主席、副主席都缺位"] &&
      chair.who == "全国人民代表大会常务委员会委员长" && chair.what == "暂时代理主席职位" &&
      chair.cond == ["主席、副主席都缺位","在补选以前"] && chair.when == "在补选以前")
    return vacancyStep .viceSucceeds .established .negated .undetermined == .established &&
      vacancyStep .electVice .negated .established .undetermined == .established &&
      vacancyStep .electBoth .established .established .negated == .established &&
      vacancyStep .chairActsTemporarily .established .established .negated == .negated
  [termLine edition_1982 == some previous,
   termLine edition_2004 == some previous,
   termLine edition_2018 == some (term ++ "。"),
   amendment_2018.contains ("宪法第七十九条第三款“" ++ previous ++ "”修改为：“" ++ term ++ "。”"),
   satisfiesExpressCeiling (CnLaw.Edition.select .enacted1982) 2 == some true,
   satisfiesExpressCeiling (CnLaw.Edition.select .amended2004) 3 == some false,
   satisfiesExpressCeiling (CnLaw.Edition.select .amended2018) 3 == none,
   src "2004-03-14" 79 "3" == .unavailableEdition,
   termAmendment satisfiesExpressCeiling (CnLaw.Edition.select .amended2004) edition_2004 3 == some true,
   termAmendment satisfiesExpressCeiling (CnLaw.Edition.select .amended2018) edition_2018 3 == some true,
   termAmendment (fun _ => satisfiesExpressCeiling (CnLaw.Edition.select .amended2004)) (CnLaw.Edition.select .amended2018) edition_2018 3 == some false,
   termAmendment satisfiesExpressCeiling (CnLaw.Edition.select .amended2018) "" 3 == none,
   eligibility id == some true,
   eligibility (fun r => {r with cond := r.cond.reverse}) == some true,
   eligibility (fun r => {r with cond := r.cond.map (·.replace "权和被" "权或者被")}) == some false,
   eligibility (fun r => {r with cond := r.cond.take 2}) == none,
   candidate .established .established .established none == .undetermined,
   promulgation id == some true,
   promulgation (fun r => {r with cond := ["主席自行决定"]}) == some false,
   promulgation (fun r => {r with cond := []}) == none,
   exercise .president .promulgate npcOrgId (fun _ _ => .undetermined) == .undetermined,
   exercise .president .promulgate npcOrgId (fun _ a => if a == .issuePardon then .established else .undetermined) == .undetermined,
   exercise .vicePresident .promulgate npcOrgId (fun _ _ => .established) == .negated,
   historical edition_2004 " " previous,
   historical edition_2018 "　" (term ++ "。"),
   institutional == some true,
   sameTerm 5 5 && !sameTerm 4 5,
   continuingText edition_2004 " ",
   continuingText edition_2018 "　",
   foreignScope id == some true,
   foreignScope (fun r => {r with cond := ["所有行为均须根据全国人民代表大会常务委员会的决定"]}) == some false,
   foreignPower .president .ratifyAgreement .established .established .established .undetermined == .undetermined,
   deputy id == some true,
   deputy (fun r => {r with what := "代行主席的全部职权"}) == some false,
   deputy (fun r => {r with cond := []}) == none,
   continuity id == some true,
   continuity (fun r => {r with when := "到选出继任者时为止"}) == some false,
   vacancies id == some true,
   vacancies (fun r => {r with cond := r.cond.take 1}) == none,
   vacancyStep .chairActsTemporarily .established .undetermined .established == .undetermined,
   assistsPresident .vicePresident .president && !assistsPresident .president .vicePresident,
   exercise .president (.appointOrRemove .courtPresident) npcOrgId (fun _ _ => .established) == .negated,
   exercise .president (.appointOrRemove .premier) npcOrgId (fun _ _ => .established) == .established,
   exercise .president .promulgate stateCouncilOrgId (fun _ _ => .established) == .negated,
   candidate .undetermined .negated .established (some 45) == .negated,
   continuesUntilInauguration .undetermined == .undetermined,
   entrustedExercise .vicePresident .president .undetermined .established == .undetermined]
end CnLaw.Semantics.Constitution.Presidency
end

section
namespace CnLaw.Semantics.Constitution.CommitteeLists
/-! 审核侧真实抽取回归。 -/
open CnLaw CnLaw.Organization CnLaw.Semantics.Constitution.CommitteeLists
open CnLaw.Semantics.OrganizationAuthority
open NormSemanticsPilot (lookup)
-- Read only between neighboring article headings; both paragraphs are compared
-- against the model lists without substituting the 2018 Norm for a historical one.
-- Control for the neighboring provision retained between the two editions.
-- Normalize only the separator following the article number.

private def readOffice : String → Option OfficeClass
  | "国家行政机关" => some .administration
  | "监察机关" => some .supervision
  | "审判机关" => some .adjudication
  | "检察机关" => some .prosecution
  | _ => none
private def readTarget : String → Option OversightTarget
  | "国务院" => some .stateCouncil
  | "中央军事委员会" => some .militaryCommission
  | "国家监察委员会" => some .supervisionCommission
  | "最高人民法院" => some .supremeCourt
  | "最高人民检察院" => some .supremeProcuratorate
  | _ => none
private def items {α : Type} (pre post s : String) (read : String → Option α) : Option (List α) := do
  guard (s.startsWith pre && s.endsWith post)
  let body := ((s.dropPrefix pre).dropSuffix post).toString
  ((body.replace "和" "、").splitOn "、").mapM read
private def offices (s : String) := items "不得担任" "的职务" s readOffice
private def targets (s : String) := items "监督" "的工作" s readTarget
private def same {α : Type} [DecidableEq α] (a b : List α) := decide (a.Perm b)
private def clean (r : Norm) := r.cond.isEmpty && r.exc.isEmpty && r.scope.isEmpty &&
  r.when.isEmpty && r.amt.isEmpty && r.refs.isEmpty

def incompatibilityBindingReview (binding : CnLaw.LegalModel (List OfficeClass))
    (constitution : CnLawNormVerify.Snapshot) : List Bool :=
  let compare (source : CnLawNormVerify.Lookup) (edit : Norm → Norm) : Option Bool :=
    source.decode fun rs => do
      let [original] := rs | none
      let r := edit original
      guard (clean r && r.quote == binding.quotation && r.kind == .prohibition)
      let xs ← offices r.what
      guard (r.who == "全国人民代表大会常务委员会的组成人员" || r.who == "全国人民代表大会代表")
      return r.who == "全国人民代表大会常务委员会的组成人员" && same xs binding.expected
  let input := lookup binding.provision constitution
  let check := compare input
  [check id == some true,
   check (fun r => {r with who := "全国人民代表大会代表"}) == some false,
   check (fun r => {r with what := r.what.replace "监察机关、" ""}) == some false,
   check (fun r => {r with what := r.what.replace "监察机关、审判机关" "审判机关、监察机关"}) == some true,
   check (fun r => {r with what := r.what.replace "监察机关" "某机关"}) == none,
   check (fun r => {r with what := r.what.replace "监察机关" "审判机关"}) == some false,
   check (fun r => {r with quote := ""}) == none,
   check (fun r => {r with kind := .power}) == none,
   compare (lookup binding.provision {constitution with edition := "missing-edition"}) id == none,
   compare (lookup binding.provision {constitution with items := []}) id == none,
   expressIncompatibility (CnLaw.Edition.select .amended2018) (some .supervision) .established .undetermined == .undetermined,
   expressIncompatibility (CnLaw.Edition.select .amended2004) (some .supervision) .established .established == .negated]


/-- 同一份第65条原文独立支持兼职清单及实际条件模型；共享出处不等于事实成立。 -/
def incompatibilityConditionsModelBindingReview
    (model : CnLaw.LegalModel (Option OfficeClass → FactStatus → FactStatus → FactStatus))
    (constitution : CnLawNormVerify.Snapshot) : List Bool :=
  let decoded (snapshot : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option (List OfficeClass) := do
    (lookup model.provision snapshot).decode fun rs => do
      let [original] := rs | none
      let r := edit original
      guard (r.quote == model.quotation && r.kind == .prohibition &&
        r.who == "全国人民代表大会常务委员会的组成人员" && clean r)
      offices r.what
  let agrees := (decoded constitution id).map fun xs =>
    [OfficeClass.administration,.supervision,.adjudication,.prosecution].all fun office =>
      model.expected (some office) .established .established == .ofBool (xs.contains office)
  [model.readingCompleteness == some true,
   model.provision == incompatibilityBinding.provision && model.quotation == incompatibilityBinding.quotation,
   agrees == some true,
   decoded constitution (fun r => {r with what := "不得担任国家行政机关、审判机关和检察机关的职务"}) ==
     some [.administration,.adjudication,.prosecution],
   (decoded constitution (fun r => {r with what := "不得担任国家行政机关、审判机关和检察机关的职务"})).map
      (fun xs => model.expected (some .supervision) .established .established == .ofBool (xs.contains .supervision)) == some false,
   decoded constitution (fun r => {r with who := "全国人民代表大会代表"}) == none,
   decoded {constitution with edition := "wrong-edition"} id == none,
   model.expected (some .supervision) .undetermined .established == .undetermined,
   model.expected (some .supervision) .established .undetermined == .undetermined,
   model.expected none .established .established == .undetermined,
   historicIncompatibilityConditionsModelBinding.provision == historicIncompatibilityBinding.provision,
   lookup historicIncompatibilityConditionsModelBinding.provision constitution == .unavailableEdition,
   historicIncompatibilityConditionsModelBinding.expected (some .supervision) .established .established == .negated,
   lookup ({model with reading := incompatibilityReading (CnLaw.Edition.select .amended2004)}).provision constitution == .unavailableEdition]

def oversightBindingReview (binding : CnLaw.LegalModel (List OversightTarget))
    (constitution : CnLawNormVerify.Snapshot) : List Bool :=
  let compare (source : CnLawNormVerify.Lookup) (edit : Norm → Norm) : Option Bool :=
    source.decode fun rs => do
      let [original] := rs.filter (·.quote.startsWith "（六）") | none
      let r := edit original
      guard (r.quote == binding.quotation && r.kind == .power && r.who == "全国人民代表大会常务委员会" && clean r)
      return same (← targets r.what) binding.expected
  let input := lookup binding.provision constitution
  let check := compare input
  [check id == some true,
   check (fun r => {r with what := r.what.replace "国家监察委员会、" ""}) == some false,
   check (fun r => {r with what := r.what.replace "国务院、中央军事委员会" "中央军事委员会、国务院"}) == some true,
   check (fun r => {r with what := r.what.replace "国家监察委员会" "国务院"}) == some false,
   check (fun r => {r with what := r.what.replace "国家监察委员会" "某机关"}) == none,
   check (fun r => {r with who := "全国人民代表大会"}) == none,
   check (fun r => {r with kind := .prohibition}) == none,
   compare (lookup binding.provision {constitution with items := []}) id == none,
   (input.decode fun rs => compare (.found (rs ++ rs)) id) == none,
   hasListedOversight (CnLaw.Edition.select .amended2018) npcOrgId .supervisionCommission == false]

def committeeListsNormRegressions (constitution : CnLawNormVerify.Snapshot)
    (edition_2004 edition_2018 : String) : List Bool :=
  let historical (edition : Edition) (text : String) : Option Bool := do
    let lines := text.splitOn "\n"
    let articleBody := fun (start stop : String) =>
      ((lines.dropWhile (!·.startsWith start)).drop 1).takeWhile (!·.startsWith stop)
    let [a] := (articleBody "第六十五条" "第六十六条").filter (·.startsWith "全国人民代表大会常务委员会的组成人员不得") | none
    let [b] := (articleBody "第六十七条" "第六十八条").filter (·.startsWith "（六）") | none
    let xs ← offices ((a.dropPrefix "全国人民代表大会常务委员会的组成人员").dropSuffix "。").toString
    let ys ← targets ((b.dropPrefix "（六）").dropSuffix "；").toString
    return same xs (incompatibleOffices edition) && same ys (oversightTargets edition)
  let oldText := edition_2004
  let newText := edition_2018
  let termParagraphs (text : String) : List String :=
    let lines := (text.splitOn "\n").dropWhile (!·.startsWith "第六十六条")
    (lines.takeWhile (!·.startsWith "第六十七条")).map fun s =>
      ((s.dropPrefix "第六十六条").dropPrefix "　").toString.trimAscii.toString
  let termText := ["全国人民代表大会常务委员会每届任期同全国人民代表大会每届任期相同，它行使职权到下届全国人民代表大会选出新的常务委员会为止。",
    "委员长、副委员长连续任职不得超过两届。"]
  [termParagraphs oldText == termText,
   termParagraphs newText == termText,
   termParagraphs (oldText.replace "委员长、副委员长连续任职" "委员长连续任职") != termText,
   historical (CnLaw.Edition.select .amended2004) oldText == some true,
   historical (CnLaw.Edition.select .amended2018) newText == some true,
   historical (CnLaw.Edition.select .amended2018) oldText == some false,
   historical (CnLaw.Edition.select .amended2004) newText == some false,
   lookup ⟨.registered constitution.law, "2004-03-14", ⟨65,0⟩, "8"⟩ constitution == .unavailableEdition]
end CnLaw.Semantics.Constitution.CommitteeLists
end

section
namespace CnLaw.Semantics.Constitution.CommitteePersonnel
/-! 审核侧真实抽取回归。 -/
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.CommitteePersonnel
open NormSemanticsPilot (lookup)
-- Office names are reviewed in the context of their own clause; e.g. 委员
-- in item 11 denotes a member of the supervision commission.
-- A submission for a different path supplies no evidence of the underlying
-- provincial appointment/removal. The clause does not specify personal qualifications.

private def decodeBasis (name : String) : Option Basis :=
  match name with
  | "国务院总理的提名" => some (.nomination .premier)
  | "中央军事委员会主席的提名" => some (.nomination .militaryChair)
  | "国家监察委员会主任的提请" => some (.submission .supervisionDirector)
  | "最高人民法院院长的提请" => some (.submission .courtPresident)
  | "最高人民检察院检察长的提请" => some (.submission .procuratorGeneral)
  | _ => none
private def officeNames (i : Nat) : List String :=
  match i with
  | 0 => ["部长","委员会主任","审计长","秘书长"]
  | 1 => ["中央军事委员会其他组成人员"]
  | 2 => ["国家监察委员会副主任","委员"]
  | 3 => ["最高人民法院副院长","审判员","审判委员会委员","军事法院院长"]
  | 4 => ["最高人民检察院副检察长","检察员","检察委员会委员","军事检察院检察长"]
  | _ => []
private def comparePersonnelRoute (i : Nat) (offices : List Office) (quote : String)
    (expectedRoute : Office → Option Route) (r : Norm) : Option Bool := do
  let recess := "在全国人民代表大会闭会期间"
  guard (r.kind == .power && r.who == "全国人民代表大会常务委员会" && r.quote == quote &&
    r.exc.isEmpty && r.amt.isEmpty && r.when.isEmpty && r.refs.isEmpty && r.scope.isEmpty)
  let hasRecess ← if r.cond == [recess] then some true else if r.cond.isEmpty then some false else none
  let clause := r.what.dropPrefix (recess ++ "，")
  guard (clause.startsWith "根据")
  let stem := (clause.dropPrefix "根据").toString
  let name :: tail := stem.splitOn "，" | none
  let content := String.intercalate "，" tail
  let basis ← decodeBasis name
  let verb ← if content.startsWith "决定" then some Action.decideCandidate
    else if content.startsWith "任免" then some .appointOrRemove else none
  let limbs := (content.drop 2).toString.splitOn "，并且"
  let main ← limbs.head?
  let names ← if i < 2 then do
      guard (main.endsWith "的人选")
      pure (main.dropSuffix "的人选").toString
    else pure main
  guard (if i == 4 then limbs.tail == ["批准省、自治区、直辖市的人民检察院检察长的任免"] else limbs.tail.isEmpty)
  let decoded ← ((names.replace "和" "、").splitOn "、").mapM fun n =>
    ((officeNames i).zip offices).lookup n
  let expectedOffices := if i == 4 then offices.filter (· != .provincialProcuratorHead) else offices
  if !(decide (decoded.Perm expectedOffices)) then return false
  return offices.all fun o =>
    let provincial := o == .provincialProcuratorHead
    expectedRoute o == some ⟨i + 9, if provincial then .approveAppointmentOrRemoval else verb,
      if provincial then .provincialAppointmentOrRemoval else basis, hasRecess⟩ &&
    r.what.startsWith (recess ++ "，") == hasRecess

def cabinetRouteBindingReview (binding : CnLaw.LegalModel (Office → Option Route))
    (constitution : CnLawNormVerify.Snapshot) : List Bool :=
  let offices : List Office := [.cabinet .minister,.cabinet .commissionDirector,.cabinet .auditorGeneral,.cabinet .secretaryGeneral]
  let check (source : CnLawNormVerify.Lookup) (edit : Norm → Norm) : Option Bool := do
    let rs ← source.decode some
    let [r] := rs.filter (·.quote == binding.quotation) | none
    comparePersonnelRoute 0 offices binding.quotation binding.expected (edit r)
  let input := lookup binding.provision constitution
  [check input id == some true,
   check input (fun r => {r with what := r.what.replace "部长、委员会主任" "委员会主任、部长"}) == some true,
   check input (fun r => {r with what := r.what.replace "国务院总理" "中央军事委员会主席"}) == some false,
   check input (fun r => {r with what := r.what.replace "部长、" ""}) == some false,
   check input (fun r => {r with who := "全国人民代表大会"}) == none,
   check input (fun r => {r with what := r.what.replace "国务院总理的提名" "提名"}) == none,
   check (lookup binding.provision {constitution with items := []}) id == none,
   supported (CnLaw.Edition.select .amended2018) npcscOrgId (.cabinet .minister) .decideCandidate .negated (fun _ => .established) == some .negated,
   supported (CnLaw.Edition.select .amended2018) npcscOrgId (.cabinet .minister) .decideCandidate .established (fun _ => .undetermined) == some .undetermined]

def committeePersonnelNormRegressions (constitution : CnLawNormVerify.Snapshot)
    (edition_2018 edition_2004 : String) : List Bool :=
  let recess := "在全国人民代表大会闭会期间"
  let chairText := "根据中央军事委员会主席的提名，决定中央军事委员会其他组成人员的人选"
  let cabinetText := "根据国务院总理的提名，决定部长、委员会主任、审计长、秘书长的人选"
  let supervision := "根据国家监察委员会主任的提请，任免国家监察委员会副主任、委员"
  let court := "根据最高人民法院院长的提请，任免最高人民法院副院长、审判员、审判委员会委员和军事法院院长"
  let prosecution := "根据最高人民检察院检察长的提请，任免最高人民检察院副检察长、检察员、检察委员会委员和军事检察院检察长，并且批准省、自治区、直辖市的人民检察院检察长的任免"
  let labels := ["（九）","（十）","（十一）","（十二）","（十三）"]
  let texts := [recess ++ "，" ++ cabinetText,recess ++ "，" ++ chairText,supervision,court,prosecution]
  let groups : List (List Office) := [[.cabinet .minister,.cabinet .commissionDirector,.cabinet .auditorGeneral,.cabinet .secretaryGeneral],
    [.militaryOtherMember],[.supervisionDeputy,.supervisionMember],[.courtDeputy,.judge,.judicialCommittee,.militaryCourtHead],
    [.procuratorDeputy,.procurator,.procuratorialCommittee,.militaryProcuratorHead,.provincialProcuratorHead]]
  let passage (text : String) := (((text.splitOn "\n").dropWhile (!·.startsWith "第六十七条")).drop 9).take 5
  let numbered (xs : List String) := labels.zipWith (fun n body => n ++ body ++ "；") xs
  let agrees (i : Nat) (edit : Norm → Norm) : Option Bool := do
    let quote ← (numbered texts)[i]?
    let offices ← groups[i]?
    let rs ← (lookup cabinetRouteBinding.provision constitution).decode some
    let [n] := rs.filter (·.quote == quote) | none
    let r := edit n
    comparePersonnelRoute i offices quote (route (CnLaw.Edition.select .amended2018)) r
  [passage edition_2018 == numbered texts,
   passage edition_2004 == numbered ([recess ++ "，" ++ cabinetText,recess ++ "，" ++ chairText,court,prosecution,"决定驻外全权代表的任免"]),
   route (CnLaw.Edition.select .amended2004) .supervisionDeputy == none,
   ((route (CnLaw.Edition.select .amended2004) .judge).map Route.item, (route (CnLaw.Edition.select .amended2004) .procurator).map Route.item) == (some 11,some 12),
   [1,2,3,4].all fun i => agrees i id == some true,
   agrees 3 (fun r => {r with what := r.what.replace "审判员、" ""}) == some false,
   agrees 2 (fun r => {r with cond := [recess]}) == some false,
   agrees 2 (fun r => {r with what := r.what.replace "任免" "决定"}) == some false,
   agrees 3 (fun r => {r with what := r.what.replace "最高人民法院院长的提请" "提请"}) == none,
   agrees 4 (fun r => {r with what := r.what.replace "并且批准" "并且任免"}) == none,
   supported (CnLaw.Edition.select .amended2018) npcscOrgId .judge .appointOrRemove .negated (fun _ => .undetermined) == some .undetermined,
   supported (CnLaw.Edition.select .amended2018) npcscOrgId .supervisionMember .appointOrRemove .negated (fun _ => .established) == some .established,
   supported (CnLaw.Edition.select .amended2018) npcscOrgId .provincialProcuratorHead .appointOrRemove .established (fun _ => .established) == some .negated,
   supported (CnLaw.Edition.select .amended2018) npcscOrgId .provincialProcuratorHead .approveAppointmentOrRemoval .negated (fun b => if b == .submission .procuratorGeneral then .established else .undetermined) == some .undetermined,
   supported (CnLaw.Edition.select .amended2018) npcscOrgId .provincialProcuratorHead .approveAppointmentOrRemoval .negated (fun b => if b == .provincialAppointmentOrRemoval then .established else .undetermined) == some .established]
end CnLaw.Semantics.Constitution.CommitteePersonnel
end

section
namespace CnLaw.Semantics.Constitution.CommitteeWork
/-! 审核侧真实抽取回归。 -/
open CnLaw CnLaw.Organization CnLaw.Semantics.Constitution CnLaw.Semantics.OrganizationAuthority CommitteeWork
open NormSemanticsPilot (lookup)
-- Each of these input pairs is assessed for one transaction; either negative
-- premise blocks the express route, and a missing premise alone never grants it.

def committeeWorkNormRegressions (constitution : CnLawNormVerify.Snapshot)
    (edition_2018 edition_2004 : String) : List Bool :=
  let src (a : Nat) (p : String) := lookup ⟨.registered constitution.law,constitution.edition,⟨a,0⟩,p⟩ constitution
  let quotes (a : Nat) (p : String) := (src a p).decode fun rs => some (String.join (rs.map Norm.quote))
  let paragraphs := [(68,"1","第六十八条"),(68,"2",""),(69,"1","第六十九条"),(70,"1","第七十条"),
    (70,"2",""),(71,"1","第七十一条"),(71,"2","")]
  let checkedText (text : String) (old : Bool) :=
    let ls := (((text.splitOn "\n").dropWhile (!·.startsWith "第六十八条")).takeWhile (!·.startsWith "第七十二条"))
    ls.length == paragraphs.length && (ls.zip paragraphs).all fun (line,(a,p,h)) =>
      (quotes a p).any fun q =>
        let q := if old && a == 70 && p == "1" then q.replace "宪法和法律委员会" "法律委员会" else q
        line == (if h.isEmpty then "" else h ++ (if old then " " else "　")) ++ q
  let row (a : Nat) (p : String) (i : Nat) (edit : Norm → Norm) : Option Norm := do
    let rs ← (src a p).decode some
    let n ← rs[i]?
    let r := edit n
    guard (r.quote == n.quote && r.exc.isEmpty && r.scope.isEmpty && r.when.isEmpty && r.refs.isEmpty && r.amt.isEmpty)
    return r
  let office : String → Option StandingCommitteeTerm.Office
    | "全国人民代表大会常务委员会委员长" | "委员长" => some .chair
    | "副委员长" => some .viceChair
    | "秘书长" => some .secretaryGeneral
    | _ => none
  let officers (edit : Norm → Norm) : Option Bool := do
    let leader ← row 68 "1" 0 edit
    let assistants ← row 68 "1" 1 id
    let meeting ← row 68 "2" 0 id
    guard (leader.kind == .power && assistants.kind == .duty && meeting.kind == .procedure && meeting.quote == chairMeetingBinding.quotation &&
      [leader,assistants,meeting].all (·.cond.isEmpty) &&
      leader.what == "主持全国人民代表大会常务委员会的工作，召集全国人民代表大会常务委员会会议" &&
      assistants.what == "协助委员长工作" && meeting.what == "组成委员长会议，处理全国人民代表大会常务委员会的重要日常工作")
    let head ← office leader.who
    let aides ← (assistants.who.splitOn "、").mapM office
    let members ← (meeting.who.splitOn "、").mapM office
    return officerTask head .preside && officerTask head .convene && aides.all (officerTask · .assist) &&
      decide (members.Perm chairMeetingBinding.expected)
  let specialty (edit : Norm → Norm) : Option Bool := do
    let r ← row 70 "1" 0 edit
    guard (r.kind == .power && r.who == "全国人民代表大会" && r.cond.isEmpty)
    let pre := "设立民族委员会、"
    let post := "、财政经济委员会、教育科学文化卫生委员会、外事委员会、华侨委员会和其他需要设立的专门委员会"
    guard (r.what.startsWith pre && r.what.endsWith post)
    let name := ((r.what.dropPrefix pre).dropSuffix post).toString
    let committee ← if name == "宪法和法律委员会" then some Specialty.constitutionAndLaw
      else if name == "法律委员会" then some .law else none
    return establish (CnLaw.Edition.select .amended2018) npcOrgId committee .undetermined == .established
  let proposalWork (edit : Norm → Norm) : Option Bool := do
    let leader ← row 70 "1" 1 id
    let r ← row 70 "2" 0 edit
    guard (leader.kind == .procedure && leader.who == "各专门委员会" &&
      leader.what == "受全国人民代表大会常务委员会的领导" && leader.cond == ["在全国人民代表大会闭会期间"] &&
      r.kind == .duty && r.who == "各专门委员会" && r.cond == ["在全国人民代表大会和全国人民代表大会常务委员会领导下"])
    let relatedOnly ← if r.what == "研究、审议和拟订有关议案" then some true
      else if r.what == "研究、审议和拟订所有议案" then some false else none
    return recessLeadership npcscOrgId .established == .established &&
      [ProposalTask.research,.deliberate,.draft].all fun t => [true,false].all fun related =>
        committeeProposalTask t (.ofBool related) .established == .ofBool (!relatedOnly || related)
  let accountability (edit : Norm → Norm) : Option Bool := do
    let r ← row 69 "1" 0 edit
    guard (r.who == "全国人民代表大会常务委员会" && r.cond.isEmpty)
    guard (r.kind == .power || r.kind == .duty)
    let target ← if r.what == "对全国人民代表大会负责并报告工作" then some npcOrgId
      else if r.what == "对国务院负责并报告工作" then some stateCouncilOrgId else none
    return r.kind == .duty && [Accountability.beResponsible,.reportWork].all (owes npcscOrgId target)
  let inquiry (edit : Norm → Norm) : Option Bool := do
    let r ← row 71 "1" 0 edit
    guard (r.kind == .power && r.cond == ["认为必要的时候"] &&
      r.what == "组织关于特定问题的调查委员会，并且根据调查委员会的报告，作出相应的决议")
    let actors ← (r.who.splitOn "和").mapM fun name =>
      if name == "全国人民代表大会" then some npcOrgId
      else if name == "全国人民代表大会常务委员会" then some npcscOrgId
      else if name == "国务院" then some stateCouncilOrgId else none
    return [npcOrgId,npcscOrgId,stateCouncilOrgId].all fun actor =>
      mayOrganizeInquiry actor .established .established == .ofBool (actors.contains actor) &&
        inquiryResolution actor .established .established == .ofBool (actors.contains actor)
  let material (edit : Norm → Norm) : Option Bool := do
    let r ← row 71 "2" 0 edit
    guard (r.kind == .duty && r.cond == ["调查委员会进行调查的时候"] &&
      r.what == "有义务向调查委员会提供必要的材料")
    let relatedOnly ← if r.who == "一切有关的国家机关、社会团体和公民" then some true
      else if r.who == "一切国家机关、社会团体和公民" then some false else none
    return [Supplier.stateOrgan,.socialGroup,.citizen].all fun s => [true,false].all fun related =>
      owesMaterial s .established (.ofBool related) .established .established == .ofBool (!relatedOnly || related)
  let statuses := [FactStatus.established,.negated,.undetermined]
  [checkedText edition_2018 false,
   checkedText edition_2004 true,
   officers id == some true,
   officers (fun r => {r with who := "副委员长"}) == some false,
   chairMeetingWork .undetermined .established == .undetermined,
   specialty id == some true,
   specialty (fun r => {r with what := r.what.replace "宪法和法律委员会" "法律委员会"}) == some false,
   establish (CnLaw.Edition.select .amended2004) npcOrgId .law .undetermined == .established,
   establish (CnLaw.Edition.select .amended2018) npcOrgId .other .undetermined == .undetermined,
   proposalWork id == some true,
   proposalWork (fun r => {r with what := r.what.replace "有关" "所有"}) == some false,
   proposalWork (fun r => {r with cond := []}) == none,
   accountability id == some true,
   accountability (fun r => {r with kind := .power}) == some false,
   accountability (fun r => {r with what := r.what.replace "全国人民代表大会" "国务院"}) == some false,
   inquiry id == some true,
   inquiry (fun r => {r with who := "全国人民代表大会常务委员会和全国人民代表大会"}) == some true,
   inquiry (fun r => {r with who := r.who ++ "和国务院"}) == some false,
   inquiry (fun r => {r with cond := []}) == none,
   inquiry (fun r => {r with what := r.what.replace "根据调查委员会的报告，" ""}) == none,
   inquiryResolution npcOrgId .undetermined .established == .undetermined,
   material id == some true,
   material (fun r => {r with who := r.who.replace "有关的" ""}) == some false,
   material (fun r => {r with what := r.what.replace "必要的" ""}) == none,
   owesMaterial .citizen .established .established .undetermined .established == .undetermined,
   statuses.all fun necessity => statuses.all fun specific => mayOrganizeInquiry npcscOrgId necessity specific == necessity.and specific,
   statuses.all fun report => statuses.all fun corresponding => inquiryResolution npcOrgId report corresponding == report.and corresponding,
   owesMaterial .stateOrgan .established .established .established .negated == .negated,
   owesMaterial .socialGroup .negated .established .established .established == .negated,
   owesMaterial .other .established .established .established .established == .negated,
   committeeProposalTask .deliberate .established .undetermined == .undetermined,
   recessLeadership npcOrgId .established == .negated]
end CnLaw.Semantics.Constitution.CommitteeWork
end

section
namespace NormSemanticsPilot.CongressFixtures
open CnLaw CnLaw.Organization CnLawNormVerify
open CnLaw.Semantics.OrganizationAuthority CnLaw.Semantics.Constitution.Congress

private abbrev constitution : Snapshot :=
  { law := "cn_01_001", edition := "2018-03-11", items := CnLawNational.N.Constitution.S001.items }

private def source (article : Nat) (path : String) :=
  lookup ⟨.registered constitution.law, constitution.edition, ⟨article, 0⟩, path⟩ constitution

private def readUnit : String → Option ElectingUnit
  | "省" => some .province
  | "自治区" => some .autonomousRegion
  | "直辖市" => some .municipality
  | "特别行政区" => some .specialAdministrativeRegion
  | "军队" => some .armedForces
  | _ => none

private def composition (rules : List Norm) : Option (List ElectingUnit) := do
  let [r] := rules.filter (fun r => r.kind == .definition) | none
  guard (r.who == "全国人民代表大会" && r.cond.isEmpty && r.exc.isEmpty && r.scope.isEmpty &&
    r.when.isEmpty && r.amt.isEmpty && r.refs.isEmpty)
  let some body := r.what.dropPrefix? "由" | none
  let some units := body.dropSuffix? "选出的代表组成" | none
  let names := (units.toString.splitOn "、").flatMap (fun name => name.splitOn "和")
  let parsed ← names.mapM readUnit
  guard (parsed.eraseDups.length == parsed.length)
  return parsed

-- Compare membership independently of presentation order. Both directions matter.
private def compositionAgrees (edit : List Norm → List Norm) : Option Bool := do
  let units ← (source 59 "1").decode (fun rules => composition (edit rules))
  return units.all electingUnits.contains && electingUnits.all units.contains

#guard compositionAgrees id = some true
private def replaceUnits (text : String) (rs : List Norm) :=
  rs.map fun r => if r.kind == .definition then {r with what := text} else r

#guard compositionAgrees (replaceUnits "由自治区、省、直辖市、特别行政区和军队选出的代表组成") = some true
#guard compositionAgrees (replaceUnits "由省、自治区、直辖市和军队选出的代表组成") = some false
#guard compositionAgrees (fun rs => rs ++ (replaceUnits "由省选出的代表组成" rs).filter
    (fun r => r.kind == .definition)) = none

private def officer (index : Nat) (kind : NKind) (action : String) (rules : List Norm) : Option CnLaw.Objects.ObjectId := do
  let r ← rules[index]?
  guard (r.kind == kind && r.what == action)
  match r.who with
  | "全国人民代表大会" => some npcOrgId
  | "全国人民代表大会常务委员会" => some npcscOrgId
  | _ => none

example :
    (source 59 "2").agreesWith (officer 0 .procedure "主持全国人民代表大会代表的选举")
      Function.presideDeputyElection.holder = some true ∧
    (source 61 "1").agreesWith (officer 0 .procedure "召集全国人民代表大会会议")
      Function.conveneSession.holder = some true ∧
    (source 62 "1").agreesWith (officer 6 .power "选举国家监察委员会主任")
      CnLaw.Semantics.Constitution.CongressPowers.current.expected.1 = some true ∧
    (source 62 "1").agreesWith (officer 6 .power "选举国家监察委员会主任")
      Function.conveneSession.holder = some false := by
  simp only [source, lookup, constitution, CnLawNational.N.Constitution.S001.items, List.filter_append]
  have checked :
      [CnLaw.Semantics.OrganizationAuthority.npcOrgId].Perm
        [CnLaw.Semantics.Constitution.CongressPowers.current.expected.1] :=
    CnLaw.Semantics.Constitution.LegislativePowers.congressPowerIntroductionMapping.complete
  have actor := List.singleton_inj.mp (List.perm_singleton.mp checked.symm)
  refine ⟨rfl, rfl, ?_, rfl⟩
  rw [actor]
  rfl

private def termYears : List Norm → Option Nat
  | [r] => if r.kind == .procedure && r.who == "全国人民代表大会" && r.what == "每届任期五年"
    then some 5 else none
  | _ => none

example : (source 60 "1").agreesWith termYears ordinaryTermYears = some true ∧
    (source 59 "2").agreesWith termYears ordinaryTermYears = none := by
  simp only [source, lookup, constitution, CnLawNational.N.Constitution.S001.items, List.filter_append]
  exact ⟨rfl, rfl⟩

private def proposalEvidence (necessary : Bool) (n total : Nat) (rules : List Norm) : Option Bool := do
  let [r] := rules.filter (fun x => x.kind == .procedure && x.what == "临时召集全国人民代表大会会议") | none
  guard (r.who == "全国人民代表大会常务委员会" &&
    r.cond == ["全国人民代表大会常务委员会认为必要", "或者有五分之一以上的全国人民代表大会代表提议"])
  guard (total > 0 && n ≤ total)
  return necessary || n * 5 ≥ total

example (necessary : Bool) (n total : Nat) (h : 0 < total) (le : n ≤ total) :
    (source 61 "1").decode (proposalEvidence necessary n total) =
      some (@decide (extraordinaryGround necessary n total) (by unfold extraordinaryGround; infer_instance)) := by
  simp only [source, lookup, constitution, CnLawNational.N.Constitution.S001.items, List.filter_append]
  change (do
    guard (total > 0 && n ≤ total)
    pure (necessary || decide (total ≤ n * 5)) : Option Bool) = _
  simp [h, le, Nat.mul_comm, extraordinaryGround, guard]

example : extraordinaryGround false 20 100 ∧ ¬ extraordinaryGround false 19 100 ∧
    extraordinaryGround true 0 100 := by simp [extraordinaryGround]

-- Audit the connective independently of condition count. These are the two
-- reviewed grounds of 61(1); an unreviewed expression has no projection.
private def sessionConnective (conditions : List String) : Option (Bool → Bool → Bool) :=
  let necessity := "全国人民代表大会常务委员会认为必要"
  let proposal := "有五分之一以上的全国人民代表大会代表提议"
  match conditions with
  | [a, b] =>
    if (a == necessity && b == "或者" ++ proposal) || (a == proposal && b == "或者" ++ necessity)
    then some (· || ·)
    else if (a == necessity && b == "并且" ++ proposal) || (a == proposal && b == "并且" ++ necessity)
    then some (· && ·)
    else none
  | _ => none

private def compareSessionGrounds (edit : List String → List String) : Option Bool :=
  (source 61 "1").decode fun rules => do
    let [r] := rules.filter (fun x => x.kind == .procedure &&
      x.what == "临时召集全国人民代表大会会议") | none
    guard (r.who == "全国人民代表大会常务委员会")
    let op ← sessionConnective (edit r.cond)
    return [false, true].all fun necessary => [false, true].all fun qualifies =>
      let count := if qualifies then 1 else 0
      op necessary qualifies == @decide (extraordinaryGround necessary count 5) (by unfold extraordinaryGround; infer_instance)

#guard compareSessionGrounds id == some true
#guard compareSessionGrounds (fun xs => xs.map (·.replace "或者" "并且")) == some false
#guard compareSessionGrounds (fun xs => match xs with
  | [a, b] => [(b.dropPrefix "或者").toString, "或者" ++ a]
  | _ => xs) == some true
#guard compareSessionGrounds (·.take 1) == none
#guard compareSessionGrounds (· ++ ["另有条件"]) == none

-- The extractor preserved the vote in the quotation but omitted it from cond/amt.
-- Only the reviewed quotation can supply this missing component.
private def extensionEvidence (readQuote : Bool) (rules : List Norm) : Option (CnLaw.Objects.ObjectId × Bool × Nat × Nat) := do
  let r ← rules[1]?
  guard (r.kind == .procedure && r.who == "全国人民代表大会常务委员会" &&
    r.what == "可以推迟选举，延长本届全国人民代表大会的任期" && r.cond == ["遇到不能进行选举的非常情况"] &&
    r.amt == "")
  guard (readQuote && r.quote == "如果遇到不能进行选举的非常情况，由全国人民代表大会常务委员会以全体组成人员的三分之二以上的多数通过，可以推迟选举，延长本届全国人民代表大会的任期。")
  return (npcscOrgId, true, 2, 3)

private theorem termParagraph :
    source 60 "2" = .found CnLawNational.N.Constitution.S001.i_131.rules := by
  simp only [source, lookup, constitution, CnLawNational.N.Constitution.S001.items, List.filter_append]
  rfl

private theorem extension_at :
    (source 60 "2").decode (extensionEvidence true) =
      some (α := CnLaw.Objects.ObjectId × Bool × Nat × Nat) (npcscOrgId, true, 2, 3) ∧
    (source 60 "2").decode (extensionEvidence false) = none := by
  rw [termParagraph]
  simp [Lookup.decode, CnLawNational.N.Constitution.S001.i_131, extensionEvidence, guard]

example (actor : CnLaw.Objects.ObjectId) (blocked : Bool) (yes members : Nat) :
    ((source 60 "2").decode (extensionEvidence true)).any (fun (holder, needsEmergency, num, den) =>
      actor == holder && blocked == needsEmergency && members > 0 && yes ≤ members &&
        num * members ≤ den * yes) = mayExtendTerm actor blocked yes members := by
  rw [extension_at.1]
  cases blocked <;> rfl

example : mayExtendTerm npcscOrgId true 4 6 ∧ !mayExtendTerm npcscOrgId true 3 6 ∧
    !mayExtendTerm npcOrgId true 4 6 ∧ !mayExtendTerm npcscOrgId false 4 6 := by decide

private def postEndYears (rules : List Norm) : Option Nat := do
  let r ← rules[2]?
  guard (r.kind == .procedure && r.who == "全国人民代表大会常务委员会" &&
    r.what == "必须完成下届全国人民代表大会代表的选举" && r.cond == ["非常情况结束后一年内"] &&
    r.when == "非常情况结束后一年内")
  return 1

example (ended elected : CnLaw.TimePeriod.Ymd) :
    (do
      let years ← (source 60 "2").decode postEndYears
      let last ← ended.addYearsClamped? years
      guard elected.valid
      return ended.lt elected && elected.le last) = electionAfterEmergency ended elected := by
  rw [termParagraph]
  rfl

example : electionAfterEmergency ⟨2024,2,29⟩ ⟨2024,2,28⟩ = some false ∧
    electionAfterEmergency ⟨2024,2,29⟩ ⟨2024,2,29⟩ = some false ∧
    electionAfterEmergency ⟨2024,2,29⟩ ⟨2025,2,28⟩ = some true ∧
    electionAfterEmergency ⟨2024,2,29⟩ ⟨2025,3,1⟩ = some false ∧
    electionAfterEmergency ⟨2024,2,29⟩ ⟨2025,2,29⟩ = none := by decide

private def presidiumSelection (rules : List Norm) : Option CnLaw.Objects.ObjectId := do
  let [r] := rules | none
  guard (r.cond == ["全国人民代表大会举行会议的时候"])
  officer 0 .procedure "选举主席团主持会议" [r]

example : (source 61 "2").agreesWith presidiumSelection Function.electSessionPresidium.holder =
    some true ∧ presidiumMayChair npcOrgId true true ∧
    !presidiumMayChair npcscOrgId true true ∧ !presidiumMayChair npcOrgId true false := by
  simp only [source, lookup, constitution, CnLawNational.N.Constitution.S001.items, List.filter_append]
  exact ⟨rfl, rfl, rfl, rfl⟩

private def advanceMonths (rules : List Norm) : Option Nat := do
  let r ← rules[0]?
  guard (r.kind == .procedure && r.who == "全国人民代表大会常务委员会" &&
    r.what == "必须完成下届全国人民代表大会代表的选举" &&
    r.cond == ["全国人民代表大会任期届满的两个月以前"] && r.when == "任期届满的两个月以前")
  return 2

example (expiry completed : CnLaw.TimePeriod.Ymd) :
    (do
      let months ← (source 60 "2").decode advanceMonths
      let cutoff ← expiry.subMonthsClamped? months
      guard completed.valid
      return completed.le cutoff) = ordinaryElectionTimely expiry completed := by
  rw [termParagraph]
  rfl

example : ordinaryElectionTimely ⟨2024,4,30⟩ ⟨2024,2,29⟩ = some true ∧
    ordinaryElectionTimely ⟨2024,4,30⟩ ⟨2024,3,1⟩ = some false ∧
    ordinaryElectionTimely ⟨2023,4,30⟩ ⟨2023,2,29⟩ = none := by decide

private def minorityRequirement {Group : Type} (assessment : Group → FactStatus)
    (rules : List Norm) : Option Prop := do
  let r ← rules[1]?
  guard (r.kind == .duty && r.who == "各少数民族" && r.what == "应当有适当名额的代表" &&
    r.amt == "" && r.quote == "各少数民族都应当有适当名额的代表。")
  return ∀ g, assessment g = .established

example {Group : Type} (assessment : Group → FactStatus) :
    (source 59 "1").decode (minorityRequirement assessment) =
      some (minorityRepresentationSupported assessment) := by
  simp only [source, lookup, constitution, CnLawNational.N.Constitution.S001.items, List.filter_append]
  rfl

-- Omit the denominator from the actual rule's quotation, preserving its
-- structured fields and the words “三分之二以上”. The evidence is now incomplete.
example : ((source 60 "2").decode fun rules => extensionEvidence true
    (rules.modify 1 fun r => {r with quote := "如果遇到不能进行选举的非常情况，由全国人民代表大会常务委员会以三分之二以上的多数通过，可以推迟选举，延长本届全国人民代表大会的任期。"})) = none := by
  rw [termParagraph]
  simp [Lookup.decode, CnLawNational.N.Constitution.S001.i_131, extensionEvidence, guard, List.modify]

/-- 实际抽取保留开放用语“适当”，未规定数额。单一抽象组只用于模型反向审计。 -/
def _root_.CnLaw.Semantics.Constitution.Congress.minorityRepresentationBindingReview
    (binding : CnLaw.LegalModel (FactStatus → Prop)) (snapshot electoralSnapshot : CnLawNormVerify.Snapshot) : List Bool :=
  let compare (input : CnLawNormVerify.Lookup) (edit : Norm → Norm) : Option Bool := input.decode fun rs => do
    let [original] := rs.filter (fun r => r.quote == binding.quotation) | none
    let r := edit original
    guard (r.kind == .duty && r.who == "各少数民族" && r.what == "应当有适当名额的代表" &&
      r.quote == binding.quotation && r.cond.isEmpty && r.exc.isEmpty && r.refs.isEmpty && r.scope.isEmpty)
    if r.amt == "" then return true
    else if r.amt == "一名" then return false else none
  let input := lookup binding.provision snapshot
  let floor (model : CnLaw.LegalModel (FactStatus → Prop)) (s : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Nat := do
    let [support] := model.supporting | none
    (lookup support.provision s).decode fun rs => do
      let [original] := rs.filter (fun r => r.quote == support.quotation) | none
      let r := edit original
      guard (r.kind == .right && r.who == "人口特少的民族" &&
        r.what == "至少应有代表一人" && r.amt == "至少一人" &&
        r.quote == "人口特少的民族，至少应有代表一人。" &&
        r.cond.isEmpty && r.exc.isEmpty && r.scope.isEmpty)
      return 1
  [compare input id == some true,
   compare input (fun r => {r with amt := "一名"}) == some false,
   compare input (fun r => {r with amt := "待核数额"}) == none,
   compare input (fun r => {r with quote := ""}) == none,
   compare (lookup binding.provision {snapshot with items := []}) id == none,
   compare (lookup binding.provision {snapshot with edition := "missing-edition"}) id == none,
   binding.readingCompleteness == some true,
   ({binding with reading := {binding.reading with methods := []}}).readingCompleteness == some false,
   floor {binding with reading := {binding.reading with supporting := []}} electoralSnapshot id == none,
   floor binding electoralSnapshot id == some 1,
   floor binding electoralSnapshot (fun r => {r with who := "各少数民族"}) == none,
   floor binding electoralSnapshot (fun r => {r with amt := "两人"}) == none,
   floor binding {electoralSnapshot with edition := "other"} id == none,
   floor binding {electoralSnapshot with items := []} id == none]

-- 独立的审计证明：未认定或否定不能自动支持合规；充分认定才支持。
-- 若作者将绑定换成常量 true / false，这个等价性即无法通过。
example (status : FactStatus) : minorityRepresentationBinding.expected status ↔ status = .established :=
  ⟨fun h => h (), fun h _ => h⟩

/-- 独立从真实结构化期间字段解码；同数而单位不同不能通过模型对照。 -/
def _root_.CnLaw.Semantics.Constitution.Congress.ordinaryElectionBindingReview
    (binding : CnLaw.LegalModel (CnLaw.TimePeriod.Ymd → CnLaw.TimePeriod.Ymd → Option Bool))
    (snapshot : CnLawNormVerify.Snapshot) : List Bool :=
  let compare (input : CnLawNormVerify.Lookup) (edit : Norm → Norm) : Option Bool := input.decode fun rs => do
    let [base] := rs.filter (·.quote == binding.quotation) | none
    let r := edit base
    guard (r.quote == binding.quotation && r.kind == .procedure && r.who == "全国人民代表大会常务委员会" &&
      r.what == "必须完成下届全国人民代表大会代表的选举" && r.exc.isEmpty && r.refs.isEmpty && r.scope.isEmpty && r.amt.isEmpty)
    let period ← if r.cond == ["全国人民代表大会任期届满的两个月以前"] && r.when == "任期届满的两个月以前" then some true
      else if r.cond == ["全国人民代表大会任期届满的两日以前"] && r.when == "任期届满的两日以前" then some false else none
    let dates : List (CnLaw.TimePeriod.Ymd × CnLaw.TimePeriod.Ymd) :=
      [(⟨2024,4,30⟩,⟨2024,2,29⟩),(⟨2024,4,30⟩,⟨2024,3,1⟩),(⟨2023,4,30⟩,⟨2023,2,29⟩)]
    return dates.all fun (expiry, completed) =>
      binding.expected expiry completed == (do
        let cutoff ← if period then expiry.subMonthsClamped? 2 else expiry.subDays? 2
        guard completed.valid
        return completed.le cutoff)
  let input := lookup binding.provision snapshot
  [compare input id == some true,
   compare input (fun r => {r with cond := ["全国人民代表大会任期届满的两日以前"], when := "任期届满的两日以前"}) == some false,
   compare input (fun r => {r with cond := ["非常情况结束后两个月以前"], when := "非常情况结束后两个月以前"}) == none,
   compare input (fun r => {r with cond := ["全国人民代表大会任期届满的两个工作日以前"], when := "任期届满的两个工作日以前"}) == none,
   compare input (fun r => {r with when := ""}) == none,
   compare (lookup binding.provision {snapshot with items := []}) id == none,
   compare (lookup binding.provision {snapshot with edition := "missing-edition"}) id == none,
   binding.expected ⟨2024,4,30⟩ ⟨2024,2,29⟩ == some true,
   binding.expected ⟨2024,4,30⟩ ⟨2024,3,1⟩ == some false,
   binding.expected ⟨2023,4,30⟩ ⟨2023,2,29⟩ == none]

end NormSemanticsPilot.CongressFixtures
end

section
/-! Reviewed 2018 personnel clauses. Item labels in the source quotation identify the
record independently of generated list order. Decode the extracted fields separately. -/
namespace NormSemanticsPilot.PersonnelFixtures
open CnLaw CnLaw.Organization CnLawNormVerify CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.Personnel

private abbrev constitution : Snapshot :=
  { law := "cn_01_001", edition := "2018-03-11", items := CnLawNational.N.Constitution.S001.items }

private def actorId : String → Option CnLaw.Objects.ObjectId
  | "全国人民代表大会" => some npcOrgId
  | "全国人民代表大会常务委员会" => some npcscOrgId
  | _ => none

private def nominator : String → Option Nominator
  | "中华人民共和国主席" => some .president
  | "国务院总理" => some .premier
  | "中央军事委员会主席" => some .militaryChair
  | _ => none

private def readOffice : String → Option Office
  | "中华人民共和国主席" => some .president
  | "副主席" => some .vicePresident
  | "国务院总理" => some .premier
  | "国务院副总理" | "副总理" => some .vicePremier
  | "国务委员" => some .stateCouncillor
  | "各部部长" => some .minister
  | "各委员会主任" => some .commissionDirector
  | "审计长" => some .auditorGeneral
  | "秘书长" => some .secretaryGeneral
  | "中央军事委员会主席" => some .militaryChair
  | "中央军事委员会其他组成人员" => some .militaryMember
  | "国家监察委员会主任" => some .supervisionDirector
  | "最高人民法院院长" => some .courtPresident
  | "最高人民检察院检察长" => some .procuratorGeneral
  | _ => none

private def officeList (actor : CnLaw.Objects.ObjectId) (action : Action) (who : Option Nominator)
    (text : String) : Option (List Power) := do
  -- Prefer a complete office name (including the 和 in 中华人民共和国).
  -- Interpret a conjunction only if each member is itself a recognized office.
  let groups ← (text.splitOn "、").mapM fun name => do
    if let some office := readOffice name then return [office]
    (name.splitOn "和").mapM readOffice
  let offices := groups.flatten
  return offices.map (fun office => ⟨actor, action, office, who⟩)

private def clause (actor : CnLaw.Objects.ObjectId) (s : String) : Option (List Power) := do
  if let some offices := s.dropPrefix? "选举" then return ← officeList actor .elect none offices.toString
  if let some offices := s.dropPrefix? "罢免" then return ← officeList actor .remove none offices.toString
  let some rest := s.dropPrefix? "根据" | none
  let [who, object] := rest.toString.splitOn "的提名，决定" | none
  let some offices := object.dropSuffix? "的人选" | none
  officeList actor .decideNominee (some (← nominator who)) offices.toString

private def powers (label : String) (rules : List Norm) : Option (List Power) := do
  let [r] := rules.filter (fun r => r.quote.startsWith label) | none
  guard (r.kind == .power && r.cond.isEmpty && r.exc.isEmpty && r.scope.isEmpty &&
    r.when.isEmpty && r.amt.isEmpty && r.refs.isEmpty)
  let actor ← actorId r.who
  return (← (r.what.splitOn "；").mapM (clause actor)).flatten

private def project (label : String) (office : Office) (rules : List Norm) : Option Power := do
  let [p] := (← powers label rules).filter (fun p => decide (p.office = office)) | none
  return p

private def source (article : Nat) :=
  lookup ⟨.registered constitution.law, constitution.edition, ⟨article, 0⟩, "1"⟩ constitution

-- The complete lists are checked, so losing or adding any office changes the result.
private def families : List (String × String × List Office) :=
  [("（四）", "（一）", [.president, .vicePresident]),
   ("（五）", "（二）", [.premier, .vicePremier, .stateCouncillor, .minister,
     .commissionDirector, .auditorGeneral, .secretaryGeneral]),
   ("（六）", "（三）", [.militaryChair, .militaryMember]),
   ("（七）", "（四）", [.supervisionDirector]),
   ("（八）", "（五）", [.courtPresident]),
   ("（九）", "（六）", [.procuratorGeneral])]

#guard families.all fun (pick, dismiss, offices) =>
  (source 62).agreesWith (powers pick) (offices.map selectionForOffice) == some true &&
  (source 63).agreesWith (powers dismiss) (offices.map removalForOffice) == some true

#guard (source 62).agreesWith (project "（五）" .premier) (selectionForOffice .premier) = some true ∧
    (source 62).agreesWith (project "（七）" .supervisionDirector) (selectionForOffice .supervisionDirector) = some true ∧
    (source 63).agreesWith (project "（二）" .premier) (removalForOffice .premier) = some true ∧
    (source 63).agreesWith (project "（四）" .supervisionDirector) (removalForOffice .supervisionDirector) = some true

#guard (source 62).agreesWith (project "（五）" .premier)
    {selectionForOffice .premier with nomination := some .premier} = some false ∧
    (source 62).agreesWith (project "（五）" .premier) {selectionForOffice .premier with action := .elect} = some false ∧
    (source 63).agreesWith (project "（四）" .supervisionDirector)
      {removalForOffice .supervisionDirector with actor := npcscOrgId} = some false ∧
    (source 62).agreesWith (project "（七）" .premier) (selectionForOffice .premier) = none

-- Item 5 retains the nomination inside what. Its separate condition list is empty.
#guard (source 62).decode (fun rules => do
  let [r] := rules.filter (fun r => r.quote.startsWith "（五）") | none
  return r.cond) = some []

-- Change only the data under test. The common verifier must follow the new
-- nominator and refuse an unqualified decision when the nomination is omitted.
private def withDecisionText (text : String) (rules : List Norm) :=
  rules.map (fun r => if r.quote.startsWith "（五）" then { r with what := text } else r)

#guard (source 62).decode (fun rs => project "（五）" .premier
    (withDecisionText "根据国务院总理的提名，决定国务院总理的人选" rs)) =
      some {selectionForOffice .premier with nomination := some .premier}
#guard (source 62).decode (fun rs => project "（五）" .premier
    (withDecisionText "决定国务院总理的人选" rs)) = none

private def changedPremierAgrees (edit : Norm → Norm) : Option Bool := do
  let actual ← (source 62).decode fun rules => project "（五）" .premier
    (rules.map fun r => if r.quote.startsWith "（五）" then edit r else r)
  return decide (actual = selectionForOffice .premier)

#guard changedPremierAgrees id = some true
#guard changedPremierAgrees (fun r => {r with cond := ["新增前提"]}) = none
#guard changedPremierAgrees (fun r => {r with exc := ["新增例外"]}) = none
#guard changedPremierAgrees (fun r => {r with scope := "新增范围"}) = none

private def wrongEdition := lookup ⟨.registered constitution.law, "2004-03-14", ⟨62, 0⟩, "1"⟩ constitution
example : wrongEdition = .unavailableEdition := rfl
example : wrongEdition.agreesWith (project "（五）" .premier) (selectionForOffice .premier) = none := rfl

example : (selectionForOffice .premier).nominationEvidence (fun _ => .undetermined) = .undetermined := by
  decide +kernel

#guard (source 62).decode (fun rs => powers "（五）"
    (withDecisionText "根据中华人民共和国主席的提名，决定国务院总理的人选；未解析的另一项职权" rs)) = none
#guard (source 63).decode (powers "（七）") = none

-- Independent source channel: use article boundaries and the item label to
-- read each edition's actual line from the digest-checked corpus.
private def seventh (text : String) : Option String := do
  let [_, rest] := text.splitOn "第六十二条" | none
  let [body, _] := rest.splitOn "第六十三条" | none
  let [line] := (body.splitOn "\n").filter (·.startsWith "（七）") | none
  return line

private def oldLine := seventh historicalPersonnelText
private def currentLine := seventh currentPersonnelText

private def quoteTrial (replacement : Option String) : Option (Bool × Bool) := do
  let expected ← currentLine
  let rules ← (source 62).decode some
  let updated := rules.map fun r =>
    if r.quote.startsWith "（七）" then {r with quote := replacement.getD r.quote} else r
  let [r] := updated.filter (fun n => n.quote.startsWith "（七）") | none
  let p ← project "（七）" .supervisionDirector updated
  return (decide (p = selectionForOffice .supervisionDirector), r.quote == expected)

#guard oldLine = some "（七）选举最高人民法院院长；"
#guard currentLine = some "（七）选举国家监察委员会主任；"
#guard quoteTrial none = some (true, true)
#guard quoteTrial oldLine = some (true, false)

end NormSemanticsPilot.PersonnelFixtures
end

section
namespace NormSemanticsPilot.LegislativeFixtures
open CnLaw CnLaw.Organization CnLawNormVerify CnLaw.Semantics.OrganizationAuthority CnLaw.VotingThreshold
open CnLaw.Semantics.Constitution.LegislativePowers

private abbrev constitution : Snapshot :=
  { law := "cn_01_001", edition := "2018-03-11", items := CnLawNational.N.Constitution.S001.items }

private def src (article : Nat) (paragraph := "1") :=
  lookup ⟨.registered constitution.law, constitution.edition, ⟨article, 0⟩, paragraph⟩ constitution

private def clean (r : Norm) := r.exc.isEmpty && r.cond.isEmpty && r.scope.isEmpty &&
  r.when.isEmpty && r.refs.isEmpty

private def grant (label : String) (rs : List Norm) : Option (CnLaw.Objects.ObjectId × List Function) := do
  let [r] := rs.filter (fun n => n.quote.startsWith label) | none
  guard (clean r && r.amt.isEmpty && r.kind == .power)
  let actor : CnLaw.Objects.ObjectId ← match r.who with
    | "全国人民代表大会" => some npcOrgId
    | "全国人民代表大会常务委员会" => some npcscOrgId
    | _ => none
  let actions ← match r.what with
    | "修改宪法" => some [.amendConstitution]
    | "监督宪法的实施" => some [.superviseImplementation]
    | "制定和修改刑事、民事、国家机构的和其他的基本法律" => some [.enactBasicLaw, .amendBasicLaw]
    | _ => none
  return (actor, actions)

private def agrees (label : String) (actions : List Function) : Bool := Id.run do
  let some (actor, extracted) := (src 62).decode (grant label) | return false
  return decide (actions = extracted) && actions.all (fun f => legislativePowerHolder f == some actor)

#guard agrees "（一）" [.amendConstitution] && agrees "（二）" [.superviseImplementation] &&
  agrees "（三）" [.enactBasicLaw, .amendBasicLaw]
#guard !agrees "（二）" [.amendConstitution]
#guard !agrees "（三）" [.enactBasicLaw]

private def proposal (byCommittee : Bool) (n total : Nat) : List Norm → Option Bool
  | [r] => do
    guard (clean r && r.kind == .procedure && r.what == "提议修改宪法" &&
      r.who == "全国人民代表大会常务委员会或者五分之一以上的全国人民代表大会代表" &&
      r.amt == "五分之一以上")
    return byCommittee || (total > 0 && n ≤ total && total ≤ n * 5)
  | _ => none

example (committee : Bool) (n total : Nat) :
    (src 64).decode (proposal committee n total) = some (amendmentProposalForCounts committee n total) := by
  have comparison :
      amendmentProposalForCounts committee n total =
        (committee || (total > 0 && n ≤ total && total ≤ n * 5)) := by
    change ((FactStatus.ofBool committee).or
      (if total > 0 && n ≤ total then
        FactStatus.ofBool ((⟨1, 5, .atLeast⟩ : RatioThreshold).meets n total)
      else .undetermined) == .established) = _
    cases committee <;> by_cases pos : 0 < total <;> by_cases bound : n ≤ total <;>
      by_cases votes : total ≤ 5 * n <;>
      simp [RatioThreshold.meets, FactStatus.ofBool, FactStatus.or, pos, bound, votes, Nat.mul_comm n 5]
  rw [comparison]
  simp only [src, lookup, constitution, CnLawNational.N.Constitution.S001.items, List.filter_append]
  rfl

private def vote (readQuote : Bool) (yes total : Nat) : List Norm → Option Bool
  | [r] => do
    guard (clean r && r.kind == .procedure)
    let valid := total > 0 && yes ≤ total
    if r.who == "全国人民代表大会" && r.what == "以全体代表的过半数通过法律和其他议案" &&
        r.amt == "过半数" then return valid && 2 * yes > total
    guard (readQuote && r.quote == "宪法的修改，由全国人民代表大会常务委员会或者五分之一以上的全国人民代表大会代表提议，并由全国人民代表大会以全体代表的三分之二以上的多数通过。")
    return valid && 3 * yes ≥ 2 * total
  | _ => none

#guard (src 64).decode (vote false 4 6) = none
#guard (src 64).agreesWith (vote true 4 6) (voteAcceptedForCounts .constitutionalAmendment npcOrgId 4 6) = some true
#guard (src 64).decode (vote true 3 6) = some false
#guard (src 64 "2").agreesWith (vote false 3 6) (voteAcceptedForCounts .lawOrOtherBill npcOrgId 3 6) = some true
#guard (src 64 "2").decode (vote false 4 6) = some true
#guard voteAcceptedForCounts .constitutionalAmendment npcscOrgId 4 6 = false

private def articleLines (heading nextHeading : String) : Option (List String) := do
  let text := congressVotingArchiveText
  let [_, tail] := text.splitOn heading | none
  let [body, _] := tail.splitOn nextHeading | none
  return (body.trimAscii.toString.splitOn "\n").filter (!·.isEmpty)

private def grantQuote (label : String) : Option Bool := do
  let lines ← articleLines "第六十二条" "第六十三条"
  let [line] := lines.filter (·.startsWith label) | none
  let rules ← (src 62).decode some
  let [r] := rules.filter (fun n => n.quote.startsWith label) | none
  return r.quote == line

#guard ["（一）", "（二）", "（三）"].all (fun label => grantQuote label == some true)
#guard (do
  let lines ← articleLines "第六十四条　" "第六十五条"
  let [a] ← (src 64).decode some | none
  let [b] ← (src 64 "2").decode some | none
  return lines == [a.quote, b.quote]) = some true

namespace Listed
open CnLaw.Semantics.Constitution.ListedPowers

private def record (label : String) (rules : List Norm) : Option Norm := do
  let [r] := rules.filter (fun n => n.quote.startsWith label) | none
  guard (clean r && r.amt.isEmpty && r.kind == .power && r.who == "全国人民代表大会")
  return r

#guard listedPower npcOrgId .approve .sarEstablishment .established = .negated
#guard listedPower npcOrgId .change .standingCommitteeDecision .undetermined = .undetermined
#guard listedPower npcscOrgId .revoke .standingCommitteeDecision .established = .negated

private def completeQuotes (edit : List Norm → List Norm) : Option Bool := do
  let _ :: items ← articleLines "第六十二条" "第六十三条" | none
  let rs ← (src 62).decode some
  return (edit rs).map Norm.quote == items

#guard completeQuotes id = some true
#guard completeQuotes (fun rs => rs.filter (fun r => !r.quote.startsWith "（十三）")) = some false
#guard completeQuotes (fun rs => rs ++ rs.filter (fun r => r.quote.startsWith "（十三）")) = some false

#guard (src 62).decode (fun rs => (record "（十六）" rs).map Norm.what) =
    some "应当由最高国家权力机关行使的其他职权"
-- Synthetic assessment applies to one named matter only; the residual text grants
-- no answer about either test matter on its own.
private def assessed (m : String) : FactStatus :=
  if m == "fixture-A" then .established else .undetermined
#guard residualPower npcOrgId "fixture-A" none = .undetermined
#guard residualPower npcOrgId "fixture-A" (some assessed) = .established
#guard residualPower npcOrgId "fixture-B" (some assessed) = .undetermined
#guard residualPower npcscOrgId "fixture-A" (some assessed) = .negated

end Listed
/-- 第64条第1款提议条件：实际结构字段与独立计数模型比较，不借引句填充通过条件。 -/
def _root_.CnLaw.Semantics.Constitution.LegislativePowers.amendmentProposalModelBindingReview
    (model : CnLaw.LegalModel (Bool → Nat → Nat → Bool))
    (snapshot : CnLawNormVerify.Snapshot) : List Bool :=
  let compare (data : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Bool := do
    let [n] ← (lookup model.provision data).decode some | none
    let r := edit n
    guard (r.quote == model.quotation && clean r && r.kind == .procedure && r.what == "提议修改宪法")
    let disjunction ← match r.who with
      | "全国人民代表大会常务委员会或者五分之一以上的全国人民代表大会代表" => some true
      | "全国人民代表大会常务委员会并且五分之一以上的全国人民代表大会代表" => some false
      | "全国人民代表大会常务委员会或者四分之一以上的全国人民代表大会代表" => some true
      | _ => none
    let divisor ← if r.amt == "五分之一以上" && !(r.who.contains "四分之一") then some 5
      else if r.amt == "四分之一以上" && r.who.contains "四分之一" then some 4 else none
    return [true,false].all fun committee => [0,1,4,5,6,10,20,21].all fun n =>
      [0,5,10,20].all fun total =>
        let deputy := total > 0 && n ≤ total && total ≤ n * divisor
        model.expected committee n total == (if disjunction then committee || deputy else committee && deputy)
  let check := compare snapshot
  [check id == some true,
   check (fun r => {r with who := r.who.replace "或者" "并且"}) == some false,
   check (fun r => {r with who := r.who.replace "五分之一" "四分之一", amt := "四分之一以上"}) == some false,
   check (fun r => {r with amt := ""}) == none,
   check (fun r => {r with who := ""}) == none,
   compare {snapshot with items := []} id == none,
   compare {snapshot with edition := "2004-03-14"} id == none]

/-- 第64条表决：区分第一款仅引句保留的通过规则与第二款的完整结构字段。 -/
def _root_.CnLaw.Semantics.Constitution.LegislativePowers.adoptionVoteModelBindingReview
    (model : CnLaw.LegalModel (Motion → CnLaw.Objects.ObjectId → Nat → Nat → Bool))
    (snapshot : CnLawNormVerify.Snapshot) : List Bool :=
  let compare (data : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Bool := do
    let [companion] := model.supporting | none
    let [n] ← (lookup companion.provision data).decode some | none
    let r := edit n
    guard (r.quote == companion.quotation && clean r && r.kind == .procedure)
    let actor ← if r.who == "全国人民代表大会" then some npcOrgId
      else if r.who == "全国人民代表大会常务委员会" then some npcscOrgId else none
    let inclusive ← if r.what == "以全体代表的过半数通过法律和其他议案" && r.amt == "过半数" then some false
      else if r.what == "以全体代表的半数以上通过法律和其他议案" && r.amt == "半数以上" then some true else none
    return [npcOrgId,npcscOrgId].all fun who => [0,1,3,4,5,6,7].all fun yes =>
      [0,5,6].all fun total => model.expected .lawOrOtherBill who yes total ==
        (who == actor && total > 0 && yes ≤ total && (if inclusive then yes + yes ≥ total else yes + yes > total))
  let quoted (data : CnLawNormVerify.Snapshot) : Option Bool := do
    let [n] ← (lookup model.provision data).decode some | none
    guard (n.quote == model.quotation && clean n && n.kind == .procedure &&
      n.what == "提议修改宪法" && n.amt == "五分之一以上")
    -- 通过门槛不在该记录结构字段中：只验证引句明确保留的数学判断。
    let text := "并由全国人民代表大会以全体代表的三分之二以上的多数通过。"
    guard (n.quote.endsWith text)
    return [npcOrgId,npcscOrgId].all fun who => [0,1,3,4,5,6,7].all fun yes =>
      [0,5,6].all fun total => model.expected .constitutionalAmendment who yes total ==
        (who == npcOrgId && total > 0 && yes ≤ total && yes + yes + yes ≥ total + total)
  let check := compare snapshot
  [check id == some true,
   check (fun r => {r with what := "以全体代表的半数以上通过法律和其他议案", amt := "半数以上"}) == some false,
   check (fun r => {r with who := "全国人民代表大会常务委员会"}) == some false,
   check (fun r => {r with what := "以出席代表的过半数通过法律和其他议案"}) == none,
   check (fun r => {r with amt := ""}) == none,
   compare {snapshot with items := []} id == none,
   compare {snapshot with edition := "2004-03-14"} id == none,
   quoted snapshot == some true,
   (lookup model.provision snapshot).decode (vote false 4 6) == none,
   quoted {snapshot with items := []} == none]

end NormSemanticsPilot.LegislativeFixtures
end

section
namespace NormSemanticsPilot.CommitteeTermFixtures
open CnLawNormVerify

private abbrev constitution : Snapshot :=
  { law := CnLawNational.S.Constitution.S001.statute.id
    edition := CnLawNational.S.Constitution.S001.statute.effectiveDate
    items := CnLawNational.N.Constitution.S001.items }
open CnLaw CnLaw.Organization CnLaw.Semantics.Constitution.StandingCommitteeTerm

private def src (article : Nat) (path : String) :=
  lookup ⟨.registered constitution.law, constitution.edition, ⟨article, 0⟩, path⟩ constitution

private def title : String → Option Office
  | "委员长" => some .chair
  | "副委员长" => some .viceChair
  | "秘书长" => some .secretaryGeneral
  | "委员" => some .member
  | _ => none

-- The snapshot separates each Art. 65 office onto its own path.
private def officeAt (path : String) : Option Office := (src 65 path).decode fun rs => do
  let [r] := rs | none
  guard (r.kind == .definition && r.who == "全国人民代表大会常务委员会" &&
    r.cond.isEmpty && r.exc.isEmpty && r.scope.isEmpty)
  let some office := r.what.dropPrefix? "组成人员包括" | none
  title ((office.dropSuffix? "若干人").getD office).toString

#guard ["2","3","4","5"].mapM officeAt =
    some [.chair,.viceChair,.secretaryGeneral,.member]
#guard officeAt "6" = none

private def termLimit (o : Office) (n : Nat) : List Norm → Option Bool
  | [r] => do
    guard (r.kind == .prohibition && r.what == "连续任职不得超过两届" &&
      r.when == "连续任职" && r.amt == "两届" && r.cond.isEmpty && r.exc.isEmpty && r.scope.isEmpty)
    let covered ← (r.who.splitOn "、").mapM title
    guard (covered.contains o)
    return n ≤ 2
  | _ => none

#guard [Office.chair,.viceChair,.secretaryGeneral,.member].all fun o =>
  [2,3].all fun n => (src 66 "2").decode (termLimit o n) == withinConsecutiveLimit o n

private def continuation (elected : FactStatus) (committee congress : Nat) : List Norm → Option (Bool × FactStatus)
  | [r] => do
    guard (r.kind == .procedure && r.who == "全国人民代表大会常务委员会" &&
      r.what == "每届任期同全国人民代表大会每届任期相同，行使职权到下届全国人民代表大会选出新的常务委员会为止" &&
      r.when == "每届" && r.exc.isEmpty && r.cond.isEmpty && r.scope.isEmpty)
    return (committee == congress, elected.not)
  | _ => none

private theorem termAnchor : src 66 "1" = .found CnLawNational.N.Constitution.S001.i_146.rules := by
  simp only [src, lookup, constitution, CnLawNational.N.Constitution.S001.items, List.filter_append]
  rfl

example (e : FactStatus) (a b : Nat) : (src 66 "1").decode (continuation e a b) =
    some (sameTerm a b, outgoingContinues e) := by
  rw [termAnchor]
  simp [Lookup.decode, CnLawNational.N.Constitution.S001.i_146, continuation, guard,
    sameTerm, outgoingContinues]

#guard outgoingContinues .undetermined = .undetermined
#guard outgoingContinues .established = .negated
#guard outgoingContinues .negated = .established

-- Only the duty, actor, allocation criterion and absence of qualifications
-- are projected. Neither a seat count nor an assessment is extracted here.
private def allocationDuty (edit : Norm → Norm) : Option Bool :=
  (src 65 "6").decode fun rs => do
    let [n] := rs | none
    let r := edit n
    guard (r.who == "全国人民代表大会常务委员会" &&
      r.what == "组成人员中应当有适当名额的少数民族代表" && r.amt == "适当名额" &&
      r.cond.isEmpty && r.exc.isEmpty && r.scope.isEmpty && r.refs.isEmpty && r.when.isEmpty)
    return r.kind == .duty

#guard allocationDuty id == some true
#guard allocationDuty (fun r => {r with kind := .prohibition}) == some false
#guard allocationDuty (fun r => {r with amt := "一名"}) == none
#guard minorityAllocationCompliance .undetermined == .undetermined
#guard minorityAllocationCompliance .established == .established
#guard minorityAllocationCompliance .negated == .negated

open CnLaw.Semantics.OrganizationAuthority in
private def memberPower (edit : Norm → Norm) : Option Bool := (src 65 "7").decode fun rs => do
  let [n] := rs | none
  let r := edit n
  guard (r.kind == .power && r.what == "选举并有权罢免全国人民代表大会常务委员会的组成人员" &&
    r.exc.isEmpty && r.cond.isEmpty && r.scope.isEmpty && r.when.isEmpty && r.amt.isEmpty && r.refs.isEmpty)
  let who : CnLaw.Objects.ObjectId ← if r.who == "全国人民代表大会" then some npcOrgId
    else if r.who == "全国人民代表大会常务委员会" then some npcscOrgId else none
  return electsOrMayRemoveMembers who npcscOrgId

#guard memberPower id == some true
#guard memberPower (fun r => {r with who := "全国人民代表大会常务委员会"}) == some false
#guard memberPower (fun r => {r with who := ""}) == none


/-- 真实条文条件与个案选举事实分开；直接的 LegalModel 声明即为发现入口。 -/
def _root_.CnLaw.Semantics.Constitution.StandingCommitteeTerm.committeeTermModelBindingReview
    (model : CnLaw.LegalModel ((Nat → Nat → Bool) × (FactStatus → FactStatus)))
    (snapshot : CnLawNormVerify.Snapshot) : List Bool :=
  let check (s : CnLawNormVerify.Snapshot) (edit : Norm → Norm)
      (elected : FactStatus) (a b : Nat) : Option (Bool × FactStatus) :=
    (lookup model.provision s).decode fun rs => do
      let [original] := rs | none
      let r := edit original
      guard (r.quote == model.quotation)
      continuation elected a b [r]
  [model.readingCompleteness == some true,
   [FactStatus.established,.negated,.undetermined].all (fun e =>
     [(5,5),(5,6),(6,6)].all fun (a,b) => check snapshot id e a b ==
       some (model.expected.1 a b, model.expected.2 e)),
   check snapshot id .undetermined 5 5 == some (true,.undetermined),
   check snapshot (fun r => {r with what := r.what.replace "选出新的常务委员会为止" "届满为止"}) .undetermined 5 5 == none,
   check {snapshot with edition := "wrong-edition"} id .undetermined 5 5 == none,
   check {snapshot with items := []} id .undetermined 5 5 == none]


/-- 类型建模本身也给出真实明列类别的独立对照；不由构造子数推断人员数量。 -/
def _root_.CnLaw.Semantics.Constitution.StandingCommitteeTerm.committeeOfficeTypeModelReview
    (model : CnLaw.LegalModel (List Office)) (snapshot : CnLawNormVerify.Snapshot) : List Bool :=
  let sources := model.reading.source :: model.supporting
  let decode (source : CnLaw.LawSource.SourceText) (s : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Office :=
    (lookup source.provision s).decode fun rs => do
      let [original] := rs | none
      let r := edit original
      guard (r.quote == source.quotation && r.kind == .definition &&
        r.who == "全国人民代表大会常务委员会" && r.cond.isEmpty && r.exc.isEmpty &&
        r.scope.isEmpty && r.when.isEmpty && r.amt.isEmpty && r.refs.isEmpty)
      let text ← r.what.dropPrefix? "组成人员包括"
      title ((text.dropSuffix? "若干人").getD text).toString
  let compare (ss : List CnLaw.LawSource.SourceText) (s : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Bool := do
    let actual ← ss.mapM (fun source => decode source s edit)
    return decide (actual.Perm model.expected)
  [model.readingCompleteness == some true,
   sources.length == 4,
   compare sources snapshot id == some true,
   compare sources.reverse snapshot id == some true,
   compare (sources.drop 1) snapshot id == some false,
   compare (sources ++ [model.reading.source]) snapshot id == some false,
   compare sources snapshot (fun r => {r with who := "全国人民代表大会"}) == none,
   compare sources {snapshot with edition := "wrong-edition"} id == none,
   compare sources {snapshot with items := []} id == none,
   compare sources snapshot (fun r => if r.what == "组成人员包括秘书长" then
     {r with what := "组成人员包括委员长"} else r) == some false]

end NormSemanticsPilot.CommitteeTermFixtures
end

section
/-! 2018年宪法修正案第52条的局部条号沿革。登记版次与条款地址供沿革查询；
入库检查单独核对各版语料摘要，2018年版另从全国抽取数据回读。法源、手工核对范围及未决问题见专题说明。 -/
namespace NormSemanticsPilot.SupervisionCommissionHistory
open CnLawNormVerify

private abbrev constitution : Snapshot :=
  { law := CnLawNational.S.Constitution.S001.statute.id
    edition := CnLawNational.S.Constitution.S001.statute.effectiveDate
    items := CnLawNational.N.Constitution.S001.items }

open CnLaw CnLaw.Semantics.Constitution.SupervisionCommissions

-- Verify the recorded insertion separately from the recorded transfer.
example : ([], [⟨.registered "cn_01_001", "2018-03-11", ⟨124, 0⟩, "1"⟩]) ∈
    amendment.map CnLaw.Syntax.Lineage.ends := by decide

private def sourceText (article : Nat) (path : String) : Option String :=
  match lookup ⟨.registered "cn_01_001", "2018-03-11", ⟨article, 0⟩, path⟩ constitution with
  | .found [r] => some r.quote
  | _ => none

-- 路径 "7" 是全国数据的定位键，包含逐项拆分的列表行。
example : sourceText 124 "1" = some "中华人民共和国设立国家监察委员会和地方各级监察委员会。" ∧
    sourceText 124 "7" = some "监察委员会的组织和职权由法律规定。" ∧
    sourceText 129 "1" = some "中华人民共和国设立最高人民法院、地方各级人民法院和军事法院等专门人民法院。" := by
  simp only [sourceText, lookup, constitution, CnLawNational.N.Constitution.S001.items, List.filter_append]
  exact ⟨rfl, rfl, rfl⟩

example : sourceText 124 "6" = some
    "监察委员会主任每届任期同本级人民代表大会每届任期相同。国家监察委员会主任连续任职不得超过两届。" := by
  simp only [sourceText, lookup, constitution, CnLawNational.N.Constitution.S001.items, List.filter_append]
  rfl

example : ¬ directorTermWithinArt124 .national 5 5 3 ∧ directorTermWithinArt124 .local 5 5 3 := by
  rw [nationalTerm_iff, localTerm_iff]
  decide

end NormSemanticsPilot.SupervisionCommissionHistory
end

section
namespace CnLaw.Semantics.Constitution.CouncilFunctions
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
/-! ## 原文术语映射 -/

@[legal_auxiliary "解码独立抽取的职权条目文字"]
private def readActions : String → Option (List Function)
  | "根据宪法和法律，规定行政措施，制定行政法规，发布决定和命令" =>
    some [.prescribeMeasures,.makeAdministrativeRegulations,.issueDecisions,.issueOrders]
  | "向全国人民代表大会或者全国人民代表大会常务委员会提出议案" =>
    some [.submitBill CnLaw.Semantics.Constitution.GeneralPrinciple.powerOrgans.npcInstitution.id,.submitBill CnLaw.Semantics.Constitution.CongressStatus.standing.committeeInstitution.id]
  | "向全国人民代表大会常务委员会或者全国人民代表大会提出议案" =>
    some [.submitBill CnLaw.Semantics.Constitution.CongressStatus.standing.committeeInstitution.id,.submitBill CnLaw.Semantics.Constitution.GeneralPrinciple.powerOrgans.npcInstitution.id]
  | "规定各部和各委员会的任务和职责，统一领导各部和各委员会的工作，并且领导不属于各部和各委员会的全国性的行政工作" =>
    some [.assignMinistryAndCommissionDuties,.leadMinistriesAndCommissions,.leadNationalAdministrationOutsideDepartments]
  | "统一领导全国地方各级国家行政机关的工作，规定中央和省、自治区、直辖市的国家行政机关的职权的具体划分" =>
    some [.leadLocalAdministrativeOrgans,.divideCentralAndProvincialAdministrativePowers]
  | "编制和执行国民经济和社会发展计划和国家预算" =>
    some [.prepareDevelopmentPlan,.implementDevelopmentPlan,.prepareBudget,.executeBudget]
  | "领导和管理经济工作和城乡建设、生态文明建设" =>
    some [.leadAndManageEconomy,.leadAndManageUrbanRuralConstruction,.leadAndManageEcologicalCivilization]
  | "统一领导全国地方各级国家行政机关的工作" => some [.leadLocalAdministrativeOrgans]
  | "领导和管理经济工作和城乡建设" => some [.leadAndManageEconomy,.leadAndManageUrbanRuralConstruction]
  | "领导和管理教育、科学、文化、卫生、体育和计划生育工作" =>
    some [.leadManageEducation,.leadManageScience,.leadManageCulture,.leadManageHealth,.leadManageSports,.leadManageFamilyPlanning]
  | "领导和管理民政、公安、司法行政等工作" => some [.leadManageCivilAffairs,.leadManagePublicSecurity,.leadManageJudicialAdministration]
  | "领导和管理民政、公安、司法行政和监察等工作" =>
    some [.leadManageCivilAffairs,.leadManagePublicSecurity,.leadManageJudicialAdministration,.leadManageSupervision]
  | "管理对外事务，同外国缔结条约和协定" => some [.manageForeignAffairs,.concludeTreatiesWithForeignStates,.concludeAgreementsWithForeignStates]
  | "同外国缔结条约和协定，管理对外事务" => some [.concludeTreatiesWithForeignStates,.concludeAgreementsWithForeignStates,.manageForeignAffairs]
  | "领导和管理国防建设事业" => some [.leadManageDefenseConstruction]
  | "领导和管理民族事务，保障少数民族的平等权利和民族自治地方的自治权利" =>
    some [.leadManageEthnicAffairs,.safeguardMinorityEquality,.safeguardRegionalAutonomy]
  | "保护华侨的正当的权利和利益，保护归侨和侨眷的合法的权利和利益" =>
    some [.protectOverseasChineseLegitimateInterests,.protectReturneeLawfulInterests,.protectRelativesLawfulInterests]
  | "保护华侨的正当的权利和利益，保护归侨的合法的权利和利益" =>
    some [.protectOverseasChineseLegitimateInterests,.protectReturneeLawfulInterests]
  | _ => none

/-- 将经核对的表述解码为动作，项号只用于查询模型。未知表述保留待定。 -/
@[legal_auxiliary "区分抽取职权与独立反例的表示"]
private inductive ObservedAction where
  | council (action : Function)
  | enactLaw | ratifyForeignInstrument | commandArmedForces
  deriving DecidableEq

@[legal_auxiliary "解码独立抽取及反例"]
private def observed : String → Option (List ObservedAction)
  | "最终制定法律" => some [.enactLaw]
  | "管理对外事务，批准同外国缔结的条约和重要协定" => some [.council .manageForeignAffairs,.ratifyForeignInstrument]
  | "领导全国武装力量" => some [.commandArmedForces]
  | s => (readActions s).map (List.map .council)

/-! ## Norm–Semantics 对照接口
输入为指定版本锚定记录及待比较记录。 -/

@[legal_auxiliary "比较独立抽取与已有职权模型"]
private def compareExtracted (edition : Edition) (i : Nat) (base r : Norm) : Option Bool := do
  guard (r == {base with who := r.who, what := r.what} && r.kind == .power)
  guard (["国务院","中华人民共和国主席","全国人民代表大会"].contains r.who)
  if r.who != "国务院" then return false
  let actions ← observed r.what
  let binding ← councilFunctionBinding i
  guard (edition == (CnLaw.Edition.select .amended2018) && r.quote == binding.quotation)
  let expected := binding.expected
  return decide (actions.Perm (expected.map ObservedAction.council))

/-! ## 真实抽取回归（参数化） -/
open NormSemanticsPilot (lookup)

@[legal_auxiliary "执行各版原文和独立职权抽取回归"]
def councilFunctionRegressions (constitution legislation2023 : CnLawNormVerify.Snapshot)
    (text1982 text2004 text2018 amendment2018 : String) : List Bool :=
  let art := lookup ⟨.registered constitution.law,constitution.edition,.ordinary 89,"1"⟩ constitution
  let lines89 (text : String) :=
    (((text.splitOn "\n").dropWhile (!·.startsWith "第八十九条")).drop 1).take 12
  let current := lines89 text2018
  let history (text : String) :=
    (lines89 text).take 6 == current.take 5 ++ ["（六）领导和管理经济工作和城乡建设；"]
  let oldMiddle (text : String) :=
    (lines89 text).drop 6 == (current.drop 6).set 1 "（八）领导和管理民政、公安、司法行政和监察等工作；"
  let selected (i : Nat) : Option Norm := do
    let q ← current[i]?
    let [r] ← art.decode (fun rs => some (rs.filter (·.quote == q))) | none
    return r
  let comparison (i : Nat) (edit : Norm → Norm) : Option Bool := do
    let base ← selected i
    compareExtracted (CnLaw.Edition.select .amended2018) i base (edit base)
  let corroborates (edition : String) : Option Bool := do
    let [r] ← (lookup ⟨.registered legislation2023.law,edition,.ordinary 72,"1"⟩ legislation2023).decode some | none
    return r.kind == .power && r.who == "国务院" && r.what == "根据宪法和法律，制定行政法规" &&
      r.quote == "国务院根据宪法和法律，制定行政法规。" && comparison 0 id == some true
  [history text1982,
   history text2004,
   current[5]? == some "（六）领导和管理经济工作和城乡建设、生态文明建设；",
   amendment2018.contains "中第六项“（六）领导和管理经济工作和城乡建设”修改为“（六）领导和管理经济工作和城乡建设、生态文明建设”",
   oldMiddle text1982,
   oldMiddle text2004,
   amendment2018.contains "第八项“（八）领导和管理民政、公安、司法行政和监察等工作”修改为“（八）领导和管理民政、公安、司法行政等工作”",
   (List.range 12).all (fun i => comparison i id == some true),
   comparison 1 (fun r => {r with what := "向全国人民代表大会常务委员会或者全国人民代表大会提出议案"}) == some true,
   comparison 1 (fun r => {r with what := "最终制定法律"}) == some false,
   comparison 1 (fun r => {r with who := "中华人民共和国主席"}) == some false,
   comparison 0 (fun r => {r with who := "全国人民代表大会"}) == some false,
   comparison 3 (fun r => {r with what := "统一领导全国地方各级国家行政机关的工作"}) == some false,
   comparison 5 (fun r => {r with what := "领导和管理经济工作和城乡建设"}) == some false,
   comparison 0 (fun r => {r with cond := ["未经核验的依据"]}) == none,
   comparison 1 (fun r => {r with who := ""}) == none,
   item (CnLaw.Edition.select .amended2004) stateCouncilOrgId .leadAndManageEcologicalCivilization == none,
   item (CnLaw.Edition.select .amended2018) CnLaw.Semantics.Constitution.GeneralPrinciple.powerOrgans.npcInstitution.id .makeAdministrativeRegulations == none,
   item (CnLaw.Edition.select .amended2018) stateCouncilOrgId (.submitBill stateCouncilOrgId) == none,
   firstItemBasis stateCouncilOrgId .makeAdministrativeRegulations .undetermined == .undetermined,
   comparison 7 (fun r => {r with what := r.what.replace "司法行政等" "司法行政和监察等"}) == some false,
   comparison 8 (fun r => {r with what := "同外国缔结条约和协定，管理对外事务"}) == some true,
   comparison 8 (fun r => {r with what := "管理对外事务，批准同外国缔结的条约和重要协定"}) == some false,
   comparison 9 (fun r => {r with what := "领导全国武装力量"}) == some false,
   comparison 11 (fun r => {r with what := r.what.replace "归侨和侨眷" "归侨"}) == some false,
   comparison 7 (fun r => {r with what := "领导和管理其他工作"}) == none,
   eighthItemScope (CnLaw.Edition.select .amended2004) .leadManageSupervision (fun _ _ => .undetermined) == .established,
   eighthItemScope (CnLaw.Edition.select .amended2018) .leadManageSupervision (fun _ _ => .undetermined) == .undetermined,
   eighthItemScope (CnLaw.Edition.select .amended2018) .leadManageEducation (fun _ _ => .undetermined) == .undetermined,
   lookup ⟨.registered constitution.law,"2004-03-14",.ordinary 89,"1"⟩ constitution == .unavailableEdition,
   corroborates "2023-03-13" == some true,
   corroborates "2023-03-15" == none,
   corroborates "2004-03-14" == none]


/-- 同一 Function 建模全集按版本及条文解释过滤；真实2018抽取不得读入旧版监察。 -/
@[legal_auxiliary "执行第八项职权和历史监察范围的对照"]
def functionBinding8Review (model : CnLaw.LegalModel (List Function))
    (constitution : CnLawNormVerify.Snapshot) : List Bool :=
  let compare (snapshot : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Bool :=
    (lookup model.provision snapshot).decode fun rs => do
      let [base] := rs.filter (·.quote == model.quotation) | none
      let r := edit base
      guard (r == {base with who := r.who, what := r.what} && r.kind == .power)
      guard (["国务院","全国人民代表大会"].contains r.who)
      if r.who != "国务院" then return false
      let actions ← readActions r.what
      return decide (actions.Perm model.expected)
  [model.readingCompleteness == some true,
   compare constitution id == some true,
   compare constitution (fun r => {r with what := r.what.replace "司法行政等" "司法行政和监察等"}) == some false,
   compare constitution (fun r => {r with who := "全国人民代表大会"}) == some false,
   compare {constitution with edition := "2004-03-14"} id == none,
   compare {constitution with items := []} id == none,
   !model.expected.contains .leadManageSupervision,
   functionUniverse.contains .leadManageSupervision,
   historicFunctions2004.expected.1 stateCouncilOrgId .leadManageSupervision == some 8,
   historicFunctions1982.expected.1 stateCouncilOrgId .leadManageSupervision == some 8,
   lookup historicFunctions2004.provision constitution == .unavailableEdition,
   eighthItemScopeBinding.expected .leadManageSupervision (fun _ _ => .undetermined) == .undetermined]

/-- 同一第一项原文的职权与具体依据是独立方面；配套法内联来源实际核对。 -/
@[legal_auxiliary "核对第一项依据与配套法的独立抽取"]
def firstItemBasisBindingReview (model : CnLaw.LegalModel (CnLaw.Objects.ObjectId → Function → FactStatus → FactStatus))
    (constitution legislation : CnLawNormVerify.Snapshot) : List Bool :=
  let compare (snapshot : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Bool := do
    let [support] := model.supporting | none
    let [l] ← (lookup support.provision snapshot).decode some | none
    let l := edit l
    guard (l.quote == support.quotation && l.kind == .power && l.who == "国务院" &&
      l.what == "根据宪法和法律，制定行政法规")
    let [r] ← (lookup model.provision constitution).decode (fun rs =>
      some (rs.filter (·.quote == model.quotation))) | none
    guard (r.kind == .power && r.who == "国务院" &&
      r.what == "根据宪法和法律，规定行政措施，制定行政法规，发布决定和命令")
    return [FactStatus.established,.negated,.undetermined].all fun basis =>
      model.expected stateCouncilOrgId .makeAdministrativeRegulations basis == basis
  [model.readingCompleteness == some true,
   model.provision == functionBinding1.provision && model.quotation == functionBinding1.quotation,
   compare legislation id == some true,
   compare legislation (fun r => {r with what := "制定行政法规"}) == none,
   compare {legislation with edition := "wrong-edition"} id == none,
   compare {legislation with items := []} id == none,
   model.expected stateCouncilOrgId .makeAdministrativeRegulations .undetermined == .undetermined,
   model.expected CnLaw.Semantics.Constitution.GeneralPrinciple.powerOrgans.npcInstitution.id .makeAdministrativeRegulations .established == .negated]

end CnLaw.Semantics.Constitution.CouncilFunctions
end
