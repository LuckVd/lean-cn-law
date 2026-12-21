import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Personnel
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeLists
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteePersonnel
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeDecisions
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeDistinctions
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeReview
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeWork
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.DeputyMandate
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.DeputyProtection
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.MotionsAndQuestions
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.LocalLegislation
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.DeputiesAndPowers
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Establishment
import CnLaw.Semantics.CivilCommercial.GeneralProvisions.CivilTimeLimits
import CnLaw.Semantics.CivilCommercial.GeneralProvisions.PrescriptionSuspensionWindow
import CnLaw.Semantics.Shared.ComparisonConditions
import CnLaw.Semantics.Shared.StatutoryTimePeriodBridge
import CnLaw.Semantics.Constitution.StateInstitutions.Presidency
import CnLaw.Semantics.Constitution.StateInstitutions.CentralMilitaryCommission
import CnLaw.Kernel.InterpretiveAuthority
import CnLaw.Semantics.Constitutional.Organization.Authority
import CnLaw.Semantics.Shared.OpenEnumeration
import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeLegislation
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Congress
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.ListedPowers
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.LegislativePowers
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Personnel
import CnLaw.Kernel.Interpretation

/-! 人工核对的具体法源证明与回归。生成入口保留这些审查过的原始证明。 -/

section
/-! Local #1023 pilot. Only this test imports both libraries.
The edition is explicitly declared by the caller's checked dataset adapter, not inferred
from Sec.id. A shared position retrieves candidates; it never asserts equivalent meaning.
-/
namespace NormSemanticsPilot

open CnLaw

def defenseEvidence : CnLawNormVerify.EvidenceRow Bool :=
  ⟨{kind := .right, who := "义务人", what := "可以提出不履行义务的抗辩", cond := ["诉讼时效期间届满"],
    quote := "诉讼时效期间届满的，义务人可以提出不履行义务的抗辩。"}, true⟩


#guard civilCode.edition == "2020-05-28"

def art192p1 : CnLaw.LawSource.Provision := ⟨.registered civilCode.law, civilCode.edition, ⟨192, 0⟩, "1"⟩
def art192p2 : CnLaw.LawSource.Provision := ⟨.registered civilCode.law, civilCode.edition, ⟨192, 0⟩, "2"⟩
def art194p1 : CnLaw.LawSource.Provision := ⟨.registered civilCode.law, civilCode.edition, ⟨194, 0⟩, "1"⟩
def art194p2 : CnLaw.LawSource.Provision := ⟨.registered civilCode.law, civilCode.edition, ⟨194, 0⟩, "2"⟩
def kinds : Lookup → Option (List NKind)
  | .found rs => some (rs.map Norm.kind)
  | _ => none

private def decodeBaselineDefense := CnLawNormVerify.decodeReviewed [defenseEvidence]

#guard CnLawNormVerify.decodeReviewed [defenseEvidence,defenseEvidence] [defenseEvidence.record] == none
#guard decodeBaselineDefense [{defenseEvidence.record with exc := ["待核例外"]}] == none

example : (lookup art192p1 civilCode).agreesWith decodeBaselineDefense
    (decide (CnLaw.Semantics.CivilTimeLimits.afterExpiry false false = .defenseAvailable)) = some true := by
  simp only [art192p1, lookup, civilCode, CnLawNational.N.CivilCommercial.S001.items, List.filter_append]
  rfl

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

-- These tests search by the provision, never by generated item number.
example : kinds (lookup art192p1 civilCode) = some [.right] := by decide
example : kinds (lookup art192p2 civilCode) = some [.prohibition, .prohibition] := by decide
example : kinds (lookup art194p2 civilCode) = some [.procedure] := by decide
example : lookup { art192p1 with edition := "missing-edition" } civilCode =
    .unavailableEdition := by decide
example : lookup { art192p1 with paragraph := "222" } civilCode =
    .missingPosition := by decide

-- Preserving an open-list marker in text does not make it a typed condition.
example : (match lookup art194p1 civilCode with
  | .found [r] => r.cond.contains "因不可抗力等障碍不能行使请求权"
  | _ => false) = true := by decide

-- Use the actual after-expiry model directly; do not define a second general Rule.
open CnLaw.Semantics.CivilTimeLimits (afterExpiry)

theorem baselineDefense_certified : afterExpiry false false = .defenseAvailable :=
  rfl

theorem barRecovery_certified (agreed : Bool) :
    afterExpiry agreed true = .noRecoveryOfPerformance := rfl

theorem barDefense_under_case_split : afterExpiry true false = .agreementBarsDefense := rfl

theorem noLimitationsDefense_certified (performed : Bool) :
    afterExpiry true performed ≠ .defenseAvailable := by
  cases performed <;> decide

-- The one-outcome enum prioritizes recovery when both facts hold.
theorem barDefense_not_certified_by_outcome_alone :
    afterExpiry true true ≠ .agreementBarsDefense := by decide

-- Art. 194(2): reuse the actual theorem; a 180-day offset does not model every
-- six-calendar-month interval (e.g. 11 March to 11 September totals 184 days).
example : CnLaw.Semantics.PrescriptionSuspensionWindow.effectiveExpiry ⟨0, 210, some ⟨100, some 1000⟩⟩ =
    some (1000 + 180) := CnLaw.Semantics.PrescriptionSuspensionWindow.art194_expiry_after_clearing 0 210 100 1000 (by decide)

example : (31 + 30 + 31 + 30 + 31 + 31 : Nat) ≠ CnLaw.Semantics.PrescriptionSuspensionWindow.sixMonthsDays := by decide

end NormSemanticsPilot
end

section
/-! One cross-provision fixture, not a global Norm-to-theorem registry.
A source match and a manually reviewed proof scope are deliberately distinct. -/
namespace NormSemanticsPilot.CrossProvision

open CnLaw
open CnLaw.Semantics.CivilTimeLimits (Calendar lastDay ordinaryClaimDeadline timely_demand_restarts)

inductive Facet where
  | ordinaryThreeYearPeriod
  | knowledgeDate
  | twentyYearCeiling
  | timelyHolderDemand
  | specialLimitationRule
  | courtGrantedExtension
  | otherInterruptionGrounds
  deriving DecidableEq, Repr

structure ReviewedScope where
  anchor : CnLaw.LawSource.Provision
  covered : List Facet
  outsideProof : List Facet

def demandScope : List ReviewedScope :=
  [⟨⟨.registered civilCode.law, civilCode.edition, ⟨188, 0⟩, "1"⟩,
      [.ordinaryThreeYearPeriod], [.specialLimitationRule]⟩,
   ⟨⟨.registered civilCode.law, civilCode.edition, ⟨188, 0⟩, "2"⟩,
      [.knowledgeDate, .twentyYearCeiling], [.courtGrantedExtension]⟩,
   ⟨⟨.registered civilCode.law, civilCode.edition, ⟨195, 0⟩, "1"⟩,
      [.timelyHolderDemand], [.otherInterruptionGrounds]⟩]

-- These three real anchors each contribute one extracted procedural rule.
-- Filter each generated chunk before concatenating the matches. This still
-- checks every chunk for duplicates without reducing the full list at once.
example : demandScope.map (fun s => kinds (lookup s.anchor civilCode)) =
    [some [.procedure], some [.procedure], some [.procedure]] := by
  simp only [demandScope, List.map_cons, List.map_nil, lookup, civilCode,
    CnLawNational.N.CivilCommercial.S001.items, List.filter_append]
  decide

def outsideProof (scope : List ReviewedScope) : List Facet :=
  scope.flatMap ReviewedScope.outsideProof

example : outsideProof demandScope =
    [.specialLimitationRule, .courtGrantedExtension, .otherInterruptionGrounds] := by decide

-- An existing production theorem supplies the result. These are synthetic,
-- caller-certified last days, not a new interpretation of the legal calendar.
private def fixtureCalendar : Calendar
  | 0, .twentyYears => some 20
  | 1, .threeYears => some 10
  | 8, .threeYears => some 24
  | _, _ => none

-- A request on day 8 is timely; the restarted ordinary end (32) is capped at 20.
theorem timely_demand_respects_original_ceiling :
    ordinaryClaimDeadline fixtureCalendar 0 1 (some 8) = some 20 := by
  have h := timely_demand_restarts (cal := fixtureCalendar) (injury := 0)
    (known := 1) (demand := 8) (ceiling := 20) (original := 11) (restarted := 32)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  simpa using h

end NormSemanticsPilot.CrossProvision
end

section
/-! Advisory Norm–Semantics alignment for PRC Civil Code Art. 194(1)–(2) using the
exact Gregorian calendar engine (`CnLaw.Kernel.TimePeriod`, #1311) via
`CnLaw.Semantics.StatutoryTimePeriodBridge` (tracking #1641).

Anchors directly to `NormSemanticsPilot.art194p1` and `NormSemanticsPilot.art194p2`
in `civilCode` (`CnLawNational.N.CivilCommercial.S001.items`, edition `2020-05-28`):
- Verifies that the extracted Art. 194(2) `Norm` carries the statutory 6-month clause
  (`满六个月`) and Art. 194(1) carries the open-list obstacle clause;
- Contrasts the legacy 180-day `calendarDay` bound (returning `none` unit mismatch under
  `Bound.disagreesAt`) with the exact 6-calendar-month bound derived from the source `Norm`
  (returning `some false` unit alignment), while `evaluateArt194Exact` proves
  `2024-03-11 → 2024-09-11 = 184 days` and preserves `.undeterminedObstacle` on unassessed
  item-(5) residuals. -/
namespace NormSemanticsPilot.ExactTimePeriod

open CnLaw
open CnLaw.TimePeriod
open CnLaw.Organization
open CnLaw.Semantics.ComparisonConditions
open CnLaw.Semantics.CivilCommercial.GeneralProvisions.StatutoryTimePeriod
open CnLaw.Semantics.StatutoryTimePeriodBridge
open CnLaw.Semantics.PrescriptionSuspensionWindow (sixMonthsDays)

private def exactSuspensionBasis : Basis :=
  ⟨"Art. 194(2), post-suspension deadline", "exact Gregorian calendar months (TimePeriod #1311)"⟩

/-- Extract the statutory 6-calendar-month bound directly from the compiled `Norm` record
at `NormSemanticsPilot.art194p2` in `civilCode` (`CnLawNational.N.CivilCommercial.S001`),
requiring exact verbatim quotation match on `自中止时效的原因消除之日起满六个月，诉讼时效期间届满。`. -/
private def art194p2NormBound : Option Bound :=
  match lookup art194p2 civilCode with
  | .found [r] =>
    if r.kind == .procedure &&
       r.quote == "自中止时效的原因消除之日起满六个月，诉讼时效期间届满。" then
      some ⟨.ge, 6, .calendarMonth, exactSuspensionBasis⟩
    else none
  | _ => none

/-- The compiled `Norm` at `NormSemanticsPilot.art194p2` in `civilCode` (`S001`) extracts
the statutory 6-calendar-month bound (`满六个月`). -/
private theorem art194p2_norm_bound_extracted :
    art194p2NormBound = some ⟨.ge, 6, .calendarMonth, exactSuspensionBasis⟩ := by
  dsimp only [art194p2NormBound, lookup, art194p2, civilCode]
  simp only [CnLawNational.N.CivilCommercial.S001.items, List.filter_append]
  rfl

/-- Comparing the source `Norm` bound extracted from `art194p2` against the legacy 180-day
`calendarDay` model returns `none` (unit mismatch), whereas comparing it against the exact
Gregorian 6-calendar-month model returns `some false` (aligned unit and threshold). -/
theorem art194p2_exact_bound_unit_aligned :
    art194p2NormBound.bind (fun src =>
      Bound.disagreesAt src ⟨.ge, sixMonthsDays, .calendarDay, exactSuspensionBasis⟩ sixMonthsDays) =
        none ∧
    art194p2NormBound.bind (fun src =>
      Bound.disagreesAt src ⟨.ge, 6, .calendarMonth, exactSuspensionBasis⟩ 6) =
        some false := by
  rw [art194p2_norm_bound_extracted]
  decide

/-- Universal divergence proof inherited directly from the shared bridge: for every valid
clearing date `c`, exact Gregorian Art. 194(2) grace expiry strictly exceeds the legacy
`c + 180` approximation. -/
theorem art194p2_exact_strictly_exceeds_legacy_180
    {sched : DaySchedule} {inp : Art194ExactInput} {c eff : Ymd}
    (hc : inp.causeCleared = some c)
    (heval : evaluateArt194Exact sched inp = .determined (.extended eff)) :
    c.toOrdinal + sixMonthsDays < eff.toOrdinal :=
  art194_exact_grace_strictly_exceeds_180_days hc heval

/-- Concrete #1641 witness anchored to `art194p1` & `art194p2`: clearing on `2024-03-11`
yields exact 6-calendar-month expiry `2024-09-11` (184 days, matching the #1641 diagnostic),
while Art. 194(1) items (1)–(4) and item (5) explicit residual remain strictly separated
(`none → .undeterminedObstacle`, `some .negated → .normal`,
`some .established → .extended ⟨2024, 9, 11⟩`). -/
theorem art194_exact_calendar_and_residual_witness :
    let sched := ReplayFixtures.weekdayFixture2000To2045.classify
    let base (listed : FactStatus) (other : Option FactStatus) : Art194ExactInput :=
      ⟨⟨2021, 5, 1⟩, ⟨2024, 5, 1⟩, ⟨2024, 5, 1⟩, ⟨2024, 2, 1⟩, some ⟨2024, 3, 11⟩,
        listed, other, .noRollover⟩
    ((⟨2024, 9, 11⟩ : Ymd).toOrdinal - (⟨2024, 3, 11⟩ : Ymd).toOrdinal = 184) ∧
    evaluateArt194Exact sched (base .established none) = .determined (.extended ⟨2024, 9, 11⟩) ∧
    evaluateArt194Exact sched (base .negated none) = .determined .undeterminedObstacle ∧
    evaluateArt194Exact sched (base .negated (some .negated)) = .determined (.normal ⟨2024, 5, 1⟩) ∧
    evaluateArt194Exact sched (base .negated (some .established)) = .determined (.extended ⟨2024, 9, 11⟩) := by
  decide

end NormSemanticsPilot.ExactTimePeriod
end

section
/-! Advisory witnesses for the Constitution as amended on 2018-03-11. The snapshot stores
enumerated powers in one paragraph; each reviewed item's full quotation identifies it. -/
namespace NormSemanticsPilot.ConstitutionAuthority

open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.ComparisonConditions (Residual)

private def itemPower (article : Nat) (index : Nat) : Option (String × String × String) :=
  let p : CnLaw.LawSource.Provision := ⟨.registered "cn_01_001", "2018-03-11", ⟨article, 0⟩, "1"⟩
  match lookup p constitution with
  | .found rules => do
    let r ← rules[index]?
    guard (r.kind == .power)
    pure (r.who, r.what, r.quote)
  | _ => none

private def constitutionPower := itemPower 67 0
private def statutePower := itemPower 67 3
private def additionalPower := itemPower 89 17

private theorem identifiedPowers :
    constitutionPower = some ("全国人民代表大会常务委员会", "解释宪法，监督宪法的实施", "（一）解释宪法，监督宪法的实施；") ∧
    statutePower = some ("全国人民代表大会常务委员会", "解释法律", "（四）解释法律；") ∧
    additionalPower = some ("国务院", "全国人民代表大会和全国人民代表大会常务委员会授予的其他职权", "（十八）全国人民代表大会和全国人民代表大会常务委员会授予的其他职权。") := by
  simp only [constitutionPower, statutePower, additionalPower, itemPower, lookup, constitution,
    CnLawNational.N.Constitution.S001.items, List.filter_append]
  exact ⟨rfl, rfl, rfl⟩

-- Only item 4 maps to the kernel's statutory-interpretation matter. Item 1 also includes
-- constitutional supervision; keep its source meaning intact.
private def statutoryMatter : Option (String × String × String) → Option InterpretiveAuthority.InterpretiveMatter
  | some ("全国人民代表大会常务委员会", "解释法律", _) => some .statuteMeaning
  | _ => none

example : statutoryMatter constitutionPower = none ∧ statutoryMatter statutePower = some .statuteMeaning := by
  rw [identifiedPowers.1, identifiedPowers.2.1]
  decide

-- Art. 89(18): the separately recorded 2021-04-29 NPCSC decision supplies the grant for this
-- particular matter, territory and term. The constitutional clause alone supplies none of them.
private def adjustmentEvidence (inZone : FactStatus) : FactStatus :=
  match evaluateProvisionWithAdjustments (fun _ => false) [] accountingLawEmpiricalWindows
      empiricalOrgs empiricalTerritories empiricalTerritoryRelations
      [(ftzAccounting2017Adj, ⟨20220501, "bookkeeping_agency_approval", inZone, []⟩)]
      "accounting_law_2017" ⟨36, 0⟩ [1] 20220501 with
  | .temporarilyAdjusted adj false =>
    if adj.adjustmentId == ftzAccounting2017Adj.adjustmentId && adj.grantor == npcscOrgId && adj.grantee == stateCouncilOrgId
    then .established else .undetermined
  | _ => .undetermined

private def otherPower (evidence : Option FactStatus) : FactStatus :=
  let residual : Residual (Option FactStatus) := .explicit (fun e => e.getD .undetermined)
  match additionalPower, resolveOrgAt empiricalOrgs ftzAccounting2017Adj.grantee 20220501 with
  | some (who, _, _), .active org =>
    if who == org.name then residual.assess .negated evidence else .undetermined
  | _, _ => .undetermined

example : otherPower (some (adjustmentEvidence .established)) = .established := by
  unfold otherPower
  rw [identifiedPowers.2.2]
  unfold adjustmentEvidence
  rw [ftz_2021_empirical_accounting_two_editions_and_isolation.2.2.2.2.2.1]
  rfl
example : otherPower (some (adjustmentEvidence .undetermined)) = .undetermined := by
  unfold otherPower
  rw [identifiedPowers.2.2]
  decide
example : otherPower none = .undetermined := by
  unfold otherPower
  rw [identifiedPowers.2.2]
  rfl

end NormSemanticsPilot.ConstitutionAuthority
end

section
/-! Advisory witnesses for the Constitution as amended on 2018-03-11. The snapshot stores
enumerated powers in one paragraph; each reviewed item's full quotation identifies it. -/
namespace NormSemanticsPilot.ConstitutionSemantics

open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution

def art34 : CnLaw.LawSource.Provision := ⟨.registered constitution.law, constitution.edition, ⟨34, 0⟩, "1"⟩

#guard (lookup art34 constitution).decode (fun rs => some (rs.map Norm.kind)) == some [.right]

-- 同一自定义键即使恰与真实 ID 相同，也不得静默转成已经登记。
#guard lookup {art34 with law := .pending "cn_01_001" "中华人民共和国宪法"} constitution == .unregisteredLaw
#guard (lookup {art34 with law := .pending "cn_01_001" "中华人民共和国宪法"} constitution).decode some == none
#guard (lookup {art34 with law := .registered "cn_01_001"} constitution).decode (fun rs => some (rs.map Norm.kind)) == some [.right]


private def itemPower (article : Nat) (index : Nat) : Option (String × String × String) :=
  let p : CnLaw.LawSource.Provision := ⟨.registered "cn_01_001", "2018-03-11", ⟨article, 0⟩, "1"⟩
  match lookup p constitution with
  | .found rules => do
    let r ← rules[index]?
    guard (r.kind == .power)
    pure (r.who, r.what, r.quote)
  | _ => none

/-- 第57、58条的不同记录与有方向的机关关系。通用适配器负责选取唯一吻合的证据。 -/
def legislatureRecords : List (CnLawNormVerify.EvidenceRow (OrgId × OrgId)) :=
  [⟨{kind := .definition, who := "中华人民共和国全国人民代表大会",
      what := "是最高国家权力机关；它的常设机关是全国人民代表大会常务委员会",
      quote := "中华人民共和国全国人民代表大会是最高国家权力机关。它的常设机关是全国人民代表大会常务委员会。"},
    (npcscOrgId, npcOrgId)⟩,
   ⟨{kind := .power, who := "全国人民代表大会和全国人民代表大会常务委员会", what := "行使国家立法权",
      quote := "全国人民代表大会和全国人民代表大会常务委员会行使国家立法权。"}, (npcOrgId, npcscOrgId)⟩]


private def decodeLegislature := CnLawNormVerify.decodeReviewed legislatureRecords

private def legislatureSource (article : Nat) :=
  lookup ⟨.registered constitution.law, constitution.edition, ⟨article, 0⟩, "1"⟩ constitution

private def legislatureEvidence (article : Nat) :=
  (legislatureSource article).decode decodeLegislature

example : (legislatureSource 57).agreesWith decodeLegislature
    (npcOrgId, npcscOrgId) = some false ∧
    (legislatureSource 58).agreesWith decodeLegislature
    (npcOrgId, npcscOrgId) = some true := by
  simp only [legislatureSource, lookup, constitution, CnLawNational.N.Constitution.S001.items,
    List.filter_append]
  exact ⟨rfl, rfl⟩

private theorem legislatureEvidence_at :
    legislatureEvidence 57 = some (npcscOrgId, npcOrgId) ∧
    legislatureEvidence 58 = some (npcOrgId, npcscOrgId) := by
  simp only [legislatureEvidence, legislatureSource, lookup, constitution, CnLawNational.N.Constitution.S001.items,
    List.filter_append]
  exact ⟨rfl, rfl⟩

-- Relate the decoded Norm directly to the public model. Article 57 has directed
-- roles; Article 58 specifies both holders without distinguishing their order.
example : (∀ s p, legislatureEvidence 57 = some (s, p) ↔ isStandingOrganOf s p) ∧
    (∀ actor, (legislatureEvidence 58).any (fun (a, b) => actor == a || actor == b) = true ↔
      exercisesStateLegislativePower actor) := by
  rw [legislatureEvidence_at.1, legislatureEvidence_at.2]
  change (∀ s p, some (npcscOrgId, npcOrgId) = some (s, p) ↔ _) ∧
    (∀ actor, (actor == npcOrgId || actor == npcscOrgId) = true ↔ _)
  constructor
  · intro s p
    simp only [Option.some.injEq, Prod.mk.injEq, isStandingOrganOf, highestOrganOfStatePower, orgIdOfBody]
    exact and_congr eq_comm eq_comm
  · intro actor
    simp [stateLegislativePower_iff]

private def constitutionPower := itemPower 67 (StandingCommitteeFunction.interpretConstitution.item - 1)
private def statutePower := itemPower 67 (StandingCommitteeFunction.interpretStatute.item - 1)
private def additionalPower := itemPower 89 17

private theorem identifiedPowers :
    constitutionPower = some ("全国人民代表大会常务委员会", "解释宪法，监督宪法的实施", "（一）解释宪法，监督宪法的实施；") ∧
    statutePower = some ("全国人民代表大会常务委员会", "解释法律", "（四）解释法律；") ∧
    additionalPower = some ("国务院", "全国人民代表大会和全国人民代表大会常务委员会授予的其他职权", "（十八）全国人民代表大会和全国人民代表大会常务委员会授予的其他职权。") := by
  simp only [constitutionPower, statutePower, additionalPower, itemPower, lookup, constitution,
    CnLawNational.N.Constitution.S001.items, List.filter_append]
  exact ⟨rfl, rfl, rfl⟩

-- Exact date-specific organization record for a reviewed candidate; an unrecognized name
-- requires review. The source alone supplies neither the legal grant nor the case facts.
private def actorEvidence (power : Option (String × String × String)) (candidate : OrgId)
    (day : Nat) : FactStatus :=
  match power, resolveOrgAt empiricalOrgs candidate day with
  | some (who, _, _), .active record =>
    match empiricalOrgs.filter (fun r => r.name == who && r.activeOn day) with
    | [identified] => FactStatus.ofBool (identified.org == record.org)
    | _ => .undetermined
  | _, _ => .undetermined

example : actorEvidence (some ("未核实的机关名称", "", "")) npcscOrgId 20180311 = .undetermined := by
  decide

private def compareArt67 (power : Option (String × String × String)) (actor : OrgId)
    (f : StandingCommitteeFunction) : FactStatus :=
  let scope := match power with
    | some (_, what, _) => FactStatus.ofBool (what == match f with
      | .interpretStatute => "解释法律"
      | .interpretConstitution | .superviseImplementation => "解释宪法，监督宪法的实施")
    | none => .undetermined
  letI : Decidable (holdsArt67Function actor f) := by unfold holdsArt67Function; infer_instance
  (actorEvidence power actor 20180311).and
    ((FactStatus.ofBool (decide (holdsArt67Function actor f))).and scope)

example : compareArt67 statutePower npcscOrgId .interpretStatute = .established ∧
    compareArt67 constitutionPower npcscOrgId .interpretConstitution = .established ∧
    compareArt67 constitutionPower npcscOrgId .superviseImplementation = .established ∧
    compareArt67 constitutionPower npcscOrgId .interpretStatute = .negated ∧
    compareArt67 statutePower stateCouncilOrgId .interpretStatute = .negated ∧
    compareArt67 none npcscOrgId .interpretStatute = .undetermined := by
  rw [identifiedPowers.1, identifiedPowers.2.1]
  decide

example : holdsArt67Function npcscOrgId .interpretStatute ∧
    ¬ holdsArt67Function stateCouncilOrgId .interpretStatute := by
  simp only [holdsArt67Function_iff]
  decide

private def caseResult (inZone : FactStatus) (matter := "bookkeeping_agency_approval") : CaseApplicability :=
  evaluateProvisionWithAdjustments (fun _ => false) [] accountingLawEmpiricalWindows
      empiricalOrgs empiricalTerritories empiricalTerritoryRelations
      [(ftzAccounting2017Adj, ⟨20220501, matter, inZone, []⟩)]
      "accounting_law_2017" ⟨36, 0⟩ [1] 20220501

private def compareArt89 (power : Option (String × String × String))
    (evidence : Option FactStatus) : FactStatus :=
  let scope := match power with
    | some (_, what, _) => FactStatus.ofBool (what == "全国人民代表大会和全国人民代表大会常务委员会授予的其他职权")
    | none => .undetermined
  (actorEvidence power stateCouncilOrgId 20220501).and (scope.and (art89OtherPower evidence))

example : compareArt89 additionalPower (some (art89AdjustmentEvidence (caseResult .established))) =
    .established := by
  rw [identifiedPowers.2.2]
  unfold caseResult
  rw [ftz_2021_empirical_accounting_two_editions_and_isolation.2.2.2.2.2.1]
  rfl

example : compareArt89 additionalPower (some (art89AdjustmentEvidence (caseResult .undetermined))) =
    .undetermined := by
  rw [identifiedPowers.2.2]
  unfold caseResult
  rw [ftz_2021_empirical_accounting_two_editions_and_isolation.2.2.2.2.2.2.2.1]
  rfl

example : compareArt89 additionalPower none = .undetermined ∧
    compareArt89 additionalPower (some (art89AdjustmentEvidence (caseResult .established "other"))) =
      .undetermined ∧
    compareArt89 statutePower (some .established) = .negated := by
  rw [identifiedPowers.2.2, identifiedPowers.2.1]
  decide

-- Item (17) also identifies the State Council, but concerns a different power.
example : compareArt89 (itemPower 89 16) (some .established) = .negated := by
  simp only [itemPower, lookup, constitution, CnLawNational.N.Constitution.S001.items, List.filter_append]
  rfl

end NormSemanticsPilot.ConstitutionSemantics
end

section
namespace NormSemanticsPilot.CommitteeLegislationFixtures
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.CommitteeLegislation

private def lines67 := ["（一）解释宪法，监督宪法的实施；",
  "（二）制定和修改除应当由全国人民代表大会制定的法律以外的其他法律；",
  "（三）在全国人民代表大会闭会期间，对全国人民代表大会制定的法律进行部分补充和修改，但是不得同该法律的基本原则相抵触；",
  "（四）解释法律；"]

private def firstFour (text : String) :=
  (((text.splitOn "\n").dropWhile (!·.startsWith "第六十七条")).drop 1).take 4
#guard firstFour (include_str "../corpus/constitution-history/edition-2018.txt") == lines67
#guard firstFour (include_str "../corpus/constitution-history/edition-2004.txt") == lines67

private def record (index : Nat) (edit : Norm → Norm) : Option Norm := do
  let line ← lines67[index]?
  let rs ← (lookup ⟨.registered constitution.law, constitution.edition, ⟨67,0⟩, "1"⟩ constitution).decode some
  let [n] := rs.filter (·.quote == line) | none
  let r := edit n
  guard (r.kind == .power && r.quote == line && r.refs.isEmpty && r.scope.isEmpty &&
    r.amt.isEmpty && r.when.isEmpty)
  return r

private def actor (s : String) : Option OrgId :=
  if s == "全国人民代表大会常务委员会" then some npcscOrgId
  else if s == "全国人民代表大会" then some npcOrgId else none

open CnLaw.Semantics.Constitution in
private def interpreted (index : Nat) (edit : Norm → Norm) : Option Bool := do
  let r ← record index edit
  let who ← actor r.who
  guard (r.exc.isEmpty && r.cond.isEmpty)
  let fs : List StandingCommitteeFunction ←
    if r.what == "解释宪法，监督宪法的实施" || r.what == "监督宪法的实施，解释宪法"
    then some [.interpretConstitution,.superviseImplementation]
    else if r.what == "解释法律" then some [.interpretStatute]
    else none
  return fs.all fun f => who == npcscOrgId && f.item == index + 1

#guard interpreted 0 id == some true
#guard interpreted 3 id == some true
#guard interpreted 0 (fun r => {r with what := "监督宪法的实施，解释宪法"}) == some true
#guard interpreted 3 (fun r => {r with what := "解释宪法，监督宪法的实施"}) == some false
#guard interpreted 0 (fun r => {r with who := ""}) == none

private def second (edit : Norm → Norm) : Option Bool := do
  let r ← record 1 edit
  let who ← actor r.who
  guard (r.exc.isEmpty && r.cond.isEmpty)
  let isOther ← if r.what == "制定和修改除应当由全国人民代表大会制定的法律以外的其他法律" then some true
    else if r.what == "制定和修改应当由全国人民代表大会制定的法律" then some false else none
  return [true,false].all fun reserved => [Action.enact,.amend,.supplement].all fun a =>
    FactStatus.ofBool (who == npcscOrgId && a != .supplement && reserved != isOther) ==
      otherLaw npcscOrgId a (.ofBool reserved)

private def third (edit : Norm → Norm) : Option Bool := do
  let r ← record 2 edit
  let who ← actor r.who
  guard (r.what == "在全国人民代表大会闭会期间，对全国人民代表大会制定的法律进行部分补充和修改" &&
    r.exc == ["不得同该法律的基本原则相抵触"])
  let requiresRecess ← if r.cond == ["在全国人民代表大会闭会期间"] then some true
    else if r.cond == ["在全国人民代表大会开会期间"] then some false else none
  let bs := [true,false]
  return bs.all fun enacted => bs.all fun part => bs.all fun recess => bs.all fun conflict =>
    [Action.enact,.amend,.supplement].all fun a =>
      FactStatus.ofBool (who == npcscOrgId && a != .enact && enacted && part &&
        recess == requiresRecess && !conflict) ==
        npcLawChange npcscOrgId a (.ofBool enacted) (.ofBool part) (.ofBool recess) (.ofBool conflict)

#guard second id == some true
#guard second (fun r => {r with what := "制定和修改应当由全国人民代表大会制定的法律"}) == some false
#guard second (fun r => {r with who := "全国人民代表大会"}) == some false
#guard third id == some true
#guard third (fun r => {r with cond := ["在全国人民代表大会开会期间"]}) == some false
#guard third (fun r => {r with cond := []}) == none
#guard third (fun r => {r with exc := []}) == none
#guard npcLawChange npcscOrgId .supplement .established .established .established .undetermined == .undetermined
#guard otherLaw npcscOrgId .enact .undetermined == .undetermined

open CnLaw.Semantics.Constitution in
private def compareStandingItem (model : CnLaw.LegalModel (List StandingCommitteeFunction))
    (snapshot : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Bool := do
  let rs ← (lookup model.provision snapshot).decode some
  let [n] := rs.filter (·.quote == model.quotation) | none
  let r := edit n
  guard (r.quote == model.quotation && r.kind == .power && r.cond.isEmpty &&
    r.exc.isEmpty && r.scope.isEmpty && r.refs.isEmpty && r.amt.isEmpty && r.when.isEmpty)
  let who ← actor r.who
  let fs : List StandingCommitteeFunction ← match r.what with
    | "解释宪法，监督宪法的实施" | "监督宪法的实施，解释宪法" =>
      some [.interpretConstitution,.superviseImplementation]
    | "解释宪法" => some [.interpretConstitution]
    | "监督宪法的实施" => some [.superviseImplementation]
    | "解释法律" => some [.interpretStatute]
    | "解释宪法，解释法律" => some [.interpretConstitution,.interpretStatute]
    | _ => none
  return who == npcscOrgId && decide (fs.Perm model.expected)

open CnLaw.Semantics.Constitution in
def _root_.CnLaw.Semantics.Constitution.standingItem1BindingReview
    (model : CnLaw.LegalModel (List StandingCommitteeFunction))
    (snapshot : CnLawNormVerify.Snapshot) : List Bool :=
  let check := compareStandingItem model snapshot
  [check id == some true,
   check (fun r => {r with what := "监督宪法的实施，解释宪法"}) == some true,
   check (fun r => {r with what := "解释宪法"}) == some false,
   check (fun r => {r with what := "监督宪法的实施"}) == some false,
   check (fun r => {r with what := "解释宪法，解释法律"}) == some false,
   check (fun r => {r with who := "全国人民代表大会"}) == some false,
   check (fun r => {r with what := ""}) == none,
   check (fun r => {r with cond := ["另有条件"]}) == none,
   compareStandingItem model {snapshot with items := []} id == none]

open CnLaw.Semantics.Constitution in
def _root_.CnLaw.Semantics.Constitution.standingItem4BindingReview
    (model : CnLaw.LegalModel (List StandingCommitteeFunction))
    (snapshot : CnLawNormVerify.Snapshot) : List Bool :=
  let check := compareStandingItem model snapshot
  [check id == some true,
   check (fun r => {r with what := "解释宪法"}) == some false,
   check (fun r => {r with what := "解释宪法，监督宪法的实施"}) == some false,
   check (fun r => {r with who := ""}) == none,
   compareStandingItem model {snapshot with items := []} id == none]

private def reviewedLegislationRow (anchor : CnLaw.LawSource.Provision) (quote : String)
    (data : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Norm := do
  let rs ← (lookup anchor data).decode some
  let [n] := rs.filter (·.quote == quote) | none
  let r := edit n
  guard (r.quote == quote && r.kind == .power && r.scope.isEmpty && r.refs.isEmpty &&
    r.amt.isEmpty && r.when.isEmpty)
  return r

/-- Independent three-valued oracle: false absorbs unknown, and unknown is not a negative fact. -/
private def reviewedConjunction (facts : List FactStatus) : FactStatus :=
  if facts.contains .negated then .negated
  else if facts.contains .undetermined then .undetermined else .established

def _root_.CnLaw.Semantics.Constitution.CommitteeLegislation.otherLawsModelBindingReview
    (model : CnLaw.LegalModel (OrgId → Action → FactStatus → FactStatus))
    (snapshot : CnLawNormVerify.Snapshot) : List Bool :=
  let compare (data : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Bool := do
    let r ← reviewedLegislationRow model.provision model.quotation data edit
    let who ← actor r.who
    guard (r.cond.isEmpty && r.exc.isEmpty)
    let other ← match r.what with
      | "制定和修改除应当由全国人民代表大会制定的法律以外的其他法律"
      | "修改和制定除应当由全国人民代表大会制定的法律以外的其他法律" => some true
      | "制定和修改应当由全国人民代表大会制定的法律" => some false
      | _ => none
    return [npcOrgId,npcscOrgId].all fun organ => [Action.enact,.amend,.supplement].all fun action =>
      [FactStatus.established,.negated,.undetermined].all fun reserved =>
        let category := if reserved == .undetermined then .undetermined
          else FactStatus.ofBool ((reserved == .established) != other)
        model.expected organ action reserved ==
          reviewedConjunction [.ofBool (organ == who && action != .supplement), category]
  let check := compare snapshot
  [check id == some true,
   check (fun r => {r with what := r.what.replace "制定和修改" "修改和制定"}) == some true,
   check (fun r => {r with what := "制定和修改应当由全国人民代表大会制定的法律"}) == some false,
   check (fun r => {r with who := "全国人民代表大会"}) == some false,
   check (fun r => {r with who := ""}) == none,
   check (fun r => {r with cond := ["在全国人民代表大会闭会期间"]}) == none,
   compare {snapshot with items := []} id == none,
   compare {snapshot with edition := "2004-03-14"} id == none]

def _root_.CnLaw.Semantics.Constitution.CommitteeLegislation.partialNpcLawAmendmentModelBindingReview
    (model : CnLaw.LegalModel (OrgId → Action → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus))
    (snapshot : CnLawNormVerify.Snapshot) : List Bool :=
  let compare (data : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Bool := do
    let r ← reviewedLegislationRow model.provision model.quotation data edit
    let org ← actor r.who
    let recess ← match r.cond with
      | ["在全国人民代表大会闭会期间"] => some true
      | ["在全国人民代表大会开会期间"] => some false
      | _ => none
    let recessText := if recess then "在全国人民代表大会闭会期间，" else "在全国人民代表大会开会期间，"
    guard (r.what.startsWith recessText)
    let (enacted,part) ← match (r.what.drop recessText.length).toString with
      | "对全国人民代表大会制定的法律进行部分补充和修改"
      | "对全国人民代表大会制定的法律进行部分修改和补充" => some (true,true)
      | "对全国人民代表大会制定的法律进行补充和修改" => some (true,false)
      | "对全国人民代表大会常务委员会制定的法律进行部分补充和修改" => some (false,true)
      | _ => none
    let forbidsConflict ← match r.exc with
      | ["不得同该法律的基本原则相抵触"] => some true
      | ["必须同该法律的基本原则相抵触"] => some false
      | _ => none
    let require (positive : Bool) (fact : FactStatus) :=
      if fact == .undetermined then .undetermined else FactStatus.ofBool ((fact == .established) == positive)
    let ts := [FactStatus.established,.negated,.undetermined]
    return [npcOrgId,npcscOrgId].all fun who => [Action.enact,.amend,.supplement].all fun action =>
      ts.all fun e => ts.all fun p => ts.all fun r => ts.all fun c =>
        model.expected who action e p r c ==
          reviewedConjunction [.ofBool (who == org && action != .enact), require enacted e,
            if part then p else .established, require recess r, require (!forbidsConflict) c]
  let check := compare snapshot
  [check id == some true,
   check (fun r => {r with what := r.what.replace "补充和修改" "修改和补充"}) == some true,
   check (fun r => {r with what := r.what.replace "部分补充" "补充"}) == some false,
   check (fun r => {r with what := r.what.replace "对全国人民代表大会制定" "对全国人民代表大会常务委员会制定"}) == some false,
   check (fun r => {r with cond := ["在全国人民代表大会开会期间"], what := r.what.replace "闭会期间" "开会期间"}) == some false,
   check (fun r => {r with exc := ["必须同该法律的基本原则相抵触"]}) == some false,
   check (fun r => {r with who := "全国人民代表大会"}) == some false,
   check (fun r => {r with cond := []}) == none,
   check (fun r => {r with exc := []}) == none,
   check (fun r => {r with what := r.what.replace "闭会期间" "开会期间"}) == none,
   compare {snapshot with items := []} id == none,
   compare {snapshot with edition := "2004-03-14"} id == none]

end NormSemanticsPilot.CommitteeLegislationFixtures
end


section
/-! Dated evidence audit. The 2018 Constitution and the Electoral Law as amended
on 2020-10-17 are examined together on 2020-10-18, its first effective day. -/
namespace NormSemanticsPilot.RepresentationEvidence
open CnLaw CnLaw.Organization CnLaw.Semantics.Constitution.Congress
open CnLaw.Interpretation

private def representation := lookup ⟨.registered constitution.law, constitution.edition, ⟨59,0⟩, "1"⟩ constitution
#guard representation.decode (fun rules => do
  let [r] := rules.filter (fun r => r.kind == .duty && r.who == "各少数民族") | none
  return (r.what, r.amt, r.quote)) =
    some ("应当有适当名额的代表", "", "各少数民族都应当有适当名额的代表。")

private def minimum (rules : List Norm) : Option Nat := do
  let [r] := rules.filter (fun r => r.who == "人口特少的民族") | none
  guard (r.kind == .right && r.what == "至少应有代表一人" && r.amt == "至少一人" &&
    r.quote == "人口特少的民族，至少应有代表一人。" &&
    r.cond.isEmpty && r.exc.isEmpty && r.scope.isEmpty)
  return 1

#guard electoral.edition == "2020-10-17"

private def floorOnReviewedDay (day : Nat) : Option Nat := do
  guard (day == 20201018)
  (lookup ⟨.registered electoral.law, electoral.edition, ⟨18,0⟩, "1"⟩ electoral).decode minimum

-- This predicate evaluates only the applicable statutory floor. Qualification
-- as a very small population is externally established, as is the seat count.
private def meetsFloor (floor : Option Nat) (qualifies : FactStatus) (seats : Option Nat) : FactStatus :=
  match floor, qualifies, seats with
  | some n, .established, some k => FactStatus.ofBool (n ≤ k)
  | _, _, _ => .undetermined

#guard floorOnReviewedDay 20201018 = some 1
#guard meetsFloor (floorOnReviewedDay 20201017) .established (some 1) = .undetermined
#guard meetsFloor (floorOnReviewedDay 20201018) .undetermined (some 1) = .undetermined
#guard meetsFloor (floorOnReviewedDay 20201018) .established none = .undetermined
#guard meetsFloor (floorOnReviewedDay 20201018) .established (some 0) = .negated
#guard meetsFloor (floorOnReviewedDay 20201018) .established (some 1) = .established
#guard meetsFloor (floorOnReviewedDay 20201018) .established (some 2) = .established

-- Reverse audit of the actual public Art. 59 model. An established floor alone
-- supplies no all-things-considered assessment of appropriateness for every group.
example : ¬ minorityRepresentationSupported (fun _ : Unit => .undetermined) := by
  intro h
  cases h ()
example : minorityRepresentationSupported (fun _ : Unit => .established) := fun _ => rfl

-- The National People's Congress is the institution receiving the deputies.
-- Its Standing Committee distributes seats. The qualification for the floor
-- remains an external fact. Read the two sentences together.
open CnLaw.Semantics.OrganizationAuthority in
private def scopedFloor (edition : String) (target : Option OrgId)
    (edit : List Norm → List Norm) : Option Bool := do
  let recipient ← target
  let organ ← representation.decode fun rs => do
    let [r] := rs.filter (fun r => r.kind == .definition) | none
    guard (r.who == "全国人民代表大会" && r.what == "由省、自治区、直辖市、特别行政区和军队选出的代表组成")
    return npcOrgId
  let rules ← (lookup ⟨.registered electoral.law, edition, ⟨18,0⟩, "1"⟩ electoral).decode (some ∘ edit)
  let [allocation] := rules.filter (fun r => r.kind == .duty) | none
  guard (rules.length == 2 && allocation.scope == "全国少数民族" &&
    allocation.who == "全国人民代表大会常务委员会" && allocation.exc.isEmpty &&
    allocation.cond.isEmpty && allocation.refs.isEmpty && allocation.when.isEmpty && allocation.amt.isEmpty &&
    allocation.what == "参照各少数民族的人口数和分布等情况，分配给各省、自治区、直辖市的人民代表大会选出全国少数民族应选全国人民代表大会代表" &&
    allocation.quote == "全国少数民族应选全国人民代表大会代表，由全国人民代表大会常务委员会参照各少数民族的人口数和分布等情况，分配给各省、自治区、直辖市的人民代表大会选出。")
  let bound ← minimum rules
  guard (bound == 1)
  return organ == recipient

open CnLaw.Semantics.OrganizationAuthority in
#guard scopedFloor electoral.edition (some npcOrgId) id == some true
open CnLaw.Semantics.OrganizationAuthority in
#guard scopedFloor electoral.edition (some npcOrgId) List.reverse == some true
open CnLaw.Semantics.OrganizationAuthority in
#guard scopedFloor electoral.edition (some npcscOrgId) id == some false
open CnLaw.Semantics.OrganizationAuthority in
#guard scopedFloor "" (some npcOrgId) id == none
#guard scopedFloor electoral.edition none id == none
open CnLaw.Semantics.OrganizationAuthority in
#guard scopedFloor electoral.edition (some npcOrgId) (List.filter (fun r => r.kind != .duty)) == none

-- Art. 59(2) supplies a second actor anchor. Presiding over elections
-- and allocating seats are different functions of the same committee.
private def presiding := lookup ⟨.registered constitution.law, constitution.edition, ⟨59,0⟩, "2"⟩ constitution

private def sameCommittee (edit : Norm → Norm) : Option Bool := do
  let [chair] ← presiding.decode some | none
  guard (chair.kind == .procedure && chair.what == "主持全国人民代表大会代表的选举" &&
    chair.quote == "全国人民代表大会代表的选举由全国人民代表大会常务委员会主持。")
  let rules ← (lookup ⟨.registered electoral.law, electoral.edition, ⟨18,0⟩, "1"⟩ electoral).decode some
  let [alloc] := rules.filter (fun r => r.kind == .duty) | none
  let identify := fun name =>
    if name == "全国人民代表大会常务委员会" then some CnLaw.Semantics.OrganizationAuthority.npcscOrgId
    else if name == "全国人民代表大会" then some CnLaw.Semantics.OrganizationAuthority.npcOrgId
    else none
  let presidingActor ← identify chair.who
  let allocatingActor ← identify (edit alloc).who
  return presidingActor == Function.presideDeputyElection.holder && allocatingActor == presidingActor

#guard sameCommittee id == some true
#guard sameCommittee (fun r => {r with who := "全国人民代表大会"}) == some false
#guard sameCommittee (fun r => {r with who := ""}) == none

-- Combined projection, with the identical edited allocation record used by
-- both checks. Unreviewed duties and scope strings have no supported decoding.
open CnLaw.Semantics.OrganizationAuthority in
private def allocationRole (edition : String) (target : Option OrgId)
    (edit : Norm → Norm) : Option Bool := do
  let scopeMatches ← scopedFloor edition target (List.map (fun r => if r.kind == .duty then edit r else r))
  let sharedActor ← sameCommittee edit
  return scopeMatches && sharedActor

open CnLaw.Semantics.OrganizationAuthority in
#guard allocationRole electoral.edition (some npcOrgId) id == some true
open CnLaw.Semantics.OrganizationAuthority in
#guard allocationRole electoral.edition (some npcOrgId)
  (fun r => {r with what := "全国人民代表大会常务委员会组成人员的名额"}) == none
open CnLaw.Semantics.OrganizationAuthority in
#guard allocationRole electoral.edition (some npcOrgId)
  (fun r => {r with scope := "全国人民代表大会常务委员会"}) == none
open CnLaw.Semantics.OrganizationAuthority in
#guard allocationRole electoral.edition (some npcOrgId)
  (fun r => {r with what := "全国人民代表大会常务委员会组成人员的名额", scope := "全国人民代表大会常务委员会"}) == none
open CnLaw.Semantics.OrganizationAuthority in
#guard allocationRole "" (some npcOrgId) id == none
open CnLaw.Semantics.OrganizationAuthority in
#guard allocationRole electoral.edition (some npcscOrgId) id == some false

end NormSemanticsPilot.RepresentationEvidence
end

section
/-! 2023年《立法法》第105条第1款。全国性法律就同一事项的新一般规定与旧特别规定不一致且
不能确定如何适用时的裁决权限。此为法定职权，无委托或地方辖区要件。
固定核查日为本版施行日；个案事实由调用者提供。 -/
namespace NormSemanticsPilot.OrganizationAuthority

open CnLaw CnLaw.Organization CnLaw.Semantics.Legislation CnLaw.Semantics.OrganizationAuthority

private def legislationEffectiveDay : Nat := 20230315

private def provision : CnLaw.LawSource.Provision := ⟨.registered "cn_02_035", "2023-03-13", ⟨105, 0⟩, "1"⟩

#guard !CnLawNormVerify.snapshotMatchesSource {legislation2023 with items := []}
  CnLawNational.S.Constitutional.S035.statute "2023-03-15"
#guard !CnLawNormVerify.snapshotMatchesSource {legislation2023 with items := electoral.items}
  CnLawNational.S.Constitutional.S035.statute "2023-03-15"
#guard lookup {provision with edition := "2000-03-15"} legislation2023 == .unavailableEdition

private def extractedWho : Option String :=
  match lookup provision legislation2023 with
  | .found [r] => if r.kind == .power then some r.who else none
  | _ => none

private theorem source_actor : extractedWho = some "全国人民代表大会常务委员会" := by
  simp only [extractedWho, lookup, provision, legislation2023, CnLawNational.N.Constitutional.S035.items,
    List.filter_append]
  decide

-- The source-side identification is specific to this reviewed paragraph and edition.
-- Require the exact actor on the active official record; no alias or substring search.
private def sourceActor : Option OrgId :=
  match resolveOrgAt empiricalOrgs npcscOrgId legislationEffectiveDay, extractedWho with
  | .active rec, some who => if rec.name == who then some rec.org else none
  | _, _ => none

private theorem source_identified : sourceActor = some npcscOrgId := by
  unfold sourceActor
  rw [source_actor]
  decide

private def modelActor (route : Outcome) : Option OrgId :=
  match route with
  | .refer a => orgIdOfConflictAuthority a
  | _ => none

private def expectedActor := modelActor (referral (some .oldSpecialNewGeneralLaws))

private inductive Finding where
  | supported | authorityUnresolved | differentActors | actorUnresolved
  deriving DecidableEq

-- Identity compares the two identified actors. Authority evidence comes independently
-- from the existing referral model on supplied facts; missing facts remain open.
private def compareActors (source modeled : Option OrgId) (evidence : Outcome) : Finding :=
  match source, modeled with
  | some a, some b =>
    if a != b then .differentActors
    else if modelActor evidence == some b then .supported else .authorityUnresolved
  | _, _ => .actorUnresolved

private def establishedRoute :=
  art105Laws true true true ⟨some .left, some .right⟩

example : compareActors sourceActor expectedActor establishedRoute = .supported := by
  rw [source_identified]
  decide

example : compareActors sourceActor expectedActor (referral none) = .authorityUnresolved := by
  rw [source_identified]
  decide

-- Negative control: substitute the State Council from the existing administrative-regulation
-- route for the actor of paragraph 1. This tests distinct IDs, not a reported extraction error.
example : compareActors sourceActor (modelActor (referral (some .oldSpecialNewGeneralAdmin)))
    establishedRoute = .differentActors := by
  rw [source_identified]
  decide

end NormSemanticsPilot.OrganizationAuthority
end

section
/-! 第95条原有核验及第96条第二款的审核词项。模型作者不操作 Norm 字段。 -/
namespace CnLaw.Semantics.Constitution.LocalOrgans
open CnLaw CnLaw.Organization
/-! ## Norm–Semantics 对照接口
输入为调用方按版本、条款定位的记录；这里仅核验其字段及语义。 -/

def compareUnits (autonomous : Bool) (base r : CnLaw.Norm) : Option Bool := do
  guard (r == {base with who := r.who} && r.kind == .other &&
    r.what == (if autonomous then "设立自治机关；自治机关的组织和工作根据宪法第三章第五节、第六节规定的基本原则由法律规定"
      else "设立人民代表大会和人民政府"))
  CnLawNormVerify.compareEnumeration (r.who.splitOn "、") unitFromText
    (if autonomous then autonomousUnits else unitsInFirstParagraph)

def compareReferencedPrinciples (base r : CnLaw.Norm) : Option Bool := do
  guard (r == {base with what := r.what} && r.kind == .other)
  let sections ← match r.what with
    | "设立自治机关；自治机关的组织和工作根据宪法第三章第五节、第六节规定的基本原则由法律规定" => some [5,6]
    | "设立自治机关；自治机关的组织和工作根据宪法第三章第五节规定的基本原则由法律规定" => some [5]
    | _ => none
  return decide (sections.Perm autonomousPrincipleSections)

private def standingTemplate : Norm :=
  {kind := .other, who := "县级以上的地方各级人民代表大会", what := "设立常务委员会",
    quote := "县级以上的地方各级人民代表大会设立常务委员会。"}

private def standingPhrases : List (String × List Level) :=
  [("县级以上的地方各级人民代表大会", [.county,.aboveCounty]),
   ("高于县级的地方各级人民代表大会", [.aboveCounty]),
   ("地方各级人民代表大会", [.belowCounty,.county,.aboveCounty])]

/-- 审核侧，仅对已核定表述比较，不把抽取结构交给模型作者。 -/
def standingCommitteeScopeReview (model : CnLaw.LegalModel (List Level))
    (source : CnLawNormVerify.Snapshot) : List Bool :=
  let binding := model
  let compare := CnLawNormVerify.compareReviewedScope binding standingTemplate standingPhrases
  let input := CnLawNormVerify.lookup binding.provision source
  let edit (f : Norm → Norm) : Option Bool := do
    let [r] ← input.decode some | none
    compare (.found [f r])
  [compare input == some true,
   edit id == some true,
   edit (fun r => {r with who := "高于县级的地方各级人民代表大会"}) == some false,
   edit (fun r => {r with who := "地方各级人民代表大会"}) == some false,
   edit (fun r => {r with who := "待核层级"}) == none,
   edit (fun r => {r with exc := ["待核例外"]}) == none,
   edit (fun r => {r with scope := "待核范围"}) == none,
   compare (CnLawNormVerify.lookup binding.provision {source with items := []}) == none,
   compare .unreadPosition == none,
   compare (CnLawNormVerify.lookup binding.provision {source with edition := "missing-edition"}) == none,
   binding.readingCompleteness == some true,
   ({binding with reading := {binding.reading with methods := []}}).readingCompleteness == some false,
   ({binding with reading := {binding.reading with source := {binding.reading.source with quotation := ""}}}).readingCompleteness == some false,
   ({binding with reading := {binding.reading with conclusion := ""}}).readingCompleteness == some false]

def compareRoles (r p : CnLaw.Norm) : Option Bool := do
  guard (r.what == "组织由法律规定" && r.who == "地方各级人民代表大会和地方各级人民政府" &&
    p.kind == .definition && p.who == "地方各级人民代表大会" && p.what == "是地方国家权力机关")
  return organOfLocalStatePower == .congress && statutoryMatters .congress == [.organization] &&
    statutoryMatters .government == [.organization] && statutoryMatters .autonomousOrgan == [.organization,.work]

/-! ## 真实抽取回归（参数化） -/
open NormSemanticsPilot (lookup)

def establishmentRegressions (constitution : CnLawNormVerify.Snapshot)
    (edition_1982 edition_2004 edition_2018 : String) : List Bool :=
  let row (a : Nat) (p : String) : Option Norm := do
    let [r] ← (lookup ⟨.registered constitution.law,constitution.edition,⟨a,0⟩,p⟩ constitution).decode some | none
    return r
  let anchored (text sep : String) := Id.run do
    let mut expected := []
    for (a,p,h) in [(95,"1","第九十五条"),(95,"2",""),(95,"3",""),(96,"1","第九十六条"),(96,"2","")] do
      let some r := row a p | return false
      expected := expected ++ [(if h.isEmpty then "" else h ++ sep) ++ r.quote]
    return ((text.splitOn "\n").dropWhile (!·.startsWith "第九十五条")).take 5 == expected
  let units (autonomous : Bool) (edit : Norm → Norm) : Option Bool := do
    let base ← row 95 (if autonomous then "3" else "1")
    compareUnits autonomous base (edit base)
  let referencedPrinciples (edit : Norm → Norm) : Option Bool := do
    let base ← row 95 "3"
    compareReferencedPrinciples base (edit base)
  let roles : Option Bool := do
    let r ← row 95 "2"
    let p ← row 96 "1"
    compareRoles r p
  [anchored edition_1982 "　",
   anchored edition_2004 " ",
   anchored edition_2018 "　",
   units false id == some true && units true id == some true,
   units true (fun r => {r with who := "自治县、自治区、自治州"}) == some true,
   units true (fun r => {r with who := "自治区、自治州、民族乡"}) == some false,
   units false (fun r => {r with who := r.who.replace "民族乡、" ""}) == some false,
   units false (fun r => {r with who := "待核地域"}) == none,
   requiredByArt95 .ethnicTownship .government && !requiredByArt95 .ethnicTownship .autonomousOrgan,
   referencedPrinciples id == some true,
   referencedPrinciples (fun r => {r with what := r.what.replace "、第六节" ""}) == some false,
   referencedPrinciples (fun r => {r with what := ""}) == none,
   requiresStandingCommittee .congress none == .undetermined,
   requiresStandingCommittee .government (some .county) == .negated,
   roles == some true,
   lookup ⟨.registered constitution.law,"2004-03-14",⟨96,0⟩,"2"⟩ constitution == .unavailableEdition]

end CnLaw.Semantics.Constitution.LocalOrgans
end

section
namespace CnLaw.Semantics.Constitution.StateCouncil
open CnLaw CnLaw.Semantics.OrganizationAuthority
/-! ## 原文术语映射 -/

private def officeFromText : String → Option Personnel.Office
  | "总理" => some .premier
  | "副总理" | "副总理若干人" => some .vicePremier
  | "国务委员" | "国务委员若干人" => some .stateCouncillor
  | "各部部长" => some .minister
  | "各委员会主任" => some .commissionDirector
  | "审计长" => some .auditorGeneral
  | "秘书长" => some .secretaryGeneral
  | _ => none

/-! ## Norm–Semantics 对照接口
输入为调用方定位的记录。人数和实际任职另查。 -/

private def compareMembers (executive : Bool) (original r : Norm) : Option Bool := do
  guard (r == {original with what := r.what} && r.kind == .definition &&
    r.who == (if executive then "国务院常务会议" else "国务院") &&
    r.what.startsWith "由" && r.what.endsWith "组成")
  let binding := if executive then executiveCompositionBinding else councilCompositionBinding
  guard (r.quote == binding.quotation)
  let names := (((r.what.drop 1).dropEnd 2).toString).splitOn "、"
  CnLawNormVerify.compareEnumeration names officeFromText binding.expected


private def compareResponsibility (base r : Norm) : Option Bool := do
  guard (r == {base with what := r.what, kind := r.kind} && r.who == "国务院")
  let (ministry, commission) ← match r.what with
    | "实行总理负责制；各部、各委员会实行部长、主任负责制" =>
      some (Personnel.Office.minister, Personnel.Office.commissionDirector)
    | "实行总理负责制；各部、各委员会实行主任、部长负责制" =>
      some (Personnel.Office.commissionDirector, Personnel.Office.minister)
    | _ => none
  match r.kind with
  | .other => return responsibleOffice .council == .premier && responsibleOffice .ministry == ministry &&
      responsibleOffice .commission == commission
  | .power => return false
  | _ => none

private def compareTerm (t base r : Norm) : Option Bool := do
  guard (r == {base with who := r.who})
  guard (t.who == "国务院" && t.what == "每届任期同全国人民代表大会每届任期相同" &&
    r.kind == .prohibition && r.what == "连续任职不得超过两届" && r.when == "连续任职" && r.amt == "两届")
  let offices ← (r.who.splitOn "、").mapM officeFromText
  guard (r.quote == consecutiveLimitBinding.quotation)
  return decide (offices.Perm consecutiveLimitBinding.expected) && sameTerm 5 5 && !sameTerm 5 4 && offices.all (fun o =>
    consecutiveTermsAllowed o 2 == some true && consecutiveTermsAllowed o 3 == some false) &&
    consecutiveTermsAllowed .minister 3 == none

private def compareMeeting (leader base helpers meeting : Norm) : Option Bool := do
  guard (helpers == {base with who := helpers.who})
  guard (helpers.quote == assistanceBinding.quotation)
  let actors ← (helpers.who.splitOn "、").mapM officeFromText
  return leader.kind == .power && leader.who == "总理" && leader.what == "领导国务院的工作" &&
    helpers.kind == .duty && helpers.what == "协助总理工作" && decide (actors.Perm assistanceBinding.expected) && actors.all assistsPremier &&
    meeting.kind == .power && meeting.what == "召集和主持国务院常务会议和国务院全体会议" &&
    officeFromText meeting.who == some (convenesAndPresides .executive) &&
    officeFromText meeting.who == some (convenesAndPresides .plenary)
/-! ## 真实抽取回归（参数化） -/
open NormSemanticsPilot (lookup)

private def rows (constitution : CnLawNormVerify.Snapshot) (a : Nat) (p : String) :=
  lookup ⟨.registered constitution.law, constitution.edition, ⟨a,0⟩, p⟩ constitution

private def one (constitution : CnLawNormVerify.Snapshot) (a : Nat) (p : String) : Option Norm := do
  let [r] ← (rows constitution a p).decode some | none
  return r

private def unchangedQuote (constitution : CnLawNormVerify.Snapshot) (text sep : String) := Id.run do
  let mut expected := []
  for (a,h,count) in [(85,"第八十五条",1),(86,"第八十六条",10),(87,"第八十七条",2),(88,"第八十八条",3)] do
    for i in List.range count do
      let some q := (rows constitution a (toString (i+1))).decode (fun rs => some (String.join (rs.map Norm.quote))) | return false
      expected := expected ++ [(if i == 0 then h ++ sep else "") ++ q]
  return ((text.splitOn "\n").dropWhile (!·.startsWith "第八十五条")).take expected.length == expected


/-- 真实版本数据注入；名单数量和身份比较由公开模型提供。 -/
private def members (constitution : CnLawNormVerify.Snapshot) (executive : Bool) (edit : Norm → Norm) : Option Bool := do
  let original ← if executive then one constitution 88 "2" else one constitution 86 "1"
  compareMembers executive original (edit original)

private def responsibility (constitution : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Bool := do
  let base ← one constitution 86 "9"
  compareResponsibility base (edit base)

private def termCheck (constitution : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Bool := do
  let t ← one constitution 87 "1"
  let base ← one constitution 87 "2"
  compareTerm t base (edit base)

private def meetingCheck (constitution : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Bool := do
  let [leader,base] ← (rows constitution 88 "1").decode some | none
  let meeting ← one constitution 88 "3"
  compareMeeting leader base (edit base) meeting

/-- 第86条援引法律；2024年组织法的全体会议规则须按版别核验。 -/

private def plenary (constitution : CnLawNormVerify.Snapshot) (organic : CnLawNormVerify.Snapshot) (edition : String) : Option Bool := do
  let r ← one constitution 86 "10"
  guard (r.who == "国务院" && r.what == "组织由法律规定")
  let [s] ← (lookup ⟨.registered organic.law,edition,⟨7,0⟩,"1"⟩ organic).decode some | none
  return (s.quote.splitOn "。").contains "国务院全体会议由国务院全体成员组成" &&
    (s.what.splitOn "。").contains "国务院全体会议由国务院全体成员组成"
/-- 每项返回独立的布尔结果；统一核验入口传入真实快照与版本正文。 -/
def organizationNormRegressions (constitution organic : CnLawNormVerify.Snapshot)
    (text1982 text2004 text2018 : String) : List Bool :=
  [unchangedQuote constitution text1982 "　",
   unchangedQuote constitution text2004 " ",
   unchangedQuote constitution text2018 "　",
   lookup ⟨.registered constitution.law,"2004-03-14",⟨86,0⟩,"9"⟩ constitution == .unavailableEdition,
   members constitution false id == some true && members constitution true id == some true,
   members constitution true (fun r => {r with what := "由秘书长、国务委员、副总理、总理组成"}) == some true,
   members constitution false (fun r => {r with what := r.what.replace "审计长、" ""}) == some false,
   members constitution true (fun r => {r with what := r.what.replace "秘书长" "审计长"}) == some false,
   members constitution true (fun r => {r with scope := "国务院全体会议"}) == none,
   responsibility constitution id == some true,
   responsibility constitution (fun r => {r with kind := .power}) == some false,
   responsibility constitution (fun r => {r with what := r.what.replace "部长、主任" "主任、部长"}) == some false,
   responsibility constitution (fun r => {r with what := ""}) == none,
   termCheck constitution id == some true,
   termCheck constitution (fun r => {r with who := "国务委员、总理、副总理"}) == some true,
   termCheck constitution (fun r => {r with who := "总理、副总理"}) == some false,
   termCheck constitution (fun r => {r with who := "总理、副总理、副总理"}) == some false,
   termCheck constitution (fun r => {r with who := "待核身份"}) == none,
   meetingCheck constitution id == some true,
   meetingCheck constitution (fun r => {r with who := "国务委员、副总理"}) == some true,
   meetingCheck constitution (fun r => {r with who := "国务委员"}) == some false,
   meetingCheck constitution (fun r => {r with who := "国务委员、国务委员"}) == some false,
   meetingCheck constitution (fun r => {r with who := "待核身份"}) == none,
   plenary constitution organic "2024-03-11" == some true,
   plenary constitution organic "2004-03-14" == none]


/-- 真实第86条的标题与七段内联来源独立核对，不把 Office 类型全集当组成。 -/
def councilCompositionBindingReview (model : CnLaw.LegalModel (List Personnel.Office))
    (constitution : CnLawNormVerify.Snapshot) : List Bool :=
  let fromSource (source : CnLaw.LawSource.SourceText) (snap : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Personnel.Office := do
    (lookup source.provision snap).decode fun rs => do
      let [r] := rs | none
      let r := edit r
      guard (r.quote == source.quotation && r.kind == .definition && r.who == "国务院组成人员" &&
        r.cond.isEmpty && r.exc.isEmpty && r.scope.isEmpty && r.when.isEmpty && r.amt.isEmpty && r.refs.isEmpty)
      officeFromText r.what
  let compare (sources : List CnLaw.LawSource.SourceText) (snap : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Bool := do
    let [r] ← (lookup model.provision snap).decode some | none
    guard (r.quote == model.quotation && r.kind == .definition && r.who == "国务院" &&
      r.what.startsWith "由" && r.what.endsWith "组成")
    let categories ← (((r.what.drop 1).dropEnd 2).toString.splitOn "、").mapM officeFromText
    let individual ← sources.mapM (fun source => fromSource source snap edit)
    return decide (categories.Perm model.expected) && decide (individual.Perm model.expected)
  [model.readingCompleteness == some true,
   model.supporting.length == 7,
   compare model.supporting constitution id == some true,
   compare model.supporting.reverse constitution id == some true,
   compare (model.supporting.drop 1) constitution id == some false,
   compare (model.supporting ++ model.supporting.take 1) constitution id == some false,
   compare model.supporting constitution (fun r => if r.what == "秘书长" then {r with what := "审计长"} else r) == some false,
   compare model.supporting constitution (fun r => {r with who := "全国人民代表大会"}) == none,
   compare model.supporting {constitution with items := []} id == none,
   compare model.supporting {constitution with edition := "2004-03-14"} id == none,
   !model.expected.contains .president,
   model.expected.contains .auditorGeneral]

end CnLaw.Semantics.Constitution.StateCouncil
end

section
namespace CnLaw.Semantics.Constitution.DepartmentalWork
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
/-! ## 真实抽取回归（参数化） -/
open CnLaw CnLaw.Semantics.OrganizationAuthority CnLaw.Semantics.Constitution
open DepartmentalWork
open NormSemanticsPilot (lookup)
-- 2023年立法法第91条列有更多制定规章的主体。仅就各部、委员会和两项限制交叉核对。

/-- 两法的重合范围，而非把立法法所有规章主体归入宪法明列的部门。 -/
def departmentIssuingBindingReview (binding : CnLaw.LegalModel (StateCouncil.Body → CouncilAdministration.Instrument → FactStatus → FactStatus → FactStatus))
    (constitution legislation2023 : CnLawNormVerify.Snapshot) : List Bool :=
  let basis := "根据法律和国务院的行政法规、决定、命令"
  let within := "在本部门的权限内"
  let issuing (edit : Norm → Norm) : Option Bool := do
    let [base] ← (lookup binding.provision constitution).decode some | none
    let r := edit base
    guard (r == {base with cond := r.cond} && r.quote == binding.quotation && r.kind == .power && r.who == "各部、各委员会" &&
      r.what == basis ++ "，" ++ within ++ "，发布命令、指示和规章")
    guard (decide (r.cond.Perm [basis,within]) || r.cond == [basis] || r.cond == [within])
    return [true,false].all fun b => [true,false].all fun w =>
      binding.expected .ministry .rule (.ofBool b) (.ofBool w) == .ofBool ((!r.cond.contains basis || b) && (!r.cond.contains within || w))
  let companion (snapshot : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Bool := do
    let [support] := binding.supporting | none
    let [base] ← (lookup support.provision snapshot).decode some | none
    let r := edit base
    guard (r.quote == support.quotation && r.kind == .power && r.exc.isEmpty && r.refs.isEmpty &&
      r.when.isEmpty && r.amt.isEmpty && r.scope == "本部门权限范围内")
    let rest := "中国人民银行、审计署和具有行政管理职能的直属机构以及法律规定的机构"
    let overlap ← if r.who == "国务院各部、委员会、" ++ rest || r.who == "国务院委员会、各部、" ++ rest then some true
      else if r.who == "国务院" then some false else none
    let rule ← if r.what == "制定规章" then some true else if r.what == "制定行政法规" then some false else none
    guard (decide (r.cond.Perm [basis,"在本部门的权限范围内"]))
    return overlap && rule && (issuing id == some true) &&
      [StateCouncil.Body.ministry,.commission].all fun body =>
        [true,false].all fun b => [true,false].all fun w =>
          binding.expected body .rule (.ofBool b) (.ofBool w) == .ofBool (b && w)
  [issuing id == some true,
   issuing (fun r => {r with cond := r.cond.reverse}) == some true,
   issuing (fun r => {r with cond := [basis]}) == some false,
   issuing (fun r => {r with cond := []}) == none,
   binding.expected .commission .order .established .undetermined == .undetermined,
   binding.expected .council .rule .established .established == .negated,
   companion legislation2023 id == some true,
   companion {legislation2023 with edition := "2023-03-15"} id == none,
   companion {legislation2023 with edition := "2004-03-14"} id == none,
   companion legislation2023 (fun r => {r with who := r.who.replace "各部、委员会" "委员会、各部"}) == some true,
   companion legislation2023 (fun r => {r with who := "国务院"}) == some false,
   companion legislation2023 (fun r => {r with what := "制定行政法规"}) == some false,
   companion legislation2023 (fun r => {r with scope := ""}) == none,
   companion legislation2023 (fun r => {r with quote := ""}) == none,
   companion {legislation2023 with items := []} id == none]

def departmentalWorkNormRegressions (constitution _legislation2023 : CnLawNormVerify.Snapshot)
    (edition_1982 edition_2004 edition_2018 : String) : List Bool :=
  let row (a : Nat) (p : String) : Option Norm := do
    let [r] ← (lookup ⟨.registered constitution.law,constitution.edition,⟨a,0⟩,p⟩ constitution).decode some | none
    return r
  let anchored (text sep : String) := Id.run do
    let mut expected := []
    for (a,p,h) in [(90,"1","第九十条"),(90,"2",""),(91,"1","第九十一条"),(91,"2",""),(92,"1","第九十二条")] do
      let some r := row a p | return false
      expected := expected ++ [(if h.isEmpty then "" else h ++ sep) ++ r.quote]
    return ((text.splitOn "\n").dropWhile (!·.startsWith "第九十条")).take 5 == expected
  let auditing (edit : Norm → Norm) : Option Bool := do
    let base ← row 91 "2"
    let r := edit base
    guard (r == {base with what := r.what} && r.kind == .power && r.who == "审计机关" &&
      decide (r.cond.Perm ["在国务院总理领导下","依照法律规定"]))
    let independent ← match r.what with
      | "在国务院总理领导下，依照法律规定独立行使审计监督权，不受其他行政机关、社会团体和个人的干涉" => some true
      | "在国务院总理领导下，依照法律规定经总理逐案批准行使审计监督权，不受其他行政机关、社会团体和个人的干涉" => some false
      | _ => none
    return auditLeader == .premier && independentExercise naoOrgId .established == .ofBool independent
  let accounts (edit : Norm → Norm) : Option Bool := do
    let base ← row 91 "1"
    let r := edit base
    guard (r == {base with what := r.what} && r.kind == .power && r.who == "国务院审计机关")
    let [first, second, act] := r.what.splitOn "，" | none
    guard (act == "进行审计监督")
    let decode (clause subject : String) : Option Accounts :=
      if clause == subject ++ "的财政收支" then some .budgetary
      else if clause == subject ++ "的财务收支" then some .financial else none
    let publicAccounts ← decode first "对国务院各部门和地方各级政府"
    let institutionalAccounts ← decode second "对国家的财政金融机构和企业事业组织"
    return [AuditSubject.councilDepartment,.localGovernment].all (fun s => auditedAccounts s == publicAccounts) &&
      [AuditSubject.stateFinancialInstitution,.enterpriseOrInstitution].all (fun s => auditedAccounts s == institutionalAccounts)
  let heads (edit : Norm → Norm) : Option Bool := do
    let base ← row 90 "1"
    let r := edit base
    guard (r == {base with who := r.who} && r.quote == departmentalHeadsBinding.quotation && r.kind == .duty &&
      r.what == "负责本部门的工作；召集和主持部务会议或者委员会会议、委务会议，讨论决定本部门工作的重大问题")
    let decode : String → Option Personnel.Office
      | "国务院各部部长" => some .minister
      | "各委员会主任" => some .commissionDirector
      | _ => none
    CnLawNormVerify.compareEnumeration (r.who.splitOn "、") decode
      departmentalHeadsBinding.expected
  let recessText := "全国人民代表大会闭会期间"
  let reporting (edit : Norm → Norm) : Option Bool := do
    let base ← row 92 "1"
    let r := edit base
    guard (r == {base with what := r.what} && r.kind == .duty && r.who == "国务院" && r.when == recessText)
    let qualifier := "在" ++ recessText ++ "，"
    let first := "对全国人民代表大会负责并报告工作"
    let second := "对全国人民代表大会常务委员会负责并报告工作"
    let appliesToFirst ← if r.what == first ++ "；" ++ qualifier ++ second then some false
      else if r.what == qualifier ++ first ++ "；" ++ second then some true else none
    return [Accountability.beResponsible,.reportWork].all fun duty => [true,false].all fun recess =>
      owes stateCouncilOrgId npcOrgId duty (.ofBool recess) == .ofBool (!appliesToFirst || recess) &&
      owes stateCouncilOrgId npcscOrgId duty (.ofBool recess) == .ofBool (appliesToFirst || recess)
  [anchored edition_1982 "　",
   anchored edition_2004 " ",
   anchored edition_2018 "　",
   departmentMeeting .ministry .minister .ministry .established == .established,
   departmentMeeting .commission .minister .commission .established == .negated,
   auditing id == some true,
   auditing (fun r => {r with what := r.what.replace "独立" "经总理逐案批准"}) == some false,
   auditing (fun r => {r with what := ""}) == none,
   independentExercise naoOrgId .undetermined == .undetermined,
   auditedAccounts .localGovernment == .budgetary && auditedAccounts .stateFinancialInstitution == .financial,
   accounts id == some true,
   accounts (fun r => {r with what := r.what.replace "财政收支" "财务收支"}) == some false,
   accounts (fun r => {r with what := ""}) == none,
   heads id == some true,
   heads (fun r => {r with who := "国务院各部部长"}) == some false,
   reporting id == some true,
   reporting (fun r => {r with what := "在全国人民代表大会闭会期间，对全国人民代表大会负责并报告工作；对全国人民代表大会常务委员会负责并报告工作"}) == some false,
   owes stateCouncilOrgId npcscOrgId .reportWork .undetermined == .undetermined]

end CnLaw.Semantics.Constitution.DepartmentalWork
end

section
namespace CnLaw.Semantics.Constitution.CentralMilitaryCommission
/-! 审核侧真实抽取回归。 -/
open CnLaw CnLaw.Semantics.OrganizationAuthority CnLaw.Semantics.Constitution
open CentralMilitaryCommission
open NormSemanticsPilot (lookup)


def centralMilitaryCommissionNormRegressions (constitution : CnLawNormVerify.Snapshot)
    (edition_1982 edition_2004 edition_2018 : String) : List Bool :=
  let row (a : Nat) (p : String) : Option Norm := do
    let [r] ← (lookup ⟨.registered constitution.law,constitution.edition,⟨a,0⟩,p⟩ constitution).decode some | none
    return r
  let anchored (text sep : String) := Id.run do
    let mut expected := []
    for i in List.range 8 do
      let some r := row (if i == 7 then 94 else 93) (if i == 7 then "1" else toString (i+1)) | return false
      let header := if i == 0 then "第九十三条" ++ sep else if i == 7 then "第九十四条" ++ sep else ""
      expected := expected ++ [header ++ r.quote]
    return ((text.splitOn "\n").dropWhile (!·.startsWith "第九十三条")).take 8 == expected
  let institutions (editChair : Norm → Norm) : Option Bool := do
    let leader ← row 93 "1"
    let base ← row 93 "6"
    let chair := editChair base
    let term ← row 93 "7"
    guard (leader.kind == .power && leader.what == "领导全国武装力量" && leader.who == "中华人民共和国中央军事委员会" &&
      chair == {base with what := chair.what} && chair.kind == .other && chair.who == "中央军事委员会" &&
      term.who == "中央军事委员会" && term.what == "每届任期同全国人民代表大会每届任期相同")
    let office ← match chair.what with
      | "实行主席负责制" => some Personnel.Office.militaryChair
      | "实行总理负责制" => some .premier
      | _ => none
    return leadershipHolder == .militaryCommission && responsibleOffice == office && sameTerm 5 5 && !sameTerm 4 5
  let accountable (edit : Norm → Norm) : Option Bool := do
    let base ← row 94 "1"
    let r := edit base
    guard (r == {base with what := r.what} && r.quote == responsibilityBinding.quotation && r.kind == .duty && r.who == "中央军事委员会主席" && r.what.startsWith "对")
    let (reports,suffixLength) ← if r.what.endsWith "负责并报告工作" then some (true,"负责并报告工作".length)
      else if r.what.endsWith "负责" then some (false,"负责".length) else none
    let names := ((r.what.drop 1 |>.dropEnd suffixLength).toString).splitOn "和"
    let recipients ← CnLawNormVerify.compareEnumeration names (fun s =>
      if s == "全国人民代表大会" then some npcOrgId else if s == "全国人民代表大会常务委员会" then some npcscOrgId else none)
      responsibilityBinding.expected
    let duties := if reports then [Duty.responsibility,.reporting] else [.responsibility]
    return recipients && (answerableTo .militaryChair).all fun recipient =>
      decide (duties.Perm (expressDuties .militaryChair recipient))
  [anchored edition_1982 "　",
   anchored edition_2004 " ",
   anchored edition_2018 "　",
   lookup ⟨.registered constitution.law,"2004-03-14",⟨94,0⟩,"1"⟩ constitution == .unavailableEdition,
   institutions id == some true,
   institutions (fun r => {r with what := "实行总理负责制"}) == some false,
   accountable id == some true,
   accountable (fun r => {r with what := "对全国人民代表大会常务委员会和全国人民代表大会负责"}) == some true,
   accountable (fun r => {r with what := "对全国人民代表大会负责"}) == some false,
   accountable (fun r => {r with what := r.what ++ "并报告工作"}) == some false,
   accountable (fun r => {r with what := "对某机关负责"}) == none]
/-- 第94条明列对象及义务的独立检查，核对直接模型而不是机关名称字符串的相等。 -/
def responsibilityBindingReview (model : CnLaw.LegalModel (List CnLaw.Organization.OrgId))
    (snapshot : CnLawNormVerify.Snapshot) : List Bool :=
  let duties := militaryAccountabilityModelBinding
  let compare (data : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Bool := do
    let rs ← (lookup model.provision data).decode some
    let [n] := rs.filter (·.quote == model.quotation) | none
    let r := edit n
    guard (r == {n with what := r.what} && r.kind == .duty && r.who == "中央军事委员会主席")
    guard (r.what.startsWith "对")
    let (reporting, suffix) ← if r.what.endsWith "负责并报告工作" then some (true, "负责并报告工作")
      else if r.what.endsWith "负责" then some (false, "负责") else none
    let names := ((r.what.drop 1 |>.dropEnd suffix.length).toString).splitOn "和"
    let same ← CnLawNormVerify.compareEnumeration names (fun name =>
      if name == "全国人民代表大会" then some npcOrgId
      else if name == "全国人民代表大会常务委员会" then some npcscOrgId else none) model.expected
    let expected := if reporting then [Duty.responsibility,.reporting] else [.responsibility]
    return same && model.provision == duties.provision && model.quotation == duties.quotation &&
      model.expected.all (fun recipient => decide (expected.Perm (duties.expected .militaryChair recipient)))
  [compare snapshot id == some true,
   compare snapshot (fun r => {r with what := "对全国人民代表大会常务委员会和全国人民代表大会负责"}) == some true,
   compare snapshot (fun r => {r with what := "对全国人民代表大会负责"}) == some false,
   compare snapshot (fun r => {r with what := "对全国人民代表大会和全国人民代表大会负责"}) == some false,
   compare snapshot (fun r => {r with what := r.what ++ "并报告工作"}) == some false,
   compare snapshot (fun r => {r with what := "对某机关负责"}) == none,
   compare {snapshot with items := []} id == none,
   compare {snapshot with edition := "2004-03-14"} id == none]

end CnLaw.Semantics.Constitution.CentralMilitaryCommission
end

section
namespace CnLaw.Semantics.Constitution.CommitteeDecisions
/-! 审核侧真实抽取回归。 -/
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.CommitteeDecisions
open NormSemanticsPilot (lookup)
-- Check ordering, omissions, duplications and the complete set of quotations.
-- Synthetic grant to test the reference mechanism, not evidence of an actual exercise.

private def actor (s : String) : Option OrgId :=
  if s == "全国人民代表大会常务委员会" then some npcscOrgId
  else if s == "全国人民代表大会" then some npcOrgId else none

private def readDecisionRow {α : Type} (binding : CnLaw.LegalModel α)
    (source : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Norm := do
  let rs ← (lookup binding.provision source).decode some
  let [n] := rs.filter (·.quote == binding.quotation) | none
  let r := edit n
  guard (r.quote == binding.quotation && r.kind == .power && r.amt.isEmpty && r.scope.isEmpty &&
    r.when.isEmpty && r.exc.isEmpty && r.refs.isEmpty)
  return r

def warDecisionBindingReview (binding : CnLaw.LegalModel (OrgId → Decision → FactStatus → FactStatus → FactStatus → FactStatus))
    (source : CnLawNormVerify.Snapshot) : List Bool :=
  let recess := "在全国人民代表大会闭会期间"
  let invasion := "国家遭受武装侵犯"
  let obligation := "必须履行国际间共同防止侵略的条约"
  let war (edit : Norm → Norm) : Option Bool := do
    let r ← readDecisionRow binding source edit
    let who ← actor r.who
    guard (r.quote == binding.quotation && r.what == "在全国人民代表大会闭会期间，如果遇到国家遭受武装侵犯或者必须履行国际间共同防止侵略的条约的情况，决定战争状态的宣布")
    let [closed, grounds] := r.cond | none
    guard (closed == recess)
    let alternatives ← if grounds == invasion ++ "或者" ++ obligation ||
        grounds == obligation ++ "或者" ++ invasion then some true
      else if grounds == invasion ++ "并且" ++ obligation then some false else none
    let bs := [true,false]
    return bs.all fun c => bs.all fun a => bs.all fun t =>
      binding.expected npcscOrgId .declarationOfWarState (.ofBool c) (.ofBool a) (.ofBool t) ==
        .ofBool (who == npcscOrgId && c && (if alternatives then a || t else a && t))
  [war id == some true,
   war (fun r => {r with cond := [recess,obligation ++ "或者" ++ invasion]}) == some true,
   war (fun r => {r with cond := [recess,invasion ++ "并且" ++ obligation]}) == some false,
   war (fun r => {r with cond := r.cond.drop 1}) == none,
   binding.expected npcscOrgId .declarationOfWarState .established .negated .undetermined == .undetermined,
   war (fun r => {r with who := "全国人民代表大会"}) == some false,
   readDecisionRow binding {source with items := []} id == none,
   readDecisionRow binding {source with edition := "missing-edition"} id == none,
   binding.expected npcscOrgId .declarationOfWarState .negated .established .established == .negated,
   binding.expected npcscOrgId .declarationOfWarState .established .undetermined .established == .established]

def otherPowerBindingReview (binding : CnLaw.LegalModel (List AuthorityGrant → List OrgRecord → String → AuthorityRequest → Option AuthorityDecision))
    (source : CnLawNormVerify.Snapshot) : List Bool :=
  let residual (edit : Norm → Norm) : Option Bool := do
    let r ← readDecisionRow binding source edit
    let who ← actor r.who
    guard r.cond.isEmpty
    let grantor ← actor (r.what.dropSuffix "授予的其他职权").toString
    guard (r.what.endsWith "授予的其他职权")
    return who == npcscOrgId && grantor == npcOrgId
  let grant : AuthorityGrant :=
    {grantId := "test-only-67", source := .specificDelegation, grantor := some npcOrgId,
     grantee := npcscOrgId, allowedGranteeTypes := [orgTypeStandingCommittee], matters := ["example"],
     territory := .dynamicDivision cnNationalTerritoryId, begins := 20200101, ending := none,
     basis := {sourceKind := "synthetic", title := "fixture", citation := "fixture-only"}}
  let request : AuthorityRequest :=
    ⟨npcscOrgId,"example",20200102,.established,.established,.negated,false⟩
  [residual id == some true,
   residual (fun r => {r with what := "全国人民代表大会常务委员会授予的其他职权"}) == some false,
   binding.expected [] empiricalOrgs grant.grantId request == none,
   binding.expected [{grant with grantor := some npcscOrgId}] empiricalOrgs grant.grantId request == none,
   (binding.expected [grant] empiricalOrgs grant.grantId request).any fun | .authorized .. => true | _ => false,
   binding.expected [grant] empiricalOrgs grant.grantId {request with matter := "other"} == some (.denied .outsideMatterScope),
   binding.expected [grant,grant] empiricalOrgs grant.grantId request == none,
   (binding.expected [grant] empiricalOrgs grant.grantId {request with inTerritory := .undetermined}).any fun | .undetermined .. => true | _ => false,
   residual (fun r => {r with what := "决定特赦"}) == none,
   readDecisionRow binding {source with items := []} id == none,
   readDecisionRow binding {source with edition := "missing-edition"} id == none]

def committeeDecisionsNormRegressions (constitution : CnLawNormVerify.Snapshot)
    (edition_2018 edition_2004 : String) : List Bool :=
  let recess := "在全国人民代表大会闭会期间"
  let invasion := "国家遭受武装侵犯"
  let obligation := "必须履行国际间共同防止侵略的条约"
  let bodies := ["决定特赦",recess ++ "，如果遇到" ++ invasion ++ "或者" ++ obligation ++ "的情况，决定战争状态的宣布",
    "决定全国总动员或者局部动员","决定全国或者个别省、自治区、直辖市进入紧急状态","全国人民代表大会授予的其他职权"]
  let labels := ["（十七）","（十八）","（十九）","（二十）","（二十一）","（二十二）"]
  let numbered (offset : Nat) := (labels.drop offset).zipWith (fun n t => n ++ t ++ (if t == bodies.getLast! then "。" else "；")) bodies
  let article (text : String) := (((text.splitOn "\n").dropWhile (!·.startsWith "第六十七条")).drop 1).takeWhile (!·.startsWith "第六十八条")
  let current := article edition_2018
  let source := lookup warDecisionBinding.provision constitution
  let row (i : Nat) (edit : Norm → Norm) : Option Norm := do
    let q ← (numbered 1)[i]?
    let rs ← source.decode some
    let [n] := rs.filter (·.quote == q) | none
    let r := edit n
    guard (r.quote == q && r.kind == .power && r.amt.isEmpty && r.scope.isEmpty &&
      r.when.isEmpty && r.exc.isEmpty && r.refs.isEmpty)
    return r
  let actor (s : String) : Option OrgId :=
    if s == "全国人民代表大会常务委员会" then some npcscOrgId
    else if s == "全国人民代表大会" then some npcOrgId else none
  let explicit (i : Nat) (edit : Norm → Norm) : Option Bool := do
    let r ← row i edit
    let who ← actor r.who
    guard r.cond.isEmpty
    let ds : List Decision ← match r.what with
      | "决定特赦" => some [.specialPardon]
      | "决定全国总动员或者局部动员" => some [.generalMobilization,.partialMobilization]
      | "决定局部动员" => some [.partialMobilization]
      | "决定全国或者个别省、自治区、直辖市进入紧急状态" =>
        some [.emergency .nationwide,.emergency .individualProvince,.emergency .individualAutonomousRegion,.emergency .individualMunicipality]
      | "决定县进入紧急状态" => some [.emergency .subprovincial]
      | _ => none
    let expected : List Decision ← match i with
      | 0 => some [.specialPardon]
      | 2 => some [.generalMobilization,.partialMobilization]
      | 3 => some [.emergency .nationwide,.emergency .individualProvince,.emergency .individualAutonomousRegion,.emergency .individualMunicipality]
      | _ => none
    return decide (ds.Perm expected) && ds.all fun d =>
      authority who d .undetermined .undetermined .undetermined == .established
  [current.drop 17 == numbered 1,
   (article edition_2004).drop 16 == numbered 0,
   source.decode (some ∘ List.map Norm.quote) == some current,
   [0,2,3].all fun i => explicit i id == some true,
   explicit 0 (fun r => {r with who := "全国人民代表大会"}) == some false,
   explicit 2 (fun r => {r with what := "决定局部动员"}) == some false,
   explicit 3 (fun r => {r with what := "决定县进入紧急状态"}) == some false,
   authority npcscOrgId (.emergency .subprovincial) .undetermined .undetermined .undetermined == .negated]
end CnLaw.Semantics.Constitution.CommitteeDecisions
end

section
namespace CnLaw.Semantics.Constitution.CommitteeDistinctions
/-! 审核侧真实抽取回归。 -/
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.CommitteeDistinctions
open NormSemanticsPilot (lookup)


def committeeDistinctionsNormRegressions (constitution : CnLawNormVerify.Snapshot)
    (edition_2004 edition_2018 : String) : List Bool :=
  let bodies := ["决定驻外全权代表的任免","决定同外国缔结的条约和重要协定的批准和废除",
    "规定军人和外交人员的衔级制度和其他专门衔级制度","规定和决定授予国家的勋章和荣誉称号"]
  let labels := ["（十三）","（十四）","（十五）","（十六）","（十七）"]
  let numbered (offset : Nat) := (labels.drop offset).zipWith (fun n t => n ++ t ++ "；") bodies
  let anchored (text : String) (offset : Nat) :=
    ((((text.splitOn "\n").dropWhile (!·.startsWith "第六十七条")).drop (13 + offset)).take 4) == numbered offset
  let actions : List Action := [.decideAppointment,.decideRemoval,.decideRatification,
    .decideAbrogation,.prescribeSystem,.prescribeAward,.decideAward]
  let subjects : List (List Subject) := [[.representativeAbroad],[.treaty,.agreement],
    [.militaryRanks,.diplomaticRanks,.otherSpecialRanks],[.nationalMedal,.nationalHonor]]
  let decode (s : String) : Option (List Action × List Subject) :=
    match s with
    | "决定驻外全权代表的任免" => some ([.decideAppointment,.decideRemoval],[.representativeAbroad])
    | "决定同外国缔结的条约和重要协定的批准和废除" =>
      some ([.decideRatification,.decideAbrogation],[.treaty,.agreement])
    | "规定军人和外交人员的衔级制度和其他专门衔级制度" =>
      some ([.prescribeSystem],[.militaryRanks,.diplomaticRanks,.otherSpecialRanks])
    | "规定和决定授予国家的勋章和荣誉称号" | "规定和决定授予国家的荣誉称号和勋章" =>
      some ([.prescribeAward,.decideAward],[.nationalMedal,.nationalHonor])
    | "决定授予国家的勋章和荣誉称号" => some ([.decideAward],[.nationalMedal,.nationalHonor])
    | _ => none
  let agrees (i : Nat) (edit : Norm → Norm) : Option Bool := do
    let quote ← (numbered 1)[i]?
    let expected ← subjects[i]?
    let rs ← (lookup representativeBinding.provision constitution).decode some
    let [n] := rs.filter (·.quote == quote) | none
    let r := edit n
    guard (r.quote == quote && r.kind == .power && r.cond.isEmpty && r.scope.isEmpty &&
      r.exc.isEmpty && r.refs.isEmpty && r.amt.isEmpty && r.when.isEmpty)
    let who ← if r.who == "全国人民代表大会常务委员会" then some npcscOrgId
      else if r.who == "全国人民代表大会" then some npcOrgId else none
    let (verbs, objects) ← decode r.what
    guard (i != 0 || r.quote == representativeBinding.quotation)
    let e : Evidence := ⟨.established,.established,.established,.established⟩
    return who == npcscOrgId && decide (objects.Perm expected) && expected.all fun s =>
      actions.all fun a => (if i == 0 then representativeBinding.expected else authority) who a s e == .ofBool (verbs.contains a)
  let findings := [FactStatus.established,.negated,.undetermined]
  [anchored edition_2004 0,
   anchored edition_2018 1,
   !anchored edition_2004 1,
   [0,1,2,3].all fun i => agrees i id == some true,
   agrees 3 (fun r => {r with what := "规定和决定授予国家的荣誉称号和勋章"}) == some true,
   agrees 3 (fun r => {r with what := "决定授予国家的勋章和荣誉称号"}) == some false,
   agrees 2 (fun r => {r with what := "决定驻外全权代表的任免"}) == some false,
   agrees 0 (fun r => {r with who := "全国人民代表大会"}) == some false,
   agrees 1 (fun r => {r with what := r.what.replace "重要协定" "协定"}) == none,
   representativeBinding.expected npcscOrgId .decideRatification .agreement {concludedWithForeignState := .established} == .undetermined,
   authority npcscOrgId .decideRatification .treaty {concludedWithForeignState := .established} == .established,
   authority npcscOrgId .prescribeSystem .otherSpecialRanks {} == .undetermined,
   authority npcscOrgId .decideRemoval .representativeAbroad {} == .undetermined,
   findings.all fun foreignState => findings.all fun important => let e : Evidence := {concludedWithForeignState := foreignState, importantAgreement := important}
     [Action.decideRatification,.decideAbrogation].all fun a =>   authority npcscOrgId a .treaty e == foreignState &&   authority npcscOrgId a .agreement e == foreignState.and important,
   agrees 0 (fun r => {r with what := r.what.replace "全权" ""}) == none,
   agrees 2 (fun r => {r with what := r.what.replace "专门" ""}) == none]
end CnLaw.Semantics.Constitution.CommitteeDistinctions
end

section
namespace CnLaw.Semantics.Constitution.CommitteeReview
/-! 审核侧真实抽取回归。 -/
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority CnLaw.Semantics.Legislation
open CnLaw.Semantics.Constitution.CommitteeReview
open CnLaw.Semantics.Constitution
open NormSemanticsPilot (lookup)
-- An independently evaluated OR over every admissible comparator, with
-- inapplicable ranks set to established to expose accidental rank leakage.

private def historicallyAnchored (index : Nat) (quote text : String) : Bool :=
  let lines := (((text.splitOn "\n").dropWhile (!·.startsWith "第六十七条")).drop 1).takeWhile
    (!·.startsWith "第六十八条")
  lines[index]? == some quote

private def readReviewedRow {α : Type} (binding : CnLaw.LegalModel α)
    (source : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Norm := do
  let rs ← (lookup binding.provision source).decode some
  let [n] := rs.filter (·.quote == binding.quotation) | none
  let r := edit n
  guard (r.quote == binding.quotation && r.kind == .power && r.who == "全国人民代表大会常务委员会" &&
    r.scope.isEmpty && r.refs.isEmpty && r.when.isEmpty && r.amt.isEmpty && r.exc.isEmpty)
  return r

private def factualValues := [FactStatus.established,.negated,.undetermined]

/-- 结构化 cond 只记录闭会；其余三项仍由 what 与原句支持，不能说成已抽取完整条件树。 -/
def adjustmentBindingReview (binding : CnLaw.LegalModel (OrgId → ListedPowers.Action → ListedPowers.Subject → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus))
    (source : CnLawNormVerify.Snapshot) : List Bool :=
  let compare (edit : Norm → Norm) (model : OrgId → ListedPowers.Action → ListedPowers.Subject → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus := binding.expected) : Option Bool := do
    let r ← readReviewedRow binding source edit
    guard (r.what == "在全国人民代表大会闭会期间，审查和批准国民经济和社会发展计划、国家预算在执行过程中所必须作的部分调整方案")
    let recess ← if r.cond == ["在全国人民代表大会闭会期间"] then some true
      else if r.cond == ["在全国人民代表大会开会期间"] then some false else none
    return factualValues.all fun closed => factualValues.all fun executing => factualValues.all fun necessary => factualValues.all fun part =>
      [ListedPowers.Action.examine,.approve].all fun a =>
        [ListedPowers.Subject.developmentPlan,.stateBudget].all fun s =>
          model npcscOrgId a s closed executing necessary part ==
          FactStatus.all [if recess then closed else closed.not, executing,necessary,part]
  [historicallyAnchored 4 binding.quotation (include_str "../corpus/constitution-history/edition-2004.txt"),
   historicallyAnchored 4 binding.quotation (include_str "../corpus/constitution-history/edition-2018.txt"),
   compare id == some true,
   compare (fun r => {r with cond := []}) == none,
   compare (fun r => {r with who := "全国人民代表大会"}) == none,
   binding.expected npcOrgId .approve .stateBudget .established .established .established .established == .negated,
   binding.expected npcscOrgId .change .stateBudget .established .established .established .established == .negated,
   compare (fun r => {r with cond := ["在全国人民代表大会开会期间"]}) == some false,
   ["在执行过程中","必须","部分"].all fun word => compare (fun r => {r with what := r.what.replace word ""}) == none,
   binding.expected npcscOrgId .approve .budgetExecutionReport .established .established .established .established == .negated,
   binding.expected npcscOrgId .approve .stateBudget .established .established .undetermined .established == .undetermined,
   compare id (fun _ _ _ _ _ _ _ => .established) == some false,
   compare id (fun a v s c e _ p => binding.expected a v s c e .established p) == some false,
   compare id (fun a v s c e n _ => binding.expected a v s c e n .established) == some false,
   compare (fun r => {r with exc := ["待核例外"]}) == none,
   readReviewedRow binding {source with items := []} id == none,
   readReviewedRow binding {source with edition := "missing-edition"} id == none]

private def parseKind : String → Option Kind
  | "宪法" => some .constitution
  | "法律" => some .law
  | "行政法规" => some .administrativeRegulation
  | _ => none

private def parseInstrument : String → Option CommitteeReview.Instrument
  | "行政法规" => some (.regulation .administrativeRegulation)
  | "地方性法规" => some (.regulation .localRegulation)
  | "决定" => some .decision
  | "命令" => some .order
  | "决议" => some .resolution
  | _ => none

private def enumWords (s : String) := (s.replace "和" "、").splitOn "、"

/-- 真值表由经审核的抽取机关、文种和上位法集合单独构造。
不因同为“决定”就混同国务院决定与省级权力机关决议；未识别的文种/上位法留待核实。 -/
private def revokeAgrees (binding : CnLaw.LegalModel (OrgId → Issuer → Instrument → (Kind → FactStatus) → FactStatus))
    (source : CnLawNormVerify.Snapshot) (expectedIssuer : Issuer) (edit : Norm → Norm)
    (model : OrgId → Issuer → Instrument → (Kind → FactStatus) → FactStatus := binding.expected) : Option Bool := do
  let r ← readReviewedRow binding source edit
  guard r.cond.isEmpty
  let [first, rest] := r.what.splitOn "制定的同" | none
  let issuer ← if first == "撤销国务院" then some Issuer.stateCouncil
    else if first == "撤销省、自治区、直辖市国家权力机关" then some .provincialLevelStatePowerOrgan else none
  let [standards, objects] := rest.splitOn "相抵触的" | none
  let ks ← (enumWords standards).mapM parseKind
  let os ← (enumWords objects).mapM parseInstrument
  guard (ks.Nodup && os.Nodup)
  return issuer == expectedIssuer && [CommitteeReview.Instrument.regulation .administrativeRegulation,
    .regulation .localRegulation,.decision,.order,.resolution].all fun o =>
      decide ((if os.contains o then ks else []).Perm (grounds issuer o)) &&
      [npcOrgId,npcscOrgId].all fun actor =>
        factualValues.all fun c => factualValues.all fun l => factualValues.all fun a =>
          let evidence := fun (k : Kind) => match k with
            | .constitution => c | .law => l | .administrativeRegulation => a | _ => .established
          let decoded := (FactStatus.ofBool (actor == npcscOrgId && os.contains o)).and
            (ks.foldl (fun acc k => acc.or (evidence k)) .negated)
          model actor expectedIssuer o evidence == decoded

def councilRevocationBindingReview (binding : CnLaw.LegalModel (OrgId → Issuer → Instrument → (Kind → FactStatus) → FactStatus))
    (source : CnLawNormVerify.Snapshot) : List Bool :=
  let compare (edit : Norm → Norm) (model : OrgId → Issuer → Instrument → (Kind → FactStatus) → FactStatus := binding.expected) :=
    revokeAgrees binding source .stateCouncil edit model
  [historicallyAnchored 6 binding.quotation (include_str "../corpus/constitution-history/edition-2004.txt"),
   historicallyAnchored 6 binding.quotation (include_str "../corpus/constitution-history/edition-2018.txt"),
   compare id == some true,
   compare (fun r => {r with what := r.what.replace "宪法、法律" "法律和宪法"}) == some true,
   compare (fun r => {r with what := r.what.replace "宪法、法律" "宪法、法律和行政法规"}) == some false,
   compare (fun r => {r with what := r.what.replace "决定" "决议"}) == some false,
   compare (fun r => {r with what := r.what.replace "决定" "待核文种"}) == none,
   compare (fun r => {r with what := r.what.replace "法律" "待核依据"}) == none,
   binding.expected npcscOrgId .stateCouncil .order (fun _ => .undetermined) == .undetermined,
   binding.expected npcscOrgId .stateCouncil .order (fun k => if k == .administrativeRegulation then .established else .negated) == .negated,
   binding.expected npcOrgId .stateCouncil .order (fun _ => .established) == .negated,
   compare id (fun _ _ _ _ => .established) == some false,
   compare id (fun a i o e => binding.expected a i o (fun k => if e k == .undetermined then .negated else e k)) == some false,
   readReviewedRow binding {source with items := []} id == none]

def provincialRevocationBindingReview (binding : CnLaw.LegalModel (OrgId → Issuer → Instrument → (Kind → FactStatus) → FactStatus))
    (source : CnLawNormVerify.Snapshot) : List Bool :=
  let compare (edit : Norm → Norm) (model : OrgId → Issuer → Instrument → (Kind → FactStatus) → FactStatus := binding.expected) :=
    revokeAgrees binding source .provincialLevelStatePowerOrgan edit model
  [historicallyAnchored 7 binding.quotation (include_str "../corpus/constitution-history/edition-2004.txt"),
   historicallyAnchored 7 binding.quotation (include_str "../corpus/constitution-history/edition-2018.txt"),
   compare id == some true,
   compare (fun r => {r with what := r.what.replace "和决议" "和决定"}) == some false,
   compare (fun r => {r with what := r.what.replace "省、自治区、直辖市国家权力机关" "国务院"}) == some false,
   compare (fun r => {r with what := r.what.replace "宪法、法律和行政法规" "行政法规、宪法和法律"}) == some true,
   compare (fun r => {r with what := r.what.replace "和行政法规" ""}) == some false,
   compare (fun r => {r with what := r.what.replace "和决议" "和待核文种"}) == none,
   binding.expected npcscOrgId .provincialLevelStatePowerOrgan .resolution (fun k => if k == .administrativeRegulation then .established else .undetermined) == .established,
   factualValues.all fun c => factualValues.all fun l => factualValues.all fun a => let evidence := fun (k : Kind) => match k with
     | .constitution => c | .law => l | .administrativeRegulation => a | _ => .established
     revocation npcscOrgId .stateCouncil .decision evidence == c.or l && binding.expected npcscOrgId .provincialLevelStatePowerOrgan .resolution evidence == (c.or l).or a,
   compare id (fun a i o e => binding.expected a i o (fun k => if k == .administrativeRegulation then .negated else e k)) == some false,
   compare id (fun _ _ _ _ => .established) == some false,
   readReviewedRow binding {source with edition := "missing-edition"} id == none]

end CnLaw.Semantics.Constitution.CommitteeReview
end

section
namespace CnLaw.Semantics.Constitution.DeputyMandate
/-! 审核侧真实抽取回归。 -/
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.DeputyMandate
open NormSemanticsPilot (lookup)


def deputyMandateNormRegressions (constitution : CnLawNormVerify.Snapshot)
    (edition_2018 edition_2004 : String) : List Bool :=
  let src (a : Nat) (p : String) := lookup ⟨.registered constitution.law,constitution.edition,⟨a,0⟩,p⟩ constitution
  let paths := [(75,"1","第七十五条"),(76,"1","第七十六条"),(76,"2",""),(77,"1","第七十七条"),(78,"1","第七十八条")]
  let anchored (text sep : String) :=
    let lines := ((text.splitOn "\n").dropWhile (!·.startsWith "第七十五条")).take 5
    lines.length == paths.length && (lines.zip paths).all fun (line,(a,p,h)) =>
      ((src a p).decode (some ∘ String.join ∘ List.map Norm.quote)).any fun q =>
        line == (if h.isEmpty then "" else h ++ sep) ++ q
  let row (a : Nat) (p : String) (i : Nat) (edit : Norm → Norm) : Option Norm := do
    let rs ← (src a p).decode some
    let n ← rs[i]?
    let r := edit n
    guard (r.quote == n.quote && r.exc.isEmpty && r.scope.isEmpty && r.when.isEmpty && r.amt.isEmpty && r.refs.isEmpty)
    return r
  let protection (edit : Norm → Norm) : Option Bool := do
    let r ← row 75 "1" 0 edit
    guard (r.quote == speechVoteBinding.quotation && r.kind == .exemption && r.who == "全国人民代表大会代表" && r.what == "发言和表决不受法律追究")
    let restricted ← if r.cond == ["在全国人民代表大会各种会议上"] then some true
      else if r.cond == ["在任何场合"] then some false else none
    return [true,false].all fun inside => [Conduct.speech,.vote].all fun c =>
      speechVoteBinding.expected .established (.ofBool inside) c == .ofBool (!restricted || inside)
  let duties (readQuote : Bool) (edit : Norm → Norm) (editPublic : Norm → Norm := id) : Option Bool := do
    let r ← row 76 "1" 0 edit
    let publicWork ← row 76 "2" 0 editPublic
    guard (r.kind == .duty && publicWork.kind == .duty && r.who == "全国人民代表大会代表" &&
      publicWork.who == r.who && publicWork.cond.isEmpty &&
      publicWork.what == "同原选举单位和人民保持密切的联系，听取和反映人民的意见和要求，努力为人民服务" &&
      r.what == "模范地遵守宪法和法律，保守国家秘密，协助宪法和法律的实施" &&
      r.cond == ["在自己参加的生产、工作和社会活动中"])
    guard (readQuote && r.quote == "全国人民代表大会代表必须模范地遵守宪法和法律，保守国家秘密，并且在自己参加的生产、工作和社会活动中，协助宪法和法律的实施。")
    return [false,true].all fun active =>
      dutyApplies .assistImplementation .established (.ofBool active) == .ofBool active &&
      [Duty.observeConstitutionAndLaw,.preserveStateSecrets,.contactElectingUnit,.contactPeople,
        .hearViewsAndRequests,.conveyViewsAndRequests,.striveToServe].all fun d =>
          dutyApplies d .established (.ofBool active) == .established
  let recallScope (edit : Norm → Norm) : Option Bool := do
    let s ← row 77 "1" 0 id
    let r ← row 77 "1" 1 edit
    guard (s.kind == .duty && s.who == "全国人民代表大会代表" && s.what == "受原选举单位的监督" &&
      s.cond.isEmpty && r.kind == .power && r.cond.isEmpty)
    let original ← if r.who == "原选举单位" && r.what == "依照法律规定的程序罢免本单位选出的代表" then some true
      else if r.who == "任一选举单位" && r.what == "依照法律规定的程序罢免任何代表" then some false else none
    return [false,true].all fun elected => [false,true].all fun lawful =>
      supervision .established (.ofBool elected) == .ofBool elected &&
      mayRecall .established (.ofBool elected) (.ofBool lawful) == .ofBool ((!original || elected) && lawful)
  let basis (edit : Norm → Norm) : Option Bool := do
    let r ← row 78 "1" 0 edit
    guard (r.kind == .other && r.cond.isEmpty && r.who == "全国人民代表大会和全国人民代表大会常务委员会")
    let statutory ← if r.what == "组织和工作程序由法律规定" then some true
      else if r.what == "组织和工作程序由内部通知规定" then some false else none
    return [npcOrgId,npcscOrgId].all fun org => [StatutorySubject.organization,.workingProcedure].all fun s =>
      statutoryBasis org s (.ofBool statutory) == .established
  [anchored edition_2018 "　",
   anchored edition_2004 " ",
   protection id == some true,
   protection (fun r => {r with cond := ["在任何场合"]}) == some false,
   protection (fun r => {r with cond := []}) == none,
   meetingProtection .established .established .other == .negated,
   duties true id == some true,
   duties false id == none,
   duties true (fun r => {r with what := r.what.replace "保守国家秘密，" ""}) == none,
   duties true id (fun r => {r with what := r.what.replace "听取和反映" "听取"}) == none,
   duties true id (fun r => {r with cond := ["仅在会议期间"]}) == none,
   protection (fun r => {r with exc := ["另有例外"]}) == none,
   dutyApplies .assistImplementation .established .undetermined == .undetermined,
   dutyApplies .preserveStateSecrets .established .undetermined == .established,
   recallScope id == some true,
   recallScope (fun r => {r with who := "任一选举单位", what := "依照法律规定的程序罢免任何代表"}) == some false,
   recallScope (fun r => {r with what := r.what.replace "依照法律规定的程序" ""}) == none,
   mayRecall .established .established .undetermined == .undetermined,
   basis id == some true,
   basis (fun r => {r with what := "组织和工作程序由内部通知规定"}) == some false,
   statutoryBasis npcscOrgId .workingProcedure .undetermined == .undetermined,
   statutoryBasis stateCouncilOrgId .organization .established == .negated]
end CnLaw.Semantics.Constitution.DeputyMandate
end

section
namespace CnLaw.Semantics.Constitution.DeputyProtection
/-! 审核侧真实抽取回归。 -/
open CnLaw CnLaw.Organization CnLaw.Semantics.Constitution.DeputyProtection
open NormSemanticsPilot (lookup)
-- The extracted conditions are positive permission phrases. The negative
-- polarity attaching them to the immunity is recoverable from the quotation.
-- Equivalent reading: neither applicable permission route is established.
-- A phase mismatch disables that route, even if the other body gave permission.
-- Incorrect scope: either body's permission defeats the protection in both phases.
-- Incorrect polarity: treat the positive permission fields as the immunity trigger.

def protectionBindingReview (binding : CnLaw.LegalModel (Session → FactStatus → FactStatus → FactStatus))
    (constitution : CnLawNormVerify.Snapshot) : List Bool :=
  let src := lookup binding.provision constitution
  let sitting := "经全国人民代表大会会议主席团许可（开会期间）"
  let recess := "经全国人民代表大会常务委员会许可（闭会期间）"
  let statuses := [FactStatus.established, .negated, .undetermined]
  let line := binding.quotation
  let authority (session : Session) (conditions : List String) : Option Bool := do
    let tags ← conditions.mapM fun s =>
      if s == sitting then some (Session.sitting, true)
      else if s == recess then some (.recess, false)
      else if s == "经全国人民代表大会会议主席团许可（闭会期间）" then some (.recess, true)
      else none
    guard (tags.length == 2)
    let [(_, presidium)] := tags.filter (·.1 == session) | none
    return presidium
  let agrees (edit : Norm → Norm)
      (model : Session → FactStatus → FactStatus → FactStatus := binding.expected) : Option Bool := src.decode fun rs => do
    let [original] := rs | none
    let r := edit original
    guard (r.who == "全国人民代表大会代表" && r.kind == .exemption &&
      r.what == "不受逮捕或者刑事审判" && r.quote == line && r.exc.isEmpty &&
      r.amt.isEmpty && r.scope.isEmpty && r.refs.isEmpty && r.when.isEmpty)
    let results ← [Session.sitting, .recess].mapM fun session => do
      let presidium ← authority session r.cond
      return statuses.all fun p => statuses.all fun c =>
        (if presidium then p else c).not == model session p c
    return results.all id
  let neitherRoute (session : Session) (p c : FactStatus) : FactStatus :=
    let sittingRoute := (FactStatus.ofBool (session == .sitting)).and p
    let recessRoute := (FactStatus.ofBool (session == .recess)).and c
    sittingRoute.not.and recessRoute.not
  [agrees id == some true,
   agrees id neitherRoute == some true,
   agrees id (fun _ p c => (p.or c).not) == some false,
   agrees id (fun session p c => if session == .sitting then p else c) == some false,
   agrees (fun r => {r with cond := r.cond.reverse}) == some true,
   agrees (fun r => {r with cond := r.cond.map (·.replace recess "经全国人民代表大会会议主席团许可（闭会期间）")}) == some false,
   agrees (fun r => {r with cond := r.cond.take 1}) == none,
   agrees (fun r => {r with quote := ""}) == none,
   agrees (fun r => {r with kind := .power}) == none,
   agrees (fun r => {r with exc := ["待核例外"]}) == none,
   (lookup binding.provision {constitution with items := []}).decode some == none,
   lookup binding.provision {constitution with edition := "missing-edition"} == .unavailableEdition,
   protectionApplies .sitting .undetermined .established == .undetermined,
   protectionApplies .recess .established .negated == .established]

def deputyProtectionNormRegressions (_constitution : CnLawNormVerify.Snapshot)
    (edition_2018 : String) : List Bool :=
  [edition_2018.splitOn "\n" |>.contains ("第七十四条　" ++ protectionBinding.quotation)]
end CnLaw.Semantics.Constitution.DeputyProtection
end

section
namespace CnLaw.Semantics.Constitution.MotionsAndQuestions
/-! 审核侧真实抽取回归。 -/
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.MotionsAndQuestions
open NormSemanticsPilot (lookup)


def motionsAndQuestionsNormRegressions (constitution : CnLawNormVerify.Snapshot)
    (edition_2004 edition_2018 : String) : List Bool :=
  let motion := proposalBinding.quotation
  let question := "全国人民代表大会代表在全国人民代表大会开会期间，全国人民代表大会常务委员会组成人员在常务委员会开会期间，有权依照法律规定的程序提出对国务院或者国务院各部、各委员会的质询案。"
  let reply := "受质询的机关必须负责答复。"
  let anchored (text : String) (sep : String) :=
    let ls := text.splitOn "\n"
    ls.contains ("第七十二条" ++ sep ++ motion) && ls.contains ("第七十三条" ++ sep ++ question ++ reply)
  let row (article : Nat) (q : String) (edit : Norm → Norm) : Option Norm := do
    let rs ← (lookup ⟨.registered constitution.law,constitution.edition,⟨article,0⟩,"1"⟩ constitution).decode some
    let [n] := rs.filter (·.quote == q) | none
    let r := edit n
    guard (r.quote == q && r.exc.isEmpty && r.scope.isEmpty && r.when.isEmpty && r.amt.isEmpty && r.refs.isEmpty)
    return r
  let proposal (edit : Norm → Norm) : Option Bool := do
    let r ← row 72 motion edit
    guard (r.kind == .right && r.who == "全国人民代表大会代表和全国人民代表大会常务委员会组成人员" && r.cond.isEmpty)
    let respective ← match r.what with
      | "有权依照法律规定的程序分别提出属于全国人民代表大会和全国人民代表大会常务委员会职权范围内的议案" => some true
      | "有权依照法律规定的程序向任一机关提出属于全国人民代表大会和全国人民代表大会常务委员会职权范围内的议案" => some false
      | _ => none
    return [(Capacity.deputy,npcOrgId),(.committeeMember,npcscOrgId)].all fun (role, own) =>
      [npcOrgId,npcscOrgId].all fun body =>
        proposalBinding.expected role body .established .established == .ofBool (!respective || own == body)
  let interpellation (edit : Norm → Norm) : Option Bool := do
    let r ← row 73 question edit
    guard (r.kind == .right && r.who == "全国人民代表大会代表、全国人民代表大会常务委员会组成人员")
    let terms := ["在全国人民代表大会开会期间（代表）","在常务委员会开会期间（组成人员）"]
    guard (decide (terms.Perm r.cond))
    let allOrgans ← match r.what with
      | "依照法律规定的程序提出对国务院或者国务院各部、各委员会的质询案" => some false
      | "依照法律规定的程序提出对所有国家机关的质询案" => some true
      | _ => none
    return [false,true].all fun n => [false,true].all fun c =>
      [(Capacity.deputy,n),(.committeeMember,c)].all fun (role,inSession) =>
        [Respondent.stateCouncil,.councilMinistry,.councilCommission,.other].all fun target =>
          let sitting := fun body => FactStatus.ofBool (if body == npcOrgId then n else c)
          mayInterpellate role sitting target .established ==
            .ofBool (inSession && (allOrgans || target != .other))
  let answer (edit : Norm → Norm) : Option Bool := do
    let r ← row 73 reply edit
    guard (r.kind == .duty && r.what == "负责答复" && r.cond == ["收到质询案"])
    let anyone ← match r.who with
      | "受质询的机关" => some false
      | "任何机关" => some true
      | _ => none
    return [npcOrgId,stateCouncilOrgId].all fun body =>
      mustAnswer stateCouncilOrgId body .established == .ofBool (anyone || body == stateCouncilOrgId)
  [anchored edition_2004 " ",
   anchored edition_2018 "　",
   proposal id == some true,
   proposal (fun r => {r with what := r.what.replace "分别提出" "向任一机关提出"}) == some false,
   proposal (fun r => {r with what := r.what.replace "依照法律规定的程序" ""}) == none,
   interpellation id == some true,
   interpellation (fun r => {r with cond := r.cond.reverse}) == some true,
   interpellation (fun r => {r with cond := r.cond.take 1}) == none,
   interpellation (fun r => {r with what := r.what.replace "国务院或者国务院各部、各委员会" "所有国家机关"}) == some false,
   answer id == some true,
   answer (fun r => {r with who := "任何机关"}) == some false,
   mayPropose .deputy npcOrgId .undetermined .established == .undetermined,
   mayInterpellate .deputy (fun _ => .established) .councilMinistry .undetermined == .undetermined,
   mustAnswer stateCouncilOrgId stateCouncilOrgId .undetermined == .undetermined,
   interpellation (fun r => {r with what := r.what.replace "依照法律规定的程序" ""}) == none,
   answer (fun r => {r with cond := []}) == none,
   mayPropose .committeeMember npcscOrgId .established .negated == .negated,
   mayInterpellate .committeeMember (fun body => if body == npcOrgId then .established else .negated) .councilMinistry .established == .negated]
end CnLaw.Semantics.Constitution.MotionsAndQuestions
end
