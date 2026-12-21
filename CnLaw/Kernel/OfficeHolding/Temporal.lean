import CnLaw.Kernel.OfficeHolding

/-! An office credential answers who holds a specific seat at an instant.
It does not decide whether that office or person may perform an act. -/

namespace CnLaw.OfficeHolding.Temporal

open CnLaw.Organization
open CnLaw.Objects (ObjectId)

structure Holding (Instant : Type) where
  person : ObjectId
  office : OfficeId
  begins : Instant
  ending : Option Instant
  basis : CnLaw.LawSource.SourceText
  confirmed : FactStatus := .undetermined
  deriving DecidableEq

/-- Use the caller's explicit conversion of civil-day boundaries to instants.
Never round a query instant to a civil day. -/
def Holding.ofDay (boundary : Day → Instant) (r : OfficeHolding.Holding) : Holding Instant :=
  ⟨r.person, r.office, boundary r.begins, r.ending.map boundary, r.basis, r.confirmed⟩

/-- Supply the chronological order for the instant type. Periods are half-open. -/
def Holding.validInterval [Ord Instant] (r : Holding Instant) : Bool :=
  r.ending.all (fun last => compare r.begins last == .lt)

def Holding.covers [Ord Instant] (r : Holding Instant) (office : OfficeId) (instant : Instant) : Bool :=
  decide (r.office = office) &&
    (compare instant r.begins != .lt) &&
    r.ending.all (fun last => compare instant last == .lt)

inductive Lookup (Instant : Type) where
  | unknownOffice | outsideRecordedPeriods | invalidEvidence
  | unique (record : Holding Instant)
  | conflict (records : List (Holding Instant))
  deriving DecidableEq

/-- A malformed interval for the queried seat invalidates the evidence.
Overlapping records at the instant are not resolved by input order. -/
def lookupAt [Ord Instant] (rows : List (Holding Instant)) (office : OfficeId)
    (instant : Instant) : Lookup Instant :=
  let known := rows.filter (fun r => decide (r.office = office))
  if known.any (fun r => !r.validInterval) then .invalidEvidence else
  match known.filter (fun r => r.covers office instant) with
  | [] => if known.isEmpty then .unknownOffice else .outsideRecordedPeriods
  | [r] => .unique r
  | rs => .conflict rs

/-- A different confirmed current holder negates only this seat credential.
Missing, invalid, conflicting or unconfirmed evidence leaves it undetermined. -/
def credentialAt [Ord Instant] (rows : List (Holding Instant)) (person : ObjectId)
    (office : OfficeId) (instant : Instant) : FactStatus :=
  match lookupAt rows office instant with
  | .unique r =>
      if r.confirmed = .established then
        if r.person = person then .established else .negated
      else .undetermined
  | _ => .undetermined

theorem credential_of_confirmed_holder [Ord Instant]
    {rows : List (Holding Instant)} {office : OfficeId} {instant : Instant} {r : Holding Instant}
    (lookup : lookupAt rows office instant = .unique r)
    (confirmed : r.confirmed = .established) :
    credentialAt rows r.person office instant = .established := by
  simp [credentialAt, lookup, confirmed]

theorem credential_of_conflict [Ord Instant]
    {rows conflicting : List (Holding Instant)} {office : OfficeId} {instant : Instant}
    {person : ObjectId} (lookup : lookupAt rows office instant = .conflict conflicting) :
    credentialAt rows person office instant = .undetermined := by
  simp [credentialAt, lookup]

namespace Regression

-- Synthetic ordered ticks, not deployment dates or evidence about real officeholders.
private def seat : OfficeId := ⟨"fixture-seat"⟩
private def evidence : CnLaw.LawSource.SourceText :=
  ⟨⟨.pending "fixture" "Office fixture", "test", .ordinary 1, "1"⟩, "synthetic evidence"⟩
private def old : Holding Nat := ⟨⟨"old"⟩, seat, 1, some 3, evidence, .established⟩
private def next : Holding Nat := ⟨⟨"next"⟩, seat, 3, none, evidence, .established⟩

example : lookupAt [old, next] seat 2 = .unique old := rfl
example : lookupAt [old, next] seat 3 = .unique next := rfl
example : credentialAt [old, next] old.person seat 3 = .negated := rfl
example : credentialAt [old, next] next.person seat 3 = .established := rfl
example : lookupAt [old] seat 3 = .outsideRecordedPeriods := rfl
example : credentialAt [old] old.person seat 3 = .undetermined := rfl
example : lookupAt ([] : List (Holding Nat)) seat 3 = .unknownOffice := rfl
example : credentialAt [old, { next with begins := 2 }] old.person seat 2 = .undetermined := rfl
example : lookupAt [{ old with ending := some 1 }, next] seat 3 = .invalidEvidence := rfl
example : credentialAt [{ next with confirmed := .undetermined }] next.person seat 3 =
    .undetermined := rfl

end Regression

end CnLaw.OfficeHolding.Temporal
