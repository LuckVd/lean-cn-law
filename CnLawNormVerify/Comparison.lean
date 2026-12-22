import CnLaw.Kernel.Norm
import CnLaw.Kernel.LawSource

/-! Law-independent advisory comparison of versioned extracted Norms with a reviewed
projection of a public Semantics model. A decoder must return none outside its scope. -/
namespace NormSemanticsPilot
open CnLaw CnLaw.LawSource

structure Snapshot where
  law : String
  edition : String
  items : List Item
  /-- Reviewed identity links only; edition and original national item identities remain unchanged. -/
  lawAliases : List String := []
  /-- Parent and item text from the independently registered edition archive. -/
  itemSources : List SourceText := []

def Snapshot.acceptsLaw (s : Snapshot) (law : String) : Bool :=
  law == s.law || s.lawAliases.contains law

/-- 对照快照的来源校验：骨架的法律标识、施行日及抽取记录的定位须匹配。
通过日由审核登记另行提供，不从施行日反推。空快照不得通过。 -/
def snapshotMatchesSource (s : Snapshot) (statute : Statute) (effective : String) : Bool :=
  s.law == statute.id && statute.effectiveDate == effective && !s.items.isEmpty &&
    s.items.all (fun i => i.loc.valid && i.loc.sec.lawId == statute.id)

/-- 架构门禁只注入已审定骨架的版别身份及摘要，不读取抽取语义值。 -/
structure SourceStructure where
  reference : CnLaw.Edition.Reference
  statute : Statute
  effective : String
  actualDigest : String
  expectedDigest : String

/-- 完整原文证据与抽取文字分开。仅有 Norm 引句不足以证明结构单元全文。 -/
inductive QuotationCoverage where
  | complete | excerpt | mismatch | unavailableEvidence
  deriving DecidableEq, Repr

def quotationCoverage (declared : SourceText) (complete : Option SourceText) : QuotationCoverage :=
  match complete with
  | none => .unavailableEvidence
  | some full =>
    if declared.provision != full.provision || declared.quotation.trimAscii.isEmpty then .mismatch
    else if declared.quotation == full.quotation then .complete
    else if full.quotation.contains declared.quotation then .excerpt
    else .mismatch

/-- 从独立固定正文解析的结构单元，结构清单还须与已审定骨架相符。 -/
structure CompleteSourceEvidence where
  full : SourceText
  paragraphLabels : List String
  childPaths : List StructuralPath

def verifiedCompleteSource? (declared : SourceText) (structures : List SourceStructure)
    (evidence : List CompleteSourceEvidence) : Option SourceText := do
  let .registered law := declared.provision.law | none
  let [row] := structures.filter (fun r =>
    r.reference.instrument == law && r.reference.key == declared.provision.edition &&
      r.statute.id == law && r.statute.effectiveDate == r.effective &&
      !r.expectedDigest.isEmpty && r.actualDigest == r.expectedDigest) | none
  let [sec] := row.statute.sections.filter (·.articleId == declared.provision.article) | none
  let path ← if declared.provision.paragraph == "0" then some []
    else (declared.provision.paragraph.splitOn ".").mapM String.toNat?
  guard (sec.hasPath path)
  guard (declared.provision.paragraph == (if path.isEmpty then "0" else String.intercalate "." (path.map toString)))
  let [entry] := evidence.filter (fun e => e.full.provision == declared.provision &&
    e.paragraphLabels == sec.subs.map Prod.fst &&
    decide (e.childPaths.Perm sec.childPaths)) | none
  return entry.full

private def canonicalPath? (text : String) : Option StructuralPath := do
  let path ← (text.splitOn ".").mapM String.toNat?
  guard (path.all (· > 0) && String.intercalate "." (path.map toString) == text)
  return path

/-- Parent and all its immediate items must agree with the actual skeleton.
The quotation is compared to their registered text, independent of its label. -/
private def recordedChildTexts? (s : Snapshot) (sec : Sec) (parent : StructuralPath) :
    Option (String × List (StructuralPath × String)) := do
  let pathText := String.intercalate "." (parent.map toString)
  let texts := s.itemSources.filter fun row =>
    row.provision.law == .registered s.law && row.provision.article == sec.articleId &&
      row.provision.edition == s.edition
  let [parentText] := texts.filter (·.provision.paragraph == pathText) | none
  let children := texts.filterMap fun row => do
    let path ← canonicalPath? row.provision.paragraph
    guard (path.dropLast == parent)
    return (path, row.quotation)
  let expected := sec.childPaths.filter (fun path => path.dropLast == parent)
  guard (!expected.isEmpty && decide ((children.map Prod.fst).Perm expected) &&
    expected.all sec.hasPath && children.all (fun entry =>
      !entry.2.isEmpty && parentText.quotation.contains entry.2))
  return (parentText.quotation, children)

private def uniqueExcerpt (text quote : String) : Bool :=
  !quote.isEmpty && match text.splitOn quote with
    | [_, after] => !(((quote.drop 1).toString ++ after).contains quote)
    | _ => false

private def matchChildQuote (texts : String × List (StructuralPath × String))
    (quote : String) : Option StructuralPath := do
  guard (uniqueExcerpt texts.1 quote)
  let [(path, _)] := texts.2.filter (fun row => row.2.contains quote) | none
  return path

private def Snapshot.itemTexts? (s : Snapshot) (item : Item) :
    Option (String × List (StructuralPath × String)) := do
  guard (item.loc.valid && item.loc.sec.lawId == s.law && item.read)
  let parent ← canonicalPath? item.loc.path
  recordedChildTexts? s item.loc.sec parent

/-- The source renderer joins the complete lead and registered items by
newlines. Neither the label nor the order of extracted records is evidence. -/
private def isRecordedLead (texts : String × List (StructuralPath × String))
    (lead : String) : Bool :=
  !lead.isEmpty && !lead.contains '\n' &&
    texts.2.any fun (_, body) => !body.isEmpty && texts.1.startsWith (lead ++ "\n" ++ body)

#guard isRecordedLead ("Powers\na) first\nb) second", [([1,2],"b) second"), ([1,1],"a) first")]) "Powers" &&
    !isRecordedLead ("Other\na) first", [([1,1],"a) first")]) "Powers" &&
    !isRecordedLead ("Powers\na) first", [([1,1],"other")]) "Powers"

def Snapshot.matchesIntroduction (s : Snapshot) (item : Item) (lead : String)
    (rows : List Norm) : Bool :=
  (s.itemTexts? item).any fun texts =>
    isRecordedLead texts lead && !rows.isEmpty &&
      rows.all fun row => (matchChildQuote texts row.quote).isSome

/-- Path of a parent record's quote when the registered source proves it
belongs to one child. Missing or ambiguous evidence yields no candidate. -/
def Snapshot.childPathForQuote? (s : Snapshot) (item : Item) (quote : String) : Option String := do
  let texts ← s.itemTexts? item
  let path ← matchChildQuote texts quote
  return String.intercalate "." (path.map toString)

/-- Identify an item-scoped quotation only with independent complete text
whose coordinate agrees with the registered skeleton and edition. -/
def expectedSingleItemPath? (source : SourceText) (structures : List SourceStructure)
    (evidence : List CompleteSourceEvidence) : Option StructuralPath := do
  guard (!source.quotation.isEmpty)
  let targets := evidence.filterMap fun entry => do
    let full := entry.full
    guard (full.provision.law == source.provision.law &&
      full.provision.edition == source.provision.edition &&
      full.provision.article == source.provision.article && full.quotation.startsWith source.quotation)
    let path ← canonicalPath? full.provision.paragraph
    guard (path.length > 1)
    let _ ← verifiedCompleteSource? full structures evidence
    return path
  let [target] := targets | none
  return target

inductive Lookup where
  | unregisteredLaw
  | unavailableEdition
  | missingPosition
  | missingItemEvidence
  | ambiguousPosition
  | unreadPosition
  | found (rules : List Norm)
  /-- 原文项路径存在，但抽取快照仅在父款保存有明确编号的记录。 -/
  | foundThroughParent (parent : String) (rules : List Norm)
  deriving DecidableEq, Repr

/-- Match records only after locating a registered child of an actual
read parent. Quote order and typography carry no address information. -/
private def numberedChildLookup (p : Provision) (law : String) (s : Snapshot) : Lookup := Id.run do
  let some path := canonicalPath? p.paragraph | return .missingPosition
  let parentPath := path.dropLast
  if parentPath.isEmpty then return .missingPosition
  let parent := String.intercalate "." (parentPath.map toString)
  let parents := s.items.filter (fun i => i.loc.sec.articleId == p.article && i.loc.path == parent &&
    i.loc.sec.lawId == law && i.loc.valid)
  match parents with
  | [] => return .missingPosition
  | [i] =>
    if !i.loc.sec.hasPath path then
      if i.loc.sec.childPaths.any (fun child => child.dropLast == parentPath && i.loc.sec.hasPath child)
      then return .missingPosition
      else return .missingItemEvidence
    if !i.read then return .unreadPosition
    let some texts := recordedChildTexts? s i.loc.sec parentPath | return .missingItemEvidence
    let rules := i.rules.filter (fun r => matchChildQuote texts r.quote == some path)
    if rules.isEmpty then return .missingItemEvidence
    return .foundThroughParent parent rules
  | _ => return .ambiguousPosition

def lookup (p : Provision) (s : Snapshot) : Lookup :=
  match p.law with
  | .pending .. => .unregisteredLaw
  | .registered law =>
    if !s.acceptsLaw law || p.edition != s.edition then .unavailableEdition
    else
      -- Reject unrelated articles before validating a full section path.
      match s.items.filter (fun i =>
        i.loc.sec.articleId == p.article && i.loc.path == p.paragraph &&
        i.loc.sec.lawId == s.law && i.loc.valid) with
      | [] => if p.paragraph.toList.any (· == '.') then numberedChildLookup p s.law s else .missingPosition
      | [i] => if i.read then .found i.rules else .unreadPosition
      | _ => .ambiguousPosition

/-- 合成快照：相同基号、不同印刷形态决不能互相匹配。
此回归不声称存在已抽取的民航规则。 -/
example :
    let sec : Sec := {
      id := "fixture#art91.03"
      lawId := "fixture"
      articleNo := 91
      articleSuffix := .dotted "03" (by decide)
      status := .inForce
      subs := [("1", .inForce)] }
    let rule : Norm := { kind := .other, who := "", what := "synthetic", quote := "synthetic" }
    let snapshot : Snapshot := { law := "fixture", edition := "v1", items := [⟨⟨sec, "1", some 0⟩, [rule], true⟩] }
    let p : Provision := ⟨.registered "fixture", "v1", .dotted 91 "03", "1"⟩
    lookup p snapshot = .found [rule] ∧
      lookup { p with article := .ordinary 91 } snapshot = .missingPosition ∧
      lookup { p with article := .inserted 91 3 } snapshot = .missingPosition ∧
      lookup { p with article := .dotted 91 "3" } snapshot = .missingPosition ∧
      lookup { p with edition := "v0" } snapshot = .unavailableEdition ∧
      lookup { p with law := .registered "reviewed-alias" }
        { snapshot with lawAliases := ["reviewed-alias"] } = .found [rule] ∧
      lookup { p with law := .registered "reviewed-alias", edition := "v0" }
        { snapshot with lawAliases := ["reviewed-alias"] } = .unavailableEdition ∧
      lookup { p with law := .registered "unrelated" }
        { snapshot with lawAliases := ["reviewed-alias"] } = .unavailableEdition := by decide

/-- 历史的成组核验先取已登记的父款，再由见证按各项完整引句筛选。
此入口不返回某个子项的语义一致结论；新的单项核验必须使用精确 lookup。
错误版别、未知子路径仍不得退化成父款。 -/
def lookupRecordedParent (p : Provision) (s : Snapshot) : Lookup :=
  match lookup p s with
  | .foundThroughParent parent _ => lookup { p with paragraph := parent } s
  | result => result

def Lookup.decode (result : Lookup) (review : List Norm → Option α) : Option α :=
  match result with
  | .found rules | .foundThroughParent _ rules => review rules
  | _ => none

/-- Some true/false records agreement/disagreement on the reviewed projection only.
Unavailable source positions and unsupported extractions yield no comparison. -/
def Lookup.agreesWith [DecidableEq α] (result : Lookup) (review : List Norm → Option α)
    (modeled : α) : Option Bool :=
  (result.decode review).map (fun extracted => decide (extracted = modeled))

/-- AI: This advisory compares only a trigger condition or an exclusion.
It does not classify all legal relationships in a paragraph. -/
inductive ConditionRelation where
  | condition
  | exclusion
  deriving DecidableEq, Repr

def ConditionRelation.extractedText (role : ConditionRelation) (rule : Norm) : List String :=
  match role with
  | .condition => rule.cond
  | .exclusion => rule.exc

/-- AI: Keep a missing or ambiguous witness distinct from a contradiction. -/
inductive RelationEvidenceGap where
  | unregisteredLaw | lawMismatch | editionMismatch | unavailableEdition
  | missingPosition | missingItemEvidence | ambiguousPosition | unreadPosition
  | emptyQuotation | missingQuotation | ambiguousQuotation
  | missingRelation | malformedRelation | unsupportedRelation
  deriving DecidableEq, Repr

inductive RelationComparison (α : Type) where
  | unavailable (reason : RelationEvidenceGap)
  | agrees
  | differs (expected observed : α)
  deriving DecidableEq, Repr

def compareConditionRelation [DecidableEq α] (source : SourceText) (result : Lookup)
    (role : ConditionRelation) (decode : List String → Option α)
    (expected : α) : RelationComparison α := Id.run do
  if source.quotation.trimAscii.isEmpty then return .unavailable .emptyQuotation
  let rules ← match result with
    | .unregisteredLaw => return .unavailable .unregisteredLaw
    | .unavailableEdition => return .unavailable .unavailableEdition
    | .missingPosition => return .unavailable .missingPosition
    | .missingItemEvidence => return .unavailable .missingItemEvidence
    | .ambiguousPosition => return .unavailable .ambiguousPosition
    | .unreadPosition => return .unavailable .unreadPosition
    | .found rules | .foundThroughParent _ rules => pure rules
  let rule ← match rules.filter (·.quote == source.quotation) with
    | [] => return .unavailable .missingQuotation
    | [rule] => pure rule
    | _ => return .unavailable .ambiguousQuotation
  let fragments := role.extractedText rule
  if fragments.isEmpty then return .unavailable .missingRelation
  if fragments.any (fun text => text.trimAscii.isEmpty) then return .unavailable .malformedRelation
  let some observed := decode fragments | return .unavailable .unsupportedRelation
  return if observed = expected then .agrees else .differs expected observed

/-- AI: A witness from a different law or edition cannot be used to score this
relation. The expected value comes from separately declared semantics. -/
def Snapshot.compareConditionRelation [DecidableEq α] (snapshot : Snapshot) (source : SourceText)
    (role : ConditionRelation) (decode : List String → Option α)
    (expected : α) : RelationComparison α :=
  match source.provision.law with
  | .pending .. => .unavailable .unregisteredLaw
  | .registered law =>
    if !snapshot.acceptsLaw law then .unavailable .lawMismatch
    else if source.provision.edition != snapshot.edition then .unavailable .editionMismatch
    else NormSemanticsPilot.compareConditionRelation source (lookup source.provision snapshot)
      role decode expected

-- AI: No matching Norm is not positive evidence of an omitted or absent exception.
example (source : SourceText) (decode : List String → Option (List String))
    (h : source.quotation.trimAscii.isEmpty = false) :
    compareConditionRelation source (.found []) .exclusion decode [] = .unavailable .missingQuotation := by
  simp [compareConditionRelation, h]

theorem unavailableEdition_agreesWith [DecidableEq α] (review : List Norm → Option α)
    (modeled : α) : Lookup.unavailableEdition.agreesWith review modeled = none := rfl

end NormSemanticsPilot

-- Public imports for law adapters. The historical pilot names remain usable.
namespace CnLawNormVerify
export NormSemanticsPilot (Snapshot Lookup lookup lookupRecordedParent snapshotMatchesSource)
/-- 名称和独立版别字段联合识别，不把名称本身当作版本。
未知名称、缺版别或不唯一证据均待定。 -/
def compareEditionName (expected : CnLaw.Edition.Reference)
    (names : List CnLaw.Edition.NamedReference) (title : String) (key : Option String) : Option Bool :=
  (CnLaw.Edition.resolveNamed names title key).map (fun actual => actual == expected)

/-- 用真实全国快照的法律身份、独立版别键及骨架法名对照作者的版别名称映射。
这不是抽取规则内容或个案适用的一致性结论。 -/
def editionNameRegressions (family : CnLaw.Edition.Family α) (snapshot : Snapshot)
    (statute : CnLaw.Statute) : List Bool :=
  let expected : CnLaw.Edition.Reference := ⟨family.instrument, snapshot.edition⟩
  let names := family.namedReferences
  let compare := compareEditionName expected names statute.titleZh
  let alternate := names.find? (fun n =>
    n.reference.key != snapshot.edition && n.title == statute.titleZh)
  [statute.id == snapshot.law, snapshot.acceptsLaw family.instrument, compare (some snapshot.edition) == some true, compare none == none,
    compareEditionName expected names (statute.titleZh ++ "（未核对称谓）") (some snapshot.edition) == none] ++
    (alternate.map (fun n => [compare (some n.reference.key) == some false])).getD []

end CnLawNormVerify
