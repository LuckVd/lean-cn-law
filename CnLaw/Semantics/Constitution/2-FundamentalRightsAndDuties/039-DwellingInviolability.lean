import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«033-CitizenshipAndRights»

/-!
# 宪法第二章：住宅不受侵犯

两句均属于第三十九条第一款。住宅与公民的联系不以已证所有权为前提。
第二句共用住宅对象，但两处「非法」分别限定搜查和侵入；一项的行为或
违法证据不替代另一项，也不能移用于另一住宅或事件。
-/
namespace CnLaw.Semantics.Constitution.DwellingInviolability

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.PrivateProperty (protectListedOwnership)
open CnLaw.Semantics.Constitution.CitizenshipAndRights

formalized_article article39
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜中华人民共和国公民的住宅不受侵犯。
  | S dwellingInviolable source 39 "1"
    -- AI 层级原文：名词短语｜中华人民共和国公民的住宅
    | NOUN
      -- AI 层级原文：名词短语·修饰｜中华人民共和国公民的
      | NOUN .adjunction
        -- AI 层级原文：名词短语｜中华人民共和国公民
        | NOUN
          | PROPN "中华人民共和国" =>
              use_term stateNature.prcTerm =>
                model_word country : ObjectId := defineCitizenship.citizenshipState =>
                  { explanation := "沿用第三十三条所指的国籍国家。", value := .term country }
          | NOUN "公民" =>
              use_term protectListedOwnership.citizenTerm =>
                model_word citizenship :
                  (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
                  defineCitizenship.model.expected.recognition =>
                  { explanation := "公民身份沿用第三十三条，不等同于房屋所有权。",
                    value := .term citizenship }
        | PART "的",
          { explanation := "住宅与该公民的居住关系须另证，不要求所有权。", value := .term dwellingInviolable.citizenship }
      | NOUN "住宅" export_term dwellingTerm =>
          model_word dwelling : ObjectId := ⟨"cn.constitution.art39.dwelling"⟩ =>
            { explanation := "公民生活居住的住宅；是否属于同一公民的住宅须另以事实核实。",
              value := .term dwelling }
    -- AI 层级原文：动词短语｜不受侵犯
    | VERB
      | ADV "不" =>
          model_word negation : (FactStatus → FactStatus) := FactStatus.not =>
            { explanation := "否定住宅遭受侵犯；缺少侵犯证据不等于已证明未受侵犯。", value := .term negation }
      | AUX "受" =>
          model_word affects : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) :=
            PropertyAttribution.mk =>
            { explanation := "住宅是受到侵犯的对象，不是施加侵犯的主体。", value := .term affects }
      | VERB "侵犯" =>
          model_word infringement : ObjectId := ⟨"cn.constitution.art39.infringement"⟩ =>
            { explanation := "指对住宅的侵犯行为，不是整句所确认的权利。", value := .term infringement }
      , { formalization := fun node =>
            model_phrase root_field rightModality : NKind := .right =>
            model_phrase root_field protectedAgainst : (PropertyAttribution ObjectId ObjectId) :=
              (dwellingInviolable.affects dwellingInviolable.dwelling dwellingInviolable.infringement) =>
            model_phrase root_field protection :
              (CnLaw.RulePair.Rule (FactStatus × (FactStatus × FactStatus × FactStatus) × FactStatus)
                (NKind × ObjectId) FactStatus) :=
              { applies := fun (scope, identity, residence) =>
                  let citizenship := dwellingInviolable.citizenship
                  scope.and ((citizenship.activeStatus identity).and residence)
                blocked := fun _ => .negated
                effect := (rightModality, protectedAgainst.subject) } =>
            model_phrase protectedAt :
              ((Time : Type) → Time → ObjectId → ObjectId → FactStatus →
                (ObjectId → ObjectId → FactStatus) →
                (Time → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                (Time → ObjectId → ObjectId → ObjectId → FactStatus) → FactStatus) :=
              (fun _ instant person home scope classify nationality resides =>
                protection.activeStatus (scope, (scope, classify person defineCitizenship.person,
                  nationality instant person dwellingInviolable.country
                    defineCitizenship.hasNationality defineCitizenship.nationality),
                  resides instant person home protectedAgainst.subject)) =>
            model_phrase infringementAbsentOn :
              (ObjectId → (ObjectId → ObjectId → ObjectId → FactStatus) → FactStatus) :=
              (fun residence evidence => dwellingInviolable.negation
                (evidence residence protectedAgainst.subject protectedAgainst.property)) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜禁止非法搜查或者非法侵入公民的住宅。
  | S prohibitDwellingIntrusions source 39 "1"
    | VERB "禁止" =>
        model_word banModality : NKind := .prohibition =>
          { explanation := "禁止两项非法行为，不据此认定刑事处分或授予搜查权。",
            value := .term banModality }
    -- AI 层级原文：动词短语｜非法搜查或者非法侵入公民的住宅
    | VERB
      -- AI 层级原文：动词短语｜非法搜查或者非法侵入
      | VERB collect_selected branches
        -- AI 层级原文：动词短语｜非法搜查
        | VERB
          | ADV "非法" .advmod =>
              model_word unlawfulSearch : ObjectId := ⟨"cn.constitution.art39.unlawfulDwellingSearch"⟩ =>
                { explanation := "只核本次住宅搜查是否合法。", value := .term unlawfulSearch }
          | VERB "搜查" =>
              model_word search : ObjectId := ⟨"cn.constitution.art39.searchDwelling"⟩ =>
                { explanation := "对象为住宅；不能拿第三十七条的身体搜查事实替代。",
                  value := .term search }
        | CCONJ "或者" =>
            model_word either : (FactStatus → FactStatus → FactStatus) := FactStatus.or =>
              { explanation := "任一分支达到自己的前提即适用，两项可同时发生。",
                value := .term either }
        -- AI 层级原文：动词短语｜非法侵入
        | VERB .conj
          | ADV "非法" .advmod =>
              model_word unlawfulEntry : ObjectId := ⟨"cn.constitution.art39.unlawfulDwellingEntry"⟩ =>
                { explanation := "只核本次住宅侵入是否合法。", value := .term unlawfulEntry }
          | VERB "侵入" =>
              model_word entry : ObjectId := ⟨"cn.constitution.art39.enterDwelling"⟩ =>
                { explanation := "侵入单独判断，不以同时发生搜查为条件。", value := .term entry }
      -- AI 层级原文：名词短语｜公民的住宅
      | NOUN
        -- AI 层级原文：名词短语·修饰｜公民的
        | NOUN .adjunction
          | NOUN "公民" =>
              use_term protectListedOwnership.citizenTerm =>
                model_word root_field targetCitizen :
                  (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
                  defineCitizenship.model.expected.recognition =>
                  { explanation := "所核身份是住宅关联的公民，不是实施搜查或侵入的人。",
                    value := .term targetCitizen }
          | PART "的",
            { explanation := "住宅与该公民的居住关系须另证，不要求所有权。", value := .term prohibitDwellingIntrusions.targetCitizen }
        | NOUN "住宅" =>
            use_term dwellingInviolable.dwellingTerm =>
              model_word targetDwelling : ObjectId := dwellingInviolable.dwelling =>
                { explanation := "复用第一句受保护的住宅，为两项行为的共同对象。",
                  value := .term targetDwelling }
      , { description := "每次搜查或侵入须核同一住宅及该动作各自的非法证据。",
          formalization := fun node =>
            model_phrase root_field prohibition :
              (CnLaw.RulePair.Rule
                (FactStatus × FactStatus × FactStatus × (ObjectId → FactStatus) × (ObjectId → FactStatus))
                (NKind × ObjectId) FactStatus) :=
              { applies := fun (scope, citizen, residence, acts, unlawful) =>
                  let prohibited := prohibitDwellingIntrusions.branches.map fun (condition, act) =>
                    (acts act).and (unlawful condition)
                  scope.and (citizen.and (residence.and
                    (prohibited.foldr prohibitDwellingIntrusions.either .negated)))
                blocked := fun _ => .negated
                effect := (prohibitDwellingIntrusions.banModality, prohibitDwellingIntrusions.targetDwelling) } =>
            model_phrase prohibitAt :
              ((Time : Type) → Time → ObjectId → ObjectId → ObjectId → FactStatus →
                (ObjectId → ObjectId → FactStatus) →
                (Time → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                (Time → ObjectId → ObjectId → ObjectId → FactStatus) →
                (Time → ObjectId → ObjectId → ObjectId → FactStatus) →
                (Time → ObjectId → ObjectId → ObjectId → FactStatus) → FactStatus) :=
              (fun _ instant event resident dwelling scope classify nationality isDwellingOf acted unlawful =>
                let citizenship := prohibitDwellingIntrusions.targetCitizen
                let citizen := citizenship.activeStatus (scope, classify resident defineCitizenship.person,
                  nationality instant resident defineCitizenship.nationalityState
                    defineCitizenship.hasNationality defineCitizenship.nationality)
                prohibition.activeStatus (scope, citizen,
                  isDwellingOf instant resident dwelling prohibitDwellingIntrusions.targetDwelling,
                  acted instant event dwelling, unlawful instant event dwelling)) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.DwellingInviolability

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«039-DwellingInviolability»
import CnLawNational.N.Constitution.S001.Part001
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«037-PersonalFreedom»

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.DwellingInviolability
open CnLaw.Semantics.Constitution.CitizenshipAndRights

private def sentences := article39.reviewProjection.sentences
private def protectedText := "中华人民共和国公民的住宅不受侵犯。"
private def prohibitionText := "禁止非法搜查或者非法侵入公民的住宅。"
#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.quotation == protectedText)).length == 6
#guard (sentences.filter (·.source.quotation == prohibitionText)).length == 6
#guard dwellingInviolable.termEntries.any (fun row => row.declaresTerm && row.spelling == "住宅")
#guard prohibitDwellingIntrusions.termEntries.any (fun row => !row.declaresTerm && row.spelling == "住宅")

private def resident : ObjectId := ⟨"resident"⟩
private def other : ObjectId := ⟨"other-person"⟩
private def house : ObjectId := ⟨"dwelling"⟩
private def otherHouse : ObjectId := ⟨"other-dwelling"⟩
private def event : ObjectId := ⟨"event"⟩
private def otherEvent : ObjectId := ⟨"other-event"⟩
private def protection := dwellingInviolable.model.expected.protection
private def prohibition := prohibitDwellingIntrusions.model.expected.prohibition
private def holder : FactStatus × FactStatus × FactStatus := (.established, .established, .established)
#guard protection.activeStatus (.established, holder, .established) == .established
#guard protection.activeStatus (.established, holder, .undetermined) == .undetermined
#guard protection.activeStatus (.established, holder, .negated) == .negated
#guard prohibition.effect.2 == protection.effect.2

#guard dwellingInviolable.protectedAgainst.subject == dwellingInviolable.dwelling
#guard dwellingInviolable.protectedAgainst.property == dwellingInviolable.infringement

private def evaluateInfringement (place : ObjectId) (status : FactStatus) :=
  dwellingInviolable.infringementAbsentOn place (fun where_ target action =>
    if where_ == house && target == dwellingInviolable.dwelling &&
      action == dwellingInviolable.infringement then status else .undetermined)
#guard [.established, .negated, .undetermined].all (fun status =>
  evaluateInfringement house status == status.not &&
  evaluateInfringement otherHouse status == .undetermined &&
  protection.activeStatus (.established, holder, .established) == .established)


private def only (kind : ObjectId) (state : FactStatus := .established) : ObjectId → FactStatus :=
  fun k => if k == kind then state else .negated
private def applies (act unlawfulness : ObjectId) (status : FactStatus := .established) :=
  prohibition.activeStatus (.established, .established, .established, only act, only unlawfulness status)
#guard applies prohibitDwellingIntrusions.search prohibitDwellingIntrusions.unlawfulSearch == .established
#guard applies prohibitDwellingIntrusions.entry prohibitDwellingIntrusions.unlawfulEntry == .established
#guard applies prohibitDwellingIntrusions.search prohibitDwellingIntrusions.unlawfulEntry == .negated
#guard applies prohibitDwellingIntrusions.entry prohibitDwellingIntrusions.unlawfulSearch == .negated
#guard applies prohibitDwellingIntrusions.search prohibitDwellingIntrusions.unlawfulSearch .undetermined ==
  .undetermined
#guard applies prohibitDwellingIntrusions.entry prohibitDwellingIntrusions.unlawfulEntry .undetermined ==
  .undetermined

private def checkEvent (day : Nat) (e person place : ObjectId) : FactStatus :=
  prohibitDwellingIntrusions.prohibitAt Nat day e person place .established
    (fun p kind => if p == resident && kind == defineCitizenship.person then .established else .undetermined)
    (fun day p country relation nationality =>
      if day == 5 && p == resident && country == defineCitizenship.nationalityState &&
          relation == defineCitizenship.hasNationality && nationality == defineCitizenship.nationality
      then .established else .undetermined)
    (fun _ p d kind =>
      if p == resident && d == house && kind == dwellingInviolable.dwelling then .established else .negated)
    (fun _ ev d k =>
      if ev == event && d == house then only prohibitDwellingIntrusions.search .established k else .negated)
    (fun _ ev d k =>
      if ev == event && d == house then only prohibitDwellingIntrusions.unlawfulSearch .established k else .negated)
#guard checkEvent 5 event resident house == .established
#guard checkEvent 4 event resident house == .undetermined
#guard checkEvent 5 otherEvent resident house == .negated
#guard checkEvent 5 event other house == .negated
#guard checkEvent 5 event resident otherHouse == .negated

private def norm := CnLawNational.N.Constitution.S001.i_93.rules
#guard norm.map (·.quote) ==
  (sentences.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)
#guard norm.map (·.kind) == [protection.effect.1, prohibition.effect.1]
#print axioms prohibitDwellingIntrusions.prohibitAt

private def spanText (row : SentenceProjection) (span : Nat × Nat) : String :=
  ((row.source.quotation.drop span.1).take (span.2 - span.1)).toString

-- In every edition, “的” belongs to the resident modifier, not to the
-- action or the dwelling head. The residence evidence is checked above.
#guard sentences.all fun row =>
  let residentModifier := if row.source.quotation == protectedText then "中华人民共和国公民的" else "公民的"
  row.tree.constituentSpans.any fun modifier =>
    modifier.phrase && modifier.parent.isSome && spanText row modifier.span == residentModifier &&
    row.tree.constituentSpans.any (fun leaf =>
      spanText row leaf.span == "的" && leaf.parent == some modifier.id) &&
    row.tree.constituentSpans.any (fun head =>
      spanText row head.span == "住宅" && head.parent == modifier.parent)

#guard (sentences.filter (·.source.quotation == prohibitionText)).all fun row =>
  row.tree.constituentSpans.any fun alternatives =>
    spanText row alternatives.span == "非法搜查或者非法侵入" && alternatives.parent.isSome &&
    row.tree.constituentSpans.any (fun target =>
      spanText row target.span == "公民的住宅" && target.parent == alternatives.parent) &&
    row.tree.constituentSpans.any (fun first =>
      spanText row first.span == "非法搜查" &&
        row.tree.constituentSpans.any (fun second =>
          spanText row second.span == "非法侵入" && second.parent == first.parent))

open CnLaw.Semantics.Constitution
open prohibitDwellingIntrusions (branches unlawfulSearch search unlawfulEntry entry prohibitAt)
#guard sentences.all fun row =>
  let same := sentences.filter (·.source.provision.edition == row.source.provision.edition)
  let groups := row.tree.subtrees.map fun node => node.children.map (String.join ∘ Tree.tokens)
  row.source.provision.paragraph == "1" && same.map (·.source.quotation) == [protectedText, prohibitionText] &&
    if row.source.quotation == protectedText then
      groups.contains ["中华人民共和国公民的", "住宅"] && groups.contains ["不", "受", "侵犯"]
    else
      groups.contains ["非法搜查或者非法侵入", "公民的住宅"] &&
      groups.contains ["非法搜查", "或者", "非法侵入"] &&
      ["搜查", "侵入"].all fun act =>
        row.tree.subtrees.any fun node =>
          node.children.map (String.join ∘ Tree.tokens) == ["非法", act] &&
          node.children.head?.any (·.value.cat.dependency == some .advmod) &&
          (node.value.cat.dependency == some .conj) == (act == "侵入")

#guard branches == [(unlawfulSearch, search), (unlawfulEntry, entry)]
#guard branches == [(⟨"cn.constitution.art39.unlawfulDwellingSearch"⟩, ⟨"cn.constitution.art39.searchDwelling"⟩),
  (⟨"cn.constitution.art39.unlawfulDwellingEntry"⟩, ⟨"cn.constitution.art39.enterDwelling"⟩)]
private def states39 : List FactStatus := [.established, .negated, .undetermined]
#guard states39.all fun scope => states39.all fun citizen => states39.all fun home =>
  states39.all fun s => states39.all fun us => states39.all fun e => states39.all fun ue =>
    let actual := prohibition.activeStatus (scope, citizen, home,
      (fun key => if key == search then s else if key == entry then e else .undetermined),
      (fun key => if key == unlawfulSearch then us else if key == unlawfulEntry then ue else .undetermined))
    actual == ((scope.and citizen).and home).and ((s.and us).or (e.and ue))

private def classify39 (person kind : ObjectId) : FactStatus :=
  if person == resident && kind == defineCitizenship.person then .established else .undetermined
private def nationality39 (day : Nat) (person : ObjectId) (country : OrgId) (relation kind : ObjectId) :=
  if day == 5 && person == resident && country == defineCitizenship.nationalityState &&
      relation == defineCitizenship.hasNationality && kind == defineCitizenship.nationality
  then FactStatus.established else FactStatus.undetermined
private def resides39 (day : Nat) (person place kind : ObjectId) :=
  if day == 5 && person == resident && place == house && kind == dwellingInviolable.dwelling
  then FactStatus.established else FactStatus.undetermined
#guard [house, otherHouse].map (fun place =>
  dwellingInviolable.protectedAt Nat 5 resident place .established classify39 nationality39 resides39) ==
  [.established, .undetermined]

private def incident39 (act legality : ObjectId) (id : ObjectId := event) :=
  let evidence := fun (wanted : ObjectId) (day : Nat) (ev place key : ObjectId) =>
    if day == 5 && ev == event && place == house && key == wanted
    then FactStatus.established else FactStatus.undetermined
  prohibitAt Nat 5 id resident house .established classify39 nationality39 resides39
    (evidence act) (evidence legality)
open PersonalFreedom.prohibitDetentionAndSearch (searchAction) in
#guard incident39 search unlawfulSearch == .established &&
  incident39 entry unlawfulEntry == .established &&
  incident39 search unlawfulEntry == .undetermined &&
  incident39 entry unlawfulEntry otherEvent == .undetermined &&
  incident39 searchAction unlawfulSearch == .undetermined &&
  incident39 search PersonalFreedom.prohibitDetentionAndSearch.unlawfulSearch == .undetermined
CNLAW-END-TESTS -/
