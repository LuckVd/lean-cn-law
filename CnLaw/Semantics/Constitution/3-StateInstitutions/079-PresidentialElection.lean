import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Kernel.OfficeHolding
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«034-ElectoralRights»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«060-CongressTerm»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»

/-!
# 国家主席、副主席的选举、资格和任期

两职务均由全国人大选举。资格独立于选举事实。2018 年仅删除连续任职限制，任期对应关系沿用。
-/

namespace CnLaw.Semantics.Constitution.PresidentialElection
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.PrivateProperty (protectListedOwnership)
open CnLaw.Semantics.Constitution.ElectoralRights
open CnLaw.Semantics.Constitution.CongressTerm (termLength)

formalized_article article79
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜中华人民共和国主席、副主席由全国人民代表大会选举。
  | S election source 79 "1"
    -- AI 层级原文：名词短语｜中华人民共和国主席、副主席
    | NOUN
      | PROPN "中华人民共和国" =>
          use_term stateNature.prcTerm =>
            model electCountry : ObjectId := stateNature.subject.id =>
              { explanation := "限定两职务所属国家。", value := .term electCountry }
      -- AI 层级原文：名词短语｜主席、副主席
      | NOUN collect_selected offices
        | NOUN "主席" =>
            model electPresident : (ClauseKey `office) := ⟨⟨"cn.office.president"⟩⟩ =>
              { explanation := "国家主席职务。", value := .term electPresident }
        | PUNCT "、",
          { explanation := "并列国家主席、副主席。", value := .term election.offices }
        | NOUN "副主席" .conj =>
            model electVicePresident : (ClauseKey `office) := ⟨⟨"cn.office.vicePresident"⟩⟩ =>
              { explanation := "国家副主席职务。", value := .term electVicePresident }
    -- AI 层级原文：动词短语｜由全国人民代表大会选举
    | VERB
      -- AI 层级原文：介词短语·修饰｜由全国人民代表大会
      | ADP .adjunction
        | ADP "由",
            { explanation := "引出唯一明列的选举机关。", value := .term election.elector }
        | PROPN "全国人民代表大会" =>
            use_term powerOrgans.npcTerm =>
              model elector : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
                { explanation := "沿用第二条的全国人民代表大会。", value := .term elector }
      | VERB "选举" =>
          model electAction : (ClauseKey `personnelAction) := ⟨⟨"cn.action.elect"⟩⟩ =>
            { explanation := "在职务层面确立选举机关。", value := .term electAction }
      , { formalization := fun node =>
          model root_field authority : (ObjectId × CnLaw.Objects.ObjectRef × (ClauseKey `personnelAction) × List (ClauseKey `office)) :=
            (election.electCountry, election.elector, election.electAction, election.offices) =>
          model root_field presidentOfficeId : CnLaw.OfficeHolding.OfficeId :=
            ⟨"prc.office.president"⟩ =>
          model electedAt :=
            (fun (person event : ObjectId) (body : CnLaw.Objects.ObjectRef) (office : (ClauseKey `office))
                (evidence : CnLaw.Objects.ObjectRef → ObjectId → ObjectId → (ClauseKey `personnelAction) → (ClauseKey `office) → FactStatus) =>
              (FactStatus.ofBool (body == election.elector && election.offices.contains office)).and
                (evidence body person event election.electAction office)) => node }
    | PUNCT "。"
  -- AI 层级原文：句子｜有选举权和被选举权的年满四十五周岁的中华人民共和国公民可以被选为中华人民共和国主席、副主席。
  | S eligibility source 79 "2"
    -- AI 层级原文：名词短语｜有选举权和被选举权的年满四十五周岁的中华人民共和国公民
    | NOUN
      -- AI 层级原文：动词短语·修饰｜有选举权和被选举权的
      | VERB .adjunction
        | VERB "有",
            { explanation := "须已享有后列两项权利。", value := .term eligibility.rights }
        -- AI 层级原文：名词短语｜选举权和被选举权
        | NOUN collect_selected rights
          | NOUN "选举权" =>
              use_term votingAndCandidacy.votingRightTerm =>
                model voter : ObjectId := votingAndCandidacy.voteRight =>
                  { explanation := "沿用第三十四条选举权。", value := .term voter }
          | CCONJ "和",
            { explanation := "选举权与被选举权两项均需核定。", value := .term eligibility.rights }
          | NOUN "被选举权" .conj =>
              use_term votingAndCandidacy.candidacyRightTerm =>
                model candidate : ObjectId := votingAndCandidacy.candidacyRight =>
                  { explanation := "沿用第三十四条被选举权。", value := .term candidate }
        | PART "的",
            { explanation := "两项权利限定候选公民。", value := .term eligibility.rights }
      -- AI 层级原文：动词短语·修饰｜年满四十五周岁的
      | VERB .adjunction
        | VERB "年满" =>
            model completed : ObjectId := ⟨"cn.constitution.art79.completed"⟩ =>
              { explanation := "已达到年龄下限，四十五周岁包含本数。", value := .term completed }
        | NUM "四十五" =>
            model minimumAge : Nat := 45 =>
              { explanation := "法定最低已满周岁。", value := .term minimumAge }
        | NOUN "周岁",
            { explanation := "以已满周岁为计量单位。", value := .term eligibility.completed }
        | PART "的",
            { explanation := "年龄限定候选公民。", value := .term eligibility.minimumAge }
      -- AI 层级原文：名词短语｜中华人民共和国公民
      | NOUN
        | PROPN "中华人民共和国" =>
            use_term stateNature.prcTerm =>
              model citizenCountry : ObjectId := stateNature.subject.id =>
                { explanation := "中华人民共和国国籍。", value := .term citizenCountry }
        | NOUN "公民" =>
            use_term protectListedOwnership.citizenTerm =>
              model citizen : ObjectId := protectListedOwnership.citizen =>
                { explanation := "复用第五条后的公民术语。", value := .term citizen }
    -- AI 层级原文：动词短语｜可以被选为中华人民共和国主席、副主席
    | VERB
      | AUX "可以" =>
          model permissionKind : NKind := .permission =>
            { explanation := "规定可被选的资格。", value := .term permissionKind }
      | VERB "被选为" =>
          model electionAct : (ClauseKey `personnelAction) := ⟨⟨"cn.action.elect"⟩⟩ =>
            { explanation := "资格不等于已经当选。", value := .term electionAct }
      -- AI 层级原文：名词短语｜中华人民共和国主席、副主席
      | NOUN
        | PROPN "中华人民共和国" =>
            use_term stateNature.prcTerm =>
              model eligibleCountry : ObjectId := stateNature.subject.id =>
                { explanation := "限定两职务所属国家。", value := .term eligibleCountry }
        -- AI 层级原文：名词短语｜主席、副主席
        | NOUN collect_selected offices
          | NOUN "主席" =>
              model eligiblePresident : (ClauseKey `office) := ⟨⟨"cn.office.president"⟩⟩ =>
                { explanation := "国家主席职务。", value := .term eligiblePresident }
          | PUNCT "、",
            { explanation := "并列国家主席、副主席。", value := .term eligibility.offices }
          | NOUN "副主席" .conj =>
              model eligibleVicePresident : (ClauseKey `office) := ⟨⟨"cn.office.vicePresident"⟩⟩ =>
                { explanation := "国家副主席职务。", value := .term eligibleVicePresident }
      , { formalization := fun node =>
          model root_field conditions : (NKind × ObjectId × ObjectId × Nat × List ObjectId × List (ClauseKey `office)) :=
            (eligibility.permissionKind, eligibility.citizenCountry, eligibility.citizen, eligibility.minimumAge,
              eligibility.rights, eligibility.offices) =>
          model qualifiesAt :=
            (fun (person occasion : ObjectId) (office : (ClauseKey `office))
                (citizenship : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
                (right : ObjectId → ObjectId → ObjectId → FactStatus)
                (age : ObjectId → ObjectId → Option Nat) =>
              let ageStatus := match age person occasion with
                | some years => FactStatus.ofBool (eligibility.minimumAge ≤ years)
                | none => FactStatus.undetermined
              FactStatus.all [.ofBool (eligibility.offices.contains office),
                citizenship person occasion eligibility.citizenCountry eligibility.citizen,
                ageStatus, FactStatus.all (eligibility.rights.map (right person occasion))]) => node }
    | PUNCT "。"
  -- AI 层级原文：句子｜中华人民共和国主席、副主席每届任期同全国人民代表大会每届任期相同连续任职不得超过两届。
  | S term source 79 "3"
      ({ conclusion := "两职位每届任期同全国人大每届任期相同。旧版另有连续任职限制。",
         scopeNote := "2018年起无本款列举的连续届数上限；并不判断个案能否当选。",
         value := tenureAssessment offices })
    -- AI 层级原文：名词短语｜中华人民共和国主席、副主席
    | NOUN
      | PROPN "中华人民共和国" =>
          use_term stateNature.prcTerm =>
            model tenureCountry : ObjectId := stateNature.subject.id =>
              { explanation := "限定两职务所属国家。", value := .term tenureCountry }
      -- AI 层级原文：名词短语｜主席、副主席
      | NOUN collect_selected offices
        | NOUN "主席" =>
            model tenurePresident : (ClauseKey `office) := ⟨⟨"cn.office.president"⟩⟩ =>
              { explanation := "国家主席职务。", value := .term tenurePresident }
        | PUNCT "、",
          { explanation := "并列国家主席、副主席。", value := .term (⟨⟨"cn.office.vicePresident"⟩⟩ : (ClauseKey `office)) }
        | NOUN "副主席" .conj =>
            model tenureVicePresident : (ClauseKey `office) := ⟨⟨"cn.office.vicePresident"⟩⟩ =>
              { explanation := "国家副主席职务。", value := .term tenureVicePresident }
    -- AI 层级原文：动词短语｜每届任期同全国人民代表大会每届任期相同连续任职不得超过两届
    | VERB bind_selected tenureAssessment :=
        (fun (offices : List (ClauseKey `office)) =>
          let ceiling := oldHoldingLimit.map (fun (_, _, _, _, limit) => limit)
          some (offices, referenceBody, congressTerm, ceiling,
              fun (office : (ClauseKey `office)) (presidentialYears congressYears : Nat) =>
                offices.contains office && presidentialYears == congressYears,
              fun (consecutiveTerms : Nat) => ceiling.map (fun limit => decide (consecutiveTerms ≤ limit))))
      -- AI 层级原文：名词短语｜每届任期
      | NOUN
        | DET "每届" =>
            model eachTerm : CnLaw.LegalModel.ScopeQuantifier := .universal =>
              { explanation := "逐届适用。", value := .term CnLaw.LegalModel.ScopeQuantifier.universal }
        | NOUN "任期" =>
            use_term termLength.tenureTerm =>
              model termDuration : ObjectId := termLength.tenure =>
                { explanation := "复用第六十条任期术语。", value := .term termDuration }
      -- AI 层级原文：介词短语·修饰｜同全国人民代表大会每届任期
      | ADP .adjunction
        | ADP "同",
            { explanation := "以全国人大每届任期作为比较对象。", value := .term powerOrgans.npc }
        -- AI 层级原文：名词短语｜全国人民代表大会每届任期
        | NOUN
          | PROPN "全国人民代表大会" =>
              use_term powerOrgans.npcTerm =>
                model referenceBody : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
                  { explanation := "沿用第二条的全国人民代表大会。", value := .term powerOrgans.npc }
          | DET "每届",
              { explanation := "逐届比较全国人大任期。", value := .term CnLaw.LegalModel.ScopeQuantifier.universal }
          | NOUN "任期" =>
              use_term termLength.tenureTerm =>
                model congressTerm : ObjectId := termLength.tenure =>
                  { explanation := "对照第六十条任期。", value := .term congressTerm }
      | ADJ "相同" =>
          model equality : ObjectId := ⟨"cn.constitution.art79.equality"⟩ =>
            { explanation := "规定任期相同。", value := .term equality }
      | PUNCT "，" through .amended2004
      -- AI 层级原文：动词短语｜连续任职不得超过两届
      | VERB .conj through .amended2004
          bind_selected oldHoldingLimit := ((consecutive, holding, historicalKind, exceed, limit))
        | ADV "连续" =>
            model consecutive : ObjectId := ⟨"cn.constitution.art79.consecutive"⟩ =>
              { explanation := "上限仅涉及连续任职。", value := .term consecutive }
        | VERB "任职" =>
            model holding : ObjectId := ⟨"cn.constitution.art79.holding"⟩ =>
              { explanation := "针对连续任职的届数。", value := .term holding }
        | AUX "不得" =>
            model historicalKind : NKind := .prohibition =>
              { explanation := "旧版禁止超过上限。", value := .term historicalKind }
        | VERB "超过" =>
            model exceed : ObjectId := ⟨"cn.constitution.art79.exceed"⟩ =>
              { explanation := "超过两届才触发旧版禁止。", value := .term exceed }
        -- AI 层级原文：名词短语｜两届
        | NOUN
          | NUM "两" =>
              model limit : Nat := 2 =>
                { explanation := "旧版明列两届上限。", value := .term termLength.tenure }
          | NOUN "届",
              { explanation := "按连续任职届数计量。", value := .term termLength.tenure }
      , { description := "任期相同持续适用；连续届数仅在旧版文字存在。"
          formalization := fun node => model durationRelation : ObjectId := equality => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.PresidentialElection

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«079-PresidentialElection»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.PresidentialElection
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)

private def rows := article79.reviewProjection.sentences
private def reference := CnLawNational.N.Constitution.S001.i_164.rules ++ CnLawNational.N.Constitution.S001.i_165.rules ++ CnLawNational.N.Constitution.S001.i_166.rules
#guard rows.length == 18 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  reference.map (·.quote)
#guard reference.map (·.kind) == [.procedure, .permission, .other]
private def states : List FactStatus := [.established, .negated, .undetermined]

open CnLaw.Semantics.Constitution
private def editions : List Edition :=
  [.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018]
#guard election.authority.2 == (powerOrgans.npc, ⟨⟨"cn.action.elect"⟩⟩, [⟨⟨"cn.office.president"⟩⟩, ⟨⟨"cn.office.vicePresident"⟩⟩])
#guard editions.all fun edition => (term.modelAt edition).any fun model =>
  let (offices, chamber, basis, ceiling, equalTerm, underCap) := model.expected
  offices == [⟨⟨"cn.office.president"⟩⟩, ⟨⟨"cn.office.vicePresident"⟩⟩] && chamber == powerOrgans.npc &&
    basis == ⟨"cn.constitution.art60.tenure"⟩ &&
    ceiling == (if edition == .amended2018 then none else some 2) &&
    equalTerm ⟨⟨"cn.office.president"⟩⟩ 5 5 && equalTerm ⟨⟨"cn.office.vicePresident"⟩⟩ 5 5 && !equalTerm ⟨⟨"cn.office.vicePresident"⟩⟩ 4 5 &&
    !equalTerm ⟨⟨"cn.office.premier"⟩⟩ 5 5 &&
    underCap 2 == (if edition == .amended2018 then none else some true) &&
    underCap 3 == (if edition == .amended2018 then none else some false)
#guard (rows.filter fun row => row.source.quotation.startsWith
  "中华人民共和国主席、副主席每届任期").all fun row =>
  let modern := row.source.provision.edition == "2018-03-11"
  (row.source.quotation.splitOn "连续任职不得超过两届").length == (if modern then 1 else 2)
private def person : ObjectId := ⟨"candidate"⟩
private def occasion : ObjectId := ⟨"election"⟩
#guard states.all fun citizenship => states.all fun vote => states.all fun candidacy =>
  let citizen := fun p t _ _ => if (p,t) == (person,occasion) then citizenship else .undetermined
  let rights := fun p t key =>
    if (p,t) != (person,occasion) then .undetermined
    else if key == ⟨"cn.constitution.rightToVote"⟩ then vote
    else if key == ⟨"cn.constitution.rightToStandForElection"⟩ then candidacy else .undetermined
  let query := fun office years => eligibility.qualifiesAt person occasion office citizen rights (fun _ _ => years)
  query ⟨⟨"cn.office.president"⟩⟩ (some 45) == FactStatus.all [citizenship,vote,candidacy] &&
  query ⟨⟨"cn.office.vicePresident"⟩⟩ (some 45) == FactStatus.all [citizenship,vote,candidacy] &&
  query ⟨⟨"cn.office.vicePresident"⟩⟩ (some 44) == .negated &&
  query ⟨⟨"cn.office.premier"⟩⟩ (some 45) == .negated &&
  query ⟨⟨"cn.office.president"⟩⟩ none == FactStatus.all [citizenship,vote,candidacy,.undetermined]

CNLAW-END-TESTS -/
