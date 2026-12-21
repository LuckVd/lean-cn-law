import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«079-PresidentialElection»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«065-StandingCommitteeComposition»

/-!
# 主席、副主席缺位及补选前代理

主席单缺、副主席单缺及两职同时缺位分别核验。共同缺位下的补选机关和暂时代理职务不同。
-/

namespace CnLaw.Semantics.Constitution.PresidentialVacancies
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.PresidentialElection (election)
open CnLaw.Semantics.Constitution.StandingCommitteeComposition (offices)

formalized_article article84
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜中华人民共和国主席缺位的时候，由副主席继任主席的职位。
  | S succession source 84 "1"
    -- AI 层级原文：名词短语·修饰｜中华人民共和国主席缺位的时候
    | NOUN .adjunction
      -- AI 层级原文：动词短语·修饰｜中华人民共和国主席缺位的
      | VERB .adjunction
        -- AI 层级原文：名词短语｜中华人民共和国主席
        | NOUN
          | PROPN "中华人民共和国" =>
              use_term stateNature.prcTerm =>
                model_word vacantOfficeState : ObjectId := stateNature.subject.id =>
                  { explanation := "限定中华人民共和国。", value := .term vacantOfficeState }
          | NOUN "主席" =>
              model_word vacantOffice : Personnel.Office := election.electPresident =>
                { explanation := "沿用第七十九条的国家职务。", value := .term vacantOffice }
        | VERB "缺位" =>
            model_word vacancy : ObjectId := ⟨"cn.constitution.art84.vacancy"⟩ =>
              { explanation := "本句核对相应职务缺位。", value := .term vacancy }
        | PART "的",
            { explanation := "引出适用条件。", value := .term succession.vacancy }
      | NOUN "时候",
          { explanation := "限于缺位时。", value := .term succession.vacancy }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜由副主席继任主席的职位
    | VERB
      -- AI 层级原文：介词短语·修饰｜由副主席
      | ADP .adjunction
        | ADP "由",
            { explanation := "引出本句承担者。", value := .term succession.successor }
        | NOUN "副主席" =>
            model_word successor : Personnel.Office := election.electVicePresident =>
              { explanation := "沿用第七十九条的国家职务。", value := .term successor }
      | VERB "继任" =>
          model_word succeed : ObjectId := ⟨"cn.constitution.art84.succeed"⟩ =>
            { explanation := "副主席依缺位规则继任主席。", value := .term succeed }
      -- AI 层级原文：名词短语｜主席的职位
      | NOUN
        -- AI 层级原文：名词短语·修饰｜主席的
        | NOUN .adjunction
          | NOUN "主席" =>
              model_word target : Personnel.Office := election.electPresident =>
                { explanation := "沿用第七十九条的国家职务。", value := .term target }
          | PART "的",
              { explanation := "继任对象是主席职位。", value := .term succession.target }
        | NOUN "职位" =>
            model_word position : ObjectId := ⟨"cn.constitution.art84.position"⟩ =>
              { explanation := "职位与具体持有人分开。", value := .term position }
      , { formalization := fun node =>
          model_phrase root_field rule : (Personnel.Office × ObjectId × Personnel.Office) :=
            (succession.successor, succession.succeed, succession.target) =>
          model_phrase successionAt :=
            (fun (holder : Personnel.Office) (vacancyCase : ObjectId)
                (vacant : ObjectId → Personnel.Office → FactStatus) =>
              FactStatus.all [.ofBool (holder == succession.successor),
                vacant vacancyCase succession.vacantOffice,
                (vacant vacancyCase succession.successor).not]) => node }
    | PUNCT "。"
  -- AI 层级原文：句子｜中华人民共和国副主席缺位的时候，由全国人民代表大会补选。
  | S electVice source 84 "2"
    -- AI 层级原文：名词短语·修饰｜中华人民共和国副主席缺位的时候
    | NOUN .adjunction
      -- AI 层级原文：动词短语·修饰｜中华人民共和国副主席缺位的
      | VERB .adjunction
        -- AI 层级原文：名词短语｜中华人民共和国副主席
        | NOUN
          | PROPN "中华人民共和国" =>
              use_term stateNature.prcTerm =>
                model_word vacantOfficeState : ObjectId := stateNature.subject.id =>
                  { explanation := "限定中华人民共和国。", value := .term vacantOfficeState }
          | NOUN "副主席" =>
              model_word vacantOffice : Personnel.Office := election.electVicePresident =>
                { explanation := "沿用第七十九条的国家职务。", value := .term vacantOffice }
        | VERB "缺位" =>
            model_word vacancy : ObjectId := ⟨"cn.constitution.art84.vacancy"⟩ =>
              { explanation := "本句核对相应职务缺位。", value := .term vacancy }
        | PART "的",
            { explanation := "引出适用条件。", value := .term electVice.vacancy }
      | NOUN "时候",
          { explanation := "限于缺位时。", value := .term electVice.vacancy }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜由全国人民代表大会补选
    | VERB
      -- AI 层级原文：介词短语·修饰｜由全国人民代表大会
      | ADP .adjunction
        | ADP "由",
            { explanation := "引出本句承担者。", value := .term electVice.elector }
        | PROPN "全国人民代表大会" =>
            use_term powerOrgans.npcTerm =>
              model_word elector : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
                { explanation := "沿用第二条的全国人民代表大会。", value := .term elector }
      | VERB "补选" =>
          model_word byElection : ObjectId := ⟨"cn.constitution.art84.byElection"⟩ =>
            { explanation := "本款为副主席缺位的补选。", value := .term byElection }
      , { formalization := fun node =>
          model_phrase root_field authority : (CnLaw.Objects.ObjectRef × ObjectId × Personnel.Office) :=
            (electVice.elector, electVice.byElection, electVice.vacantOffice) =>
          model_phrase electionRequiredAt :=
            (fun (actor : CnLaw.Objects.ObjectRef) (vacancyCase : ObjectId)
                (vacant : ObjectId → Personnel.Office → FactStatus) =>
              FactStatus.all [.ofBool (actor == electVice.elector),
                vacant vacancyCase electVice.vacantOffice,
                (vacant vacancyCase election.electPresident).not]) => node }
    | PUNCT "。"
  -- AI 层级原文：句子｜中华人民共和国主席、副主席都缺位的时候，由全国人民代表大会补选；在补选以前，由全国人民代表大会常务委员会委员长暂时代理主席职位。
  | S jointVacancy source 84 "3"
    -- AI 层级原文：名词短语·修饰｜中华人民共和国主席、副主席都缺位的时候
    | NOUN .adjunction
      -- AI 层级原文：动词短语·修饰｜中华人民共和国主席、副主席都缺位的
      | VERB .adjunction
        -- AI 层级原文：名词短语｜中华人民共和国主席、副主席
        | NOUN
          | PROPN "中华人民共和国" =>
              use_term stateNature.prcTerm =>
                model_word vacantOfficesState : ObjectId := stateNature.subject.id =>
                  { explanation := "限定中华人民共和国。", value := .term vacantOfficesState }
          -- AI 层级原文：名词短语｜主席、副主席
          | NOUN collect_selected vacantOffices
            | NOUN "主席" =>
                model_word vacantOfficesPresident : Personnel.Office := election.electPresident =>
                  { explanation := "沿用第七十九条的国家职务。", value := .term vacantOfficesPresident }
            | PUNCT "、" =>
                ClauseTree.word { explanation := "主席、副主席并列。", value := .term jointVacancy.vacantOffices }
            | NOUN "副主席" .conj =>
                model_word vacantOfficesVice : Personnel.Office := election.electVicePresident =>
                  { explanation := "沿用第七十九条的国家职务。", value := .term vacantOfficesVice }
        -- AI 层级原文：动词短语｜都缺位的
        | VERB
          | ADV "都",
              { explanation := "两职均须缺位。", value := .term jointVacancy.vacantOffices }
          | VERB "缺位" =>
              model_word vacancy : ObjectId := ⟨"cn.constitution.art84.vacancy"⟩ =>
                { explanation := "同一事件中两职均缺位。", value := .term vacancy }
          | PART "的",
              { explanation := "引出共同缺位条件。", value := .term jointVacancy.vacancy }
      | NOUN "时候",
          { explanation := "条件支配补选与补选前临时代理。", value := .term jointVacancy.vacancy }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜由全国人民代表大会补选
    | VERB
      -- AI 层级原文：介词短语·修饰｜由全国人民代表大会
      | ADP .adjunction
        | ADP "由",
            { explanation := "引出共同缺位时的补选机关。", value := .term jointVacancy.elector }
        | PROPN "全国人民代表大会" =>
            use_term powerOrgans.npcTerm =>
              model_word elector : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
                { explanation := "沿用第二条的全国人民代表大会。", value := .term elector }
      | VERB "补选" =>
          model_word byElection : ObjectId := electVice.byElection =>
            { explanation := "本款补选两职。", value := .term byElection }
    | PUNCT "；"
    -- AI 层级原文：动词短语｜在补选以前，由全国人民代表大会常务委员会委员长暂时代理主席职位
    | VERB
      -- AI 层级原文：介词短语·修饰｜在补选以前
      | ADP .adjunction
        | ADP "在",
            { explanation := "引出暂时代理的期间。", value := .term jointVacancy.pending }
        | VERB "补选",
            { explanation := "回指本次两职补选。", value := .term jointVacancy.byElection }
        | ADP "以前" =>
            model_word pending : ObjectId := ⟨"cn.constitution.art84.pending"⟩ =>
              { explanation := "仅限本次补选以前。", value := .term pending }
      | PUNCT "，"
      -- AI 层级原文：介词短语·修饰｜由全国人民代表大会常务委员会委员长
      | ADP .adjunction
        | ADP "由",
            { explanation := "引出暂时代理的职务。", value := .term jointVacancy.chair }
        -- AI 层级原文：名词短语｜全国人民代表大会常务委员会委员长
        | NOUN
          | PROPN "全国人民代表大会常务委员会" =>
              use_term standing.npcscTerm =>
                model_word committee : CnLaw.Objects.ObjectRef := standing.committee =>
                  { explanation := "沿用第五十七条的全国人大常委会。", value := .term committee }
          | NOUN "委员长" =>
              use_term offices.chairTerm =>
                model_word chair : ObjectId := offices.chair =>
                  { explanation := "复用第六十五条明确的委员长职务。", value := .term chair }
      | ADV "暂时" =>
          model_word temporary : ObjectId := ⟨"cn.constitution.art84.temporary"⟩ =>
            { explanation := "只规定过渡代理。", value := .term temporary }
      | VERB "代理" =>
          model_word act : ObjectId := ⟨"cn.constitution.art84.act"⟩ =>
            { explanation := "暂时代理主席职位，并不继任。", value := .term act }
      -- AI 层级原文：名词短语｜主席职位
      | NOUN
        | NOUN "主席" =>
            model_word actingOffice : Personnel.Office := election.electPresident =>
              { explanation := "沿用第七十九条的国家职务。", value := .term actingOffice }
        | NOUN "职位" =>
            model_word position : ObjectId := succession.position =>
              { explanation := "代理主席职位。", value := .term position }
      , { formalization := fun node =>
          model_phrase root_field rule :
            (List Personnel.Office × CnLaw.Objects.ObjectRef × ObjectId × CnLaw.Objects.ObjectRef × ObjectId × Personnel.Office) :=
            (jointVacancy.vacantOffices, jointVacancy.elector, jointVacancy.byElection,
              jointVacancy.committee, jointVacancy.chair, jointVacancy.actingOffice) =>
          model_phrase bothVacant :=
            (fun (vacancyCase : ObjectId) (vacant : ObjectId → Personnel.Office → FactStatus) =>
              FactStatus.all (jointVacancy.vacantOffices.map (vacant vacancyCase))) =>
          model_phrase electionRequiredAt :=
            (fun (vacancyCase : ObjectId) (actor : CnLaw.Objects.ObjectRef) (vacant : ObjectId → Personnel.Office → FactStatus) =>
              (FactStatus.ofBool (actor == jointVacancy.elector)).and (bothVacant vacancyCase vacant)) =>
          model_phrase actingAt :=
            (fun (vacancyCase : ObjectId) (organ : CnLaw.Objects.ObjectRef) (role : ObjectId) (office : Personnel.Office)
                (vacant : ObjectId → Personnel.Office → FactStatus)
                (pending : ObjectId → CnLaw.Objects.ObjectRef → ObjectId → ObjectId → FactStatus) =>
              FactStatus.all [.ofBool
                (organ == jointVacancy.committee && role == jointVacancy.chair && office == jointVacancy.actingOffice),
                bothVacant vacancyCase vacant,
                pending vacancyCase jointVacancy.elector jointVacancy.byElection jointVacancy.pending]) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.PresidentialVacancies

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«084-PresidentialVacancies»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.PresidentialVacancies
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)

private def rows := article84.reviewProjection.sentences
private def reference := CnLawNational.N.Constitution.S001.i_172.rules ++ CnLawNational.N.Constitution.S001.i_173.rules ++ CnLawNational.N.Constitution.S001.i_174.rules
#guard rows.length == 18 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  (reference.take 3).map (·.quote)
#guard reference.map (·.kind) == [.procedure, .procedure, .procedure, .procedure]
private def states : List FactStatus := [.established, .negated, .undetermined]

open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.StandingCommitteeComposition (offices)
private def event : ObjectId := ⟨"joint-case"⟩
#guard jointVacancy.vacantOffices == [.president,.vicePresident]
#guard states.all fun president => states.all fun vice => states.all fun waiting =>
  let vacant := fun caseId office =>
    if caseId != event then .undetermined
    else if office == Personnel.Office.president then president else vice
  let pending := fun caseId body action period =>
    if (caseId,body,action,period) == (event,powerOrgans.npc,
        ⟨"cn.constitution.art84.byElection"⟩,⟨"cn.constitution.art84.pending"⟩)
    then waiting else .undetermined
  succession.successionAt .vicePresident event vacant == president.and vice.not &&
  succession.successionAt .president event vacant == .negated &&
  electVice.electionRequiredAt powerOrgans.npc event vacant == vice.and president.not &&
  jointVacancy.electionRequiredAt event powerOrgans.npc vacant == president.and vice &&
  jointVacancy.electionRequiredAt event standing.committee vacant == .negated &&
  jointVacancy.actingAt event standing.committee offices.chair .president vacant pending ==
    FactStatus.all [president,vice,waiting] &&
  jointVacancy.actingAt event standing.committee offices.secretary .president vacant pending == .negated

CNLAW-END-TESTS -/
