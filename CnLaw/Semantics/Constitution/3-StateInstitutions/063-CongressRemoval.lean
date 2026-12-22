import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Syntax.ScopedMembers

/-!
# 全国人民代表大会的罢免职权

「有权罢免」位于统领句，管辖各项所列人员。2018 年新增监察委主任，
后续项号顺移。罢免依据、程序和实际决定另行查证。
-/

namespace CnLaw.Semantics.Constitution.StateInstitution

open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans stateNature)

formalized_article article63
  retained_from .enacted1982
  source 63
  where
  -- AI 层级原文：句子｜全国人民代表大会有权罢免下列人员：（一）中华人民共和国主席、副主席；（二）国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长；（三）中央军事委员会主席和中央军事委员会其他组成人员；（四）国家监察委员会主任；最高人民法院院长；最高人民检察院检察长。
  | S removals source "1"
    | PROPN "全国人民代表大会" =>
        use_term powerOrgans.npcTerm =>
          model congress : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
            { explanation := "罢免权的机关。", value := .term congress }
    -- AI 层级原文：动词短语｜有权罢免下列人员：（一）中华人民共和国主席、副主席；（二）国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长；（三）中央军事委员会主席和中央军事委员会其他组成人员；（四）国家监察委员会主任；最高人民法院院长；最高人民检察院检察长。
    | VERB
      | AUX "有权" =>
          model authorityMode : NKind := .power =>
            { explanation := "授予罢免职权。", value := .term authorityMode }
      | VERB "罢免" =>
          model removeAction : (ClauseKey `personnelAction) := ⟨⟨"cn.action.remove"⟩⟩ =>
            { explanation := "统领全部明列职位。", value := .term removeAction }
      -- AI 层级原文：名词短语｜下列人员
      | NOUN
        | DET "下列",
          { explanation := "指向冒号后的各法定编号项，按本版名单确定范围。", value := .term removals.holders }
        | NOUN "人员" =>
            model holders : ListedOfficeHolders ObjectId (ClauseKey `office) :=
              ListedOfficeHolders.exact =>
              { explanation := "所列人员须是相应机关的职务担任者；职务名本身不证明个人任职。",
                value := .term holders }
      | PUNCT "："
      -- AI 层级原文：名词短语｜（一）中华人民共和国主席、副主席；（二）国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长；（三）中央军事委员会主席和中央军事委员会其他组成人员；（四）国家监察委员会主任；最高人民法院院长；最高人民检察院检察长。
      | NOUN collect_selected offices
        -- AI 层级原文：名词短语｜（一）中华人民共和国主席、副主席；
        | NOUN source 63 "1[1].1"
          | PUNCT "（一）"
          -- AI 层级原文：名词短语｜中华人民共和国主席、副主席
          | NOUN
            | PROPN "中华人民共和国" =>
                use_term stateNature.prcTerm =>
                  model countryOfPresidency : (ObjectId ⊕ (ClauseKey `office)) := (.inl stateNature.subject.id) =>
                    { explanation := "主席和副主席所指国家。", value := .term countryOfPresidency }
            -- AI 层级原文：名词短语｜主席、副主席
            | NOUN
              | NOUN "主席" =>
                  model presidentOffice : (ObjectId ⊕ (ClauseKey `office)) := (.inr ⟨⟨"cn.office.president"⟩⟩) =>
                    { explanation := "罢免权所列职位。", value := .term presidentOffice }
              | PUNCT "、"
              | NOUN "副主席" =>
                  model vicePresidentOffice : (ObjectId ⊕ (ClauseKey `office)) := (.inr ⟨⟨"cn.office.vicePresident"⟩⟩) =>
                    { explanation := "罢免权所列职位。", value := .term vicePresidentOffice }
          | PUNCT "；"
        -- AI 层级原文：名词短语｜（二）国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长；
        | NOUN source 63 "1[1].2"
          | PUNCT "（二）"
          -- AI 层级原文：名词短语｜国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长
          | NOUN
            | PROPN "国务院" =>
                model cabinet : (ObjectId ⊕ (ClauseKey `office)) := (.inl powers.premierInstitution) =>
                  { explanation := "本项职务所属国务院。", value := .term cabinet }
            -- AI 层级原文：名词短语｜总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长
            | NOUN
              | NOUN "总理" =>
                  model premierOffice : (ObjectId ⊕ (ClauseKey `office)) := (.inr ⟨⟨"cn.office.premier"⟩⟩) =>
                    { explanation := "罢免权所列职位。", value := .term premierOffice }
              | PUNCT "、"
              | NOUN "副总理" =>
                  model vicePremierOffice : (ObjectId ⊕ (ClauseKey `office)) := (.inr ⟨⟨"cn.office.vicePremier"⟩⟩) =>
                    { explanation := "罢免权所列职位。", value := .term vicePremierOffice }
              | PUNCT "、"
              | NOUN "国务委员" =>
                  model stateCouncillorOffice : (ObjectId ⊕ (ClauseKey `office)) := (.inr ⟨⟨"cn.office.stateCouncillor"⟩⟩) =>
                    { explanation := "罢免权所列职位。", value := .term stateCouncillorOffice }
              | PUNCT "、"
              | NOUN "各部部长" =>
                  model ministerOffice : (ObjectId ⊕ (ClauseKey `office)) := (.inr ⟨⟨"cn.office.minister"⟩⟩) =>
                    { explanation := "罢免权所列职位。", value := .term ministerOffice }
              | PUNCT "、"
              | NOUN "各委员会主任" =>
                  model commissionDirectorOffice : (ObjectId ⊕ (ClauseKey `office)) := (.inr ⟨⟨"cn.office.commissionDirector"⟩⟩) =>
                    { explanation := "罢免权所列职位。", value := .term commissionDirectorOffice }
              | PUNCT "、"
              | NOUN "审计长" =>
                  model auditorGeneralOffice : (ObjectId ⊕ (ClauseKey `office)) := (.inr ⟨⟨"cn.office.auditorGeneral"⟩⟩) =>
                    { explanation := "罢免权所列职位。", value := .term auditorGeneralOffice }
              | PUNCT "、"
              | NOUN "秘书长" =>
                  model secretaryGeneralOffice : (ObjectId ⊕ (ClauseKey `office)) := (.inr ⟨⟨"cn.office.secretaryGeneral"⟩⟩) =>
                    { explanation := "罢免权所列职位。", value := .term secretaryGeneralOffice }
          | PUNCT "；"
        -- AI 层级原文：名词短语｜（三）中央军事委员会主席和中央军事委员会其他组成人员；
        | NOUN source 63 "1[1].3"
          | PUNCT "（三）"
          -- AI 层级原文：名词短语｜中央军事委员会主席和中央军事委员会其他组成人员
          | NOUN
            -- AI 层级原文：名词短语｜中央军事委员会主席
            | NOUN
              | PROPN "中央军事委员会" =>
                  model militaryChairBody : (ObjectId ⊕ (ClauseKey `office)) := (.inl powers.militaryChairInstitution) =>
                    { explanation := "军委主席所属机关。", value := .term militaryChairBody }
              | NOUN "主席" =>
                  model militaryChairOffice : (ObjectId ⊕ (ClauseKey `office)) := (.inr ⟨⟨"cn.office.militaryChair"⟩⟩) =>
                    { explanation := "罢免权所列职位。", value := .term militaryChairOffice }
            | CCONJ "和" []
            -- AI 层级原文：名词短语｜中央军事委员会其他组成人员
            | NOUN .conj
              | PROPN "中央军事委员会" =>
                  model militaryMembersBody : (ObjectId ⊕ (ClauseKey `office)) := (.inl powers.militaryChairInstitution) =>
                    { explanation := "其他组成人员所属机关。", value := .term militaryMembersBody }
              | NOUN "其他组成人员" =>
                  model militaryMemberOffice : (ObjectId ⊕ (ClauseKey `office)) := (.inr ⟨⟨"cn.office.militaryMember"⟩⟩) =>
                    { explanation := "罢免权所列职位。", value := .term militaryMemberOffice }
          | PUNCT "；"
        -- AI 层级原文：名词短语｜（四）国家监察委员会主任；
        | NOUN retained_from .amended2018 source 63 "1[1].4"
          | PUNCT "（四）"
          -- AI 层级原文：名词短语｜国家监察委员会主任
          | NOUN
            | PROPN "国家监察委员会" =>
                model supervisionBody : (ObjectId ⊕ (ClauseKey `office)) := (.inl powers.directorInstitution) =>
                  { explanation := "监察委主任所属机关。", value := .term supervisionBody }
            | NOUN "主任" =>
                model supervisionDirectorOffice : (ObjectId ⊕ (ClauseKey `office)) := (.inr ⟨⟨"cn.office.supervisionDirector"⟩⟩) =>
                  { explanation := "罢免权所列职位。", value := .term supervisionDirectorOffice }
          | PUNCT "；"
        -- AI 层级原文：名词短语｜最高人民法院院长；
        | NOUN source 63 "1[1].4" retained_from .enacted1982 through .amended2004
            source 63 "1[1].5" retained_from .amended2018
          | PUNCT "（四）" through .amended2004
          | PUNCT "（五）" retained_from .amended2018
          -- AI 层级原文：名词短语｜最高人民法院院长
          | NOUN
            | PROPN "最高人民法院" =>
                model courtBody : (ObjectId ⊕ (ClauseKey `office)) := (.inl powers.courtInstitution) =>
                  { explanation := "法院院长所属机关。", value := .term courtBody }
            | NOUN "院长" =>
                model courtPresidentOffice : (ObjectId ⊕ (ClauseKey `office)) := (.inr ⟨⟨"cn.office.courtPresident"⟩⟩) =>
                  { explanation := "罢免权所列职位。", value := .term courtPresidentOffice }
          | PUNCT "；"
        -- AI 层级原文：名词短语｜最高人民检察院检察长。
        | NOUN source 63 "1[1].5" retained_from .enacted1982 through .amended2004
            source 63 "1[1].6" retained_from .amended2018
          | PUNCT "（五）" through .amended2004
          | PUNCT "（六）" retained_from .amended2018
          -- AI 层级原文：名词短语｜最高人民检察院检察长
          | NOUN
            | PROPN "最高人民检察院" =>
                model procuratorateBody : (ObjectId ⊕ (ClauseKey `office)) := (.inl powers.procuratorInstitution) =>
                  { explanation := "检察长所属机关。", value := .term procuratorateBody }
            | NOUN "检察长" =>
                model procuratorGeneralOffice : (ObjectId ⊕ (ClauseKey `office)) := (.inr ⟨⟨"cn.office.procuratorGeneral"⟩⟩) =>
                  { explanation := "罢免权所列职位。", value := .term procuratorGeneralOffice }
          | PUNCT "。"

end CnLaw.Semantics.Constitution.StateInstitution


/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«063-CongressRemoval»
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionCongressPersonnel
import CnLawNational.N.Constitution.S001.Part002

open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.CongressRemoval
open CnLaw.Semantics.Constitution.StateInstitution
open CnLaw.Semantics.OrganizationAuthority

private def editions63 : List Edition :=
  [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018]
private def rows63 := article63.reviewProjection.sentences
#guard rows63.length == 6
#guard editions63.all fun edition =>
  (editionFamily.reference? edition).any fun ref =>
    let rows := rows63.filter (·.source.provision.edition == ref.key)
    rows.length == 1 && rows.all fun row =>
      let groups := row.tree.subtrees.map (fun n => n.children.map (String.join ∘ Tree.tokens))
      row.source.provision.paragraph == "1" &&
        groups.contains ["中央军事委员会主席","和","中央军事委员会其他组成人员"]


private def ownership63 : List (OrgId × List Personnel.Office) :=
  [(CnLaw.Semantics.Constitution.GeneralPrinciple.stateNature.subject.id,[.president,.vicePresident]),
   (stateCouncilOrgId,[.premier,.vicePremier,.stateCouncillor,.minister,.commissionDirector,.auditorGeneral,.secretaryGeneral]),
   (centralMilitaryCommissionOrgId,[.militaryChair,.militaryMember]),
   (nationalSupervisionCommissionOrgId,[.supervisionDirector]),
   (supremeCourtOrgId,[.courtPresident]),
   (supremeProcuratorateOrgId,[.procuratorGeneral])]

private def expectedRemoval63 :=
  ownership63.map fun (_, offices) => offices.map fun office => (⟨npcOrgId,.remove,office,none⟩ : Personnel.Power)

#guard [Personnel.removalItem1.expected,Personnel.removalItem2.expected,Personnel.removalItem3.expected,
    Personnel.removalItem4.expected,Personnel.removalItem5.expected,Personnel.removalItem6.expected] ==
  expectedRemoval63
#guard editions63.all fun edition => (removals.modelAt edition).any fun model =>
  let (actor, mode, action, groups) := model.expected
  let ownership := ownership63.map fun (owner, offices) => offices.map (owner, ·)
  let expected := if edition == .amended2018 then ownership
    else ownership.take 3 ++ ownership.drop 4
  actor == npcOrgId && mode == .power && action == ⟨⟨"cn.action.remove"⟩⟩ &&
    (groups.mapM fun group => group.mapM fun (owner, office) =>
      (Personnel.Office.ofClauseKey office).map (owner, ·)) == some expected &&
    ((groups.flatten.any (·.2 == ⟨⟨"cn.office.supervisionDirector"⟩⟩)) == (edition == .amended2018))
#guard (Personnel.removal .supervisionDirector).action == .remove &&
  (Personnel.selection .supervisionDirector).action == .elect
#guard editions63.all fun requested => editions63.all fun supplied =>
  ((removals.retainedSyntax supplied).join).any fun tree =>
    (removals.retainedSource.evaluate requested tree).isSome ==
      ((requested == .amended2018) == (supplied == .amended2018))
#guard CnLawNational.N.Constitution.S001.i_135.rules.length == 7 &&
  CnLawNational.N.Constitution.S001.i_135.rules.all fun record =>
    record.kind == .power && record.who == "全国人民代表大会"
private def clauseTokens63 (tree : ClauseTree CnLaw.LegalModel.ReviewTypeBinding) : List String :=
  tree.grammar.filterMap fun row =>
    match row.1 with
    | .inl text => some text
    | .inr _ => none

-- 同一原文的「罢免」被误作「有权」的下属修饰，保留词次而改变支配层级。
#guard ((removals.retainedSyntax .amended2018).join).any fun tree =>
  let misbound := tree.fold fun label (members : List (ClauseTree CnLaw.LegalModel.ReviewTypeBinding)) =>
    match members with
    | modal :: verb :: rest =>
      if String.join (clauseTokens63 modal) == "有权" && String.join (clauseTokens63 verb) == "罢免" then
        RoseTree.node label (RoseTree.node modal.value (modal.children ++ [verb]) :: rest)
      else RoseTree.node label members
    | _ => RoseTree.node label members
  (clauseTokens63 tree) == (clauseTokens63 misbound) && ClauseTree.grammar tree != ClauseTree.grammar misbound &&
    (removals.retainedSource.evaluate .amended2018 misbound).isNone

#guard (removals.holders.select
  [[(supremeCourtOrgId, ⟨⟨"cn.office.courtPresident"⟩⟩)], [(supremeCourtOrgId, ⟨⟨"cn.office.courtPresident"⟩⟩)]]).isNone

-- The noun remains in the printing while its grammatical parent changes.
#guard editions63.all fun edition =>
  (removals.retainedSyntax edition).join.any fun tree =>
    let moved := tree.fold fun label (children : List (ClauseTree CnLaw.LegalModel.ReviewTypeBinding)) =>
      match children with
      | [determiner, head] =>
        if clauseTokens63 determiner == ["下列"] && clauseTokens63 head == ["人员"] then
          RoseTree.node label [RoseTree.node determiner.value [head]]
        else RoseTree.node label children
      | _ => RoseTree.node label children
    clauseTokens63 moved == clauseTokens63 tree &&
      ClauseTree.grammar moved != ClauseTree.grammar tree &&
      (removals.retainedSource.evaluate edition moved).isNone

CNLAW-END-TESTS -/
