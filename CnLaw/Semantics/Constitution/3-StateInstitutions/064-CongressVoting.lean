import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«059-CongressComposition»
import CnLaw.Kernel.VotingThreshold

/-!
# 全国人大修宪提议与表决

先核修宪提议，再分别核修宪议案与普通议案的表决门槛。人数均以全体代表为基数；
个案证据须对应本案，票数门槛不推导出席门槛、程序完备或生效。
-/
namespace CnLaw.Semantics.Constitution.CongressVoting

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.LegalModel
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution.CongressComposition
open CnLaw.VotingThreshold

formalized_article article64
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜宪法的修改，由全国人民代表大会常务委员会或者五分之一以上的全国人民代表大会代表提议，并由全国人民代表大会以全体代表的三分之二以上的多数通过。
  | S amendment source 64 "1"
    -- AI 层级原文：名词短语｜宪法的修改
    | NOUN
      -- AI 层级原文：名词短语·修饰｜宪法的
      | NOUN .adjunction
        | NOUN "宪法" =>
          use_term constitutionalSupremacy.constitutionTerm =>
            model_word constitution : ObjectId := constitutionalSupremacy.constitution =>
              { explanation := "修改的对象为宪法。", value := .term constitution }
        | PART "的",
          { explanation := "将修改的对象限定为宪法。", value := .term amendment.constitution }
      | VERB "修改" =>
        model_word revision : ObjectId := ⟨"cn.constitution.art64.revision"⟩ =>
          { explanation := "本案为宪法修改；不是召集临时会议。", value := .term revision }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜由全国人民代表大会常务委员会或者五分之一以上的全国人民代表大会代表提议
    | VERB
      -- AI 层级原文：介词短语·修饰｜由全国人民代表大会常务委员会或者五分之一以上的全国人民代表大会代表
      | ADP .adjunction
        | ADP "由",
          { explanation := "引出下方并列的两条提议路径，不把常委会当作通过机关。", value := .term amendment.committee }
        -- AI 层级原文：名词短语｜全国人民代表大会常务委员会或者五分之一以上的全国人民代表大会代表
        | NOUN
          | PROPN "全国人民代表大会常务委员会" =>
            use_term standing.npcscTerm =>
              model_word committee : CnLaw.Objects.ObjectRef := standing.committee =>
                { explanation := "实际提出修宪提议的机关。", value := .term committee }
          | CCONJ "或者" =>
            ClauseTree.word { explanation := "两条提议路径择一即可。", value := .term amendment.propose }
          -- AI 层级原文：名词短语｜五分之一以上的全国人民代表大会代表
          | NOUN .conj
            -- AI 层级原文：名词短语·修饰｜五分之一以上的
            | NOUN .adjunction
              -- AI 层级原文：名词短语｜五分之一以上
              | NOUN
                | NUM "五分之一" =>
                  model_word proposalRatio : (Nat × Nat) := (1, 5) =>
                    { explanation := "以全体全国人大代表为基数。", value := .term proposalRatio }
                | ADV "以上" =>
                  model_word proposalComparator : ThresholdKind := .atLeast =>
                    { explanation := "包含恰好五分之一。", value := .term proposalComparator }
              | PART "的",
                { explanation := "比例限制提议代表这一支，不限缩常委会路径。", value := .term amendment.proposalComparator }
            -- AI 层级原文：名词短语｜全国人民代表大会代表
            | NOUN
              | PROPN "全国人民代表大会" =>
                use_term powerOrgans.npcTerm =>
                  model_word deputyBody : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
                    { explanation := "全国人大本身；不等同常委会。", value := .term deputyBody }
              | NOUN "代表" =>
                use_term composition.deputyTerm =>
                  model_word proposingDeputy : ObjectId := composition.deputy =>
                    { explanation := "全国人大代表；人数由同案证据核定。", value := .term proposingDeputy }
      | VERB "提议" =>
        model_word propose : ObjectId := ⟨"cn.constitution.art64.proposeAmendment"⟩ =>
          { explanation := "核同一修宪事项的实际提议，不等于已经通过。", value := .term propose }
      , { formalization := fun node =>
          model_phrase root_field proposalThreshold : RatioThreshold :=
            ⟨amendment.proposalRatio.1, amendment.proposalRatio.2, amendment.proposalComparator⟩ =>
          model_phrase proposalFrom :=
            (fun (byCommittee : FactStatus) (signatures : Option (Nat × Nat)) =>
              byCommittee.or (match signatures with
                | some (count, total) =>
                  if total > 0 && count ≤ total then FactStatus.ofBool (proposalThreshold.meets count total)
                  else .undetermined
                | none => .undetermined)) =>
          model_phrase proposalAt :=
            (fun (matter : ObjectId)
                (byCommittee : ObjectId → CnLaw.Objects.ObjectRef → ObjectId → ObjectId → ObjectId → FactStatus)
                (byDeputies : ObjectId → CnLaw.Objects.ObjectRef → ObjectId → ObjectId → ObjectId → ObjectId → Option (Nat × Nat)) =>
              proposalFrom
                (byCommittee matter amendment.committee amendment.propose amendment.revision amendment.constitution)
                (byDeputies matter amendment.deputyBody amendment.proposingDeputy amendment.propose
                  amendment.revision amendment.constitution)) => node }
    | PUNCT "，"
    | CCONJ "并",
      { explanation := "通过另有机关和票数要求；提议成立不是通过。", value := .term amendment.propose }
    -- AI 层级原文：动词短语｜由全国人民代表大会以全体代表的三分之二以上的多数通过
    | VERB .conj
      -- AI 层级原文：介词短语·修饰｜由全国人民代表大会
      | ADP .adjunction
        | ADP "由",
          { explanation := "引出通过机关。", value := .term amendment.congress }
        | PROPN "全国人民代表大会" =>
          use_term powerOrgans.npcTerm =>
            model_word congress : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
              { explanation := "全国人大本身；不等同常委会。", value := .term congress }
      -- AI 层级原文：介词短语·修饰｜以全体代表的三分之二以上的多数
      | ADP .adjunction
        | ADP "以",
          { explanation := "引出通过的赞成票门槛。", value := .term amendment.voteComparator }
        -- AI 层级原文：名词短语｜全体代表的三分之二以上的多数
        | NOUN
          -- AI 层级原文：名词短语·修饰｜全体代表的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜全体代表
            | NOUN
              | DET "全体" =>
                model_word allDeputies : ScopeQuantifier := .universal =>
                  { explanation := "所有代表，不是到会代表或投票代表。", value := .term allDeputies }
              | NOUN "代表" =>
                use_term composition.deputyTerm =>
                  model_word voteDeputy : ObjectId := composition.deputy =>
                    { explanation := "全国人大代表；人数由同案证据核定。", value := .term voteDeputy }
            | PART "的",
              { explanation := "明确表决门槛的分母。", value := .term amendment.allDeputies }
          -- AI 层级原文：名词短语｜三分之二以上的多数
          | NOUN
            -- AI 层级原文：名词短语·修饰｜三分之二以上的
            | NOUN .adjunction
              -- AI 层级原文：名词短语｜三分之二以上
              | NOUN
                | NUM "三分之二" =>
                  model_word voteRatio : (Nat × Nat) := (2, 3) =>
                    { explanation := "通过修宪的赞成比例。", value := .term voteRatio }
                | ADV "以上" =>
                  model_word voteComparator : ThresholdKind := .atLeast =>
                    { explanation := "恰好三分之二也达到门槛。", value := .term voteComparator }
              | PART "的",
                { explanation := "三分之二以上限定多数。", value := .term amendment.voteComparator }
            | NOUN "多数",
              { explanation := "按上述比例计算。", value := .term amendment.voteComparator }
      | VERB "通过" =>
        model_word adopt : ObjectId := ⟨"cn.constitution.art64.adoptMotion"⟩ =>
          { explanation := "只核验本案的表决机关与赞成门槛。", value := .term adopt }
      , { formalization := fun node =>
          model_phrase root_field voteThreshold : RatioThreshold :=
            ⟨amendment.voteRatio.1, amendment.voteRatio.2, amendment.voteComparator⟩ =>
          model_phrase meetsVote :=
            (fun (yes total : Nat) => total > 0 && yes ≤ total && voteThreshold.meets yes total) =>
          model_phrase voteAt :=
            (fun (matter : ObjectId) (actor : CnLaw.Objects.ObjectRef)
                (tally : ObjectId → CnLaw.Objects.ObjectRef → ObjectId → ObjectId → ObjectId → ScopeQuantifier → Option (Nat × Nat)) =>
              if actor != amendment.congress then FactStatus.negated
              else match tally matter actor amendment.adopt amendment.revision amendment.voteDeputy amendment.allDeputies with
              | some (yes, total) =>
                if total > 0 && yes ≤ total then FactStatus.ofBool (meetsVote yes total) else .undetermined
              | none => .undetermined) => node }
    | PUNCT "。"
  -- AI 层级原文：句子｜法律和其他议案由全国人民代表大会以全体代表的过半数通过。
  | S ordinaryMotion source 64 "2"
    -- AI 层级原文：名词短语｜法律和其他议案
    | NOUN
      | NOUN "法律" =>
        use_term constitutionalSupremacy.nationalLawTerm =>
          model_word nationalLaw : ObjectId := constitutionalSupremacy.nationalLaw =>
            { explanation := "本款所说由全国人大表决的法律，不把行政法规并入此项。", value := .term nationalLaw }
      | CCONJ "和" =>
        ClauseTree.word { explanation := "两类事项各适用同一表决规则。", value := .term ordinaryMotion.adopt }
      -- AI 层级原文：名词短语｜其他议案
      | NOUN .conj
        | DET "其他",
          { explanation := "指本句法律之外的其他议案，不据此推定任何事项都是议案。", value := .term ordinaryMotion.otherBill }
        | NOUN "议案" =>
          model_word otherBill : ObjectId := ⟨"cn.constitution.art64.otherBill"⟩ =>
            { explanation := "议案类别由外部事实核定。", value := .term otherBill }
    -- AI 层级原文：动词短语｜由全国人民代表大会以全体代表的过半数通过
    | VERB
      -- AI 层级原文：介词短语·修饰｜由全国人民代表大会
      | ADP .adjunction
        | ADP "由",
          { explanation := "引出通过机关。", value := .term ordinaryMotion.congress }
        | PROPN "全国人民代表大会" =>
          use_term powerOrgans.npcTerm =>
            model_word congress : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
              { explanation := "全国人大本身；不等同常委会。", value := .term congress }
      -- AI 层级原文：介词短语·修饰｜以全体代表的过半数
      | ADP .adjunction
        | ADP "以",
          { explanation := "引出通过的赞成票门槛。", value := .term ordinaryMotion.voteThreshold }
        -- AI 层级原文：名词短语｜全体代表的过半数
        | NOUN
          -- AI 层级原文：名词短语·修饰｜全体代表的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜全体代表
            | NOUN
              | DET "全体" =>
                model_word allDeputies : ScopeQuantifier := .universal =>
                  { explanation := "所有代表，不是到会代表或投票代表。", value := .term allDeputies }
              | NOUN "代表" =>
                use_term composition.deputyTerm =>
                  model_word voteDeputy : ObjectId := composition.deputy =>
                    { explanation := "全国人大代表；人数由同案证据核定。", value := .term voteDeputy }
            | PART "的",
              { explanation := "明确表决门槛的分母。", value := .term ordinaryMotion.allDeputies }
          | NUM "过半数" =>
            model_word voteThreshold : RatioThreshold := strictHalf =>
              { explanation := "严格超过全体代表的一半。", value := .term voteThreshold }
      | VERB "通过" =>
        model_word adopt : ObjectId := amendment.adopt =>
          { explanation := "复用第一款的通过行为；本款适用不同事项与门槛。", value := .term adopt }
      , { formalization := fun node =>
          model_phrase root_field threshold : RatioThreshold := ordinaryMotion.voteThreshold =>
          model_phrase meetsVote :=
            (fun (yes total : Nat) => total > 0 && yes ≤ total && threshold.meets yes total) =>
          model_phrase voteAt :=
            (fun (matter : ObjectId) (actor : CnLaw.Objects.ObjectRef) (category : ObjectId)
                (tally : ObjectId → CnLaw.Objects.ObjectRef → ObjectId → ObjectId → ObjectId → ScopeQuantifier → Option (Nat × Nat)) =>
              if actor != ordinaryMotion.congress then FactStatus.negated
              else if category != ordinaryMotion.nationalLaw && category != ordinaryMotion.otherBill then .undetermined
              else match tally matter actor ordinaryMotion.adopt category ordinaryMotion.voteDeputy ordinaryMotion.allDeputies with
              | some (yes, total) =>
                if total > 0 && yes ≤ total then FactStatus.ofBool (meetsVote yes total) else .undetermined
              | none => .undetermined) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.CongressVoting

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«064-CongressVoting»
import CnLawNational.N.Constitution.S001.Part002

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.LegalModel
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.CongressVoting
open CnLaw.Semantics.OrganizationAuthority
open CnLawNational.N.Constitution.S001
open CnLaw.VotingThreshold

private def sentences64 := article64.reviewProjection.sentences
#guard sentences64.length == 12
#guard (sentences64.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences64.map (·.source.quotation)).eraseDups == (i_136.rules ++ i_137.rules).map (·.quote)
#guard sentences64.all fun row =>
  let q := row.tree.subtrees.map fun n => n.children.map (String.join ∘ Tree.tokens)
  if row.source.provision.paragraph == "1" then
    q.contains ["全国人民代表大会常务委员会","或者","五分之一以上的全国人民代表大会代表"] &&
    q.contains ["三分之二","以上"] && q.contains ["全体","代表"] &&
    q.contains ["由全国人民代表大会","以全体代表的三分之二以上的多数","通过"] &&
    q.any fun level => level.contains "并" && level.contains "由全国人民代表大会以全体代表的三分之二以上的多数通过"
  else
    q.contains ["法律","和","其他议案"] && q.contains ["全体","代表"] &&
    q.contains ["由全国人民代表大会","以全体代表的过半数","通过"]

private def motion64 : ObjectId := ⟨"matter-a"⟩
private def another64 : ObjectId := ⟨"matter-b"⟩
private def legislature64 : CnLaw.Objects.ObjectRef := .organization npcOrgId
private def standing64 : CnLaw.Objects.ObjectRef := .organization npcscOrgId
private def committeeProof64 (key : ObjectId) (known : FactStatus)
    (matter : ObjectId) (actor : CnLaw.Objects.ObjectRef) (action target constitution : ObjectId) :=
  if matter == key && actor == standing64 && action == ⟨"cn.constitution.art64.proposeAmendment"⟩ &&
    target == ⟨"cn.constitution.art64.revision"⟩ && constitution == ⟨"cn.constitution.art5.constitution"⟩
  then known else .undetermined
private def signatures64 (key : ObjectId) (record : Option (Nat × Nat))
    (matter : ObjectId) (body : CnLaw.Objects.ObjectRef) (role action target constitution : ObjectId) :=
  if matter == key && body == legislature64 && role == ⟨"cn.constitution.art59.deputy"⟩ &&
    action == ⟨"cn.constitution.art64.proposeAmendment"⟩ &&
    target == ⟨"cn.constitution.art64.revision"⟩ && constitution == ⟨"cn.constitution.art5.constitution"⟩
  then record else none
private def tallies64 (key category : ObjectId) (record : Option (Nat × Nat))
    (matter : ObjectId) (body : CnLaw.Objects.ObjectRef) (action actualCategory role : ObjectId) (denominator : ScopeQuantifier) :=
  if matter == key && body == legislature64 && action == ⟨"cn.constitution.art64.adoptMotion"⟩ &&
      actualCategory == category && role == ⟨"cn.constitution.art59.deputy"⟩ && decide (denominator = .universal)
  then record else none

#guard amendment.proposalAt motion64 (committeeProof64 motion64 .established) (signatures64 motion64 none) ==
  .established
#guard amendment.proposalAt motion64 (committeeProof64 motion64 .negated) (signatures64 motion64 (some (2,10))) ==
  .established
#guard amendment.proposalAt motion64 (committeeProof64 motion64 .negated) (signatures64 motion64 (some (1,10))) ==
  .negated
#guard amendment.proposalAt motion64 (committeeProof64 another64 .established) (signatures64 motion64 (some (1,10))) ==
  .undetermined
#guard amendment.proposalAt motion64 (committeeProof64 motion64 .negated) (signatures64 another64 (some (2,10))) ==
  .undetermined
#guard [(some (7,12),FactStatus.negated),(some (8,12),.established),(some (12,12),.established),
    (none,.undetermined),(some (0,0),.undetermined),(some (13,12),.undetermined)].all fun (record, expected) =>
  amendment.voteAt motion64 legislature64 (tallies64 motion64 ⟨"cn.constitution.art64.revision"⟩ record) ==
    expected
#guard amendment.voteAt motion64 standing64 (tallies64 motion64 ⟨"cn.constitution.art64.revision"⟩ (some (12,12))) ==
  .negated
#guard amendment.voteAt motion64 legislature64 (tallies64 another64 ⟨"cn.constitution.art64.revision"⟩ (some (8,12))) ==
  .undetermined
#guard [ObjectId.mk "cn.constitution.art5.nationalLaw",⟨"cn.constitution.art64.otherBill"⟩].all fun category =>
  [(some (6,12),FactStatus.negated),(some (7,12),.established),(none,.undetermined),
    (some (13,12),.undetermined)].all fun (record, expected) =>
  ordinaryMotion.voteAt motion64 legislature64 category (tallies64 motion64 category record) == expected
#guard ordinaryMotion.voteAt motion64 legislature64 ⟨"cn.constitution.art64.revision"⟩
  (tallies64 motion64 ⟨"cn.constitution.art64.revision"⟩ (some (7,12))) == .undetermined

CNLAW-END-TESTS -/
