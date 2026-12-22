import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Syntax.ScopedMembers

/-!
# 全国人民代表大会常务委员会的职权

由各版明列的项目树读取常委会职权。区分行权条件、动作修饰和直接对象；
联结的分句分别保留，既不移用提请条件，也不证明权限已实际行使。
-/

namespace CnLaw.Semantics.Constitution.StandingCommitteePowers

open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.CongressStatus (standing)

formalized_article article67
  retained_from .enacted1982
  source 67
  where
  | S powers source "1"
    | PROPN "全国人民代表大会常务委员会" =>
        use_term standing.npcscTerm =>
          model committee : CnLaw.Objects.ObjectRef := standing.committee =>
            { explanation := "第一层统领主体适用于所有编号项。", value := .term committee }
    -- AI 层级原文：动词短语｜行使下列职权：（一）解释宪法，监督宪法的实施；（二）制定和修改除应当由全国人民代表大会制定的法律以外的其他法律；（三）在全国人民代表大会闭会期间，对全国人民代表大会制定的法律进行部分补充和修改，但是不得同该法律的基本原则相抵触；（四）解释法律；（五）在全国人民代表大会闭会期间，审查和批准国民经济和社会发展计划、国家预算在执行过程中所必须作的部分调整方案；（六）监督国务院、中央军事委员会、国家监察委员会、最高人民法院和最高人民检察院的工作；（七）撤销国务院制定的同宪法、法律相抵触的行政法规、决定和命令；（八）撤销省、自治区、直辖市国家权力机关制定的同宪法、法律和行政法规相抵触的地方性法规和决议；（九）在全国人民代表大会闭会期间，根据国务院总理的提名，决定部长、委员会主任、审计长、秘书长的人选；（十）在全国人民代表大会闭会期间，根据中央军事委员会主席的提名，决定中央军事委员会其他组成人员的人选；（十一）根据国家监察委员会主任的提请，任免国家监察委员会副主任、委员；根据最高人民法院院长的提请，任免最高人民法院副院长、审判员、审判委员会委员和军事法院院长；根据最高人民检察院检察长的提请，任免最高人民检察院副检察长、检察员、检察委员会委员和军事检察院检察长，并且批准省、自治区、直辖市的人民检察院检察长的任免；决定驻外全权代表的任免；决定同外国缔结的条约和重要协定的批准和废除；规定军人和外交人员的衔级制度和其他专门衔级制度；规定和决定授予国家的勋章和荣誉称号；决定特赦；在全国人民代表大会闭会期间，如果遇到国家遭受武装侵犯或者必须履行国际间共同防止侵略的条约的情况，决定战争状态的宣布；决定全国总动员或者局部动员；决定全国或者个别省、自治区、直辖市；全国人民代表大会授予的其他职权。
    | VERB
      | VERB "行使" =>
          use_term CnLaw.Semantics.Constitution.StateInstitution.powers.exerciseAuthorityTerm =>
            model exerciseListed : ObjectId := CnLaw.Semantics.Constitution.StateInstitution.powers.exerciseListed =>
              { explanation := "统领各项职权的行使。", value := .term exerciseListed }
      -- AI 层级原文：名词短语｜下列职权
      | NOUN
        -- AI 层级原文：DET·修饰｜下列
        | DET .adjunction
          | DET "下列" []
            , { explanation := "指向下文所列各项。" }
        | NOUN "职权" =>
            model modality : NKind := .power =>
              { explanation := "各项是依法授予的职权，不证明已经行使。", value := .term modality }
      | PUNCT "："
      -- AI 层级原文：动词短语｜（一）解释宪法，监督宪法的实施；（二）制定和修改除应当由全国人民代表大会制定的法律以外的其他法律；（三）在全国人民代表大会闭会期间，对全国人民代表大会制定的法律进行部分补充和修改，但是不得同该法律的基本原则相抵触；（四）解释法律；（五）在全国人民代表大会闭会期间，审查和批准国民经济和社会发展计划、国家预算在执行过程中所必须作的部分调整方案；（六）监督国务院、中央军事委员会、国家监察委员会、最高人民法院和最高人民检察院的工作；（七）撤销国务院制定的同宪法、法律相抵触的行政法规、决定和命令；（八）撤销省、自治区、直辖市国家权力机关制定的同宪法、法律和行政法规相抵触的地方性法规和决议；（九）在全国人民代表大会闭会期间，根据国务院总理的提名，决定部长、委员会主任、审计长、秘书长的人选；（十）在全国人民代表大会闭会期间，根据中央军事委员会主席的提名，决定中央军事委员会其他组成人员的人选；（十一）根据国家监察委员会主任的提请，任免国家监察委员会副主任、委员；根据最高人民法院院长的提请，任免最高人民法院副院长、审判员、审判委员会委员和军事法院院长；根据最高人民检察院检察长的提请，任免最高人民检察院副检察长、检察员、检察委员会委员和军事检察院检察长，并且批准省、自治区、直辖市的人民检察院检察长的任免；决定驻外全权代表的任免；决定同外国缔结的条约和重要协定的批准和废除；规定军人和外交人员的衔级制度和其他专门衔级制度；规定和决定授予国家的勋章和荣誉称号；决定特赦；在全国人民代表大会闭会期间，如果遇到国家遭受武装侵犯或者必须履行国际间共同防止侵略的条约的情况，决定战争状态的宣布；决定全国总动员或者局部动员；决定全国或者个别省、自治区、直辖市；全国人民代表大会授予的其他职权。
      | VERB collect_selected items :
          (ClauseOperand (ClauseKey `action) ((ClauseKey `qualifier) ⊕ ObjectRef ⊕ (ClauseKey `office) ⊕ ObjectId) (ClauseKey `delegation))
        -- AI 层级原文：动词短语｜（一）解释宪法，监督宪法的实施；
        | VERB source 67 "1[1].1"
          | PUNCT "（一）"
          -- AI 层级原文：动词短语｜解释宪法
          | VERB
            | VERB "解释" =>
                model interpretConstitutionBinding : (ClauseKey `action) := ⟨⟨"cn.action.interpretConstitution"⟩⟩ =>
                  { explanation := "解释宪法是本项明确的一项权能，不等同于监督实施。", value := .term interpretConstitutionBinding }
            | NOUN "宪法" =>
                use_term constitutionalSupremacy.constitutionTerm =>
                  model interpretedConstitution : ObjectId := constitutionalSupremacy.constitution =>
                    { explanation := "此处引用宪法。", value := .term interpretedConstitution }
          | PUNCT "，"
          -- AI 层级原文：动词短语｜监督宪法的实施
          | VERB .conj
            | VERB "监督" =>
                model superviseImplementationBinding : (ClauseKey `action) := ⟨⟨"cn.action.superviseConstitutionImplementation"⟩⟩ =>
                  { explanation := "监督的是宪法的实施，不是监督宪法本身。", value := .term superviseImplementationBinding }
            -- AI 层级原文：名词短语｜宪法的实施
            | NOUN
              -- AI 层级原文：名词短语·修饰｜宪法的
              | NOUN .adjunction
                | NOUN "宪法" =>
                    use_term constitutionalSupremacy.constitutionTerm =>
                      model supervisedConstitution : ObjectId := constitutionalSupremacy.constitution =>
                        { explanation := "此处引用宪法。", value := .term supervisedConstitution }
                | PART "的" []
                  , { explanation := "连接宪法与其实施。" }
              | NOUN "实施" =>
                  model implementation : ObjectId := ⟨"cn.constitution.art67.implementation"⟩ =>
                    { explanation := "监督对象是宪法的实施。", value := .term implementation }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜（二）制定和修改除应当由全国人民代表大会制定的法律以外的其他法律；
        | VERB source 67 "1[1].2"
          | PUNCT "（二）"
          -- AI 层级原文：动词短语｜制定和修改除应当由全国人民代表大会制定的法律以外的其他法律
          | VERB
            -- AI 层级原文：动词短语｜制定和修改
            | VERB
              | VERB "制定" =>
                  model enactStatuteBinding : (ClauseKey `action) := ⟨⟨"cn.action.enactStatute"⟩⟩ =>
                    { explanation := "制定其他法律。", value := .term enactStatuteBinding }
              | CCONJ "和" []
                , { explanation := "制定和修改共用后面的法律范围。" }
              | VERB "修改" .conj =>
                  model amendStatuteBinding : (ClauseKey `action) := ⟨⟨"cn.action.amendStatute"⟩⟩ =>
                    { explanation := "修改其他法律。", value := .term amendStatuteBinding }
            -- AI 层级原文：名词短语｜除应当由全国人民代表大会制定的法律以外的其他法律
            | NOUN
              -- AI 层级原文：名词短语·修饰｜除应当由全国人民代表大会制定的法律以外的
              | NOUN .adjunction
                -- AI 层级原文：介词短语·修饰｜除应当由全国人民代表大会制定的法律以外
                | ADP .adjunction
                  | ADP "除" =>
                      model exclusionStartBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.exclusionStart"⟩⟩ =>
                        { explanation := "引出保留给全国人大的立法范围。", value := .term exclusionStartBinding }
                  -- AI 层级原文：动词短语｜应当由全国人民代表大会制定
                  | VERB
                    | AUX "应当" =>
                        model mandatedEnactmentBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.mandatedEnactment"⟩⟩ =>
                          { explanation := "排除标准是法律要求由全国人大制定。", value := .term mandatedEnactmentBinding }
                    -- AI 层级原文：介词短语·修饰｜由全国人民代表大会
                    | ADP .adjunction
                      | ADP "由" []
                        , { explanation := "引出应当制定法律的机关。" }
                      | PROPN "全国人民代表大会" =>
                          use_term powerOrgans.npcTerm =>
                            model congress1 : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
                              { explanation := "此处对象是全国人大，而非常委会。", value := .term congress1 }
                    | VERB "制定" =>
                        model enactingBodyBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.enactingBody"⟩⟩ =>
                          { explanation := "本分支所修饰的是既有规范的制定行为。", value := .term enactingBodyBinding }
                  | PART "的" []
                    , { explanation := "把制定主体限定接到法律。" }
                  | NOUN "法律" =>
                      use_term constitutionalSupremacy.nationalLawTerm =>
                        model nationalLaw2_1 : ObjectId := constitutionalSupremacy.nationalLaw =>
                          { explanation := "此处引用法律，保留本项对范围的限定。", value := .term nationalLaw2_1 }
                  | NOUN "以外" =>
                      model outsideReservedLegislationBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.outsideReservedLegislation"⟩⟩ =>
                        { explanation := "专由全国人大制定的法律排除于此授权。", value := .term outsideReservedLegislationBinding }
                | PART "的" []
                  , { explanation := "把排除条件限定到其他法律。" }
              | DET "其他" =>
                  model otherLawsBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.otherLaws"⟩⟩ =>
                    { explanation := "其他法律受前述排除范围限制。", value := .term otherLawsBinding }
              | NOUN "法律" =>
                  use_term constitutionalSupremacy.nationalLawTerm =>
                    model nationalLaw2_2 : ObjectId := constitutionalSupremacy.nationalLaw =>
                      { explanation := "此处引用法律，保留本项对范围的限定。", value := .term nationalLaw2_2 }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜（三）在全国人民代表大会闭会期间，对全国人民代表大会制定的法律进行部分补充和修改，但是不得同该法律的基本原则相抵触；
        | VERB source 67 "1[1].3"
          | PUNCT "（三）"
          -- AI 层级原文：动词短语｜在全国人民代表大会闭会期间，对全国人民代表大会制定的法律进行部分补充和修改，但是不得同该法律的基本原则相抵触
          | VERB
            -- AI 层级原文：介词短语·修饰｜在全国人民代表大会闭会期间
            | ADP .adjunction
              | ADP "在" []
                , { explanation := "引出闭会时间范围。" }
              | PROPN "全国人民代表大会" =>
                  use_term powerOrgans.npcTerm =>
                    model congress2 : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
                      { explanation := "此处对象是全国人大，而非常委会。", value := .term congress2 }
              | NOUN "闭会" =>
                  model congressInRecessBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.congressInRecess"⟩⟩ =>
                    { explanation := "全国人大闭会须针对实际行权时点核定。", value := .term congressInRecessBinding }
              | NOUN "期间" =>
                  model boundedRecessPeriodBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.boundedRecessPeriod"⟩⟩ =>
                    { explanation := "本项条件限定于闭会期间。", value := .term boundedRecessPeriodBinding }
            | PUNCT "，"
            -- AI 层级原文：介词短语·修饰｜对全国人民代表大会制定的法律
            | ADP .adjunction
              | ADP "对" =>
                  model preposedLegislativeObjectBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.preposedLegislativeObject"⟩⟩ =>
                    { explanation := "指示前置法律对象而非时间条件。", value := .term preposedLegislativeObjectBinding }
              -- AI 层级原文：名词短语｜全国人民代表大会制定的法律
              | NOUN
                -- AI 层级原文：名词短语·修饰｜全国人民代表大会制定的
                | NOUN .adjunction
                  -- AI 层级原文：动词短语｜全国人民代表大会制定
                  | VERB
                    | PROPN "全国人民代表大会" =>
                        use_term powerOrgans.npcTerm =>
                          model congress3 : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
                            { explanation := "此处对象是全国人大，而非常委会。", value := .term congress3 }
                    | VERB "制定" =>
                        model enactingBody2Binding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.enactingBody"⟩⟩ =>
                          { explanation := "本分支所修饰的是既有规范的制定行为。", value := .term enactingBody2Binding }
                  | PART "的" []
                    , { explanation := "把制定主体接到法律。" }
                | NOUN "法律" =>
                    use_term constitutionalSupremacy.nationalLawTerm =>
                      model nationalLaw3_1 : ObjectId := constitutionalSupremacy.nationalLaw =>
                        { explanation := "此处引用法律，保留本项对范围的限定。", value := .term nationalLaw3_1 }
            -- AI 层级原文：动词短语｜进行部分补充和修改
            | VERB
              | VERB "进行" =>
                  model partialLegislativeActionBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.partialLegislativeAction"⟩⟩ =>
                    { explanation := "指向后载两种局部立法动作。", value := .term partialLegislativeActionBinding }
              -- AI 层级原文：名词短语｜部分补充和修改
              | NOUN
                | ADJ "部分" =>
                    model partialExtentBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.partialExtent"⟩⟩ =>
                      { explanation := "补充及修改只及法律的一部分。", value := .term partialExtentBinding }
                -- AI 层级原文：动词短语｜补充和修改
                | VERB
                  | VERB "补充" =>
                      model supplementEnactedLawPartBinding : (ClauseKey `action) := ⟨⟨"cn.action.supplementEnactedLawPart"⟩⟩ =>
                        { explanation := "仅补充全国人大制定的法律的一部分。", value := .term supplementEnactedLawPartBinding }
                  | CCONJ "和" []
                    , { explanation := "补充和修改共受部分与闭会限定。" }
                  | VERB "修改" .conj =>
                      model amendEnactedLawPartBinding : (ClauseKey `action) := ⟨⟨"cn.action.amendEnactedLawPart"⟩⟩ =>
                        { explanation := "仅修改全国人大制定的法律的一部分。", value := .term amendEnactedLawPartBinding }
            | PUNCT "，"
            -- AI 层级原文：动词短语｜但是不得同该法律的基本原则相抵触
            | VERB
              | CCONJ "但是" =>
                  model exceptionToPowerBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.exceptionToPower"⟩⟩ =>
                    { explanation := "引出对局部补充和修改的限制。", value := .term exceptionToPowerBinding }
              | AUX "不得" =>
                  model prohibitedConflictBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.prohibitedConflict"⟩⟩ =>
                    { explanation := "抵触同一法律的基本原则的行为被禁止。", value := .term prohibitedConflictBinding }
              -- AI 层级原文：介词短语·修饰｜同该法律的基本原则
              | ADP .adjunction
                | ADP "同" []
                  , { explanation := "引出不得抵触的比较对象。" }
                -- AI 层级原文：名词短语｜该法律的基本原则
                | NOUN
                  -- AI 层级原文：名词短语·修饰｜该法律的
                  | NOUN .adjunction
                    | DET "该" =>
                        model sameBoundLawBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.sameBoundLaw"⟩⟩ =>
                          { explanation := "回指全国人大制定的前述法律。", value := .term sameBoundLawBinding }
                    | NOUN "法律" =>
                        use_term constitutionalSupremacy.nationalLawTerm =>
                          model nationalLaw3_2 : ObjectId := constitutionalSupremacy.nationalLaw =>
                            { explanation := "此处引用法律，保留本项对范围的限定。", value := .term nationalLaw3_2 }
                    | PART "的" []
                      , { explanation := "把该法限定到其基本原则。" }
                  | ADJ "基本" =>
                      model basicPrinciplesBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.basicPrinciples"⟩⟩ =>
                        { explanation := "相抵触所对照的是该法律的基本原则。", value := .term basicPrinciplesBinding }
                  | NOUN "原则" =>
                      model principlesOfSameLawBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.principlesOfSameLaw"⟩⟩ =>
                        { explanation := "指该法律本身的原则。", value := .term principlesOfSameLawBinding }
              | VERB "相抵触" =>
                  model conflictWithBasicPrinciplesBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.conflictWithBasicPrinciples"⟩⟩ =>
                    { explanation := "抵触该法基本原则的补充或修改被排除。", value := .term conflictWithBasicPrinciplesBinding }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜（四）解释法律；
        | VERB source 67 "1[1].4"
          | PUNCT "（四）"
          -- AI 层级原文：动词短语｜解释法律
          | VERB
            | VERB "解释" =>
                model interpretStatuteBinding : (ClauseKey `action) := ⟨⟨"cn.action.interpretStatute"⟩⟩ =>
                  { explanation := "解释法律另列于第四项，不能以宪法解释代替。", value := .term interpretStatuteBinding }
            | NOUN "法律" =>
                use_term constitutionalSupremacy.nationalLawTerm =>
                  model interpretedStatute : ObjectId := constitutionalSupremacy.nationalLaw =>
                    { explanation := "此处引用法律，保留本项对范围的限定。", value := .term interpretedStatute }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜（五）在全国人民代表大会闭会期间，审查和批准国民经济和社会发展计划、国家预算在执行过程中所必须作的部分调整方案；
        | VERB source 67 "1[1].5"
          | PUNCT "（五）"
          -- AI 层级原文：动词短语｜在全国人民代表大会闭会期间，审查和批准国民经济和社会发展计划、国家预算在执行过程中所必须作的部分调整方案
          | VERB
            -- AI 层级原文：介词短语·修饰｜在全国人民代表大会闭会期间
            | ADP .adjunction
              | ADP "在" []
                , { explanation := "引出闭会时间范围。" }
              | PROPN "全国人民代表大会" =>
                  use_term powerOrgans.npcTerm =>
                    model congress4 : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
                      { explanation := "此处对象是全国人大，而非常委会。", value := .term congress4 }
              | NOUN "闭会" =>
                  model congressInRecess2Binding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.congressInRecess"⟩⟩ =>
                    { explanation := "全国人大闭会须针对实际行权时点核定。", value := .term congressInRecess2Binding }
              | NOUN "期间" =>
                  model boundedRecessPeriod2Binding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.boundedRecessPeriod"⟩⟩ =>
                    { explanation := "本项条件限定于闭会期间。", value := .term boundedRecessPeriod2Binding }
            | PUNCT "，"
            -- AI 层级原文：动词短语｜审查和批准
            | VERB
              | VERB "审查" =>
                  model reviewAdjustmentBinding : (ClauseKey `action) := ⟨⟨"cn.action.reviewAdjustment"⟩⟩ =>
                    { explanation := "审查执行中必须作的部分调整。", value := .term reviewAdjustmentBinding }
              | CCONJ "和" []
                , { explanation := "审查和批准共用调整方案。" }
              | VERB "批准" .conj =>
                  model approveAdjustmentBinding : (ClauseKey `action) := ⟨⟨"cn.action.approveAdjustment"⟩⟩ =>
                    { explanation := "批准执行中必须作的部分调整。", value := .term approveAdjustmentBinding }
            -- AI 层级原文：名词短语｜国民经济和社会发展计划、国家预算在执行过程中所必须作的部分调整方案
            | NOUN
              -- AI 层级原文：名词短语·修饰｜国民经济和社会发展计划、国家预算在执行过程中所必须作的
              | NOUN .adjunction
                -- AI 层级原文：名词短语｜国民经济和社会发展计划、国家预算
                | NOUN
                  -- AI 层级原文：名词短语｜国民经济和社会发展计划
                  | NOUN
                    | NOUN "国民经济" =>
                        model nationalEconomyBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.nationalEconomy"⟩⟩ =>
                          { explanation := "共同限定所涉计划。", value := .term nationalEconomyBinding }
                    | CCONJ "和" []
                      , { explanation := "国民经济和社会发展共同限定计划。" }
                    | NOUN "社会发展" .conj =>
                        model socialDevelopmentBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.socialDevelopment"⟩⟩ =>
                          { explanation := "与国民经济并列限定计划。", value := .term socialDevelopmentBinding }
                    | NOUN "计划" =>
                        model economicAndSocialDevelopmentPlanBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.economicAndSocialDevelopmentPlan"⟩⟩ =>
                          { explanation := "调整的第一类依据是国民经济和社会发展计划。", value := .term economicAndSocialDevelopmentPlanBinding }
                  | PUNCT "、"
                  | NOUN "国家预算" =>
                      model stateBudgetBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.stateBudget"⟩⟩ =>
                        { explanation := "调整的第二类依据是国家预算。", value := .term stateBudgetBinding }
                -- AI 层级原文：动词短语·修饰｜在执行过程中所必须作
                | VERB .adjunction
                  -- AI 层级原文：介词短语·修饰｜在执行过程中
                  | ADP .adjunction
                    | ADP "在" []
                      , { explanation := "引出计划或预算的执行过程。" }
                    -- AI 层级原文：名词短语·修饰｜执行过程中
                    | NOUN .adjunction
                      | NOUN "执行" =>
                          model implementationOfPlanOrBudgetBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.implementationOfPlanOrBudget"⟩⟩ =>
                            { explanation := "调整须与该计划或预算的实际执行有关。", value := .term implementationOfPlanOrBudgetBinding }
                      | NOUN "过程" =>
                          model courseOfImplementationBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.courseOfImplementation"⟩⟩ =>
                            { explanation := "必须调整的需要出现在执行过程中。", value := .term courseOfImplementationBinding }
                      | ADP "中" []
                        , { explanation := "在执行过程中发生。" }
                  | PART "所" []
                    , { explanation := "引出所必须作的调整。" }
                  | AUX "必须" =>
                      model requiredAdjustmentBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.requiredAdjustment"⟩⟩ =>
                        { explanation := "部分调整必须在执行中确有必要。", value := .term requiredAdjustmentBinding }
                  | VERB "作" =>
                      model makeAdjustmentBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.makeAdjustment"⟩⟩ =>
                        { explanation := "所必须作的是后面的部分调整方案。", value := .term makeAdjustmentBinding }
                | PART "的" []
                  , { explanation := "把必要性修饰接到调整方案。" }
              | ADJ "部分" =>
                  model partialExtent2Binding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.partialExtent"⟩⟩ =>
                    { explanation := "批准对象限于部分调整。", value := .term partialExtent2Binding }
              | NOUN "调整方案" =>
                  model adjustmentProposalBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.adjustmentProposal"⟩⟩ =>
                    { explanation := "审查批准的直接对象是调整方案，不是原计划或整份预算。", value := .term adjustmentProposalBinding }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜（六）监督国务院、中央军事委员会、国家监察委员会、最高人民法院和最高人民检察院的工作；
        | VERB source 67 "1[1].6"
          | PUNCT "（六）"
          -- AI 层级原文：动词短语｜监督国务院、中央军事委员会、国家监察委员会、最高人民法院和最高人民检察院的工作
          | VERB
            | VERB "监督" =>
                model superviseInstitutionalWorkBinding : (ClauseKey `action) := ⟨⟨"cn.action.superviseInstitutionalWork"⟩⟩ =>
                  { explanation := "监督所列机关的工作。", value := .term superviseInstitutionalWorkBinding }
            -- AI 层级原文：名词短语｜国务院、中央军事委员会、国家监察委员会、最高人民法院和最高人民检察院的工作
            | NOUN
              -- AI 层级原文：名词短语·修饰｜国务院、中央军事委员会、国家监察委员会、最高人民法院和最高人民检察院的
              | NOUN .adjunction
                -- AI 层级原文：名词短语｜国务院、中央军事委员会、国家监察委员会、最高人民法院和最高人民检察院
                | NOUN
                  | PROPN "国务院" =>
                      model premierInstitution : CnLaw.Objects.ObjectRef := (.organization CnLaw.Semantics.Constitution.StateInstitution.powers.premierInstitution) =>
                        { explanation := "此处明指国务院这一机关。", value := .term premierInstitution }
                  | PUNCT "、"
                  | PROPN "中央军事委员会" =>
                      model militaryChairInstitution : CnLaw.Objects.ObjectRef := (.organization CnLaw.Semantics.Constitution.StateInstitution.powers.militaryChairInstitution) =>
                        { explanation := "此处明指中央军事委员会这一机关。", value := .term militaryChairInstitution }
                  | PUNCT "、"
                  -- AI 层级原文：名词短语｜国家监察委员会、
                  | NOUN retained_from .amended2018
                    | PROPN "国家监察委员会" =>
                        model directorInstitution : CnLaw.Objects.ObjectRef := (.organization CnLaw.Semantics.Constitution.StateInstitution.powers.directorInstitution) =>
                          { explanation := "此处明指国家监察委员会这一机关。", value := .term directorInstitution }
                    | PUNCT "、"
                  | PROPN "最高人民法院" =>
                      model courtInstitution : CnLaw.Objects.ObjectRef := (.organization CnLaw.Semantics.Constitution.StateInstitution.powers.courtInstitution) =>
                        { explanation := "此处明指最高人民法院这一机关。", value := .term courtInstitution }
                  | CCONJ "和" []
                    , { explanation := "继续列举职务监督所涉及的机关。" }
                  | PROPN "最高人民检察院" .conj =>
                      model procuratorInstitution : CnLaw.Objects.ObjectRef := (.organization CnLaw.Semantics.Constitution.StateInstitution.powers.procuratorInstitution) =>
                        { explanation := "此处明指最高人民检察院这一机关。", value := .term procuratorInstitution }
                | PART "的" []
                  , { explanation := "所列机关共同限定工作。" }
              | NOUN "工作" =>
                  model institutionalWorkBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.institutionalWork"⟩⟩ =>
                    { explanation := "监督对象是明列机关的工作。", value := .term institutionalWorkBinding }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜（七）撤销国务院制定的同宪法、法律相抵触的行政法规、决定和命令；
        | VERB source 67 "1[1].7"
          | PUNCT "（七）"
          -- AI 层级原文：动词短语｜撤销国务院制定的同宪法、法律相抵触的行政法规、决定和命令
          | VERB
            | VERB "撤销" =>
                model annulStateCouncilInstrumentBinding : (ClauseKey `action) := ⟨⟨"cn.action.annulStateCouncilInstrument"⟩⟩ =>
                  { explanation := "撤销同上位法相抵触的国务院文件。", value := .term annulStateCouncilInstrumentBinding }
            -- AI 层级原文：名词短语｜国务院制定的同宪法、法律相抵触的行政法规、决定和命令
            | NOUN
              -- AI 层级原文：名词短语·修饰｜国务院制定的
              | NOUN .adjunction
                -- AI 层级原文：动词短语｜国务院制定
                | VERB
                  | PROPN "国务院" =>
                      model premierInstitution2 : CnLaw.Objects.ObjectRef := (.organization CnLaw.Semantics.Constitution.StateInstitution.powers.premierInstitution) =>
                        { explanation := "此处明指国务院这一机关。", value := .term premierInstitution2 }
                  | VERB "制定" =>
                      model enactingBody3Binding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.enactingBody"⟩⟩ =>
                        { explanation := "本分支所修饰的是既有规范的制定行为。", value := .term enactingBody3Binding }
                | PART "的" []
                  , { explanation := "制定机关限定待撤销的文件。" }
              -- AI 层级原文：名词短语·修饰｜同宪法、法律相抵触的
              | NOUN .adjunction
                -- AI 层级原文：动词短语｜同宪法、法律相抵触
                | VERB
                  -- AI 层级原文：介词短语·修饰｜同宪法、法律
                  | ADP .adjunction
                    | ADP "同" []
                      , { explanation := "引出抵触的对照规范。" }
                    -- AI 层级原文：名词短语｜宪法、法律
                    | NOUN
                      | NOUN "宪法" =>
                          use_term constitutionalSupremacy.constitutionTerm =>
                            model constitution7_1 : ObjectId := constitutionalSupremacy.constitution =>
                              { explanation := "此处引用宪法。", value := .term constitution7_1 }
                      | PUNCT "、"
                      | NOUN "法律" =>
                          use_term constitutionalSupremacy.nationalLawTerm =>
                            model nationalLaw7_2 : ObjectId := constitutionalSupremacy.nationalLaw =>
                              { explanation := "此处引用法律，保留本项对范围的限定。", value := .term nationalLaw7_2 }
                  | VERB "相抵触" =>
                      model conflictingInstrumentBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.conflictingInstrument"⟩⟩ =>
                        { explanation := "以国务院文件与宪法或法律相抵触为对象条件。", value := .term conflictingInstrumentBinding }
                | PART "的" []
                  , { explanation := "抵触条件限定所列文件。" }
              -- AI 层级原文：名词短语｜行政法规、决定和命令
              | NOUN
                | NOUN "行政法规" =>
                    model administrativeRegulationBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.administrativeRegulation"⟩⟩ =>
                      { explanation := "国务院所制定的行政法规。", value := .term administrativeRegulationBinding }
                | PUNCT "、"
                | NOUN "决定" =>
                    model stateCouncilDecisionBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.stateCouncilDecision"⟩⟩ =>
                      { explanation := "国务院所制定的决定。", value := .term stateCouncilDecisionBinding }
                | CCONJ "和" []
                  , { explanation := "并列国务院的决定和命令。" }
                | NOUN "命令" .conj =>
                    model stateCouncilOrderBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.stateCouncilOrder"⟩⟩ =>
                      { explanation := "国务院所制定的命令。", value := .term stateCouncilOrderBinding }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜（八）撤销省、自治区、直辖市国家权力机关制定的同宪法、法律和行政法规相抵触的地方性法规和决议；
        | VERB source 67 "1[1].8"
          | PUNCT "（八）"
          -- AI 层级原文：动词短语｜撤销省、自治区、直辖市国家权力机关制定的同宪法、法律和行政法规相抵触的地方性法规和决议
          | VERB
            | VERB "撤销" =>
                model annulLocalInstrumentBinding : (ClauseKey `action) := ⟨⟨"cn.action.annulLocalInstrument"⟩⟩ =>
                  { explanation := "撤销同上位法相抵触的地方文件。", value := .term annulLocalInstrumentBinding }
            -- AI 层级原文：名词短语｜省、自治区、直辖市国家权力机关制定的同宪法、法律和行政法规相抵触的地方性法规和决议
            | NOUN
              -- AI 层级原文：名词短语·修饰｜省、自治区、直辖市国家权力机关制定的
              | NOUN .adjunction
                -- AI 层级原文：动词短语｜省、自治区、直辖市国家权力机关制定
                | VERB
                  -- AI 层级原文：名词短语｜省、自治区、直辖市国家权力机关
                  | NOUN
                    | NOUN "省" =>
                        model provinceBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.province"⟩⟩ =>
                          { explanation := "地区范围之一为省。", value := .term provinceBinding }
                    | PUNCT "、"
                    | NOUN "自治区" =>
                        model autonomousRegionBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.autonomousRegion"⟩⟩ =>
                          { explanation := "地区范围之一为自治区。", value := .term autonomousRegionBinding }
                    | PUNCT "、"
                    | NOUN "直辖市" =>
                        model directMunicipalityBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.directMunicipality"⟩⟩ =>
                          { explanation := "地区范围之一为直辖市。", value := .term directMunicipalityBinding }
                    | NOUN "国家权力机关" =>
                        model localStatePowerOrganBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.localStatePowerOrgan"⟩⟩ =>
                          { explanation := "限于省级明列地区的国家权力机关。", value := .term localStatePowerOrganBinding }
                  | VERB "制定" =>
                      model enactingBody4Binding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.enactingBody"⟩⟩ =>
                        { explanation := "本分支所修饰的是既有规范的制定行为。", value := .term enactingBody4Binding }
                | PART "的" []
                  , { explanation := "制定者限定后面的地方文件。" }
              -- AI 层级原文：名词短语·修饰｜同宪法、法律和行政法规相抵触的
              | NOUN .adjunction
                -- AI 层级原文：动词短语｜同宪法、法律和行政法规相抵触
                | VERB
                  -- AI 层级原文：介词短语·修饰｜同宪法、法律和行政法规
                  | ADP .adjunction
                    | ADP "同" []
                      , { explanation := "引出上位规范。" }
                    -- AI 层级原文：名词短语｜宪法、法律和行政法规
                    | NOUN
                      | NOUN "宪法" =>
                          use_term constitutionalSupremacy.constitutionTerm =>
                            model constitution8_1 : ObjectId := constitutionalSupremacy.constitution =>
                              { explanation := "此处引用宪法。", value := .term constitution8_1 }
                      | PUNCT "、"
                      | NOUN "法律" =>
                          use_term constitutionalSupremacy.nationalLawTerm =>
                            model nationalLaw8_2 : ObjectId := constitutionalSupremacy.nationalLaw =>
                              { explanation := "此处引用法律，保留本项对范围的限定。", value := .term nationalLaw8_2 }
                      | CCONJ "和" []
                        , { explanation := "行政法规与宪法和法律并列。" }
                      | NOUN "行政法规" .conj =>
                          model administrativeRegulation2Binding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.administrativeRegulation"⟩⟩ =>
                            { explanation := "地方文件的对照规范包括行政法规。", value := .term administrativeRegulation2Binding }
                  | VERB "相抵触" =>
                      model conflictingInstrument2Binding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.conflictingInstrument"⟩⟩ =>
                        { explanation := "以地方文件同宪法、法律或行政法规相抵触为对象条件。", value := .term conflictingInstrument2Binding }
                | PART "的" []
                  , { explanation := "抵触条件限定地方文件。" }
              -- AI 层级原文：名词短语｜地方性法规和决议
              | NOUN
                | NOUN "地方性法规" =>
                    model localRegulationBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.localRegulation"⟩⟩ =>
                      { explanation := "第一类撤销对象为地方性法规。", value := .term localRegulationBinding }
                | CCONJ "和" []
                  , { explanation := "地方性法规与决议并列。" }
                | NOUN "决议" .conj =>
                    model localResolutionBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.localResolution"⟩⟩ =>
                      { explanation := "第二类撤销对象为决议。", value := .term localResolutionBinding }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜（九）在全国人民代表大会闭会期间，根据国务院总理的提名，决定部长、委员会主任、审计长、秘书长的人选；
        | VERB source 67 "1[1].9"
          | PUNCT "（九）"
          -- AI 层级原文：动词短语｜在全国人民代表大会闭会期间，根据国务院总理的提名，决定部长、委员会主任、审计长、秘书长的人选
          | VERB
            -- AI 层级原文：介词短语·修饰｜在全国人民代表大会闭会期间
            | ADP .adjunction
              | ADP "在" []
                , { explanation := "引出闭会条件。" }
              | PROPN "全国人民代表大会" =>
                  use_term powerOrgans.npcTerm =>
                    model congress5 : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
                      { explanation := "此处对象是全国人大，而非常委会。", value := .term congress5 }
              | NOUN "闭会" =>
                  model congressInRecess3Binding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.congressInRecess"⟩⟩ =>
                    { explanation := "全国人大闭会须针对实际行权时点核定。", value := .term congressInRecess3Binding }
              | NOUN "期间" =>
                  model boundedRecessPeriod3Binding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.boundedRecessPeriod"⟩⟩ =>
                    { explanation := "本项条件限定于闭会期间。", value := .term boundedRecessPeriod3Binding }
            | PUNCT "，"
            -- AI 层级原文：介词短语·修饰｜根据国务院总理的提名
            | ADP .adjunction
              | ADP "根据" []
                , { explanation := "引出本次提名。" }
              -- AI 层级原文：名词短语｜国务院总理的提名
              | NOUN
                -- AI 层级原文：名词短语·修饰｜国务院总理的
                | NOUN .adjunction
                  -- AI 层级原文：名词短语｜国务院总理
                  | NOUN
                    | PROPN "国务院" =>
                        model premierInstitution3 : CnLaw.Objects.ObjectRef := (.organization CnLaw.Semantics.Constitution.StateInstitution.powers.premierInstitution) =>
                          { explanation := "此处明指国务院这一机关。", value := .term premierInstitution3 }
                    | NOUN "总理" =>
                        model premierOffice : (ClauseKey `office) := ⟨⟨"cn.office.premier"⟩⟩ =>
                          { explanation := "提名人是国务院总理。", value := .term premierOffice }
                  | PART "的" []
                    , { explanation := "总理限定提名的来源。" }
                | NOUN "提名" =>
                    model nominationForThisAppointmentBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.nominationForThisAppointment"⟩⟩ =>
                      { explanation := "证据须是本次总理提名。", value := .term nominationForThisAppointmentBinding }
            | PUNCT "，"
            | VERB "决定" =>
                model chooseCabinetNomineeBinding : (ClauseKey `action) := ⟨⟨"cn.action.chooseCabinetNominee"⟩⟩ =>
                  { explanation := "在闭会及总理提名条件下决定本项职位人选。", value := .term chooseCabinetNomineeBinding }
            -- AI 层级原文：名词短语｜部长、委员会主任、审计长、秘书长的人选
            | NOUN
              -- AI 层级原文：名词短语·修饰｜部长、委员会主任、审计长、秘书长的
              | NOUN .adjunction
                | NOUN "部长" =>
                    model ministerOffice : (ClauseKey `office) := ⟨⟨"cn.office.minister"⟩⟩ =>
                      { explanation := "明列人选之一。", value := .term ministerOffice }
                | PUNCT "、"
                | NOUN "委员会主任" =>
                    model commissionDirectorOffice : (ClauseKey `office) := ⟨⟨"cn.office.commissionDirector"⟩⟩ =>
                      { explanation := "明列人选之一。", value := .term commissionDirectorOffice }
                | PUNCT "、"
                | NOUN "审计长" =>
                    model auditorGeneralOffice : (ClauseKey `office) := ⟨⟨"cn.office.auditorGeneral"⟩⟩ =>
                      { explanation := "明列人选之一。", value := .term auditorGeneralOffice }
                | PUNCT "、"
                | NOUN "秘书长" =>
                    model secretaryGeneralOffice : (ClauseKey `office) := ⟨⟨"cn.office.secretaryGeneral"⟩⟩ =>
                      { explanation := "明列人选之一。", value := .term secretaryGeneralOffice }
                | PART "的" []
                  , { explanation := "共同限定人选的职位。" }
              | NOUN "人选" =>
                  model personToBeChosenBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.personToBeChosen"⟩⟩ =>
                    { explanation := "只决定所列职位的人选。", value := .term personToBeChosenBinding }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜（十）在全国人民代表大会闭会期间，根据中央军事委员会主席的提名，决定中央军事委员会其他组成人员的人选；
        | VERB source 67 "1[1].10"
          | PUNCT "（十）"
          -- AI 层级原文：动词短语｜在全国人民代表大会闭会期间，根据中央军事委员会主席的提名，决定中央军事委员会其他组成人员的人选
          | VERB
            -- AI 层级原文：介词短语·修饰｜在全国人民代表大会闭会期间
            | ADP .adjunction
              | ADP "在" []
                , { explanation := "引出闭会条件。" }
              | PROPN "全国人民代表大会" =>
                  use_term powerOrgans.npcTerm =>
                    model congress6 : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
                      { explanation := "此处对象是全国人大，而非常委会。", value := .term congress6 }
              | NOUN "闭会" =>
                  model congressInRecess4Binding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.congressInRecess"⟩⟩ =>
                    { explanation := "全国人大闭会须针对实际行权时点核定。", value := .term congressInRecess4Binding }
              | NOUN "期间" =>
                  model boundedRecessPeriod4Binding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.boundedRecessPeriod"⟩⟩ =>
                    { explanation := "本项条件限定于闭会期间。", value := .term boundedRecessPeriod4Binding }
            | PUNCT "，"
            -- AI 层级原文：介词短语·修饰｜根据中央军事委员会主席的提名
            | ADP .adjunction
              | ADP "根据" []
                , { explanation := "引出主席提名。" }
              -- AI 层级原文：名词短语｜中央军事委员会主席的提名
              | NOUN
                -- AI 层级原文：名词短语·修饰｜中央军事委员会主席的
                | NOUN .adjunction
                  -- AI 层级原文：名词短语｜中央军事委员会主席
                  | NOUN
                    | PROPN "中央军事委员会" =>
                        model militaryChairInstitution2 : CnLaw.Objects.ObjectRef := (.organization CnLaw.Semantics.Constitution.StateInstitution.powers.militaryChairInstitution) =>
                          { explanation := "此处明指中央军事委员会这一机关。", value := .term militaryChairInstitution2 }
                    | NOUN "主席" =>
                        model militaryChairOffice : (ClauseKey `office) := ⟨⟨"cn.office.militaryChair"⟩⟩ =>
                          { explanation := "提名人是中央军事委员会主席。", value := .term militaryChairOffice }
                  | PART "的" []
                    , { explanation := "军委主席限定提名来源。" }
                | NOUN "提名" =>
                    model nominationForThisAppointment2Binding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.nominationForThisAppointment"⟩⟩ =>
                      { explanation := "证据须是本次军委主席提名。", value := .term nominationForThisAppointment2Binding }
            | PUNCT "，"
            | VERB "决定" =>
                model chooseMilitaryNomineeBinding : (ClauseKey `action) := ⟨⟨"cn.action.chooseMilitaryNominee"⟩⟩ =>
                  { explanation := "在闭会及军委主席提名条件下决定其他组成人员人选。", value := .term chooseMilitaryNomineeBinding }
            -- AI 层级原文：名词短语｜中央军事委员会其他组成人员的人选
            | NOUN
              -- AI 层级原文：名词短语·修饰｜中央军事委员会其他组成人员的
              | NOUN .adjunction
                | PROPN "中央军事委员会" =>
                    model militaryChairInstitution3 : CnLaw.Objects.ObjectRef := (.organization CnLaw.Semantics.Constitution.StateInstitution.powers.militaryChairInstitution) =>
                      { explanation := "此处明指中央军事委员会这一机关。", value := .term militaryChairInstitution3 }
                | DET "其他" =>
                    model otherMilitaryMembersBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.otherMilitaryMembers"⟩⟩ =>
                      { explanation := "排除中央军事委员会主席。", value := .term otherMilitaryMembersBinding }
                | NOUN "组成人员" =>
                    model otherMilitaryMembers2Binding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.otherMilitaryMembers"⟩⟩ =>
                      { explanation := "人选限军委其他组成人员。", value := .term otherMilitaryMembers2Binding }
                | PART "的" []
                  , { explanation := "其他组成人员限定人选职位。" }
              | NOUN "人选" =>
                  model personToBeChosen2Binding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.personToBeChosen"⟩⟩ =>
                    { explanation := "只决定军委其他组成人员的人选。", value := .term personToBeChosen2Binding }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜（十一）根据国家监察委员会主任的提请，任免国家监察委员会副主任、委员；
        | VERB retained_from .amended2018 source 67 "1[1].11"

          | PUNCT "（十一）"
          -- AI 层级原文：动词短语｜根据国家监察委员会主任的提请，任免国家监察委员会副主任、委员
          | VERB
            -- AI 层级原文：介词短语·修饰｜根据国家监察委员会主任的提请
            | ADP .adjunction
              | ADP "根据" []
                , { explanation := "引出国家监察委员会主任提请。" }
              -- AI 层级原文：名词短语｜国家监察委员会主任的提请
              | NOUN
                -- AI 层级原文：名词短语·修饰｜国家监察委员会主任的
                | NOUN .adjunction
                  -- AI 层级原文：名词短语｜国家监察委员会主任
                  | NOUN
                    | PROPN "国家监察委员会" =>
                        model directorInstitution2 : CnLaw.Objects.ObjectRef := (.organization CnLaw.Semantics.Constitution.StateInstitution.powers.directorInstitution) =>
                          { explanation := "此处明指国家监察委员会这一机关。", value := .term directorInstitution2 }
                    | NOUN "主任" =>
                        model supervisionSubmitter : (ClauseKey `office) := ⟨⟨"cn.office.supervisionDirector"⟩⟩ =>
                          { explanation := "提请主体是国家监察委员会主任。", value := .term supervisionSubmitter }
                  | PART "的" []
                    , { explanation := "主任限定提请来源。" }
                | NOUN "提请" =>
                    model supervisionSubmission : ObjectId := ⟨"cn.constitution.art67.supervisionSubmission"⟩ =>
                      { explanation := "监察委主任的提请须针对这次任免。", value := .term supervisionSubmission }
            | PUNCT "，"
            | VERB "任免" =>
                model directSupervisionAppointmentBinding : (ClauseKey `action) := ⟨⟨"cn.action.appointAndRemoveSupervisionOfficials"⟩⟩ =>
                  { explanation := "该项由常委会直接任免所列两种职务，不是全国人大选举监察委主任。", value := .term directSupervisionAppointmentBinding }
            -- AI 层级原文：名词短语｜国家监察委员会副主任、委员
            | NOUN
              -- AI 层级原文：名词短语·修饰｜国家监察委员会
              | NOUN .adjunction
                | PROPN "国家监察委员会" =>
                    model directorInstitution3 : CnLaw.Objects.ObjectRef := (.organization CnLaw.Semantics.Constitution.StateInstitution.powers.directorInstitution) =>
                      { explanation := "此处明指国家监察委员会这一机关。", value := .term directorInstitution3 }
              -- AI 层级原文：名词短语｜副主任、委员
              | NOUN
                | NOUN "副主任" =>
                    model supervisionDeputyDirectorBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.supervisionDeputyDirector"⟩⟩ =>
                      { explanation := "国家监察委员会的副主任。", value := .term supervisionDeputyDirectorBinding }
                | PUNCT "、"
                | NOUN "委员" =>
                    model supervisionMemberBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.supervisionMember"⟩⟩ =>
                      { explanation := "国家监察委员会的委员。", value := .term supervisionMemberBinding }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜根据最高人民法院院长的提请，任免最高人民法院副院长、审判员、审判委员会委员和军事法院院长；
        | VERB source 67 "1[1].11" retained_from .enacted1982 through .amended2004
            source 67 "1[1].12" retained_from .amended2018
          | PUNCT "（十一）" through .amended2004
          | PUNCT "（十二）" retained_from .amended2018
          -- AI 层级原文：动词短语｜根据最高人民法院院长的提请，任免最高人民法院副院长、审判员、审判委员会委员和军事法院院长
          | VERB
            -- AI 层级原文：介词短语·修饰｜根据最高人民法院院长的提请
            | ADP .adjunction
              | ADP "根据" []
                , { explanation := "引出最高人民法院院长的提请。" }
              -- AI 层级原文：名词短语｜最高人民法院院长的提请
              | NOUN
                -- AI 层级原文：名词短语·修饰｜最高人民法院院长的
                | NOUN .adjunction
                  -- AI 层级原文：名词短语｜最高人民法院院长
                  | NOUN
                    | PROPN "最高人民法院" =>
                        model courtInstitution2 : CnLaw.Objects.ObjectRef := (.organization CnLaw.Semantics.Constitution.StateInstitution.powers.courtInstitution) =>
                          { explanation := "此处明指最高人民法院这一机关。", value := .term courtInstitution2 }
                    | NOUN "院长" =>
                        model courtSubmitter : (ClauseKey `office) := ⟨⟨"cn.office.courtPresident"⟩⟩ =>
                          { explanation := "提请主体是最高人民法院院长。", value := .term courtSubmitter }
                  | PART "的" []
                    , { explanation := "院长限定提请来源。" }
                | NOUN "提请" =>
                    model courtSubmission : ObjectId := ⟨"cn.constitution.art67.courtSubmission"⟩ =>
                      { explanation := "法院院长的提请只约束本次法院人事事项。", value := .term courtSubmission }
            | PUNCT "，"
            | VERB "任免" =>
                model directCourtAppointmentBinding : (ClauseKey `action) := ⟨⟨"cn.action.appointAndRemoveCourtOfficials"⟩⟩ =>
                  { explanation := "该项是直接任免，不是批准或选举。", value := .term directCourtAppointmentBinding }
            -- AI 层级原文：名词短语｜最高人民法院副院长、审判员、审判委员会委员和军事法院院长
            | NOUN
              -- AI 层级原文：名词短语｜最高人民法院副院长
              | NOUN
                | PROPN "最高人民法院" =>
                    model courtInstitution3 : CnLaw.Objects.ObjectRef := (.organization CnLaw.Semantics.Constitution.StateInstitution.powers.courtInstitution) =>
                      { explanation := "此处明指最高人民法院这一机关。", value := .term courtInstitution3 }
                | NOUN "副院长" =>
                    model supremeCourtDeputyPresidentBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.supremeCourtDeputyPresident"⟩⟩ =>
                      { explanation := "最高人民法院副院长。", value := .term supremeCourtDeputyPresidentBinding }
              | PUNCT "、"
              | NOUN "审判员" =>
                  model supremeCourtJudgeBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.supremeCourtJudge"⟩⟩ =>
                    { explanation := "最高人民法院审判员。", value := .term supremeCourtJudgeBinding }
              | PUNCT "、"
              -- AI 层级原文：名词短语｜审判委员会委员
              | NOUN
                | NOUN "审判委员会" =>
                    model supremeCourtJudicialCommitteeBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.supremeCourtJudicialCommittee"⟩⟩ =>
                      { explanation := "限定随后所列委员的委员会。", value := .term supremeCourtJudicialCommitteeBinding }
                | NOUN "委员" =>
                    model supremeCourtJudicialCommitteeMemberBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.supremeCourtJudicialCommitteeMember"⟩⟩ =>
                      { explanation := "最高人民法院审判委员会委员。", value := .term supremeCourtJudicialCommitteeMemberBinding }
              | CCONJ "和" []
                , { explanation := "军事法院院长与前列最高人民法院职位同属这一任免分句。" }
              -- AI 层级原文：名词短语｜军事法院院长
              | NOUN .conj
                | PROPN "军事法院" =>
                    model militaryCourtBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.militaryCourt"⟩⟩ =>
                      { explanation := "后项院长所在的军事法院。", value := .term militaryCourtBinding }
                | NOUN "院长" =>
                    model militaryCourtPresidentBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.militaryCourtPresident"⟩⟩ =>
                      { explanation := "军事法院院长。", value := .term militaryCourtPresidentBinding }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜根据最高人民检察院检察长的提请，任免最高人民检察院副检察长、检察员、检察委员会委员和军事检察院检察长，并且批准省、自治区、直辖市的人民检察院检察长的任免；
        | VERB source 67 "1[1].12" retained_from .enacted1982 through .amended2004
            source 67 "1[1].13" retained_from .amended2018
          | PUNCT "（十二）" through .amended2004
          | PUNCT "（十三）" retained_from .amended2018
          -- AI 层级原文：动词短语｜根据最高人民检察院检察长的提请，任免最高人民检察院副检察长、检察员、检察委员会委员和军事检察院检察长
          | VERB
            -- AI 层级原文：介词短语·修饰｜根据最高人民检察院检察长的提请
            | ADP .adjunction
              | ADP "根据" []
                , { explanation := "引出最高人民检察院检察长提请。" }
              -- AI 层级原文：名词短语｜最高人民检察院检察长的提请
              | NOUN
                -- AI 层级原文：名词短语·修饰｜最高人民检察院检察长的
                | NOUN .adjunction
                  -- AI 层级原文：名词短语｜最高人民检察院检察长
                  | NOUN
                    | PROPN "最高人民检察院" =>
                        model procuratorInstitution2 : CnLaw.Objects.ObjectRef := (.organization CnLaw.Semantics.Constitution.StateInstitution.powers.procuratorInstitution) =>
                          { explanation := "此处明指最高人民检察院这一机关。", value := .term procuratorInstitution2 }
                    | NOUN "检察长" =>
                        model procuratorSubmitter : (ClauseKey `office) := ⟨⟨"cn.office.procuratorGeneral"⟩⟩ =>
                          { explanation := "第一分句明示最高人民检察院检察长，不是检察院或省级检察长。", value := .term procuratorSubmitter }
                  | PART "的" []
                    , { explanation := "检察长限定提请的来源。" }
                | NOUN "提请" =>
                    model procuratorSubmission : ObjectId := ⟨"cn.constitution.art67.procuratorSubmission"⟩ =>
                      { explanation := "第一分句的特定提请须针对本次所列职务的直接任免。", value := .term procuratorSubmission }
            | PUNCT "，"
            | VERB "任免" =>
                model directProcuratorAppointmentBinding : (ClauseKey `action) := ⟨⟨"cn.action.appointAndRemoveProcuratorialOfficials"⟩⟩ =>
                  { explanation := "第一分句的直接任免不同于第二分句的批准。", value := .term directProcuratorAppointmentBinding }
            -- AI 层级原文：名词短语｜最高人民检察院副检察长、检察员、检察委员会委员和军事检察院检察长
            | NOUN
              -- AI 层级原文：名词短语｜最高人民检察院副检察长
              | NOUN
                | PROPN "最高人民检察院" =>
                    model procuratorInstitution3 : CnLaw.Objects.ObjectRef := (.organization CnLaw.Semantics.Constitution.StateInstitution.powers.procuratorInstitution) =>
                      { explanation := "此处明指最高人民检察院这一机关。", value := .term procuratorInstitution3 }
                | NOUN "副检察长" =>
                    model procuratorDeputy : ObjectId := ⟨"cn.constitution.art67.procuratorDeputy"⟩ =>
                      { explanation := "最高人民检察院副检察长。", value := .term procuratorDeputy }
              | PUNCT "、"
              | NOUN "检察员" =>
                  model procurator : ObjectId := ⟨"cn.constitution.art67.procurator"⟩ =>
                    { explanation := "本项明列检察员。", value := .term procurator }
              | PUNCT "、"
              -- AI 层级原文：名词短语｜检察委员会委员
              | NOUN
                | NOUN "检察委员会" =>
                    model supremeProcuratorateCommitteeBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.supremeProcuratorateCommittee"⟩⟩ =>
                      { explanation := "限定随后所列委员的委员会。", value := .term supremeProcuratorateCommitteeBinding }
                | NOUN "委员" =>
                    model procuratorialCommittee : ObjectId := ⟨"cn.constitution.art67.procuratorialCommittee"⟩ =>
                      { explanation := "最高人民检察院检察委员会委员。", value := .term procuratorialCommittee }
              | CCONJ "和" []
                , { explanation := "军事检察院检察长与前列职位同属直接任免路线。" }
              -- AI 层级原文：名词短语｜军事检察院检察长
              | NOUN .conj
                | PROPN "军事检察院" =>
                    model militaryProcuratorateBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.militaryProcuratorate"⟩⟩ =>
                      { explanation := "限定随后所列检察长的机关。", value := .term militaryProcuratorateBinding }
                | NOUN "检察长" =>
                    model militaryProcuratorHead : ObjectId := ⟨"cn.constitution.art67.militaryProcuratorHead"⟩ =>
                      { explanation := "军事检察院检察长，不是省级检察长。", value := .term militaryProcuratorHead }
          | PUNCT "，"
          -- AI 层级原文：动词短语｜并且批准省、自治区、直辖市的人民检察院检察长的任免
          | VERB .conj
            | CCONJ "并且" =>
                model additionalApprovalClauseBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.additionalApprovalClause"⟩⟩ =>
                  { explanation := "承接另一条批准路线，不把前句的提请移给本句。", value := .term additionalApprovalClauseBinding }
            | VERB "批准" =>
                model approveProvincialAppointmentBinding : (ClauseKey `action) := ⟨⟨"cn.action.approveProvincialProcuratorAppointmentOrRemoval"⟩⟩ =>
                  { explanation := "第二分句行使批准权，不替代地方的具体任免。", value := .term approveProvincialAppointmentBinding }
            -- AI 层级原文：名词短语｜省、自治区、直辖市的人民检察院检察长的任免
            | NOUN
              -- AI 层级原文：名词短语·修饰｜省、自治区、直辖市的人民检察院检察长的
              | NOUN .adjunction
                -- AI 层级原文：名词短语｜省、自治区、直辖市的人民检察院检察长
                | NOUN
                  -- AI 层级原文：名词短语·修饰｜省、自治区、直辖市的
                  | NOUN .adjunction
                    | NOUN "省" =>
                        model province2Binding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.province"⟩⟩ =>
                          { explanation := "地区范围之一为省。", value := .term province2Binding }
                    | PUNCT "、"
                    | NOUN "自治区" =>
                        model autonomousRegion2Binding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.autonomousRegion"⟩⟩ =>
                          { explanation := "地区范围之一为自治区。", value := .term autonomousRegion2Binding }
                    | PUNCT "、"
                    | NOUN "直辖市" =>
                        model directMunicipality2Binding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.directMunicipality"⟩⟩ =>
                          { explanation := "地区范围之一为直辖市。", value := .term directMunicipality2Binding }
                    | PART "的" []
                      , { explanation := "三个省级地区共同限定其人民检察院。" }
                  | NOUN "人民检察院" =>
                      model provincialProcuratorateBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.provincialProcuratorate"⟩⟩ =>
                        { explanation := "省、自治区、直辖市的人民检察院。", value := .term provincialProcuratorateBinding }
                  | NOUN "检察长" =>
                      model provincialProcuratorOffice : ObjectId := ⟨"cn.constitution.art67.provincialProcuratorOffice"⟩ =>
                        { explanation := "省、自治区、直辖市的人民检察院检察长，不能与军事检察院检察长互用。", value := .term provincialProcuratorOffice }
                | PART "的" []
                  , { explanation := "地方检察长限定批准所涉的任免。" }
              | NOUN "任免" =>
                  model underlyingProvincialAppointment : ObjectId := ⟨"cn.constitution.art67.underlyingProvincialAppointment"⟩ =>
                    { explanation := "本次被批准的省级检察长任免事项；不得以别案、别职或中央直接任免代入。", value := .term underlyingProvincialAppointment }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜决定驻外全权代表的任免；
        | VERB source 67 "1[1].13" retained_from .enacted1982 through .amended2004
            source 67 "1[1].14" retained_from .amended2018
          | PUNCT "（十三）" through .amended2004
          | PUNCT "（十四）" retained_from .amended2018
          -- AI 层级原文：动词短语｜决定驻外全权代表的任免
          | VERB
            | VERB "决定" =>
                model decideForeignRepresentativeAppointmentBinding : (ClauseKey `action) := ⟨⟨"cn.action.decideForeignRepresentativeAppointment"⟩⟩ =>
                  { explanation := "决定驻外全权代表的任免。", value := .term decideForeignRepresentativeAppointmentBinding }
            -- AI 层级原文：名词短语｜驻外全权代表的任免
            | NOUN
              -- AI 层级原文：名词短语·修饰｜驻外全权代表的
              | NOUN .adjunction
                | NOUN "驻外全权代表" =>
                    model plenipotentiaryRepresentativeAbroadBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.plenipotentiaryRepresentativeAbroad"⟩⟩ =>
                      { explanation := "明列的驻外全权代表。", value := .term plenipotentiaryRepresentativeAbroadBinding }
                | PART "的" []
                  , { explanation := "代表限定所决定的任免对象。" }
              | NOUN "任免" =>
                  model underlyingAppointmentAndRemovalBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.underlyingAppointmentAndRemoval"⟩⟩ =>
                    { explanation := "作为决定对象的任免。", value := .term underlyingAppointmentAndRemovalBinding }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜决定同外国缔结的条约和重要协定的批准和废除；
        | VERB source 67 "1[1].14" retained_from .enacted1982 through .amended2004
            source 67 "1[1].15" retained_from .amended2018
          | PUNCT "（十四）" through .amended2004
          | PUNCT "（十五）" retained_from .amended2018
          -- AI 层级原文：动词短语｜决定同外国缔结的条约和重要协定的批准和废除
          | VERB
            | VERB "决定" =>
                model decideTreatyActionBinding : (ClauseKey `action) := ⟨⟨"cn.action.decideTreatyAction"⟩⟩ =>
                  { explanation := "决定同外国缔结的条约和重要协定的批准和废除。", value := .term decideTreatyActionBinding }
            -- AI 层级原文：名词短语｜同外国缔结的条约和重要协定的批准和废除
            | NOUN
              -- AI 层级原文：名词短语·修饰｜同外国缔结的条约和重要协定的
              | NOUN .adjunction
                -- AI 层级原文：名词短语｜同外国缔结的条约和重要协定
                | NOUN
                  -- AI 层级原文：名词短语·修饰｜同外国缔结的
                  | NOUN .adjunction
                    -- AI 层级原文：动词短语｜同外国缔结
                    | VERB
                      -- AI 层级原文：介词短语·修饰｜同外国
                      | ADP .adjunction
                        | ADP "同" []
                          , { explanation := "引出缔结相对方。" }
                        | NOUN "外国" =>
                            model foreignCounterpartyBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.foreignCounterparty"⟩⟩ =>
                              { explanation := "缔约相对方是外国。", value := .term foreignCounterpartyBinding }
                      | VERB "缔结" =>
                          model concludedWithForeignStateBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.concludedWithForeignState"⟩⟩ =>
                            { explanation := "共同限定条约和重要协定。", value := .term concludedWithForeignStateBinding }
                    | PART "的" []
                      , { explanation := "缔结条件限定条约和重要协定。" }
                  -- AI 层级原文：名词短语｜条约和重要协定
                  | NOUN
                    | NOUN "条约" =>
                        model treatyBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.treaty"⟩⟩ =>
                          { explanation := "第一类缔约文书。", value := .term treatyBinding }
                    | CCONJ "和" []
                      , { explanation := "同一决定范围下的两种文书。" }
                    -- AI 层级原文：名词短语｜重要协定
                    | NOUN .conj
                      | ADJ "重要" =>
                          model importantAgreementBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.importantAgreement"⟩⟩ =>
                            { explanation := "重要只修饰协定。", value := .term importantAgreementBinding }
                      | NOUN "协定" =>
                          model agreementBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.agreement"⟩⟩ =>
                            { explanation := "第二类缔约文书是重要协定。", value := .term agreementBinding }
                | PART "的" []
                  , { explanation := "所列文书共同限定批准和废除。" }
              -- AI 层级原文：名词短语｜批准和废除
              | NOUN
                | NOUN "批准" =>
                    model approvalOfAgreementBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.approvalOfAgreement"⟩⟩ =>
                      { explanation := "决定事项之一是批准。", value := .term approvalOfAgreementBinding }
                | CCONJ "和" []
                  , { explanation := "两项处理方式并列。" }
                | NOUN "废除" .conj =>
                    model abrogationOfAgreementBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.abrogationOfAgreement"⟩⟩ =>
                      { explanation := "决定事项之一是废除。", value := .term abrogationOfAgreementBinding }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜规定军人和外交人员的衔级制度和其他专门衔级制度；
        | VERB source 67 "1[1].15" retained_from .enacted1982 through .amended2004
            source 67 "1[1].16" retained_from .amended2018
          | PUNCT "（十五）" through .amended2004
          | PUNCT "（十六）" retained_from .amended2018
          -- AI 层级原文：动词短语｜规定军人和外交人员的衔级制度和其他专门衔级制度
          | VERB
            | VERB "规定" =>
                model prescribeRankSystemsBinding : (ClauseKey `action) := ⟨⟨"cn.action.prescribeRankSystems"⟩⟩ =>
                  { explanation := "规定明列或其他专门衔级制度。", value := .term prescribeRankSystemsBinding }
            -- AI 层级原文：名词短语｜军人和外交人员的衔级制度和其他专门衔级制度
            | NOUN
              -- AI 层级原文：名词短语｜军人和外交人员的衔级制度
              | NOUN
                -- AI 层级原文：名词短语·修饰｜军人和外交人员的
                | NOUN .adjunction
                  -- AI 层级原文：名词短语｜军人和外交人员
                  | NOUN
                    | NOUN "军人" =>
                        model militaryPersonnelBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.militaryPersonnel"⟩⟩ =>
                          { explanation := "衔级制度的第一类适用人员。", value := .term militaryPersonnelBinding }
                    | CCONJ "和" []
                      , { explanation := "两类人员共同限定其衔级制度。" }
                    | NOUN "外交人员" .conj =>
                        model diplomaticPersonnelBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.diplomaticPersonnel"⟩⟩ =>
                          { explanation := "衔级制度的第二类适用人员。", value := .term diplomaticPersonnelBinding }
                  | PART "的" []
                    , { explanation := "人员限定衔级制度。" }
                | NOUN "衔级制度" =>
                    model rankSystemBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.rankSystem"⟩⟩ =>
                      { explanation := "为军人和外交人员规定的衔级制度。", value := .term rankSystemBinding }
              | CCONJ "和" []
                , { explanation := "连接明列衔级制度和其他专门制度。" }
              -- AI 层级原文：名词短语｜其他专门衔级制度
              | NOUN .conj
                | DET "其他" =>
                    model otherSpecialRanksBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.otherSpecialRanks"⟩⟩ =>
                      { explanation := "加入其他专门衔级制度。", value := .term otherSpecialRanksBinding }
                | ADJ "专门" =>
                    model specialRankSystemBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.specialRankSystem"⟩⟩ =>
                      { explanation := "限定其他专门衔级制度。", value := .term specialRankSystemBinding }
                | NOUN "衔级制度" =>
                    model specialRankSystem2Binding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.specialRankSystem"⟩⟩ =>
                      { explanation := "保留其他专门衔级制度。", value := .term specialRankSystem2Binding }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜规定和决定授予国家的勋章和荣誉称号；
        | VERB source 67 "1[1].16" retained_from .enacted1982 through .amended2004
            source 67 "1[1].17" retained_from .amended2018
          | PUNCT "（十六）" through .amended2004
          | PUNCT "（十七）" retained_from .amended2018
          -- AI 层级原文：动词短语｜规定和决定授予国家的勋章和荣誉称号
          | VERB
            -- AI 层级原文：动词短语｜规定和决定
            | VERB
              | VERB "规定" =>
                  model prescribeAwardsBinding : (ClauseKey `action) := ⟨⟨"cn.action.prescribeAwards"⟩⟩ =>
                    { explanation := "规定国家勋章和荣誉称号的授予。", value := .term prescribeAwardsBinding }
              | CCONJ "和" []
                , { explanation := "规定与决定共享授予对象。" }
              | VERB "决定" .conj =>
                  model decideAwardsBinding : (ClauseKey `action) := ⟨⟨"cn.action.decideAwards"⟩⟩ =>
                    { explanation := "决定授予国家勋章和荣誉称号。", value := .term decideAwardsBinding }
            -- AI 层级原文：动词短语｜授予国家的勋章和荣誉称号
            | VERB
              | VERB "授予" =>
                  model awardBestowalBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.awardBestowal"⟩⟩ =>
                    { explanation := "规定与决定均以授予为对象。", value := .term awardBestowalBinding }
              -- AI 层级原文：名词短语｜国家的勋章和荣誉称号
              | NOUN
                -- AI 层级原文：名词短语·修饰｜国家的
                | NOUN .adjunction
                  | NOUN "国家" =>
                      model nationalAwardBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.nationalAward"⟩⟩ =>
                        { explanation := "限定国家级勋章和荣誉称号。", value := .term nationalAwardBinding }
                  | PART "的" []
                    , { explanation := "国家限定勋章及荣誉称号。" }
                -- AI 层级原文：名词短语｜勋章和荣誉称号
                | NOUN
                  | NOUN "勋章" =>
                      model nationalMedalBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.nationalMedal"⟩⟩ =>
                        { explanation := "授予对象之一。", value := .term nationalMedalBinding }
                  | CCONJ "和" []
                    , { explanation := "连接两类国家荣誉。" }
                  | NOUN "荣誉称号" .conj =>
                      model honoraryTitleBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.honoraryTitle"⟩⟩ =>
                        { explanation := "授予对象之一。", value := .term honoraryTitleBinding }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜决定特赦；
        | VERB source 67 "1[1].17" retained_from .enacted1982 through .amended2004
            source 67 "1[1].18" retained_from .amended2018
          | PUNCT "（十七）" through .amended2004
          | PUNCT "（十八）" retained_from .amended2018
          -- AI 层级原文：动词短语｜决定特赦
          | VERB
            | VERB "决定" =>
                model decideSpecialPardonBinding : (ClauseKey `action) := ⟨⟨"cn.action.decideSpecialPardon"⟩⟩ =>
                  { explanation := "决定特赦。", value := .term decideSpecialPardonBinding }
            | NOUN "特赦" =>
                model specialPardonBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.specialPardon"⟩⟩ =>
                  { explanation := "该项明列决定特赦。", value := .term specialPardonBinding }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜在全国人民代表大会闭会期间，如果遇到国家遭受武装侵犯或者必须履行国际间共同防止侵略的条约的情况，决定战争状态的宣布；
        | VERB source 67 "1[1].18" retained_from .enacted1982 through .amended2004
            source 67 "1[1].19" retained_from .amended2018
          | PUNCT "（十八）" through .amended2004
          | PUNCT "（十九）" retained_from .amended2018
          -- AI 层级原文：动词短语｜在全国人民代表大会闭会期间，如果遇到国家遭受武装侵犯或者必须履行国际间共同防止侵略的条约的情况，决定战争状态的宣布
          | VERB
            -- AI 层级原文：介词短语·修饰｜在全国人民代表大会闭会期间
            | ADP .adjunction
              | ADP "在" []
                , { explanation := "引出必要的闭会条件。" }
              | PROPN "全国人民代表大会" =>
                  use_term powerOrgans.npcTerm =>
                    model congress7 : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
                      { explanation := "此处对象是全国人大，而非常委会。", value := .term congress7 }
              | NOUN "闭会" =>
                  model congressInRecess5Binding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.congressInRecess"⟩⟩ =>
                    { explanation := "全国人大闭会须针对实际行权时点核定。", value := .term congressInRecess5Binding }
              | NOUN "期间" =>
                  model boundedRecessPeriod5Binding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.boundedRecessPeriod"⟩⟩ =>
                    { explanation := "本项条件限定于闭会期间。", value := .term boundedRecessPeriod5Binding }
            | PUNCT "，"
            -- AI 层级原文：动词短语·修饰｜如果遇到国家遭受武装侵犯或者必须履行国际间共同防止侵略的条约的情况
            | VERB .adjunction
              | ADV "如果" =>
                  model ifCircumstanceBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.ifCircumstance"⟩⟩ =>
                    { explanation := "引出第二层实体条件。", value := .term ifCircumstanceBinding }
              | VERB "遇到" =>
                  model encounterTriggerBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.encounterTrigger"⟩⟩ =>
                    { explanation := "须出现后列两个触发情形之一。", value := .term encounterTriggerBinding }
              -- AI 层级原文：名词短语｜国家遭受武装侵犯或者必须履行国际间共同防止侵略的条约的情况
              | NOUN
                -- AI 层级原文：名词短语·修饰｜国家遭受武装侵犯或者必须履行国际间共同防止侵略的条约的
                | NOUN .adjunction
                  -- AI 层级原文：动词短语｜国家遭受武装侵犯或者必须履行国际间共同防止侵略的条约
                  | VERB
                    -- AI 层级原文：动词短语｜国家遭受武装侵犯
                    | VERB
                      | NOUN "国家" =>
                          model stateAsAffectedPartyBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.stateAsAffectedParty"⟩⟩ =>
                            { explanation := "受侵犯的是国家。", value := .term stateAsAffectedPartyBinding }
                      | VERB "遭受" =>
                          model byArmedAttackBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.byArmedAttack"⟩⟩ =>
                            { explanation := "国家遭受的情形须为武装侵犯。", value := .term byArmedAttackBinding }
                      | NOUN "武装侵犯" =>
                          model armedAttackBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.armedAttack"⟩⟩ =>
                            { explanation := "第一个触发情形。", value := .term armedAttackBinding }
                    | CCONJ "或者" =>
                        model alternativeTriggersBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.alternativeTriggers"⟩⟩ =>
                          { explanation := "武装侵犯与履约必要性为可替代的两支。", value := .term alternativeTriggersBinding }
                    -- AI 层级原文：动词短语｜必须履行国际间共同防止侵略的条约
                    | VERB .conj
                      | AUX "必须" =>
                          model requiredTreatyPerformanceBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.requiredTreatyPerformance"⟩⟩ =>
                            { explanation := "条约必须履行才构成这一支。", value := .term requiredTreatyPerformanceBinding }
                      | VERB "履行" =>
                          model mustPerformTreatyBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.mustPerformTreaty"⟩⟩ =>
                            { explanation := "须有履行相应条约的义务。", value := .term mustPerformTreatyBinding }
                      -- AI 层级原文：名词短语｜国际间共同防止侵略的条约
                      | NOUN
                        -- AI 层级原文：名词短语·修饰｜国际间共同防止侵略的
                        | NOUN .adjunction
                          | NOUN "国际间" =>
                              model internationalTreatyContextBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.internationalTreatyContext"⟩⟩ =>
                                { explanation := "限定条约属于国际间共同防止侵略的安排。", value := .term internationalTreatyContextBinding }
                          | ADV "共同" =>
                              model collectiveInternationalPreventionBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.collectiveInternationalPrevention"⟩⟩ =>
                                { explanation := "限定条约义务的共同防止侵略背景。", value := .term collectiveInternationalPreventionBinding }
                          | VERB "防止" =>
                              model preventAggressionBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.preventAggression"⟩⟩ =>
                                { explanation := "条约目的为防止侵略。", value := .term preventAggressionBinding }
                          | NOUN "侵略" =>
                              model aggressionBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.aggression"⟩⟩ =>
                                { explanation := "共同防止的对象是侵略。", value := .term aggressionBinding }
                          | PART "的" []
                            , { explanation := "条约目的限定到条约。" }
                        | NOUN "条约" =>
                            model collectivePreventionTreatyBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.collectivePreventionTreaty"⟩⟩ =>
                              { explanation := "只有本项指明的条约履行义务属于第二个触发情形。", value := .term collectivePreventionTreatyBinding }
                  | PART "的" []
                    , { explanation := "两种触发条件限定这里的情况。" }
                | NOUN "情况" =>
                    model qualifyingCircumstanceBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.qualifyingCircumstance"⟩⟩ =>
                      { explanation := "只接受详列的任一触发情形。", value := .term qualifyingCircumstanceBinding }
            | PUNCT "，"
            | VERB "决定" =>
                model decideStateOfWarBinding : (ClauseKey `action) := ⟨⟨"cn.action.decideStateOfWar"⟩⟩ =>
                  { explanation := "仅在本项两层条件成立时决定战争状态的宣布。", value := .term decideStateOfWarBinding }
            -- AI 层级原文：名词短语｜战争状态的宣布
            | NOUN
              -- AI 层级原文：名词短语·修饰｜战争状态的
              | NOUN .adjunction
                | NOUN "战争状态" =>
                    model stateOfWarBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.stateOfWar"⟩⟩ =>
                      { explanation := "决定对象是战争状态的宣布。", value := .term stateOfWarBinding }
                | PART "的" []
                  , { explanation := "战争状态限定宣布的对象。" }
              | NOUN "宣布" =>
                  model declarationOfStateOfWarBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.declarationOfStateOfWar"⟩⟩ =>
                    { explanation := "宣布本身和决定权限是不同事实。", value := .term declarationOfStateOfWarBinding }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜决定全国总动员或者局部动员；
        | VERB source 67 "1[1].19" retained_from .enacted1982 through .amended2004
            source 67 "1[1].20" retained_from .amended2018
          | PUNCT "（十九）" through .amended2004
          | PUNCT "（二十）" retained_from .amended2018
          -- AI 层级原文：动词短语｜决定全国总动员或者局部动员
          | VERB
            | VERB "决定" =>
                model decideMobilizationBinding : (ClauseKey `action) := ⟨⟨"cn.action.decideMobilization"⟩⟩ =>
                  { explanation := "分别保留全国总动员和局部动员。", value := .term decideMobilizationBinding }
            -- AI 层级原文：名词短语｜全国总动员或者局部动员
            | NOUN
              -- AI 层级原文：名词短语｜全国总动员
              | NOUN
                | ADJ "全国" =>
                    model nationalMobilizationBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.nationalMobilization"⟩⟩ =>
                      { explanation := "限定第一分支为全国。", value := .term nationalMobilizationBinding }
                | NOUN "总动员" =>
                    model nationalMobilization2Binding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.nationalMobilization"⟩⟩ =>
                      { explanation := "该分支以全国总动员为对象。", value := .term nationalMobilization2Binding }
              | CCONJ "或者" =>
                  model alternativeExtentBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.alternativeExtent"⟩⟩ =>
                    { explanation := "全国总动员和局部动员为两个范围。", value := .term alternativeExtentBinding }
              -- AI 层级原文：名词短语｜局部动员
              | NOUN
                | ADJ "局部" =>
                    model partialMobilizationBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.partialMobilization"⟩⟩ =>
                      { explanation := "限定第二分支为局部。", value := .term partialMobilizationBinding }
                | NOUN "动员" =>
                    model partialMobilization2Binding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.partialMobilization"⟩⟩ =>
                      { explanation := "该分支以局部动员为对象。", value := .term partialMobilization2Binding }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜决定全国或者个别省、自治区、直辖市；
        | VERB source 67 "1[1].20" retained_from .enacted1982 through .amended2004
            source 67 "1[1].21" retained_from .amended2018
          | PUNCT "（二十）" through .amended2004
          | PUNCT "（二十一）" retained_from .amended2018
          -- AI 层级原文：动词短语｜决定全国或者个别省、自治区、直辖市
          | VERB
            | VERB "决定" =>
                model decideEmergencyStatusBinding : (ClauseKey `action) := ⟨⟨"cn.action.decideEmergencyStatus"⟩⟩ =>
                  { explanation := "依本版对象区分戒严与进入紧急状态。", value := .term decideEmergencyStatusBinding }
            -- AI 层级原文：名词短语·修饰｜全国或者个别省、自治区、直辖市
            | NOUN .adjunction
              | NOUN "全国" =>
                  model entireCountryBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.entireCountry"⟩⟩ =>
                    { explanation := "全域分支是全国。", value := .term entireCountryBinding }
              | CCONJ "或者" =>
                  model alternativeExtent2Binding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.alternativeExtent"⟩⟩ =>
                    { explanation := "分别保留全国与个别省级地区。", value := .term alternativeExtent2Binding }
              -- AI 层级原文：名词短语｜个别省、自治区、直辖市
              | NOUN
                | ADJ "个别" =>
                    model individualProvincialRegionsBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.individualProvincialRegions"⟩⟩ =>
                      { explanation := "在省、自治区、直辖市三类中仅限个别。", value := .term individualProvincialRegionsBinding }
                | NOUN "省" =>
                    model province3Binding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.province"⟩⟩ =>
                      { explanation := "地区范围之一为省。", value := .term province3Binding }
                | PUNCT "、"
                | NOUN "自治区" =>
                    model autonomousRegion3Binding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.autonomousRegion"⟩⟩ =>
                      { explanation := "地区范围之一为自治区。", value := .term autonomousRegion3Binding }
                | PUNCT "、"
                | NOUN "直辖市" =>
                    model directMunicipality3Binding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.directMunicipality"⟩⟩ =>
                      { explanation := "地区范围之一为直辖市。", value := .term directMunicipality3Binding }
              | PART "的" [] through .amended1999,
                { explanation := "地区范围限定旧版的戒严。" }
            | NOUN "戒严" through .amended1999 =>
                model martialLawBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.martialLaw"⟩⟩ =>
                  { explanation := "旧版决定对象是戒严。", value := .term martialLawBinding }
            | VERB "进入" retained_from .amended2004 =>
                model entryIntoEmergencyBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.entryIntoEmergency"⟩⟩ =>
                  { explanation := "修订后决定对象是进入紧急状态。", value := .term entryIntoEmergencyBinding }
            | NOUN "紧急状态" retained_from .amended2004 =>
                model emergencyStatusBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.emergencyStatus"⟩⟩ =>
                  { explanation := "2004 年起采用的法定状态。", value := .term emergencyStatusBinding }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜全国人民代表大会授予的其他职权。
        | VERB source 67 "1[1].21" retained_from .enacted1982 through .amended2004
            source 67 "1[1].22" retained_from .amended2018
          | PUNCT "（二十一）" through .amended2004
          | PUNCT "（二十二）" retained_from .amended2018
          -- AI 层级原文：名词短语｜全国人民代表大会授予的其他职权
          | NOUN
            -- AI 层级原文：名词短语·修饰｜全国人民代表大会授予的
            | NOUN .adjunction
              -- AI 层级原文：动词短语｜全国人民代表大会授予
              | VERB
                | PROPN "全国人民代表大会" =>
                    use_term powerOrgans.npcTerm =>
                      model congress8 : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
                        { explanation := "此处对象是全国人大，而非常委会。", value := .term congress8 }
                | VERB "授予" =>
                    model grantByCongressBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.grantByCongress"⟩⟩ =>
                      { explanation := "其他职权须有全国人大的授予。", value := .term grantByCongressBinding }
              | PART "的" []
                , { explanation := "授予来源限定其他职权。" }
            | DET "其他" =>
                model onlyDelegatedOtherPowersBinding : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.onlyDelegatedOtherPowers"⟩⟩ =>
                  { explanation := "仅附着于全国人大确已授予的其他职权。", value := .term onlyDelegatedOtherPowersBinding }
            | NOUN "职权" =>
                model delegatedPowerBinding : (ClauseKey `delegation) := ⟨⟨"cn.delegation.grantedByCongress"⟩⟩ =>
                  { explanation := "常委会其余职权须由全国人大授予。", value := .term delegatedPowerBinding }
          | PUNCT "。"

end CnLaw.Semantics.Constitution.StandingCommitteePowers

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«067-StandingCommitteePowers»
import CnLawNational.N.Constitution.S001.Part002
import Lean.Data.Json

open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.StandingCommitteePowers
open CnLaw.Semantics.Constitution.CongressStatus (standing)

private def detailType {Mode Action Detail Open : Type}
    (_ : Edition → Option (LegalModel (NumberedAuthority Mode Action Detail Open))) : Type := Detail

private abbrev StandingCommitteeDetails := detailType powers.modelAt

private abbrev Authority := NumberedAuthority NKind (ClauseKey `action)
  StandingCommitteeDetails (ClauseKey `delegation)
private abbrev AuthorityItem := GovernedItem (ClauseKey `action) StandingCommitteeDetails
  (ClauseKey `delegation)
private abbrev Clause := GovernedClause (ClauseKey `action) StandingCommitteeDetails

private def editions : List Edition :=
  [.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018]

private def currentActions : List (List (List (ClauseKey `action))) :=
  [[[⟨⟨"cn.action.interpretConstitution"⟩⟩], [⟨⟨"cn.action.superviseConstitutionImplementation"⟩⟩]],
    [[⟨⟨"cn.action.enactStatute"⟩⟩, ⟨⟨"cn.action.amendStatute"⟩⟩]],
    [[⟨⟨"cn.action.supplementEnactedLawPart"⟩⟩, ⟨⟨"cn.action.amendEnactedLawPart"⟩⟩]],
    [[⟨⟨"cn.action.interpretStatute"⟩⟩]],
    [[⟨⟨"cn.action.reviewAdjustment"⟩⟩, ⟨⟨"cn.action.approveAdjustment"⟩⟩]],
    [[⟨⟨"cn.action.superviseInstitutionalWork"⟩⟩]],
    [[⟨⟨"cn.action.annulStateCouncilInstrument"⟩⟩]],
    [[⟨⟨"cn.action.annulLocalInstrument"⟩⟩]],
    [[⟨⟨"cn.action.chooseCabinetNominee"⟩⟩]],
    [[⟨⟨"cn.action.chooseMilitaryNominee"⟩⟩]],
    [[⟨⟨"cn.action.appointAndRemoveSupervisionOfficials"⟩⟩]],
    [[⟨⟨"cn.action.appointAndRemoveCourtOfficials"⟩⟩]],
    [[⟨⟨"cn.action.appointAndRemoveProcuratorialOfficials"⟩⟩], [⟨⟨"cn.action.approveProvincialProcuratorAppointmentOrRemoval"⟩⟩]],
    [[⟨⟨"cn.action.decideForeignRepresentativeAppointment"⟩⟩]],
    [[⟨⟨"cn.action.decideTreatyAction"⟩⟩]],
    [[⟨⟨"cn.action.prescribeRankSystems"⟩⟩]],
    [[⟨⟨"cn.action.prescribeAwards"⟩⟩, ⟨⟨"cn.action.decideAwards"⟩⟩]],
    [[⟨⟨"cn.action.decideSpecialPardon"⟩⟩]],
    [[⟨⟨"cn.action.decideStateOfWar"⟩⟩]],
    [[⟨⟨"cn.action.decideMobilization"⟩⟩]],
    [[⟨⟨"cn.action.decideEmergencyStatus"⟩⟩]],
    []]

private def actions : AuthorityItem → List (List (ClauseKey `action))
  | .governed clauses => clauses.map (·.actions)
  | .openClause _ _ => []

private def clausesAt (model : Authority) (n : Nat) : List Clause :=
  match model.items[n-1]?.map Prod.snd with
  | some (.governed clauses) => clauses
  | _ => []

private def qualifiers (tree : RoseTree (SelectedNode StandingCommitteeDetails)) :
    List (ClauseKey `qualifier) :=
  tree.values.filterMap fun node =>
    node.binding.bind fun
      | .inl value => some value
      | _ => none

private def institutions (tree : RoseTree (SelectedNode StandingCommitteeDetails)) :
    List ObjectId :=
  tree.values.filterMap fun node =>
    node.binding.bind fun
      | .inr (.inl (.organization value)) => some value
      | _ => none

private def officeHolders (tree : RoseTree (SelectedNode StandingCommitteeDetails)) :
    List (ClauseKey `office) :=
  tree.values.filterMap fun node =>
    node.binding.bind fun
      | .inr (.inr (.inl value)) => some value
      | _ => none

private def jurisdictionAgrees (e : Edition) (model : Authority) : Bool :=
  let latest := e == .amended2018
  let expected := if latest then currentActions else currentActions.take 10 ++ currentActions.drop 11
  match standing.committee, model.items.getLast? with
  | .organization actor, some (_, .openClause basis context) =>
    basis == ⟨⟨"cn.delegation.grantedByCongress"⟩⟩ &&
    model.actor == actor && model.mode == .power &&
      model.items.map (fun group => actions group.2) == expected &&
      (qualifiers context).contains ⟨⟨"cn.qualifier.grantByCongress"⟩⟩
  | _, _ => false

private def legislationAgrees (model : Authority) : Bool :=
  match clausesAt model 2, clausesAt model 3, clausesAt model 5 with
  | [otherLaws], [part], [adjustment] =>
    (qualifiers otherLaws.target).contains ⟨⟨"cn.qualifier.outsideReservedLegislation"⟩⟩ &&
      (qualifiers otherLaws.target).contains ⟨⟨"cn.qualifier.mandatedEnactment"⟩⟩ &&
      (part.conditions.flatMap qualifiers).contains ⟨⟨"cn.qualifier.preposedLegislativeObject"⟩⟩ &&
      (part.conditions.flatMap qualifiers).contains ⟨⟨"cn.qualifier.congressInRecess"⟩⟩ &&
      (qualifiers part.actionScope).contains ⟨⟨"cn.qualifier.partialExtent"⟩⟩ &&
      (qualifiers part.target).contains ⟨⟨"cn.qualifier.prohibitedConflict"⟩⟩ &&
      (qualifiers part.target).contains ⟨⟨"cn.qualifier.sameBoundLaw"⟩⟩ &&
      (adjustment.conditions.flatMap qualifiers).contains ⟨⟨"cn.qualifier.congressInRecess"⟩⟩ &&
      (qualifiers adjustment.target).contains ⟨⟨"cn.qualifier.economicAndSocialDevelopmentPlan"⟩⟩ &&
      (qualifiers adjustment.target).contains ⟨⟨"cn.qualifier.stateBudget"⟩⟩ &&
      (qualifiers adjustment.target).contains ⟨⟨"cn.qualifier.requiredAdjustment"⟩⟩ &&
      (qualifiers adjustment.target).contains ⟨⟨"cn.qualifier.partialExtent"⟩⟩
  | _, _, _ => false

private def supervisionAgrees (e : Edition) (model : Authority) : Bool :=
  let agencyIds : List OrgId :=
    [⟨"cn-state-council"⟩, ⟨"cn-cmc"⟩] ++
      (if e == .amended2018 then [⟨"cn-nsc"⟩] else []) ++ [⟨"cn-spc"⟩, ⟨"cn-spp"⟩]
  match clausesAt model 6, clausesAt model 7, clausesAt model 8 with
  | [oversight], [councilAnnulment], [localAnnulment] =>
    institutions oversight.target == agencyIds &&
      (qualifiers oversight.target).contains ⟨⟨"cn.qualifier.institutionalWork"⟩⟩ &&
      institutions councilAnnulment.target == [⟨"cn-state-council"⟩] &&
      (qualifiers councilAnnulment.target).contains ⟨⟨"cn.qualifier.conflictingInstrument"⟩⟩ &&
      (qualifiers councilAnnulment.target).contains ⟨⟨"cn.qualifier.stateCouncilOrder"⟩⟩ &&
      (qualifiers localAnnulment.target).contains ⟨⟨"cn.qualifier.localStatePowerOrgan"⟩⟩ &&
      (qualifiers localAnnulment.target).contains ⟨⟨"cn.qualifier.administrativeRegulation"⟩⟩ &&
      (qualifiers localAnnulment.target).contains ⟨⟨"cn.qualifier.localRegulation"⟩⟩ &&
      (qualifiers localAnnulment.target).contains ⟨⟨"cn.qualifier.localResolution"⟩⟩
  | _, _, _ => false

private def personnelAgrees (e : Edition) (model : Authority) : Bool :=
  let latest := e == .amended2018
  match clausesAt model 9, clausesAt model 10, clausesAt model (if latest then 13 else 12) with
  | [cabinet], [military], [direct, approval] =>
    (cabinet.conditions.flatMap officeHolders) == [⟨⟨"cn.office.premier"⟩⟩] &&
      officeHolders cabinet.target == [⟨⟨"cn.office.minister"⟩⟩, ⟨⟨"cn.office.commissionDirector"⟩⟩, ⟨⟨"cn.office.auditorGeneral"⟩⟩, ⟨⟨"cn.office.secretaryGeneral"⟩⟩] &&
      (military.conditions.flatMap officeHolders) == [⟨⟨"cn.office.militaryChair"⟩⟩] &&
      (qualifiers military.target).contains ⟨⟨"cn.qualifier.otherMilitaryMembers"⟩⟩ &&
      (direct.conditions.flatMap officeHolders) == [⟨⟨"cn.office.procuratorGeneral"⟩⟩] &&
      (approval.conditions.flatMap officeHolders).isEmpty &&
      (approval.conditions.flatMap qualifiers).contains ⟨⟨"cn.qualifier.additionalApprovalClause"⟩⟩ &&
      (qualifiers approval.target).contains ⟨⟨"cn.qualifier.provincialProcuratorate"⟩⟩ &&
      (qualifiers direct.target).contains ⟨⟨"cn.qualifier.supremeProcuratorateCommittee"⟩⟩ &&
      !(qualifiers direct.target).contains ⟨⟨"cn.qualifier.provincialProcuratorate"⟩⟩
  | _, _, _ => false

private def emergencyAgrees (e : Edition) (model : Authority) : Bool :=
  let latest := e == .amended2018
  match clausesAt model (if latest then 19 else 18), clausesAt model (if latest then 21 else 20) with
  | [war], [emergency] =>
    let restrictions := war.conditions.flatMap qualifiers
    let territory := qualifiers emergency.target
    restrictions.contains ⟨⟨"cn.qualifier.congressInRecess"⟩⟩ && restrictions.contains ⟨⟨"cn.qualifier.alternativeTriggers"⟩⟩ &&
      restrictions.contains ⟨⟨"cn.qualifier.armedAttack"⟩⟩ && restrictions.contains ⟨⟨"cn.qualifier.requiredTreatyPerformance"⟩⟩ &&
      restrictions.contains ⟨⟨"cn.qualifier.collectivePreventionTreaty"⟩⟩ &&
      territory.contains ⟨⟨"cn.qualifier.entireCountry"⟩⟩ && territory.contains ⟨⟨"cn.qualifier.individualProvincialRegions"⟩⟩ &&
      territory.contains ⟨⟨"cn.qualifier.martialLaw"⟩⟩ ==
        (e != .amended2004 && e != .amended2018) &&
      territory.contains ⟨⟨"cn.qualifier.emergencyStatus"⟩⟩ ==
        (e == .amended2004 || e == .amended2018)
  | _, _ => false

#guard editions.all fun edition =>
  (powers.modelAt edition).any fun model =>
    jurisdictionAgrees edition model.expected &&
      legislationAgrees model.expected && supervisionAgrees edition model.expected &&
      personnelAgrees edition model.expected && emergencyAgrees edition model.expected

private def material (tree : ClauseTree CnLaw.LegalModel.ReviewTypeBinding) : List String :=
  tree.components.map (·.text)

private def numberedNodes (tree : ClauseTree CnLaw.LegalModel.ReviewTypeBinding) :
    List (Nat × String) :=
  tree.subtrees.filterMap fun node =>
    match node.value.cat.note.bind (·.sourceAddress) with
    | some (67, .sentence "1" 1 [n]) => some (n, String.join (material node))
    | _ => none

#guard editions.all fun edition =>
  (powers.retainedSyntax edition).join.any fun tree =>
    let n := if edition == .amended2018 then 22 else 21
    (numberedNodes tree).map Prod.fst == List.range' 1 n

#guard editions.all fun edition =>
  (powers.retainedSyntax edition).join.any fun tree =>
    let oldMartialLaw := edition != .amended2004 && edition != .amended2018
    (tree.subtrees.any fun node => material node ==
      ["全国", "或者", "个别", "省", "、", "自治区", "、", "直辖市", "的"]) == oldMartialLaw

open CnLawNational.N.Constitution.S001 in
#guard (powers.retainedSyntax .amended2018).join.any fun tree =>
  i_148.loc.valid && i_148.loc.sec.articleId == .ordinary 67 &&
    i_148.rules.all (fun rule => rule.kind == .power && rule.who == "全国人民代表大会常务委员会") &&
    (numberedNodes tree).map Prod.snd == i_148.rules.map (·.quote)

-- Keep the original quote while moving the provincial approval into the direct
-- appointment clause. This mutation must lose the typed model in each edition.
#guard editions.all fun edition =>
  (powers.retainedSyntax edition).join.any fun tree =>
    let changed := tree.fold fun label (children : List (ClauseTree CnLaw.LegalModel.ReviewTypeBinding)) =>
      let (before, tail) := children.span fun child =>
        !(String.join (material child)).startsWith "根据最高人民检察院检察长的提请"
      match tail with
      | direct :: comma :: approval :: rest =>
        if material comma == ["，"] && (String.join (material approval)).startsWith "并且批准" then
          RoseTree.node label
            (before ++ [RoseTree.node direct.value (direct.children ++ [comma, approval])] ++ rest)
        else RoseTree.node label children
      | _ => RoseTree.node label children
    material changed == material tree &&
      ClauseTree.grammar changed != ClauseTree.grammar tree &&
      (powers.retainedSource.evaluate edition changed).isNone

CNLAW-END-TESTS -/
