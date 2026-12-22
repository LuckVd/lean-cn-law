import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«085-StateCouncilIdentity»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«086-StateCouncilOrganization»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Syntax.ScopedMembers

/-!
# 国务院列举职权

逐项读取各版职权。项内并列分句及其限定分别保留，不从职权推出个案行使。
-/

namespace CnLaw.Semantics.Constitution.StateCouncilPowers
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution.StateCouncilIdentity (identity)
open CnLaw.Semantics.Constitution.StateCouncilOrganization (departmentResponsibility)
open CnLaw.Semantics.Constitution.RuleOfLaw

formalized_article article89
  retained_from .enacted1982
  source 89
  where
  | S powers source "1"
    | PROPN "国务院" =>
        use_term identity.cabinetTerm =>
          model cabinet : CnLaw.Objects.ObjectRef := (.organization identity.cabinet) =>
            { explanation := "各项职权属于国务院。", value := .term cabinet }
    -- AI 层级原文：动词短语｜行使下列职权：（一）根据宪法和法律，规定行政措施，制定行政法规，发布决定和命令；（二）向全国人民代表大会或者全国人民代表大会常务委员会提出议案；（三）规定各部和各委员会的任务和职责，统一领导各部和各委员会的工作，并且领导不属于各部和各委员会的全国性的行政工作；（四）统一领导全国地方各级国家行政机关的工作，规定中央和省、自治区、直辖市的国家行政机关的职权的具体划分；（五）编制和执行国民经济和社会发展计划和国家预算；（六）领导和管理经济工作和城乡建设；（七）领导和管理教育、科学、文化、卫生、体育和计划生育工作；（八）领导和管理民政、公安、司法行政等工作；（九）管理对外事务，同外国缔结条约和协定；（十）领导和管理国防建设事业；（十一）领导和管理民族事务，保障少数民族的平等权利和民族自治地方的自治权利；（十二）保护华侨的正当的权利和利益，保护归侨和侨眷的合法的权利和利益；（十三）改变或者撤销各部、各委员会发布的不适当的命令、指示和规章；（十四）改变或者撤销地方各级国家行政机关的不适当的决定和命令；（十五）批准省、自治区、直辖市的区域划分，批准自治州、县、自治县、市的建置和区域划分；（十六）依照法律规定决定省、自治区、直辖市的范围内部分地区；（十七）审定行政机构的编制，依照法律规定任免、培训、考核和奖惩行政人员；（十八）全国人民代表大会和全国人民代表大会常务委员会授予的其他职权。
    | VERB
      | VERB "行使" =>
          use_term CnLaw.Semantics.Constitution.StateInstitution.powers.exerciseAuthorityTerm =>
            model exercise : ObjectId := CnLaw.Semantics.Constitution.StateInstitution.powers.exerciseListed =>
              { explanation := "统领各子项的职权。", value := .term exercise }
      -- AI 层级原文：名词短语｜下列职权
      | NOUN
        -- AI 层级原文：DET·修饰｜下列
        | DET .adjunction
          | DET "下列" [],
            { explanation := "下位项依此列举。" }
        | NOUN "职权" =>
            model modality : NKind := .power =>
              { explanation := "限于职权登记。", value := .term modality }
      | PUNCT "："
      -- AI 层级原文：动词短语｜（一）根据宪法和法律，规定行政措施，制定行政法规，发布决定和命令；（二）向全国人民代表大会或者全国人民代表大会常务委员会提出议案；（三）规定各部和各委员会的任务和职责，统一领导各部和各委员会的工作，并且领导不属于各部和各委员会的全国性的行政工作；（四）统一领导全国地方各级国家行政机关的工作，规定中央和省、自治区、直辖市的国家行政机关的职权的具体划分；（五）编制和执行国民经济和社会发展计划和国家预算；（六）领导和管理经济工作和城乡建设；（七）领导和管理教育、科学、文化、卫生、体育和计划生育工作；（八）领导和管理民政、公安、司法行政等工作；（九）管理对外事务，同外国缔结条约和协定；（十）领导和管理国防建设事业；（十一）领导和管理民族事务，保障少数民族的平等权利和民族自治地方的自治权利；（十二）保护华侨的正当的权利和利益，保护归侨和侨眷的合法的权利和利益；（十三）改变或者撤销各部、各委员会发布的不适当的命令、指示和规章；（十四）改变或者撤销地方各级国家行政机关的不适当的决定和命令；（十五）批准省、自治区、直辖市的区域划分，批准自治州、县、自治县、市的建置和区域划分；（十六）依照法律规定决定省、自治区、直辖市的范围内部分地区；（十七）审定行政机构的编制，依照法律规定任免、培训、考核和奖惩行政人员；（十八）全国人民代表大会和全国人民代表大会常务委员会授予的其他职权。
      | VERB collect_selected items : (ClauseOperand (ClauseKey `action) ((ClauseKey `qualifier) ⊕ ObjectId ⊕ OrgType ⊕ ObjectRef) (ClauseKey `delegation))
        -- AI 层级原文：动词短语｜（一）根据宪法和法律，规定行政措施，制定行政法规，发布决定和命令；
        | VERB source 89 "1[1].1"
          | PUNCT "（一）"
          -- AI 层级原文：介词短语·修饰｜根据宪法和法律
          | ADP .adjunction
            | ADP "根据" [],
              { explanation := "引出并列制定依据。" }
            -- AI 层级原文：名词短语｜宪法和法律
            | NOUN
              | NOUN "宪法" =>
                  use_term constitutionalSupremacy.constitutionTerm =>
                    model constitution2 : ObjectId := constitutionalSupremacy.constitution =>
                      { explanation := "引用同一法律概念。", value := .term constitution2 }
              | CCONJ "和" [],
                { explanation := "宪法和法律都是依据。" }
              | NOUN "法律" .conj =>
                  use_term constitutionalSupremacy.nationalLawTerm =>
                    model statute4 : ObjectId := constitutionalSupremacy.nationalLaw =>
                      { explanation := "引用同一法律概念。", value := .term statute4 }
            , { description := "宪法和法律共同约束本项三类行为。", adjunctDistribution := .distributive }
          | PUNCT "，"
          -- AI 层级原文：动词短语｜规定行政措施
          | VERB
            | VERB "规定" =>
                model prescribeBinding5 : (ClauseKey `action) := ⟨⟨"cn.action.prescribe"⟩⟩ =>
                  { explanation := "本分句的行为为规定。", value := .term prescribeBinding5 }
            -- AI 层级原文：名词短语｜行政措施
            | NOUN
              | NOUN "行政措施" =>
                  model administrativeMeasureBinding6 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.administrativeMeasure"⟩⟩ =>
                    { explanation := "此处限定本分句的行政措施。", value := .term administrativeMeasureBinding6 }
          | PUNCT "，"
          -- AI 层级原文：动词短语｜制定行政法规
          | VERB .conj
            | VERB "制定" =>
                model enactBinding7 : (ClauseKey `action) := ⟨⟨"cn.action.enact"⟩⟩ =>
                  { explanation := "本分句的行为为制定。", value := .term enactBinding7 }
            -- AI 层级原文：名词短语｜行政法规
            | NOUN
              | NOUN "行政法规" =>
                  model administrativeRegulationBinding8 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.administrativeRegulation"⟩⟩ =>
                    { explanation := "此处限定本分句的行政法规。", value := .term administrativeRegulationBinding8 }
          | PUNCT "，"
          -- AI 层级原文：动词短语｜发布决定和命令
          | VERB .conj
            | VERB "发布" =>
                model issueBinding9 : (ClauseKey `action) := ⟨⟨"cn.action.issue"⟩⟩ =>
                  { explanation := "本分句的行为为发布。", value := .term issueBinding9 }
            -- AI 层级原文：名词短语｜决定和命令
            | NOUN
              | NOUN "决定" =>
                  model decisionBinding10 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.decision"⟩⟩ =>
                    { explanation := "此处限定本分句的决定。", value := .term decisionBinding10 }
              | CCONJ "和" [],
                { explanation := "两种同级文书。" }
              | NOUN "命令" .conj =>
                  model orderBinding12 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.order"⟩⟩ =>
                    { explanation := "此处限定本分句的命令。", value := .term orderBinding12 }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜（二）向全国人民代表大会或者全国人民代表大会常务委员会提出议案；
        | VERB source 89 "1[1].2"
          | PUNCT "（二）"
          -- AI 层级原文：动词短语｜向全国人民代表大会或者全国人民代表大会常务委员会提出议案
          | VERB
            -- AI 层级原文：介词短语·修饰｜向全国人民代表大会或者全国人民代表大会常务委员会
            | ADP .adjunction
              | ADP "向" [],
                { explanation := "引出可接收议案的两个机关。" }
              -- AI 层级原文：名词短语｜全国人民代表大会或者全国人民代表大会常务委员会
              | NOUN
                | PROPN "全国人民代表大会" =>
                    use_term powerOrgans.npcTerm =>
                      model npc14 : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
                        { explanation := "引用同一法律概念。", value := .term npc14 }
                | CCONJ "或者" [],
                  { explanation := "两机关分别可以为议案相对方。" }
                | PROPN "全国人民代表大会常务委员会" .conj =>
                    use_term standing.npcscTerm =>
                      model npcsc16 : CnLaw.Objects.ObjectRef := standing.committee =>
                        { explanation := "引用同一法律概念。", value := .term npcsc16 }
            | VERB "提出" =>
                model submitBinding17 : (ClauseKey `action) := ⟨⟨"cn.action.submit"⟩⟩ =>
                  { explanation := "本分句的行为为提出。", value := .term submitBinding17 }
            -- AI 层级原文：名词短语｜议案
            | NOUN
              | NOUN "议案" =>
                  model billBinding18 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.bill"⟩⟩ =>
                    { explanation := "此处限定本分句的议案。", value := .term billBinding18 }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜（三）规定各部和各委员会的任务和职责，统一领导各部和各委员会的工作，并且领导不属于各部和各委员会的全国性的行政工作；
        | VERB source 89 "1[1].3"
          | PUNCT "（三）"
          -- AI 层级原文：动词短语｜规定各部和各委员会的任务和职责
          | VERB
            | VERB "规定" =>
                model prescribeBinding19 : (ClauseKey `action) := ⟨⟨"cn.action.prescribe"⟩⟩ =>
                  { explanation := "本分句的行为为规定。", value := .term prescribeBinding19 }
            -- AI 层级原文：名词短语｜各部和各委员会的任务和职责
            | NOUN
              -- AI 层级原文：名词短语·修饰｜各部和各委员会的
              | NOUN .adjunction
                -- AI 层级原文：名词短语｜各部和各委员会
                | NOUN
                  | NOUN "各部" =>
                      use_term departmentResponsibility.ministryTerm =>
                        model ministry20 : OrgType := departmentResponsibility.ministry =>
                          { explanation := "引用同一法律概念。", value := .term ministry20 }
                  | CCONJ "和" [],
                    { explanation := "两类部委共同受本分句限定。" }
                  | NOUN "各委员会" .conj =>
                      use_term departmentResponsibility.commissionTerm =>
                        model commission22 : OrgType := departmentResponsibility.commission =>
                          { explanation := "引用同一法律概念。", value := .term commission22 }
                | PART "的" [],
                  { explanation := "scope" }
              | NOUN "任务" =>
                  model taskBinding24 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.task"⟩⟩ =>
                    { explanation := "此处限定本分句的任务。", value := .term taskBinding24 }
              | CCONJ "和" [],
                { explanation := "任务和职责都由前置部委限定。" }
              | NOUN "职责" .conj =>
                  model dutyBinding26 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.duty"⟩⟩ =>
                    { explanation := "此处限定本分句的职责。", value := .term dutyBinding26 }
          | PUNCT "，"
          -- AI 层级原文：动词短语｜统一领导各部和各委员会的工作
          | VERB .conj
            -- AI 层级原文：动词短语｜统一领导
            | VERB
              | ADV "统一" =>
                  model unifiedBinding27 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.unified"⟩⟩ =>
                    { explanation := "此处限定本分句的统一。", value := .term unifiedBinding27 }
              | VERB "领导" =>
                  model leadBinding28 : (ClauseKey `action) := ⟨⟨"cn.action.lead"⟩⟩ =>
                    { explanation := "本分句的行为为领导。", value := .term leadBinding28 }
            -- AI 层级原文：名词短语｜各部和各委员会的工作
            | NOUN
              -- AI 层级原文：名词短语·修饰｜各部和各委员会的
              | NOUN .adjunction
                -- AI 层级原文：名词短语｜各部和各委员会
                | NOUN
                  | NOUN "各部" =>
                      use_term departmentResponsibility.ministryTerm =>
                        model ministry29 : OrgType := departmentResponsibility.ministry =>
                          { explanation := "引用同一法律概念。", value := .term ministry29 }
                  | CCONJ "和" [],
                    { explanation := "两类部委共同受本分句限定。" }
                  | NOUN "各委员会" .conj =>
                      use_term departmentResponsibility.commissionTerm =>
                        model commission31 : OrgType := departmentResponsibility.commission =>
                          { explanation := "引用同一法律概念。", value := .term commission31 }
                | PART "的" [],
                  { explanation := "scope" }
              | NOUN "工作" =>
                  model workBinding33 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.work"⟩⟩ =>
                    { explanation := "此处限定本分句的工作。", value := .term workBinding33 }
          | PUNCT "，"
          | CCONJ "并且" [],
            { explanation := "后句另指部委范围以外的全国性行政工作。" }
          -- AI 层级原文：动词短语｜领导不属于各部和各委员会的全国性的行政工作
          | VERB .conj
            | VERB "领导" =>
                model leadBinding35 : (ClauseKey `action) := ⟨⟨"cn.action.lead"⟩⟩ =>
                  { explanation := "本分句的行为为领导。", value := .term leadBinding35 }
            -- AI 层级原文：名词短语｜不属于各部和各委员会的全国性的行政工作
            | NOUN
              -- AI 层级原文：动词短语·修饰｜不属于各部和各委员会的
              | VERB .adjunction
                | VERB "不属于" =>
                    model notWithinBinding36 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.notWithin"⟩⟩ =>
                      { explanation := "此处限定本分句的不属于。", value := .term notWithinBinding36 }
                -- AI 层级原文：名词短语｜各部和各委员会
                | NOUN
                  | NOUN "各部" =>
                      use_term departmentResponsibility.ministryTerm =>
                        model ministry37 : OrgType := departmentResponsibility.ministry =>
                          { explanation := "引用同一法律概念。", value := .term ministry37 }
                  | CCONJ "和" [],
                    { explanation := "两类部委共同受本分句限定。" }
                  | NOUN "各委员会" .conj =>
                      use_term departmentResponsibility.commissionTerm =>
                        model commission39 : OrgType := departmentResponsibility.commission =>
                          { explanation := "引用同一法律概念。", value := .term commission39 }
                | PART "的" [],
                  { explanation := "排除已属于各部委的工作。" }
              -- AI 层级原文：形容词短语·修饰｜全国性的
              | ADJ .adjunction
                | ADJ "全国性" =>
                    model nationalScopeBinding41 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.nationalScope"⟩⟩ =>
                      { explanation := "此处限定本分句的全国性。", value := .term nationalScopeBinding41 }
                | PART "的" [],
                  { explanation := "限于全国性的工作。" }
              | NOUN "行政工作" =>
                  model administrativeWorkBinding43 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.administrativeWork"⟩⟩ =>
                    { explanation := "此处限定本分句的行政工作。", value := .term administrativeWorkBinding43 }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜（四）统一领导全国地方各级国家行政机关的工作，规定中央和省、自治区、直辖市的国家行政机关的职权的具体划分；
        | VERB source 89 "1[1].4"
          | PUNCT "（四）"
          -- AI 层级原文：动词短语｜统一领导全国地方各级国家行政机关的工作
          | VERB
            -- AI 层级原文：动词短语｜统一领导
            | VERB
              | ADV "统一" =>
                  model unifiedBinding44 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.unified"⟩⟩ =>
                    { explanation := "此处限定本分句的统一。", value := .term unifiedBinding44 }
              | VERB "领导" =>
                  model leadBinding45 : (ClauseKey `action) := ⟨⟨"cn.action.lead"⟩⟩ =>
                    { explanation := "本分句的行为为领导。", value := .term leadBinding45 }
            -- AI 层级原文：名词短语｜全国地方各级国家行政机关的工作
            | NOUN
              -- AI 层级原文：名词短语·修饰｜全国地方各级国家行政机关的
              | NOUN .adjunction
                -- AI 层级原文：名词短语｜全国地方各级国家行政机关
                | NOUN
                  | DET "全国地方各级" =>
                      model allLocalLevelsBinding46 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.allLocalLevels"⟩⟩ =>
                        { explanation := "此处限定本分句的全国地方各级。", value := .term allLocalLevelsBinding46 }
                  | NOUN "国家行政机关" =>
                      model localAdministrativeOrganBinding47 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.localAdministrativeOrgan"⟩⟩ =>
                        { explanation := "此处限定本分句的国家行政机关。", value := .term localAdministrativeOrganBinding47 }
                | PART "的" [],
                  { explanation := "scope" }
              | NOUN "工作" =>
                  model workBinding49 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.work"⟩⟩ =>
                    { explanation := "此处限定本分句的工作。", value := .term workBinding49 }
          | PUNCT "，"
          -- AI 层级原文：动词短语｜规定中央和省、自治区、直辖市的国家行政机关的职权的具体划分
          | VERB .conj
            | VERB "规定" =>
                model prescribeBinding50 : (ClauseKey `action) := ⟨⟨"cn.action.prescribe"⟩⟩ =>
                  { explanation := "本分句的行为为规定。", value := .term prescribeBinding50 }
            -- AI 层级原文：名词短语｜中央和省、自治区、直辖市的国家行政机关的职权的具体划分
            | NOUN
              -- AI 层级原文：名词短语·修饰｜中央和省、自治区、直辖市的国家行政机关的职权的
              | NOUN .adjunction
                -- AI 层级原文：名词短语｜中央和省、自治区、直辖市的国家行政机关的职权
                | NOUN
                  -- AI 层级原文：名词短语·修饰｜中央和省、自治区、直辖市的国家行政机关的
                  | NOUN .adjunction
                    -- AI 层级原文：名词短语·修饰｜中央和省、自治区、直辖市的
                    | NOUN .adjunction
                      -- AI 层级原文：名词短语｜中央和省、自治区、直辖市
                      | NOUN
                        | NOUN "中央" =>
                            model centralBinding51 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.central"⟩⟩ =>
                              { explanation := "此处限定本分句的中央。", value := .term centralBinding51 }
                        | CCONJ "和" [],
                          { explanation := "中央与后列地方层级构成划分两侧。" }
                        -- AI 层级原文：名词短语｜省、自治区、直辖市
                        | NOUN .conj
                          | NOUN "省" =>
                              model provinceBinding53 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.province"⟩⟩ =>
                                { explanation := "此处限定本分句的省。", value := .term provinceBinding53 }
                          | PUNCT "、"
                          | NOUN "自治区" =>
                              model autonomousRegionBinding54 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.autonomousRegion"⟩⟩ =>
                                { explanation := "此处限定本分句的自治区。", value := .term autonomousRegionBinding54 }
                          | PUNCT "、"
                          | NOUN "直辖市" =>
                              model municipalityBinding55 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.municipality"⟩⟩ =>
                                { explanation := "此处限定本分句的直辖市。", value := .term municipalityBinding55 }
                      | PART "的" [],
                        { explanation := "scope" }
                    | NOUN "国家行政机关" =>
                        model stateAdministrativeOrganBinding57 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.stateAdministrativeOrgan"⟩⟩ =>
                          { explanation := "此处限定本分句的国家行政机关。", value := .term stateAdministrativeOrganBinding57 }
                    | PART "的" [],
                      { explanation := "职权归属这些国家行政机关。" }
                  | NOUN "职权" =>
                      model competenceBinding59 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.competence"⟩⟩ =>
                        { explanation := "此处限定本分句的职权。", value := .term competenceBinding59 }
                | PART "的" [],
                  { explanation := "scope" }
              | ADJ "具体" =>
                  model specificBinding61 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.specific"⟩⟩ =>
                    { explanation := "此处限定本分句的具体。", value := .term specificBinding61 }
              | NOUN "划分" =>
                  model allocationBinding62 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.allocation"⟩⟩ =>
                    { explanation := "此处限定本分句的划分。", value := .term allocationBinding62 }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜（五）编制和执行国民经济和社会发展计划和国家预算；
        | VERB source 89 "1[1].5"
          | PUNCT "（五）"
          -- AI 层级原文：动词短语｜编制和执行国民经济和社会发展计划和国家预算
          | VERB
            -- AI 层级原文：动词短语｜编制和执行
            | VERB
              | VERB "编制" =>
                  model prepareBinding63 : (ClauseKey `action) := ⟨⟨"cn.action.prepare"⟩⟩ =>
                    { explanation := "本分句的行为为编制。", value := .term prepareBinding63 }
              | CCONJ "和" [],
                { explanation := "两种行动共用后置对象。" }
              | VERB "执行" .conj =>
                  model implementBinding65 : (ClauseKey `action) := ⟨⟨"cn.action.implement"⟩⟩ =>
                    { explanation := "本分句的行为为执行。", value := .term implementBinding65 }
            -- AI 层级原文：名词短语｜国民经济和社会发展计划和国家预算
            | NOUN
              -- AI 层级原文：名词短语｜国民经济和社会发展计划
              | NOUN
                -- AI 层级原文：名词短语·修饰｜国民经济和社会
                | NOUN .adjunction
                  | NOUN "国民经济" =>
                      model nationalEconomyBinding66 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.nationalEconomy"⟩⟩ =>
                        { explanation := "此处限定本分句的国民经济。", value := .term nationalEconomyBinding66 }
                  | CCONJ "和" [],
                    { explanation := "共同修饰发展计划。" }
                  | NOUN "社会" .conj =>
                      model societyBinding68 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.society"⟩⟩ =>
                        { explanation := "此处限定本分句的社会。", value := .term societyBinding68 }
                | NOUN "发展计划" =>
                    model developmentPlanBinding69 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.developmentPlan"⟩⟩ =>
                      { explanation := "此处限定本分句的发展计划。", value := .term developmentPlanBinding69 }
              | CCONJ "和" [],
                { explanation := "计划与国家预算同为编制和执行的对象。" }
              | NOUN "国家预算" .conj =>
                  model stateBudgetBinding71 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.stateBudget"⟩⟩ =>
                    { explanation := "此处限定本分句的国家预算。", value := .term stateBudgetBinding71 }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜（六）领导和管理经济工作和城乡建设；
        | VERB source 89 "1[1].6"
          | PUNCT "（六）"
          -- AI 层级原文：动词短语｜领导和管理经济工作和城乡建设
          | VERB
            -- AI 层级原文：动词短语｜领导和管理
            | VERB
              | VERB "领导" =>
                  model leadBinding72 : (ClauseKey `action) := ⟨⟨"cn.action.lead"⟩⟩ =>
                    { explanation := "本分句的行为为领导。", value := .term leadBinding72 }
              | CCONJ "和" [],
                { explanation := "两种行动共用后置对象。" }
              | VERB "管理" .conj =>
                  model manageBinding74 : (ClauseKey `action) := ⟨⟨"cn.action.manage"⟩⟩ =>
                    { explanation := "本分句的行为为管理。", value := .term manageBinding74 }
            -- AI 层级原文：名词短语｜经济工作和城乡建设
            | NOUN
              | NOUN "经济工作" =>
                  model economicWorkBinding75 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.economicWork"⟩⟩ =>
                    { explanation := "此处限定本分句的经济工作。", value := .term economicWorkBinding75 }
              | CCONJ "和" [],
                { explanation := "连接经济工作和建设领域。" }
              -- AI 层级原文：名词短语｜城乡建设
              | NOUN .conj
                | NOUN "城乡建设" =>
                    model urbanRuralDevelopmentBinding77 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.urbanRuralDevelopment"⟩⟩ =>
                      { explanation := "此处限定本分句的城乡建设。", value := .term urbanRuralDevelopmentBinding77 }
                | PUNCT "、" retained_from .amended2018
                | NOUN "生态文明建设" retained_from .amended2018 =>
                    model ecologicalCivilizationBinding78 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.ecologicalCivilization"⟩⟩ =>
                      { explanation := "此处限定本分句的生态文明建设。", value := .term ecologicalCivilizationBinding78 }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜（七）领导和管理教育、科学、文化、卫生、体育和计划生育工作；
        | VERB source 89 "1[1].7"
          | PUNCT "（七）"
          -- AI 层级原文：动词短语｜领导和管理教育、科学、文化、卫生、体育和计划生育工作
          | VERB
            -- AI 层级原文：动词短语｜领导和管理
            | VERB
              | VERB "领导" =>
                  model leadBinding79 : (ClauseKey `action) := ⟨⟨"cn.action.lead"⟩⟩ =>
                    { explanation := "本分句的行为为领导。", value := .term leadBinding79 }
              | CCONJ "和" [],
                { explanation := "两种行动共用后置对象。" }
              | VERB "管理" .conj =>
                  model manageBinding81 : (ClauseKey `action) := ⟨⟨"cn.action.manage"⟩⟩ =>
                    { explanation := "本分句的行为为管理。", value := .term manageBinding81 }
            -- AI 层级原文：名词短语｜教育、科学、文化、卫生、体育和计划生育工作
            | NOUN
              -- AI 层级原文：名词短语·修饰｜教育、科学、文化、卫生、体育和计划生育
              | NOUN .adjunction
                | NOUN "教育" =>
                    model educationBinding82 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.education"⟩⟩ =>
                      { explanation := "此处限定本分句的教育。", value := .term educationBinding82 }
                | PUNCT "、"
                | NOUN "科学" .conj =>
                    model scienceBinding83 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.science"⟩⟩ =>
                      { explanation := "此处限定本分句的科学。", value := .term scienceBinding83 }
                | PUNCT "、"
                | NOUN "文化" .conj =>
                    model cultureBinding84 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.culture"⟩⟩ =>
                      { explanation := "此处限定本分句的文化。", value := .term cultureBinding84 }
                | PUNCT "、"
                | NOUN "卫生" .conj =>
                    model healthBinding85 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.health"⟩⟩ =>
                      { explanation := "此处限定本分句的卫生。", value := .term healthBinding85 }
                | PUNCT "、"
                | NOUN "体育" .conj =>
                    model sportsBinding86 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.sports"⟩⟩ =>
                      { explanation := "此处限定本分句的体育。", value := .term sportsBinding86 }
                | CCONJ "和" [],
                  { explanation := "六个领域共同限定工作。" }
                | NOUN "计划生育" .conj =>
                    model familyPlanningBinding88 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.familyPlanning"⟩⟩ =>
                      { explanation := "此处限定本分句的计划生育。", value := .term familyPlanningBinding88 }
              | NOUN "工作" =>
                  model workBinding89 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.work"⟩⟩ =>
                    { explanation := "此处限定本分句的工作。", value := .term workBinding89 }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜（八）领导和管理民政、公安、司法行政等工作；
        | VERB source 89 "1[1].8"
          | PUNCT "（八）"
          -- AI 层级原文：动词短语｜领导和管理民政、公安、司法行政等工作
          | VERB
            -- AI 层级原文：动词短语｜领导和管理
            | VERB
              | VERB "领导" =>
                  model leadBinding90 : (ClauseKey `action) := ⟨⟨"cn.action.lead"⟩⟩ =>
                    { explanation := "本分句的行为为领导。", value := .term leadBinding90 }
              | CCONJ "和" [],
                { explanation := "两种行动共用后置对象。" }
              | VERB "管理" .conj =>
                  model manageBinding92 : (ClauseKey `action) := ⟨⟨"cn.action.manage"⟩⟩ =>
                    { explanation := "本分句的行为为管理。", value := .term manageBinding92 }
            -- AI 层级原文：名词短语｜民政、公安、司法行政等工作
            | NOUN
              | NOUN "民政" =>
                  model civilAffairsBinding93 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.civilAffairs"⟩⟩ =>
                    { explanation := "此处限定本分句的民政。", value := .term civilAffairsBinding93 }
              | PUNCT "、"
              | NOUN "公安" .conj =>
                  model publicSecurityBinding94 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.publicSecurity"⟩⟩ =>
                    { explanation := "此处限定本分句的公安。", value := .term publicSecurityBinding94 }
              | PUNCT "、"
              | NOUN "司法行政" .conj =>
                  model judicialAdministrationBinding95 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.judicialAdministration"⟩⟩ =>
                    { explanation := "此处限定本分句的司法行政。", value := .term judicialAdministrationBinding95 }
              | CCONJ "和" [] through .amended2004,
                { explanation := "连接旧版工作范围的并列末项「监察」。" }
              | NOUN "监察" .conj through .amended2004 =>
                  model historicalAdministrativeSupervisionBinding97 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.historicalAdministrativeSupervision"⟩⟩ =>
                    { explanation := "此处限定本分句的监察。", value := .term historicalAdministrativeSupervisionBinding97 }
              | PART "等" =>
                  model nonExhaustiveBinding98 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.nonExhaustive"⟩⟩ =>
                    { explanation := "此处限定本分句的等。", value := .term nonExhaustiveBinding98 }
              | NOUN "工作" =>
                  model workBinding99 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.work"⟩⟩ =>
                    { explanation := "此处限定本分句的工作。", value := .term workBinding99 }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜（九）管理对外事务，同外国缔结条约和协定；
        | VERB source 89 "1[1].9"
          | PUNCT "（九）"
          -- AI 层级原文：动词短语｜管理对外事务
          | VERB
            | VERB "管理" =>
                model manageBinding100 : (ClauseKey `action) := ⟨⟨"cn.action.manage"⟩⟩ =>
                  { explanation := "本分句的行为为管理。", value := .term manageBinding100 }
            -- AI 层级原文：名词短语｜对外事务
            | NOUN
              | NOUN "对外事务" =>
                  model foreignAffairsBinding101 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.foreignAffairs"⟩⟩ =>
                    { explanation := "此处限定本分句的对外事务。", value := .term foreignAffairsBinding101 }
          | PUNCT "，"
          -- AI 层级原文：动词短语｜同外国缔结条约和协定
          | VERB .conj
            -- AI 层级原文：介词短语·修饰｜同外国
            | ADP .adjunction
              | ADP "同" [],
                { explanation := "条约和协定的相对方。" }
              | NOUN "外国" =>
                  model foreignStateBinding103 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.foreignState"⟩⟩ =>
                    { explanation := "此处限定本分句的外国。", value := .term foreignStateBinding103 }
            | VERB "缔结" =>
                model concludeBinding104 : (ClauseKey `action) := ⟨⟨"cn.action.conclude"⟩⟩ =>
                  { explanation := "本分句的行为为缔结。", value := .term concludeBinding104 }
            -- AI 层级原文：名词短语｜条约和协定
            | NOUN
              | NOUN "条约" =>
                  model treatyBinding105 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.treaty"⟩⟩ =>
                    { explanation := "此处限定本分句的条约。", value := .term treatyBinding105 }
              | CCONJ "和" [],
                { explanation := "两种可缔结的文书。" }
              | NOUN "协定" .conj =>
                  model agreementBinding107 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.agreement"⟩⟩ =>
                    { explanation := "此处限定本分句的协定。", value := .term agreementBinding107 }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜（十）领导和管理国防建设事业；
        | VERB source 89 "1[1].10"
          | PUNCT "（十）"
          -- AI 层级原文：动词短语｜领导和管理国防建设事业
          | VERB
            -- AI 层级原文：动词短语｜领导和管理
            | VERB
              | VERB "领导" =>
                  model leadBinding108 : (ClauseKey `action) := ⟨⟨"cn.action.lead"⟩⟩ =>
                    { explanation := "本分句的行为为领导。", value := .term leadBinding108 }
              | CCONJ "和" [],
                { explanation := "两种行动共用后置对象。" }
              | VERB "管理" .conj =>
                  model manageBinding110 : (ClauseKey `action) := ⟨⟨"cn.action.manage"⟩⟩ =>
                    { explanation := "本分句的行为为管理。", value := .term manageBinding110 }
            -- AI 层级原文：名词短语｜国防建设事业
            | NOUN
              | NOUN "国防建设事业" =>
                  model defenseDevelopmentBinding111 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.defenseDevelopment"⟩⟩ =>
                    { explanation := "此处限定本分句的国防建设事业。", value := .term defenseDevelopmentBinding111 }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜（十一）领导和管理民族事务，保障少数民族的平等权利和民族自治地方的自治权利；
        | VERB source 89 "1[1].11"
          | PUNCT "（十一）"
          -- AI 层级原文：动词短语｜领导和管理民族事务
          | VERB
            -- AI 层级原文：动词短语｜领导和管理
            | VERB
              | VERB "领导" =>
                  model leadBinding112 : (ClauseKey `action) := ⟨⟨"cn.action.lead"⟩⟩ =>
                    { explanation := "本分句的行为为领导。", value := .term leadBinding112 }
              | CCONJ "和" [],
                { explanation := "两种行动共用后置对象。" }
              | VERB "管理" .conj =>
                  model manageBinding114 : (ClauseKey `action) := ⟨⟨"cn.action.manage"⟩⟩ =>
                    { explanation := "本分句的行为为管理。", value := .term manageBinding114 }
            -- AI 层级原文：名词短语｜民族事务
            | NOUN
              | NOUN "民族事务" =>
                  model ethnicAffairsBinding115 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.ethnicAffairs"⟩⟩ =>
                    { explanation := "此处限定本分句的民族事务。", value := .term ethnicAffairsBinding115 }
          | PUNCT "，"
          -- AI 层级原文：动词短语｜保障少数民族的平等权利和民族自治地方的自治权利
          | VERB .conj
            | VERB "保障" =>
                model safeguardBinding116 : (ClauseKey `action) := ⟨⟨"cn.action.safeguard"⟩⟩ =>
                  { explanation := "本分句的行为为保障。", value := .term safeguardBinding116 }
            -- AI 层级原文：名词短语｜少数民族的平等权利和民族自治地方的自治权利
            | NOUN
              -- AI 层级原文：名词短语｜少数民族的平等权利
              | NOUN
                -- AI 层级原文：名词短语·修饰｜少数民族的
                | NOUN .adjunction
                  | NOUN "少数民族" =>
                      model ethnicMinoritiesBinding117 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.ethnicMinorities"⟩⟩ =>
                        { explanation := "此处限定本分句的少数民族。", value := .term ethnicMinoritiesBinding117 }
                  | PART "的" [],
                    { explanation := "scope" }
                | NOUN "平等权利" =>
                    model equalRightsBinding119 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.equalRights"⟩⟩ =>
                      { explanation := "此处限定本分句的平等权利。", value := .term equalRightsBinding119 }
              | CCONJ "和" [],
                { explanation := "连接具有不同权利主体的两类权利。" }
              -- AI 层级原文：名词短语｜民族自治地方的自治权利
              | NOUN .conj
                -- AI 层级原文：名词短语·修饰｜民族自治地方的
                | NOUN .adjunction
                  | NOUN "民族自治地方" =>
                      model ethnicAutonomousAreasBinding121 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.ethnicAutonomousAreas"⟩⟩ =>
                        { explanation := "此处限定本分句的民族自治地方。", value := .term ethnicAutonomousAreasBinding121 }
                  | PART "的" [],
                    { explanation := "scope" }
                | NOUN "自治权利" =>
                    model autonomyRightsBinding123 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.autonomyRights"⟩⟩ =>
                      { explanation := "此处限定本分句的自治权利。", value := .term autonomyRightsBinding123 }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜（十二）保护华侨的正当的权利和利益，保护归侨和侨眷的合法的权利和利益；
        | VERB source 89 "1[1].12"
          | PUNCT "（十二）"
          -- AI 层级原文：动词短语｜保护华侨的正当的权利和利益
          | VERB
            | VERB "保护" =>
                model protectBinding124 : (ClauseKey `action) := ⟨⟨"cn.action.protect"⟩⟩ =>
                  { explanation := "本分句的行为为保护。", value := .term protectBinding124 }
            -- AI 层级原文：名词短语｜华侨的正当的权利和利益
            | NOUN
              -- AI 层级原文：名词短语·修饰｜华侨的
              | NOUN .adjunction
                | NOUN "华侨" =>
                    model overseasChineseBinding125 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.overseasChinese"⟩⟩ =>
                      { explanation := "此处限定本分句的华侨。", value := .term overseasChineseBinding125 }
                | PART "的" [],
                  { explanation := "scope" }
              -- AI 层级原文：形容词短语·修饰｜正当的
              | ADJ .adjunction
                | ADJ "正当" =>
                    model properBinding127 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.proper"⟩⟩ =>
                      { explanation := "此处限定本分句的正当。", value := .term properBinding127 }
                | PART "的" [],
                  { explanation := "共同限定华侨的权利和利益。" }
              | NOUN "权利" =>
                  model rightBinding129 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.right"⟩⟩ =>
                    { explanation := "此处限定本分句的权利。", value := .term rightBinding129 }
              | CCONJ "和" [],
                { explanation := "保护同时及于权利和利益。" }
              | NOUN "利益" .conj =>
                  model interestBinding131 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.interest"⟩⟩ =>
                    { explanation := "此处限定本分句的利益。", value := .term interestBinding131 }
          | PUNCT "，"
          -- AI 层级原文：动词短语｜保护归侨和侨眷的合法的权利和利益
          | VERB .conj
            | VERB "保护" =>
                model protectBinding132 : (ClauseKey `action) := ⟨⟨"cn.action.protect"⟩⟩ =>
                  { explanation := "本分句的行为为保护。", value := .term protectBinding132 }
            -- AI 层级原文：名词短语｜归侨和侨眷的合法的权利和利益
            | NOUN
              -- AI 层级原文：名词短语·修饰｜归侨和侨眷的
              | NOUN .adjunction
                -- AI 层级原文：名词短语｜归侨和侨眷
                | NOUN
                  | NOUN "归侨" =>
                      model returnedOverseasChineseBinding133 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.returnedOverseasChinese"⟩⟩ =>
                        { explanation := "此处限定本分句的归侨。", value := .term returnedOverseasChineseBinding133 }
                  | CCONJ "和" [],
                    { explanation := "归侨和侨眷的权利利益同受保护。" }
                  | NOUN "侨眷" .conj =>
                      model relativesOfOverseasChineseBinding135 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.relativesOfOverseasChinese"⟩⟩ =>
                        { explanation := "此处限定本分句的侨眷。", value := .term relativesOfOverseasChineseBinding135 }
                | PART "的" [],
                  { explanation := "scope" }
              -- AI 层级原文：形容词短语·修饰｜合法的
              | ADJ .adjunction
                | ADJ "合法" =>
                    model lawfulBinding137 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.lawful"⟩⟩ =>
                      { explanation := "此处限定本分句的合法。", value := .term lawfulBinding137 }
                | PART "的" [],
                  { explanation := "合法限定后面的权利和利益。" }
              | NOUN "权利" =>
                  model rightBinding139 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.right"⟩⟩ =>
                    { explanation := "此处限定本分句的权利。", value := .term rightBinding139 }
              | CCONJ "和" [],
                { explanation := "连接两个保护对象。" }
              | NOUN "利益" .conj =>
                  model interestBinding141 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.interest"⟩⟩ =>
                    { explanation := "此处限定本分句的利益。", value := .term interestBinding141 }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜（十三）改变或者撤销各部、各委员会发布的不适当的命令、指示和规章；
        | VERB source 89 "1[1].13"
          | PUNCT "（十三）"
          -- AI 层级原文：动词短语｜改变或者撤销各部、各委员会发布的不适当的命令、指示和规章
          | VERB
            -- AI 层级原文：动词短语｜改变或者撤销
            | VERB
              | VERB "改变" =>
                  model alterBinding142 : (ClauseKey `action) := ⟨⟨"cn.action.alter"⟩⟩ =>
                    { explanation := "本分句的行为为改变。", value := .term alterBinding142 }
              | CCONJ "或者" [],
                { explanation := "改变与撤销是不同处置方式。" }
              | VERB "撤销" .conj =>
                  model revokeBinding144 : (ClauseKey `action) := ⟨⟨"cn.action.revoke"⟩⟩ =>
                    { explanation := "本分句的行为为撤销。", value := .term revokeBinding144 }
            -- AI 层级原文：名词短语｜各部、各委员会发布的不适当的命令、指示和规章
            | NOUN
              -- AI 层级原文：动词短语·修饰｜各部、各委员会发布的
              | VERB .adjunction
                -- AI 层级原文：名词短语｜各部、各委员会
                | NOUN
                  | NOUN "各部" =>
                      use_term departmentResponsibility.ministryTerm =>
                        model ministry145 : OrgType := departmentResponsibility.ministry =>
                          { explanation := "引用同一法律概念。", value := .term ministry145 }
                  | PUNCT "、"
                  | NOUN "各委员会" =>
                      use_term departmentResponsibility.commissionTerm =>
                        model commission146 : OrgType := departmentResponsibility.commission =>
                          { explanation := "引用同一法律概念。", value := .term commission146 }
                | VERB "发布" =>
                    model publicationBinding147 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.publication"⟩⟩ =>
                      { explanation := "此处限定本分句的发布。", value := .term publicationBinding147 }
                | PART "的" [],
                  { explanation := "文书须由该组部委发布。" }
                , { description := "发布机关限定并列的每一种文书。", adjunctDistribution := .distributive }
              -- AI 层级原文：形容词短语·修饰｜不适当的
              | ADJ .adjunction
                | ADJ "不适当" =>
                    model inappropriateBinding149 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.inappropriate"⟩⟩ =>
                      { explanation := "此处限定本分句的不适当。", value := .term inappropriateBinding149 }
                | PART "的" [],
                  { explanation := "不适当限定文书。" }
                , { description := "各文种分别受不适当限定。", adjunctDistribution := .distributive }
              | NOUN "命令" =>
                  model orderBinding151 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.order"⟩⟩ =>
                    { explanation := "此处限定本分句的命令。", value := .term orderBinding151 }
              | PUNCT "、"
              | NOUN "指示" .conj =>
                  model instructionBinding152 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.instruction"⟩⟩ =>
                    { explanation := "此处限定本分句的指示。", value := .term instructionBinding152 }
              | CCONJ "和" [],
                { explanation := "列举同源三类文书。" }
              | NOUN "规章" .conj =>
                  model ruleBinding154 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.rule"⟩⟩ =>
                    { explanation := "此处限定本分句的规章。", value := .term ruleBinding154 }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜（十四）改变或者撤销地方各级国家行政机关的不适当的决定和命令；
        | VERB source 89 "1[1].14"
          | PUNCT "（十四）"
          -- AI 层级原文：动词短语｜改变或者撤销地方各级国家行政机关的不适当的决定和命令
          | VERB
            -- AI 层级原文：动词短语｜改变或者撤销
            | VERB
              | VERB "改变" =>
                  model alterBinding155 : (ClauseKey `action) := ⟨⟨"cn.action.alter"⟩⟩ =>
                    { explanation := "本分句的行为为改变。", value := .term alterBinding155 }
              | CCONJ "或者" [],
                { explanation := "改变与撤销是不同处置方式。" }
              | VERB "撤销" .conj =>
                  model revokeBinding157 : (ClauseKey `action) := ⟨⟨"cn.action.revoke"⟩⟩ =>
                    { explanation := "本分句的行为为撤销。", value := .term revokeBinding157 }
            -- AI 层级原文：名词短语｜地方各级国家行政机关的不适当的决定和命令
            | NOUN
              -- AI 层级原文：名词短语·修饰｜地方各级国家行政机关的
              | NOUN .adjunction
                -- AI 层级原文：名词短语｜地方各级国家行政机关
                | NOUN
                  | DET "地方各级" =>
                      model localLevelsBinding158 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.localLevels"⟩⟩ =>
                        { explanation := "此处限定本分句的地方各级。", value := .term localLevelsBinding158 }
                  | NOUN "国家行政机关" =>
                      model localAdministrativeOrganBinding159 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.localAdministrativeOrgan"⟩⟩ =>
                        { explanation := "此处限定本分句的国家行政机关。", value := .term localAdministrativeOrganBinding159 }
                | PART "的" [],
                  { explanation := "scope" }
                , { description := "地方各级国家行政机关限定决定和命令。", adjunctDistribution := .distributive }
              -- AI 层级原文：形容词短语·修饰｜不适当的
              | ADJ .adjunction
                | ADJ "不适当" =>
                    model inappropriateBinding161 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.inappropriate"⟩⟩ =>
                      { explanation := "此处限定本分句的不适当。", value := .term inappropriateBinding161 }
                | PART "的" [],
                  { explanation := "不适当限定文书。" }
                , { description := "各文种分别受不适当限定。", adjunctDistribution := .distributive }
              | NOUN "决定" =>
                  model decisionBinding163 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.decision"⟩⟩ =>
                    { explanation := "此处限定本分句的决定。", value := .term decisionBinding163 }
              | CCONJ "和" [],
                { explanation := "地方行政机关分支只列决定和命令。" }
              | NOUN "命令" .conj =>
                  model orderBinding165 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.order"⟩⟩ =>
                    { explanation := "此处限定本分句的命令。", value := .term orderBinding165 }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜（十五）批准省、自治区、直辖市的区域划分，批准自治州、县、自治县、市的建置和区域划分；
        | VERB source 89 "1[1].15"
          | PUNCT "（十五）"
          -- AI 层级原文：动词短语｜批准省、自治区、直辖市的区域划分
          | VERB
            | VERB "批准" =>
                model approveBinding166 : (ClauseKey `action) := ⟨⟨"cn.action.approve"⟩⟩ =>
                  { explanation := "本分句的行为为批准。", value := .term approveBinding166 }
            -- AI 层级原文：名词短语｜省、自治区、直辖市的区域划分
            | NOUN
              -- AI 层级原文：名词短语·修饰｜省、自治区、直辖市的
              | NOUN .adjunction
                -- AI 层级原文：名词短语｜省、自治区、直辖市
                | NOUN
                  | NOUN "省" =>
                      model provinceBinding167 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.province"⟩⟩ =>
                        { explanation := "此处限定本分句的省。", value := .term provinceBinding167 }
                  | PUNCT "、"
                  | NOUN "自治区" =>
                      model autonomousRegionBinding168 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.autonomousRegion"⟩⟩ =>
                        { explanation := "此处限定本分句的自治区。", value := .term autonomousRegionBinding168 }
                  | PUNCT "、"
                  | NOUN "直辖市" =>
                      model municipalityBinding169 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.municipality"⟩⟩ =>
                        { explanation := "此处限定本分句的直辖市。", value := .term municipalityBinding169 }
                | PART "的" [],
                  { explanation := "scope" }
              | NOUN "区域划分" =>
                  model territorialDivisionBinding171 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.territorialDivision"⟩⟩ =>
                    { explanation := "此处限定本分句的区域划分。", value := .term territorialDivisionBinding171 }
          | PUNCT "，"
          -- AI 层级原文：动词短语｜批准自治州、县、自治县、市的建置和区域划分
          | VERB .conj
            | VERB "批准" =>
                model approveBinding172 : (ClauseKey `action) := ⟨⟨"cn.action.approve"⟩⟩ =>
                  { explanation := "本分句的行为为批准。", value := .term approveBinding172 }
            -- AI 层级原文：名词短语｜自治州、县、自治县、市的建置和区域划分
            | NOUN
              -- AI 层级原文：名词短语·修饰｜自治州、县、自治县、市的
              | NOUN .adjunction
                -- AI 层级原文：名词短语｜自治州、县、自治县、市
                | NOUN
                  | NOUN "自治州" =>
                      model autonomousPrefectureBinding173 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.autonomousPrefecture"⟩⟩ =>
                        { explanation := "此处限定本分句的自治州。", value := .term autonomousPrefectureBinding173 }
                  | PUNCT "、"
                  | NOUN "县" =>
                      model countyBinding174 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.county"⟩⟩ =>
                        { explanation := "此处限定本分句的县。", value := .term countyBinding174 }
                  | PUNCT "、"
                  | NOUN "自治县" =>
                      model autonomousCountyBinding175 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.autonomousCounty"⟩⟩ =>
                        { explanation := "此处限定本分句的自治县。", value := .term autonomousCountyBinding175 }
                  | PUNCT "、"
                  | NOUN "市" =>
                      model cityBinding176 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.city"⟩⟩ =>
                        { explanation := "此处限定本分句的市。", value := .term cityBinding176 }
                | PART "的" [],
                  { explanation := "scope" }
              | NOUN "建置" =>
                  model establishmentBinding178 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.establishment"⟩⟩ =>
                    { explanation := "此处限定本分句的建置。", value := .term establishmentBinding178 }
              | CCONJ "和" [],
                { explanation := "批准事项为建置和区域划分。" }
              | NOUN "区域划分" .conj =>
                  model territorialDivisionBinding180 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.territorialDivision"⟩⟩ =>
                    { explanation := "此处限定本分句的区域划分。", value := .term territorialDivisionBinding180 }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜（十六）依照法律规定决定省、自治区、直辖市的范围内部分地区；
        | VERB source 89 "1[1].16"
          | PUNCT "（十六）"
          -- AI 层级原文：动词短语｜依照法律规定决定省、自治区、直辖市的范围内部分地区
          | VERB
            -- AI 层级原文：介词短语·修饰｜依照法律规定
            | ADP .adjunction retained_from .amended2004
              | ADP "依照" [],
                { explanation := "引出本分句的法定依据。" }
              | NOUN "法律" =>
                  use_term constitutionalSupremacy.nationalLawTerm =>
                    model statute182 : ObjectId := constitutionalSupremacy.nationalLaw =>
                      { explanation := "引用同一法律概念。", value := .term statute182 }
              | VERB "规定" =>
                  model statutoryRuleBinding183 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.statutoryRule"⟩⟩ =>
                    { explanation := "此处限定本分句的规定。", value := .term statutoryRuleBinding183 }
            | VERB "决定" =>
                model decideBinding184 : (ClauseKey `action) := ⟨⟨"cn.action.decide"⟩⟩ =>
                  { explanation := "本分句的行为为决定。", value := .term decideBinding184 }
            -- AI 层级原文：名词短语｜省、自治区、直辖市的范围内部分地区
            | NOUN
              -- AI 层级原文：名词短语·修饰｜省、自治区、直辖市的范围内部分地区
              | NOUN .adjunction
                -- AI 层级原文：名词短语·修饰｜省、自治区、直辖市的
                | NOUN .adjunction
                  -- AI 层级原文：名词短语｜省、自治区、直辖市
                  | NOUN
                    | NOUN "省" =>
                        model provinceBinding185 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.province"⟩⟩ =>
                          { explanation := "此处限定本分句的省。", value := .term provinceBinding185 }
                    | PUNCT "、"
                    | NOUN "自治区" =>
                        model autonomousRegionBinding186 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.autonomousRegion"⟩⟩ =>
                          { explanation := "此处限定本分句的自治区。", value := .term autonomousRegionBinding186 }
                    | PUNCT "、"
                    | NOUN "直辖市" =>
                        model municipalityBinding187 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.municipality"⟩⟩ =>
                          { explanation := "此处限定本分句的直辖市。", value := .term municipalityBinding187 }
                  | PART "的" [],
                    { explanation := "scope" }
                | ADP "范围内" =>
                    model withinBinding189 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.within"⟩⟩ =>
                      { explanation := "此处限定本分句的范围内。", value := .term withinBinding189 }
                | NOUN "部分地区" =>
                    model partialTerritoryBinding190 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.partialTerritory"⟩⟩ =>
                      { explanation := "此处限定本分句的部分地区。", value := .term partialTerritoryBinding190 }
                | PART "的" [] through .amended1999,
                  { explanation := "旧版由此把部分地区连到所决定的戒严。" }
              | NOUN "戒严" through .amended1999 =>
                  model martialLawBinding192 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.martialLaw"⟩⟩ =>
                    { explanation := "此处限定本分句的戒严。", value := .term martialLawBinding192 }
              | VERB "进入" retained_from .amended2004 =>
                  model entryBinding193 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.entry"⟩⟩ =>
                    { explanation := "此处限定本分句的进入。", value := .term entryBinding193 }
              | NOUN "紧急状态" retained_from .amended2004 =>
                  model emergencyStatusBinding194 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.emergencyStatus"⟩⟩ =>
                    { explanation := "此处限定本分句的紧急状态。", value := .term emergencyStatusBinding194 }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜（十七）审定行政机构的编制，依照法律规定任免、培训、考核和奖惩行政人员；
        | VERB source 89 "1[1].17"
          | PUNCT "（十七）"
          -- AI 层级原文：动词短语｜审定行政机构的编制
          | VERB
            | VERB "审定" =>
                model examineAndDetermineBinding195 : (ClauseKey `action) := ⟨⟨"cn.action.examineAndDetermine"⟩⟩ =>
                  { explanation := "本分句的行为为审定。", value := .term examineAndDetermineBinding195 }
            -- AI 层级原文：名词短语｜行政机构的编制
            | NOUN
              -- AI 层级原文：名词短语·修饰｜行政机构的
              | NOUN .adjunction
                | NOUN "行政机构" =>
                    model administrativeBodyBinding196 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.administrativeBody"⟩⟩ =>
                      { explanation := "此处限定本分句的行政机构。", value := .term administrativeBodyBinding196 }
                | PART "的" [],
                  { explanation := "scope" }
              | NOUN "编制" =>
                  model staffingBinding198 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.staffing"⟩⟩ =>
                    { explanation := "此处限定本分句的编制。", value := .term staffingBinding198 }
          | PUNCT "，"
          -- AI 层级原文：动词短语｜依照法律规定任免、培训、考核和奖惩行政人员
          | VERB .conj
            -- AI 层级原文：介词短语·修饰｜依照法律规定
            | ADP .adjunction
              | ADP "依照" [],
                { explanation := "引出本分句的法定依据。" }
              | NOUN "法律" =>
                  use_term constitutionalSupremacy.nationalLawTerm =>
                    model statute200 : ObjectId := constitutionalSupremacy.nationalLaw =>
                      { explanation := "引用同一法律概念。", value := .term statute200 }
              | VERB "规定" =>
                  model statutoryRuleBinding201 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.statutoryRule"⟩⟩ =>
                    { explanation := "此处限定本分句的规定。", value := .term statutoryRuleBinding201 }
            -- AI 层级原文：动词短语｜任免、培训、考核和奖惩
            | VERB
              | VERB "任免" =>
                  model appointRemoveBinding202 : (ClauseKey `action) := ⟨⟨"cn.action.appointRemove"⟩⟩ =>
                    { explanation := "本分句的行为为任免。", value := .term appointRemoveBinding202 }
              | PUNCT "、"
              | VERB "培训" .conj =>
                  model trainBinding203 : (ClauseKey `action) := ⟨⟨"cn.action.train"⟩⟩ =>
                    { explanation := "本分句的行为为培训。", value := .term trainBinding203 }
              | PUNCT "、"
              | VERB "考核" .conj =>
                  model assessBinding204 : (ClauseKey `action) := ⟨⟨"cn.action.assess"⟩⟩ =>
                    { explanation := "本分句的行为为考核。", value := .term assessBinding204 }
              | CCONJ "和" [],
                { explanation := "所列行为同受法律限定。" }
              | VERB "奖惩" .conj =>
                  model rewardDisciplineBinding206 : (ClauseKey `action) := ⟨⟨"cn.action.rewardDiscipline"⟩⟩ =>
                    { explanation := "本分句的行为为奖惩。", value := .term rewardDisciplineBinding206 }
            -- AI 层级原文：名词短语｜行政人员
            | NOUN
              | NOUN "行政人员" =>
                  model administrativePersonnelBinding207 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.administrativePersonnel"⟩⟩ =>
                    { explanation := "此处限定本分句的行政人员。", value := .term administrativePersonnelBinding207 }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜（十八）全国人民代表大会和全国人民代表大会常务委员会授予的其他职权。
        | VERB source 89 "1[1].18"
          | PUNCT "（十八）"
          -- AI 层级原文：名词短语｜全国人民代表大会和全国人民代表大会常务委员会授予的其他职权
          | NOUN
            -- AI 层级原文：动词短语·修饰｜全国人民代表大会和全国人民代表大会常务委员会授予的
            | VERB .adjunction
              -- AI 层级原文：名词短语｜全国人民代表大会和全国人民代表大会常务委员会
              | NOUN
                | PROPN "全国人民代表大会" =>
                    use_term powerOrgans.npcTerm =>
                      model npc208 : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
                        { explanation := "引用同一法律概念。", value := .term npc208 }
                | CCONJ "和" [],
                  { explanation := "两个机关并列为授权来源。" }
                | PROPN "全国人民代表大会常务委员会" .conj =>
                    use_term standing.npcscTerm =>
                      model npcsc210 : CnLaw.Objects.ObjectRef := standing.committee =>
                        { explanation := "引用同一法律概念。", value := .term npcsc210 }
              | VERB "授予" =>
                  model delegateBinding211 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.delegate"⟩⟩ =>
                    { explanation := "此处限定本分句的授予。", value := .term delegateBinding211 }
              | PART "的" [],
                { explanation := "确有授权是其他职权的依据。" }
            | DET "其他" =>
                model otherBinding213 : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.other"⟩⟩ =>
                  { explanation := "此处限定本分句的其他。", value := .term otherBinding213 }
            | NOUN "职权" =>
                model delegatedBasis214 : (ClauseKey `delegation) := ⟨⟨"cn.delegation.legislativeGrant"⟩⟩ =>
                  { explanation := "引用同一法律概念。", value := .term delegatedBasis214 }
          | PUNCT "。"

end CnLaw.Semantics.Constitution.StateCouncilPowers

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«089-StateCouncilPowers»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.StateCouncilPowers
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)

open CnLaw.Semantics.Constitution CnLaw.Syntax
private def detailType {Mode Action Detail Open : Type}
    (_ : Edition → Option (LegalModel (NumberedAuthority Mode Action Detail Open))) : Type := Detail

private abbrev CouncilDetailValue := detailType powers.modelAt

private abbrev A := NumberedAuthority NKind (ClauseKey `action) CouncilDetailValue (ClauseKey `delegation)
private def editions : List Edition :=
  [.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018]
private def clausesAt (model : A) (ordinal : Nat) : List (GovernedClause (ClauseKey `action) CouncilDetailValue) :=
  match model.items[ordinal - 1]?.map Prod.snd with
  | some (.governed clauses) => clauses
  | _ => []
private def details (tree : RoseTree (SelectedNode CouncilDetailValue)) : List (ClauseKey `qualifier) :=
  tree.values.filterMap fun node => node.binding.bind fun | .inl d => some d | _ => none
private def subjects (tree : RoseTree (SelectedNode CouncilDetailValue)) : List OrgType :=
  tree.values.filterMap fun node => node.binding.bind fun | .inr (.inr (.inl d)) => some d | _ => none
private def expectedActions : List (List (List (ClauseKey `action))) :=
  [[[⟨⟨"cn.action.prescribe"⟩⟩],[⟨⟨"cn.action.enact"⟩⟩],[⟨⟨"cn.action.issue"⟩⟩]], [[⟨⟨"cn.action.submit"⟩⟩]], [[⟨⟨"cn.action.prescribe"⟩⟩],[⟨⟨"cn.action.lead"⟩⟩],[⟨⟨"cn.action.lead"⟩⟩]],
   [[⟨⟨"cn.action.lead"⟩⟩],[⟨⟨"cn.action.prescribe"⟩⟩]], [[⟨⟨"cn.action.prepare"⟩⟩,⟨⟨"cn.action.implement"⟩⟩]], [[⟨⟨"cn.action.lead"⟩⟩,⟨⟨"cn.action.manage"⟩⟩]], [[⟨⟨"cn.action.lead"⟩⟩,⟨⟨"cn.action.manage"⟩⟩]],
   [[⟨⟨"cn.action.lead"⟩⟩,⟨⟨"cn.action.manage"⟩⟩]], [[⟨⟨"cn.action.manage"⟩⟩],[⟨⟨"cn.action.conclude"⟩⟩]], [[⟨⟨"cn.action.lead"⟩⟩,⟨⟨"cn.action.manage"⟩⟩]], [[⟨⟨"cn.action.lead"⟩⟩,⟨⟨"cn.action.manage"⟩⟩],[⟨⟨"cn.action.safeguard"⟩⟩]],
   [[⟨⟨"cn.action.protect"⟩⟩],[⟨⟨"cn.action.protect"⟩⟩]], [[⟨⟨"cn.action.alter"⟩⟩,⟨⟨"cn.action.revoke"⟩⟩]], [[⟨⟨"cn.action.alter"⟩⟩,⟨⟨"cn.action.revoke"⟩⟩]], [[⟨⟨"cn.action.approve"⟩⟩],[⟨⟨"cn.action.approve"⟩⟩]],
   [[⟨⟨"cn.action.decide"⟩⟩]], [[⟨⟨"cn.action.examineAndDetermine"⟩⟩],[⟨⟨"cn.action.appointRemove"⟩⟩,⟨⟨"cn.action.train"⟩⟩,⟨⟨"cn.action.assess"⟩⟩,⟨⟨"cn.action.rewardDiscipline"⟩⟩]], []]
#guard editions.all fun edition =>
  (powers.modelAt edition).any fun binding =>
    let model : A := binding.expected
    let current := edition == .amended2018
    let emergency := edition == .amended2004 || current
    let targets := fun n => (clausesAt model n).flatMap (fun clause => details clause.target)
    model.actor == ⟨"cn-state-council"⟩ && model.mode == .power &&
    model.items.map Prod.fst == ["（一）","（二）","（三）","（四）","（五）","（六）","（七）","（八）","（九）",
      "（十）","（十一）","（十二）","（十三）","（十四）","（十五）","（十六）","（十七）","（十八）"] &&
    (List.range 18).map (fun n => (clausesAt model (n+1)).map (·.actions)) == expectedActions &&
    (targets 6).contains ⟨⟨"cn.qualifier.ecologicalCivilization"⟩⟩ == current &&
    (targets 8).contains ⟨⟨"cn.qualifier.historicalAdministrativeSupervision"⟩⟩ == !current &&
    (targets 16).contains ⟨⟨"cn.qualifier.emergencyStatus"⟩⟩ == emergency &&
    (targets 16).contains ⟨⟨"cn.qualifier.martialLaw"⟩⟩ == !emergency &&
    ((clausesAt model 16).flatMap (fun clause => clause.conditions.flatMap details)).contains ⟨⟨"cn.qualifier.statutoryRule"⟩⟩ == emergency &&
    (clausesAt model 1).all (fun clause =>
      clause.conditions.length == 1 && (clause.conditions.flatMap fun tree => tree.values.filterMap fun node =>
        node.binding.bind fun | .inr (.inl value) => some value | _ => none) ==
      [⟨"cn.constitution.art5.constitution"⟩, ⟨"cn.constitution.art5.nationalLaw"⟩]) &&
    (clausesAt model 13).flatMap (fun clause => subjects clause.target) ==
      [⟨"prc.sc_ministry"⟩, ⟨"prc.sc_commission"⟩] &&
    targets 13 == [⟨⟨"cn.qualifier.publication"⟩⟩,⟨⟨"cn.qualifier.inappropriate"⟩⟩,⟨⟨"cn.qualifier.order"⟩⟩,⟨⟨"cn.qualifier.instruction"⟩⟩,⟨⟨"cn.qualifier.rule"⟩⟩] &&
    targets 14 == [⟨⟨"cn.qualifier.localLevels"⟩⟩,⟨⟨"cn.qualifier.localAdministrativeOrgan"⟩⟩,⟨⟨"cn.qualifier.inappropriate"⟩⟩,⟨⟨"cn.qualifier.decision"⟩⟩,⟨⟨"cn.qualifier.order"⟩⟩] &&
    (clausesAt model 14).flatMap (fun clause => subjects clause.target) == []
-- 假设的分类与存续证据，时点不表示法律的真实生效日期。
open CnLaw.Objects.RelationClaims in
#guard (powers.modelAt .amended2018).any fun binding =>
  match (clausesAt binding.expected 13).map (·.actions) with
  | [[alter, revoke]] =>
    let system : ObjectId := ⟨"fixture.system"⟩
    let category : ObjectId := ⟨"fixture.action"⟩
    let lifetime : LegalModel.PropertyPeriod Nat := ⟨fun t => 2 ≤ t && t < 6⟩
    let window : LegalModel.PropertyPeriod Nat := ⟨fun t => t < 5⟩
    let existsFor := fun id => existenceRecord ⟨"fixture.life"⟩ id lifetime (.recorded ()) true
    let classified := classificationRecord ⟨"fixture.class"⟩ system alter.id category window (.recorded ()) true
    let query := fun records domain subject t =>
      classificationAt records (fun _ _ => true) domain subject category t
    let claims := [existsFor alter.id, existsFor revoke.id, classified]
    query claims system alter.id 1 == none &&
    query claims system alter.id 2 == some true &&
    query claims system alter.id 5 == none &&
    query claims system revoke.id 2 == none &&
    query claims ⟨"fixture.other"⟩ alter.id 2 == none &&
    query [classified] system alter.id 2 == none &&
    query [existenceRecord ⟨"fixture.ended"⟩ alter.id lifetime (.recorded ()) false,
      classified] system alter.id 2 == some false
  | _ => false

-- 原树中两层修饰各自作用于同一项的每种文书。仅保留字串、改成集体读法，不得逐项推出。
#guard editions.all fun edition =>
  (powers.modelAt edition).any fun model =>
    [13, 14].all fun ordinal =>
      match clausesAt model.expected ordinal with
      | [clause] =>
        match clause.distributedTargets?, clause.target with
        | some ([issuer, restriction], documents), .node root [.node phrase (first :: rest)] =>
          let .node label children := first
          let changed := { clause with target := .node root [.node phrase
            (.node { label with adjunctDistribution := .collective } children :: rest)] }
          let keys := documents.filterMap fun | .inl k => some k.id | _ => none
          let missing := { clause with target := clause.target.map fun (node : SelectedNode CouncilDetailValue) =>
            match node.binding with
            | some (.inl k) =>
              if k.id == (⟨"cn.qualifier.order"⟩ : ObjectId) then { node with binding := none } else node
            | _ => node }
          missing.distributedTargets?.isNone && changed.distributedTargets?.isNone &&
          changed.target.values.map (·.spelling) == clause.target.values.map (·.spelling) &&
          (details restriction).map (·.id) == [⟨"cn.qualifier.inappropriate"⟩] &&
          keys.length == documents.length &&
          if ordinal == 13 then
            subjects issuer == [⟨"prc.sc_ministry"⟩, ⟨"prc.sc_commission"⟩] &&
            (details issuer).map (·.id) == [⟨"cn.qualifier.publication"⟩] &&
            keys == [⟨"cn.qualifier.order"⟩, ⟨"cn.qualifier.instruction"⟩, ⟨"cn.qualifier.rule"⟩]
          else
            subjects issuer == [] &&
            (details issuer).map (·.id) == [⟨"cn.qualifier.localLevels"⟩, ⟨"cn.qualifier.localAdministrativeOrgan"⟩] &&
            keys == [⟨"cn.qualifier.decision"⟩, ⟨"cn.qualifier.order"⟩]
        | _, _ => false
      | _ => false

-- 连词和助词只有挂在实际并列或修饰层级才继承该层关系。
#guard article89.reviewProjection.sentences.all fun row =>
  let phrases := row.tree.subtrees.map fun phrase => phrase.children.map (String.join ∘ Tree.tokens)
  phrases.contains ["宪法", "和", "法律"] &&
    phrases.contains ["根据", "宪法和法律"] &&
    phrases.contains ["教育、科学、文化、卫生、体育和计划生育", "工作"] &&
    phrases.contains ["教育", "、", "科学", "、", "文化", "、", "卫生", "、", "体育", "和", "计划生育"] &&
    phrases.contains ["中央和省、自治区、直辖市的", "国家行政机关", "的"] &&
    let oldWork := row.source.provision.edition != "2018-03-11"
    let oldMartialLaw := row.source.provision.edition != "2004-03-14" && oldWork
    phrases.contains ["民政", "、", "公安", "、", "司法行政", "和", "监察", "等", "工作"] == oldWork &&
    phrases.contains ["省、自治区、直辖市的", "范围内", "部分地区", "的"] == oldMartialLaw
private def reference := CnLawNational.N.Constitution.S001.i_191.rules
#guard (article89.reviewProjection.sentences.filter (·.source.provision.edition == "2018-03-11")).map
   (·.source.quotation) == ["国务院行使下列职权：" ++ String.join (reference.map (·.quote))]

CNLAW-END-TESTS -/
