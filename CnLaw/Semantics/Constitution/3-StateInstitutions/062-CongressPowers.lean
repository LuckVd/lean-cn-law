import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«031-SpecialAdministrativeRegions»
import CnLaw.Syntax.ScopedMembers

/-!
# 全国人民代表大会的明列职权及其他职权

统领句确立各项职权的共同主体。保留印刷项号、项内条件及动作的支配范围。
2018 年修正案第四十一条新增第七项，后续项号顺移。实际提名、行权、表决和任免须另行取证。
-/

namespace CnLaw.Semantics.Constitution.StateInstitution

open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans stateNature)
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.GeneralPrinciple (divisionOutline establishSpecialRegion)
open CnLaw.Semantics.Constitution.CongressStatus (highest)

formalized_article article62
  retained_from .enacted1982
  source 62
  where
  -- AI 层级原文：句子｜全国人民代表大会行使下列职权：（一）修改宪法；（二）监督宪法的实施；（三）制定和修改刑事、民事、国家机构的和其他的基本法律；（四）选举中华人民共和国主席、副主席；（五）根据中华人民共和国主席的提名，决定国务院总理的人选；根据国务院总理的提名，决定国务院副总理、国务委员、各部部长、各委员会主任、审计长、秘书长的人选；（六）选举中央军事委员会主席；根据中央军事委员会主席的提名，决定中央军事委员会其他组成人员的人选；（七）选举国家监察委员会主任；选举最高人民法院院长；选举最高人民检察院检察长；审查和批准国民经济和社会发展计划和计划执行情况的报告；审查和批准国家的预算和预算执行情况的报告；改变或者撤销全国人民代表大会常务委员会不适当的决定；批准省、自治区和直辖市的建置；决定特别行政区的设立及其制度；决定战争和和平的问题；应当由最高国家权力机关行使的其他职权。
  | S powers source "1"
    | PROPN "全国人民代表大会" =>
        use_term powerOrgans.npcTerm =>
          model congress : CnLaw.Objects.ObjectRef := powerOrgans.npc =>
            { explanation := "统领所列各项的共同主体。", value := .term congress }
    -- AI 层级原文：动词短语｜行使下列职权：（一）修改宪法；（二）监督宪法的实施；（三）制定和修改刑事、民事、国家机构的和其他的基本法律；（四）选举中华人民共和国主席、副主席；（五）根据中华人民共和国主席的提名，决定国务院总理的人选；根据国务院总理的提名，决定国务院副总理、国务委员、各部部长、各委员会主任、审计长、秘书长的人选；（六）选举中央军事委员会主席；根据中央军事委员会主席的提名，决定中央军事委员会其他组成人员的人选；（七）选举国家监察委员会主任；选举最高人民法院院长；选举最高人民检察院检察长；审查和批准国民经济和社会发展计划和计划执行情况的报告；审查和批准国家的预算和预算执行情况的报告；改变或者撤销全国人民代表大会常务委员会不适当的决定；批准省、自治区和直辖市的建置；决定特别行政区的设立及其制度；决定战争和和平的问题；应当由最高国家权力机关行使的其他职权。
    | VERB
      | VERB "行使" export_term exerciseAuthorityTerm =>
          model exerciseListed : ObjectId := ⟨"cn.constitution.art62.exerciseAuthority"⟩ =>
            { explanation := "统领各项职权的行使，与某次职权是否实际行使分开。", value := .term exerciseListed }
      -- AI 层级原文：名词短语｜下列职权
      | NOUN
        | DET .adjunction
          | DET "下列" []
        | NOUN "职权" =>
            model modality : NKind := .power =>
              { explanation := "统领各项职权。", value := .term modality }
      | PUNCT "："
      -- AI 层级原文：动词短语｜（一）修改宪法；（二）监督宪法的实施；（三）制定和修改刑事、民事、国家机构的和其他的基本法律；（四）选举中华人民共和国主席、副主席；（五）根据中华人民共和国主席的提名，决定国务院总理的人选；根据国务院总理的提名，决定国务院副总理、国务委员、各部部长、各委员会主任、审计长、秘书长的人选；（六）选举中央军事委员会主席；根据中央军事委员会主席的提名，决定中央军事委员会其他组成人员的人选；（七）选举国家监察委员会主任；选举最高人民法院院长；选举最高人民检察院检察长；审查和批准国民经济和社会发展计划和计划执行情况的报告；审查和批准国家的预算和预算执行情况的报告；改变或者撤销全国人民代表大会常务委员会不适当的决定；批准省、自治区和直辖市的建置；决定特别行政区的设立及其制度；决定战争和和平的问题；应当由最高国家权力机关行使的其他职权。
      | VERB collect_selected items :
          (ClauseOperand ((ClauseKey `legislativeAction) ⊕ (ClauseKey `personnelAction) ⊕ (ClauseKey `disposition))
            ((ClauseKey `lawClass) ⊕ (ClauseKey `office) ⊕ (ClauseKey `nominator) ⊕
              ObjectRef ⊕ (ClauseKey `subject) ⊕ (FactStatus → FactStatus) ⊕
              (ClauseKey `rank ⊕ ClauseKey `domain ⊕ ClauseKey `category) ⊕ ObjectId)
            (ClauseKey `delegation))
        -- AI 层级原文：动词短语｜（一）修改宪法；
        | VERB source 62 "1[1].1"
          | PUNCT "（一）"
          -- AI 层级原文：动词短语｜修改宪法
          | VERB
            | VERB "修改" =>
                model amendment : (ClauseKey `legislativeAction) := ⟨⟨"cn.action.amendConstitution"⟩⟩ =>
                  { explanation := "修改宪法，程序按第六十四条另核。", value := .term amendment }
            | NOUN "宪法" =>
                use_term constitutionalSupremacy.constitutionTerm =>
                  model constitution : ObjectId := constitutionalSupremacy.constitution =>
                    { explanation := "修改的对象为宪法。", value := .term constitution }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜（二）监督宪法的实施；
        | VERB source 62 "1[1].2"
          | PUNCT "（二）"
          -- AI 层级原文：动词短语｜监督宪法的实施
          | VERB
            | VERB "监督" =>
                model oversight : (ClauseKey `legislativeAction) := ⟨⟨"cn.action.superviseImplementation"⟩⟩ =>
                  { explanation := "监督宪法实施。", value := .term oversight }
            -- AI 层级原文：名词短语｜宪法的实施
            | NOUN
              -- AI 层级原文：名词短语·修饰｜宪法的
              | NOUN .adjunction
                | NOUN "宪法" =>
                    use_term constitutionalSupremacy.constitutionTerm =>
                      model oversightConstitution : ObjectId := constitutionalSupremacy.constitution =>
                        { explanation := "实施所指的法源。", value := .term oversightConstitution }
                | PART "的" []
              | NOUN "实施" =>
                  model implementation : ObjectId := ⟨"cn.constitution.art62.constitutionalImplementation"⟩ =>
                    { explanation := "监督所指为宪法的实施，不是修改宪法。", value := .term implementation }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜（三）制定和修改刑事、民事、国家机构的和其他的基本法律；
        | VERB source 62 "1[1].3"
          | PUNCT "（三）"
          -- AI 层级原文：动词短语｜制定和修改刑事、民事、国家机构的和其他的基本法律
          | VERB
            -- AI 层级原文：动词短语｜制定和修改
            | VERB
              | VERB "制定" =>
                  model enact : (ClauseKey `legislativeAction) := ⟨⟨"cn.action.enactBasicLaw"⟩⟩ =>
                    { explanation := "制定各类基本法律。", value := .term enact }
              | CCONJ "和" []
              | VERB "修改" .conj =>
                  model amendBasic : (ClauseKey `legislativeAction) := ⟨⟨"cn.action.amendBasicLaw"⟩⟩ =>
                    { explanation := "修改各类基本法律。", value := .term amendBasic }
            -- AI 层级原文：名词短语｜刑事、民事、国家机构的和其他的基本法律
            | NOUN
              -- AI 层级原文：名词短语·修饰｜刑事、民事、国家机构的和其他的
              | NOUN .adjunction
                | NOUN "刑事" =>
                    model criminalBinding : (ClauseKey `lawClass) := ⟨⟨"cn.lawClass.criminal"⟩⟩ =>
                      { explanation := "受共同中心语基本法律限定。", value := .term criminalBinding }
                | PUNCT "、"
                | NOUN "民事" =>
                    model civilBinding : (ClauseKey `lawClass) := ⟨⟨"cn.lawClass.civil"⟩⟩ =>
                      { explanation := "受共同中心语基本法律限定。", value := .term civilBinding }
                | PUNCT "、"
                -- AI 层级原文：名词短语｜国家机构的
                | NOUN .conj .adjunction
                  | NOUN "国家机构" =>
                      model governmentLaw : (ClauseKey `lawClass) := ⟨⟨"cn.lawClass.stateInstitutions"⟩⟩ =>
                        { explanation := "受共同中心语基本法律限定。", value := .term governmentLaw }
                  | PART "的" []
                | CCONJ "和" []
                -- AI 层级原文：名词短语｜其他的
                | NOUN .conj .adjunction
                  | NOUN "其他" =>
                      model otherBasic : (ClauseKey `lawClass) := ⟨⟨"cn.lawClass.otherBasicLaw"⟩⟩ =>
                        { explanation := "受共同中心语基本法律限定。", value := .term otherBasic }
                  | PART "的" []
              -- AI 层级原文：名词短语｜基本法律
              | NOUN
                | ADJ "基本" .amod =>
                    model basicLawRestriction : ObjectId := ⟨"cn.constitution.art62.basicLawRestriction"⟩ =>
                      { explanation := "限定本项制定和修改的法律类别，适用于所有列出的领域。", value := .term basicLawRestriction }
                | NOUN "法律" =>
                    use_term constitutionalSupremacy.nationalLawTerm =>
                      model basicLawCategory : ObjectId := constitutionalSupremacy.nationalLaw =>
                        { explanation := "共同中心语中的法律，区别于行政法规与地方性法规。", value := .term basicLawCategory }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜（四）选举中华人民共和国主席、副主席；
        | VERB source 62 "1[1].4"
          | PUNCT "（四）"
          -- AI 层级原文：动词短语｜选举中华人民共和国主席、副主席
          | VERB
            | VERB "选举" =>
                model electPresident : (ClauseKey `personnelAction) := ⟨⟨"cn.action.elect"⟩⟩ =>
                  { explanation := "指明该职位所适用的行为。", value := .term electPresident }
            -- AI 层级原文：名词短语｜中华人民共和国主席、副主席
            | NOUN
              -- AI 层级原文：名词短语·修饰｜中华人民共和国
              | NOUN .adjunction
                | PROPN "中华人民共和国" =>
                    use_term stateNature.prcTerm =>
                      model countryOfPresidency : ObjectId := stateNature.subject.id =>
                        { explanation := "限定主席与副主席职务所在的国家。", value := .term countryOfPresidency }
              -- AI 层级原文：名词短语｜主席、副主席
              | NOUN
                | NOUN "主席" =>
                    model presidentBinding : (ClauseKey `office) := ⟨⟨"cn.office.president"⟩⟩ =>
                      { explanation := "该项指明的职位。", value := .term presidentBinding }
                | PUNCT "、"
                | NOUN "副主席" =>
                    model vicePresidentBinding : (ClauseKey `office) := ⟨⟨"cn.office.vicePresident"⟩⟩ =>
                      { explanation := "该项指明的职位。", value := .term vicePresidentBinding }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜（五）根据中华人民共和国主席的提名，决定国务院总理的人选；根据国务院总理的提名，决定国务院副总理、国务委员、各部部长、各委员会主任、审计长、秘书长的人选；
        | VERB source 62 "1[1].5"
          | PUNCT "（五）"
          -- AI 层级原文：动词短语｜根据中华人民共和国主席的提名，决定国务院总理的人选
          | VERB
            -- AI 层级原文：介词短语·修饰｜根据中华人民共和国主席的提名
            | ADP .adjunction
              | ADP "根据" []
              -- AI 层级原文：名词短语｜中华人民共和国主席的提名
              | NOUN
                -- AI 层级原文：名词短语·修饰｜中华人民共和国主席的
                | NOUN .adjunction
                  | NOUN "中华人民共和国主席" =>
                      model nomPresident : (ClauseKey `nominator) := ⟨⟨"cn.office.president"⟩⟩ =>
                        { explanation := "明文要求的提名机关或职位。", value := .term nomPresident }
                  | PART "的" []
                | NOUN "提名" export_term nominationTerm =>
                    model presidentNomination : ObjectId := ⟨"cn.constitution.art62.nomination"⟩ =>
                      { explanation := "本次总理人选须有国家主席提名。", value := .term presidentNomination }
            | PUNCT "，"
            | VERB "决定" =>
                model choosePremier : (ClauseKey `personnelAction) := ⟨⟨"cn.action.decideNominee"⟩⟩ =>
                  { explanation := "指明该职位所适用的行为。", value := .term choosePremier }
            -- AI 层级原文：名词短语｜国务院总理的人选
            | NOUN
              -- AI 层级原文：名词短语·修饰｜国务院总理的
              | NOUN .adjunction
                | PROPN "国务院" =>
                    model premierInstitution : ObjectId := ⟨"cn-state-council"⟩ =>
                      { explanation := "国务院限定总理职务的所属。", value := .term premierInstitution }
                -- AI 层级原文：名词短语｜总理
                | NOUN
                  | NOUN "总理" =>
                      model premierBinding : (ClauseKey `office) := ⟨⟨"cn.office.premier"⟩⟩ =>
                        { explanation := "该项指明的职位。", value := .term premierBinding }
                | PART "的" []
              | NOUN "人选" export_term candidateTerm =>
                  model premierCandidate : ObjectId := ⟨"cn.constitution.art62.candidateForOffice"⟩ =>
                    { explanation := "决定的对象是人选，实际任命另行查证。", value := .term premierCandidate }
          | PUNCT "；"
          -- AI 层级原文：动词短语｜根据国务院总理的提名，决定国务院副总理、国务委员、各部部长、各委员会主任、审计长、秘书长的人选
          | VERB
            -- AI 层级原文：介词短语·修饰｜根据国务院总理的提名
            | ADP .adjunction
              | ADP "根据" []
              -- AI 层级原文：名词短语｜国务院总理的提名
              | NOUN
                -- AI 层级原文：名词短语·修饰｜国务院总理的
                | NOUN .adjunction
                  | NOUN "国务院总理" =>
                      model nomPremier : (ClauseKey `nominator) := ⟨⟨"cn.office.premier"⟩⟩ =>
                        { explanation := "明文要求的提名机关或职位。", value := .term nomPremier }
                  | PART "的" []
                | NOUN "提名" =>
                    use_term powers.nominationTerm =>
                      model premierNomination : ObjectId := powers.presidentNomination =>
                        { explanation := "本次所列其他国务院职务人选须有总理提名。", value := .term premierNomination }
            | PUNCT "，"
            | VERB "决定" =>
                model chooseCabinet : (ClauseKey `personnelAction) := ⟨⟨"cn.action.decideNominee"⟩⟩ =>
                  { explanation := "指明该职位所适用的行为。", value := .term chooseCabinet }
            -- AI 层级原文：名词短语｜国务院副总理、国务委员、各部部长、各委员会主任、审计长、秘书长的人选
            | NOUN
              -- AI 层级原文：名词短语·修饰｜国务院副总理、国务委员、各部部长、各委员会主任、审计长、秘书长的
              | NOUN .adjunction
                | PROPN "国务院" =>
                    model cabinetInstitution : ObjectId := powers.premierInstitution =>
                      { explanation := "国务院限定本分句各并列职务的所属。", value := .term cabinetInstitution }
                -- AI 层级原文：名词短语｜副总理、国务委员、各部部长、各委员会主任、审计长、秘书长
                | NOUN
                  | NOUN "副总理" =>
                      model vicePremierBinding : (ClauseKey `office) := ⟨⟨"cn.office.vicePremier"⟩⟩ =>
                        { explanation := "该项指明的职位。", value := .term vicePremierBinding }
                  | PUNCT "、"
                  | NOUN "国务委员" =>
                      model stateCouncillorBinding : (ClauseKey `office) := ⟨⟨"cn.office.stateCouncillor"⟩⟩ =>
                        { explanation := "该项指明的职位。", value := .term stateCouncillorBinding }
                  | PUNCT "、"
                  | NOUN "各部部长" =>
                      model ministerBinding : (ClauseKey `office) := ⟨⟨"cn.office.minister"⟩⟩ =>
                        { explanation := "该项指明的职位。", value := .term ministerBinding }
                  | PUNCT "、"
                  | NOUN "各委员会主任" =>
                      model commissionDirectorBinding : (ClauseKey `office) := ⟨⟨"cn.office.commissionDirector"⟩⟩ =>
                        { explanation := "该项指明的职位。", value := .term commissionDirectorBinding }
                  | PUNCT "、"
                  | NOUN "审计长" =>
                      model auditorGeneralBinding : (ClauseKey `office) := ⟨⟨"cn.office.auditorGeneral"⟩⟩ =>
                        { explanation := "该项指明的职位。", value := .term auditorGeneralBinding }
                  | PUNCT "、"
                  | NOUN "秘书长" =>
                      model secretaryGeneralBinding : (ClauseKey `office) := ⟨⟨"cn.office.secretaryGeneral"⟩⟩ =>
                        { explanation := "该项指明的职位。", value := .term secretaryGeneralBinding }
                | PART "的" []
              | NOUN "人选" =>
                  use_term powers.candidateTerm =>
                    model cabinetCandidate : ObjectId := powers.premierCandidate =>
                      { explanation := "指本分句列出的国务院职务人选。", value := .term cabinetCandidate }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜（六）选举中央军事委员会主席；根据中央军事委员会主席的提名，决定中央军事委员会其他组成人员的人选；
        | VERB source 62 "1[1].6"
          | PUNCT "（六）"
          -- AI 层级原文：动词短语｜选举中央军事委员会主席
          | VERB
            | VERB "选举" =>
                model electMilitary : (ClauseKey `personnelAction) := ⟨⟨"cn.action.elect"⟩⟩ =>
                  { explanation := "指明该职位所适用的行为。", value := .term electMilitary }
            -- AI 层级原文：名词短语｜中央军事委员会主席
            | NOUN
              | PROPN "中央军事委员会" =>
                  model militaryChairInstitution : ObjectId := ⟨"cn-cmc"⟩ =>
                    { explanation := "限定本项选举的主席职务。", value := .term militaryChairInstitution }
              | NOUN "主席" =>
                  model militaryChairBinding : (ClauseKey `office) := ⟨⟨"cn.office.militaryChair"⟩⟩ =>
                    { explanation := "该项指明的职位。", value := .term militaryChairBinding }
          | PUNCT "；"
          -- AI 层级原文：动词短语｜根据中央军事委员会主席的提名，决定中央军事委员会其他组成人员的人选
          | VERB
            -- AI 层级原文：介词短语·修饰｜根据中央军事委员会主席的提名
            | ADP .adjunction
              | ADP "根据" []
              -- AI 层级原文：名词短语｜中央军事委员会主席的提名
              | NOUN
                -- AI 层级原文：名词短语·修饰｜中央军事委员会主席的
                | NOUN .adjunction
                  | NOUN "中央军事委员会主席" =>
                      model nomMilitary : (ClauseKey `nominator) := ⟨⟨"cn.office.militaryChair"⟩⟩ =>
                        { explanation := "明文要求的提名机关或职位。", value := .term nomMilitary }
                  | PART "的" []
                | NOUN "提名" =>
                    use_term powers.nominationTerm =>
                      model militaryNomination : ObjectId := powers.presidentNomination =>
                        { explanation := "本次军委其他组成人员的人选须有军委主席提名。", value := .term militaryNomination }
            | PUNCT "，"
            | VERB "决定" =>
                model chooseMilitary : (ClauseKey `personnelAction) := ⟨⟨"cn.action.decideNominee"⟩⟩ =>
                  { explanation := "指明该职位所适用的行为。", value := .term chooseMilitary }
            -- AI 层级原文：名词短语｜中央军事委员会其他组成人员的人选
            | NOUN
              -- AI 层级原文：名词短语·修饰｜中央军事委员会其他组成人员的
              | NOUN .adjunction
                | PROPN "中央军事委员会" =>
                    model militaryMemberInstitution : ObjectId := powers.militaryChairInstitution =>
                      { explanation := "限定依提名决定的其他组成人员。", value := .term militaryMemberInstitution }
                -- AI 层级原文：名词短语｜其他组成人员
                | NOUN
                  | NOUN "其他组成人员" =>
                      model militaryMemberBinding : (ClauseKey `office) := ⟨⟨"cn.office.militaryMember"⟩⟩ =>
                        { explanation := "该项指明的职位。", value := .term militaryMemberBinding }
                | PART "的" []
              | NOUN "人选" =>
                  use_term powers.candidateTerm =>
                    model militaryCandidate : ObjectId := powers.premierCandidate =>
                      { explanation := "指本分句明列的军委其他组成人员人选。", value := .term militaryCandidate }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜（七）选举国家监察委员会主任；
        | VERB retained_from .amended2018 source 62 "1[1].7"
          | PUNCT "（七）"
          -- AI 层级原文：动词短语｜选举国家监察委员会主任
          | VERB
            | VERB "选举" =>
                model electDirector : (ClauseKey `personnelAction) := ⟨⟨"cn.action.elect"⟩⟩ =>
                  { explanation := "指明该职位所适用的行为。", value := .term electDirector }
            -- AI 层级原文：名词短语｜国家监察委员会主任
            | NOUN
              | PROPN "国家监察委员会" =>
                  model directorInstitution : ObjectId := ⟨"cn-nsc"⟩ =>
                    { explanation := "识别本项明列职务的机关所属。", value := .term directorInstitution }
              | NOUN "主任" =>
                  model supervisionDirectorOffice : (ClauseKey `office) := ⟨⟨"cn.office.supervisionDirector"⟩⟩ =>
                    { explanation := "该项指明的职位。", value := .term supervisionDirectorOffice }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜选举最高人民法院院长；
        | VERB source 62 "1[1].7" retained_from .enacted1982 through .amended2004
            source 62 "1[1].8" retained_from .amended2018
          | PUNCT "（七）" through .amended2004
          | PUNCT "（八）" retained_from .amended2018
          -- AI 层级原文：动词短语｜选举最高人民法院院长
          | VERB
            | VERB "选举" =>
                model electCourt : (ClauseKey `personnelAction) := ⟨⟨"cn.action.elect"⟩⟩ =>
                  { explanation := "指明该职位所适用的行为。", value := .term electCourt }
            -- AI 层级原文：名词短语｜最高人民法院院长
            | NOUN
              | PROPN "最高人民法院" =>
                  model courtInstitution : ObjectId := ⟨"cn-spc"⟩ =>
                    { explanation := "识别本项明列职务的机关所属。", value := .term courtInstitution }
              | NOUN "院长" =>
                  model courtPresidentOffice : (ClauseKey `office) := ⟨⟨"cn.office.courtPresident"⟩⟩ =>
                    { explanation := "该项指明的职位。", value := .term courtPresidentOffice }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜选举最高人民检察院检察长；
        | VERB source 62 "1[1].8" retained_from .enacted1982 through .amended2004
            source 62 "1[1].9" retained_from .amended2018
          | PUNCT "（八）" through .amended2004
          | PUNCT "（九）" retained_from .amended2018
          -- AI 层级原文：动词短语｜选举最高人民检察院检察长
          | VERB
            | VERB "选举" =>
                model electProcuratorate : (ClauseKey `personnelAction) := ⟨⟨"cn.action.elect"⟩⟩ =>
                  { explanation := "指明该职位所适用的行为。", value := .term electProcuratorate }
            -- AI 层级原文：名词短语｜最高人民检察院检察长
            | NOUN
              | PROPN "最高人民检察院" =>
                  model procuratorInstitution : ObjectId := ⟨"cn-spp"⟩ =>
                    { explanation := "识别本项明列职务的机关所属。", value := .term procuratorInstitution }
              | NOUN "检察长" =>
                  model procuratorGeneralOffice : (ClauseKey `office) := ⟨⟨"cn.office.procuratorGeneral"⟩⟩ =>
                    { explanation := "该项指明的职位。", value := .term procuratorGeneralOffice }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜审查和批准国民经济和社会发展计划和计划执行情况的报告；
        | VERB source 62 "1[1].9" retained_from .enacted1982 through .amended2004
            source 62 "1[1].10" retained_from .amended2018
          | PUNCT "（九）" through .amended2004
          | PUNCT "（十）" retained_from .amended2018
          -- AI 层级原文：动词短语｜审查和批准国民经济和社会发展计划和计划执行情况的报告
          | VERB
            -- AI 层级原文：动词短语｜审查和批准
            | VERB
              | VERB "审查" =>
                  model examinePlan : (ClauseKey `disposition) := ⟨⟨"cn.action.examine"⟩⟩ =>
                    { explanation := "本项明列的动作。", value := .term examinePlan }
              | CCONJ "和" []
              | VERB "批准" .conj =>
                  model approvePlan : (ClauseKey `disposition) := ⟨⟨"cn.action.approve"⟩⟩ =>
                    { explanation := "本项明列的动作。", value := .term approvePlan }
            -- AI 层级原文：名词短语｜国民经济和社会发展计划和计划执行情况的报告
            | NOUN
              -- AI 层级原文：名词短语｜国民经济和社会发展计划
              | NOUN
                -- AI 层级原文：名词短语·修饰｜国民经济和社会发展
                | NOUN .adjunction
                  | NOUN "国民经济" =>
                      model nationalEconomy : ObjectId := ⟨"cn.constitution.art62.nationalEconomy"⟩ =>
                        { explanation := "与社会发展共同限定同一个发展计划。", value := .term nationalEconomy }
                  | CCONJ "和" []
                  | NOUN "社会发展" .conj =>
                      model socialDevelopment : ObjectId := ⟨"cn.constitution.art62.socialDevelopment"⟩ =>
                        { explanation := "与国民经济共同限定同一个发展计划。", value := .term socialDevelopment }
                | NOUN "计划" =>
                    model plan : (ClauseKey `subject) := ⟨⟨"cn.subject.developmentPlan"⟩⟩ =>
                      { explanation := "该并列组的具体事项。", value := .term plan }
              | CCONJ "和" []
              -- AI 层级原文：名词短语｜计划执行情况的报告
              | NOUN .conj
                -- AI 层级原文：名词短语·修饰｜计划执行情况的
                | NOUN .adjunction
                  -- AI 层级原文：名词短语｜计划执行情况
                  | NOUN
                    | NOUN "计划" =>
                        model reportUnderlyingPlan : (ClauseKey `subject) := ⟨⟨"cn.subject.developmentPlan"⟩⟩ =>
                          { explanation := "执行情况报告的基础事项是前列的发展计划。", value := .term reportUnderlyingPlan }
                    | NOUN "执行情况" export_term implementationStatusTerm =>
                        model planImplementationStatus : ObjectId := ⟨"cn.constitution.art62.implementationStatus"⟩ =>
                          { explanation := "报告所载的是计划执行情况，报告与计划分别列举。", value := .term planImplementationStatus }
                  | PART "的" []
                | NOUN "报告" =>
                    model planReport : (ClauseKey `subject) := ⟨⟨"cn.subject.planExecutionReport"⟩⟩ =>
                      { explanation := "该并列组的具体事项。", value := .term planReport }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜审查和批准国家的预算和预算执行情况的报告；
        | VERB source 62 "1[1].10" retained_from .enacted1982 through .amended2004
            source 62 "1[1].11" retained_from .amended2018
          | PUNCT "（十）" through .amended2004
          | PUNCT "（十一）" retained_from .amended2018
          -- AI 层级原文：动词短语｜审查和批准国家的预算和预算执行情况的报告
          | VERB
            -- AI 层级原文：动词短语｜审查和批准
            | VERB
              | VERB "审查" =>
                  model examineBudget : (ClauseKey `disposition) := ⟨⟨"cn.action.examine"⟩⟩ =>
                    { explanation := "本项明列的动作。", value := .term examineBudget }
              | CCONJ "和" []
              | VERB "批准" .conj =>
                  model approveBudget : (ClauseKey `disposition) := ⟨⟨"cn.action.approve"⟩⟩ =>
                    { explanation := "本项明列的动作。", value := .term approveBudget }
            -- AI 层级原文：名词短语｜国家的预算和预算执行情况的报告
            | NOUN
              -- AI 层级原文：名词短语·修饰｜国家的
              | NOUN .adjunction
                | NOUN "国家" =>
                    use_term stateNature.prcTerm =>
                      model stateOfBudget : ObjectId := stateNature.subject.id =>
                        { explanation := "限定本项预算的归属。", value := .term stateOfBudget }
                | PART "的" []
              -- AI 层级原文：名词短语｜预算和预算执行情况的报告
              | NOUN
                | NOUN "预算" =>
                    model stateBudgetBinding : (ClauseKey `subject) := ⟨⟨"cn.subject.stateBudget"⟩⟩ =>
                      { explanation := "该并列组的具体事项。", value := .term stateBudgetBinding }
                | CCONJ "和" []
                -- AI 层级原文：名词短语｜预算执行情况的报告
                | NOUN .conj
                  -- AI 层级原文：名词短语·修饰｜预算执行情况的
                  | NOUN .adjunction
                    -- AI 层级原文：名词短语｜预算执行情况
                    | NOUN
                      | NOUN "预算" =>
                          model reportUnderlyingBudget : (ClauseKey `subject) := ⟨⟨"cn.subject.stateBudget"⟩⟩ =>
                            { explanation := "执行情况报告的基础事项是前列的国家预算。", value := .term reportUnderlyingBudget }
                      | NOUN "执行情况" =>
                          use_term powers.implementationStatusTerm =>
                            model budgetImplementationStatus : ObjectId := powers.planImplementationStatus =>
                              { explanation := "报告所载的是预算执行情况，报告与预算分别列举。", value := .term budgetImplementationStatus }
                    | PART "的" []
                  | NOUN "报告" =>
                      model budgetReport : (ClauseKey `subject) := ⟨⟨"cn.subject.budgetExecutionReport"⟩⟩ =>
                        { explanation := "该并列组的具体事项。", value := .term budgetReport }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜改变或者撤销全国人民代表大会常务委员会不适当的决定；
        | VERB source 62 "1[1].11" retained_from .enacted1982 through .amended2004
            source 62 "1[1].12" retained_from .amended2018
          | PUNCT "（十一）" through .amended2004
          | PUNCT "（十二）" retained_from .amended2018
          -- AI 层级原文：动词短语｜改变或者撤销全国人民代表大会常务委员会不适当的决定
          | VERB
            -- AI 层级原文：动词短语｜改变或者撤销
            | VERB
              | VERB "改变" =>
                  model changeBinding : (ClauseKey `disposition) := ⟨⟨"cn.action.change"⟩⟩ =>
                    { explanation := "本项明列的动作。", value := .term changeBinding }
              | CCONJ "或者" []
              | VERB "撤销" .conj =>
                  model revokeBinding : (ClauseKey `disposition) := ⟨⟨"cn.action.revoke"⟩⟩ =>
                    { explanation := "本项明列的动作。", value := .term revokeBinding }
            -- AI 层级原文：名词短语｜全国人民代表大会常务委员会不适当的决定
            | NOUN
              -- AI 层级原文：名词短语·修饰｜全国人民代表大会常务委员会
              | NOUN .adjunction
                | PROPN "全国人民代表大会常务委员会" =>
                    use_term CongressStatus.standing.npcscTerm =>
                      model committee : CnLaw.Objects.ObjectRef := CongressStatus.standing.committee =>
                        { explanation := "决定的作出者。", value := .term committee }
              -- AI 层级原文：名词短语｜不适当的决定
              | NOUN
                -- AI 层级原文：形容词短语·修饰｜不适当的
                | ADJ .adjunction
                  | ADJ "不适当" =>
                      model impropriety : FactStatus → FactStatus := id =>
                        { explanation := "只按本次受核决定的不适当证据判断，缺证仍为待定。", value := .term impropriety }
                  | PART "的" []
                | NOUN "决定" =>
                    model decision : (ClauseKey `subject) := ⟨⟨"cn.subject.standingCommitteeDecision"⟩⟩ =>
                      { explanation := "该并列组的具体事项。", value := .term decision }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜批准省、自治区和直辖市的建置；
        | VERB source 62 "1[1].12" retained_from .enacted1982 through .amended2004
            source 62 "1[1].13" retained_from .amended2018
          | PUNCT "（十二）" through .amended2004
          | PUNCT "（十三）" retained_from .amended2018
          -- AI 层级原文：动词短语｜批准省、自治区和直辖市的建置
          | VERB
            | VERB "批准" =>
                model approveDivision : (ClauseKey `disposition) := ⟨⟨"cn.action.approve"⟩⟩ =>
                  { explanation := "本项明列的动作。", value := .term approveDivision }
            -- AI 层级原文：名词短语｜省、自治区和直辖市的建置
            | NOUN
              -- AI 层级原文：名词短语·修饰｜省、自治区和直辖市的
              | NOUN .adjunction
                | NOUN "省" =>
                    model province : (ClauseKey `subject) := ⟨⟨"cn.subject.provinceEstablishment"⟩⟩ =>
                      { explanation := "该并列组的具体事项。", value := .term province }
                | PUNCT "、"
                | NOUN "自治区" =>
                    model autonomousRegion : (ClauseKey `subject) := ⟨⟨"cn.subject.autonomousRegionEstablishment"⟩⟩ =>
                      { explanation := "该并列组的具体事项。", value := .term autonomousRegion }
                | CCONJ "和" []
                | NOUN "直辖市" .conj =>
                    model municipality : (ClauseKey `subject) := ⟨⟨"cn.subject.municipalityEstablishment"⟩⟩ =>
                      { explanation := "该并列组的具体事项。", value := .term municipality }
                | PART "的" []
              | NOUN "建置" =>
                  model divisionEstablishment : ObjectId := ⟨"cn.constitution.art62.divisionEstablishment"⟩ =>
                    { explanation := "共同限定三个省级类别的建置事项。", value := .term divisionEstablishment }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜决定特别行政区的设立及其制度；
        | VERB source 62 "1[1].13" retained_from .enacted1982 through .amended2004
            source 62 "1[1].14" retained_from .amended2018
          | PUNCT "（十三）" through .amended2004
          | PUNCT "（十四）" retained_from .amended2018
          -- AI 层级原文：动词短语｜决定特别行政区的设立及其制度
          | VERB
            | VERB "决定" =>
                model decideRegion : (ClauseKey `disposition) := ⟨⟨"cn.action.decide"⟩⟩ =>
                  { explanation := "本项明列的动作。", value := .term decideRegion }
            -- AI 层级原文：名词短语｜特别行政区的设立及其制度
            | NOUN
              -- AI 层级原文：名词短语·修饰｜特别行政区的
              | NOUN .adjunction
                | NOUN "特别行政区" =>
                    use_term establishSpecialRegion.specialRegionTerm =>
                      model specialRegionKind : ObjectRef :=
                        (.category divisionOutline.system establishSpecialRegion.region) =>
                        { explanation := "沿用第三十一条的特别行政区类别，共同限定设立与制度。", value := .term specialRegionKind }
                | PART "的" []
              -- AI 层级原文：名词短语｜设立及其制度
              | NOUN
                | NOUN "设立" =>
                    model establishRegion : (ClauseKey `subject) := ⟨⟨"cn.subject.sarEstablishment"⟩⟩ =>
                      { explanation := "该并列组的具体事项。", value := .term establishRegion }
                | CCONJ "及" []
                -- AI 层级原文：名词短语｜其制度
                | NOUN .conj
                  | PRON "其"
                  | NOUN "制度" =>
                      model regionSystem : (ClauseKey `subject) := ⟨⟨"cn.subject.sarSystem"⟩⟩ =>
                        { explanation := "该并列组的具体事项。", value := .term regionSystem }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜决定战争和和平的问题；
        | VERB source 62 "1[1].14" retained_from .enacted1982 through .amended2004
            source 62 "1[1].15" retained_from .amended2018
          | PUNCT "（十四）" through .amended2004
          | PUNCT "（十五）" retained_from .amended2018
          -- AI 层级原文：动词短语｜决定战争和和平的问题
          | VERB
            | VERB "决定" =>
                model decideWar : (ClauseKey `disposition) := ⟨⟨"cn.action.decide"⟩⟩ =>
                  { explanation := "本项明列的动作。", value := .term decideWar }
            -- AI 层级原文：名词短语｜战争和和平的问题
            | NOUN
              -- AI 层级原文：名词短语·修饰｜战争和和平的
              | NOUN .adjunction
                -- AI 层级原文：名词短语｜战争和和平
                | NOUN
                  | NOUN "战争" =>
                      model warMatter : ObjectId := ⟨"cn.constitution.art62.war"⟩ =>
                        { explanation := "与和平并列，共同限定本项的决定事项。", value := .term warMatter }
                  | CCONJ "和" []
                  | NOUN "和平" .conj =>
                      model peaceMatter : ObjectId := ⟨"cn.constitution.art62.peace"⟩ =>
                        { explanation := "与战争并列，共同限定本项的决定事项。", value := .term peaceMatter }
                | PART "的" []
              | NOUN "问题" =>
                  model warAndPeaceBinding : (ClauseKey `subject) := ⟨⟨"cn.subject.warAndPeace"⟩⟩ =>
                    { explanation := "该并列组的具体事项。", value := .term warAndPeaceBinding }
          | PUNCT "；"
        -- AI 层级原文：动词短语｜应当由最高国家权力机关行使的其他职权。
        | VERB source 62 "1[1].15" retained_from .enacted1982 through .amended2004
            source 62 "1[1].16" retained_from .amended2018
          | PUNCT "（十五）" through .amended2004
          | PUNCT "（十六）" retained_from .amended2018
          -- AI 层级原文：名词短语｜应当由最高国家权力机关行使的其他职权
          | NOUN
            -- AI 层级原文：动词短语·修饰｜应当由最高国家权力机关行使的
            | VERB .adjunction
              | AUX "应当" []
              -- AI 层级原文：动词短语｜由最高国家权力机关行使
              | VERB
                -- AI 层级原文：介词短语·修饰｜由最高国家权力机关
                | ADP .adjunction
                  | ADP "由" []
                  -- AI 层级原文：名词短语｜最高国家权力机关
                  | NOUN
                    | ADJ "最高" .amod =>
                        model residualRank : (ClauseKey `rank ⊕ ClauseKey `domain ⊕ ClauseKey `category) := (.inl ⟨highest.rank⟩) =>
                          { explanation := "承接第五十七条确定的最高层级。", value := .term residualRank }
                    -- AI 层级原文：名词短语｜国家权力机关
                    | NOUN
                      | NOUN "国家权力" =>
                          use_term powerOrgans.statePowerTerm =>
                            model residualPowerDomain : (ClauseKey `rank ⊕ ClauseKey `domain ⊕ ClauseKey `category) := (.inr (.inl ⟨highest.power⟩)) =>
                              { explanation := "延续第二条的国家权力范畴。", value := .term residualPowerDomain }
                      | NOUN "机关" =>
                          model residualAuthorityKind : (ClauseKey `rank ⊕ ClauseKey `domain ⊕ ClauseKey `category) := (.inr (.inr ⟨highest.category⟩)) =>
                            { explanation := "沿用第五十七条中的国家权力机关类别。", value := .term residualAuthorityKind }
                | VERB "行使" =>
                    use_term powers.exerciseAuthorityTerm =>
                      model exerciseResidual : ObjectId := powers.exerciseListed =>
                        { explanation := "限定其他职权也须属于最高国家权力机关应当行使的范围。", value := .term exerciseResidual }
              | PART "的" []
            -- AI 层级原文：名词短语｜其他职权
            | NOUN
              | DET .adjunction
                | DET "其他" []
              | NOUN "职权" =>
                  model residual : (ClauseKey `delegation) := ⟨⟨"cn.delegation.highestStatePowerOrganMatter"⟩⟩ =>
                    { explanation := "仅限有依据应由最高国家权力机关行使的其他职权。", value := .term residual }
          | PUNCT "。"

end CnLaw.Semantics.Constitution.StateInstitution

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Syntax.SentenceSource
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CongressPowerSelection
import CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionLegislativePowers
import CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionCongressPersonnel
import CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionListedPowers

open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.CongressPowers
open CnLaw.Semantics.Constitution.StateInstitution
open CnLaw.Semantics.OrganizationAuthority

private def editions62 : List Edition :=
  [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018]
private def returns62 := article62.reviewProjection.sentences
#guard returns62.length == 6
#guard editions62.all fun edition =>
  (editionFamily.reference? edition).any fun ref =>
    let rows := returns62.filter (·.source.provision.edition == ref.key)
    rows.length == 1 && rows.all fun row =>
      let groups := row.tree.subtrees.map fun n => n.children.map (String.join ∘ Tree.tokens)
      row.source.provision.paragraph == "1" &&
      groups.contains ["（五）","根据中华人民共和国主席的提名，决定国务院总理的人选","；",
        "根据国务院总理的提名，决定国务院副总理、国务委员、各部部长、各委员会主任、审计长、秘书长的人选","；"] &&
      groups.contains ["（六）","选举中央军事委员会主席","；",
        "根据中央军事委员会主席的提名，决定中央军事委员会其他组成人员的人选","；"] &&
      groups.contains ["根据中华人民共和国主席的提名","，","决定","国务院总理的人选"] &&
      groups.contains ["根据国务院总理的提名","，","决定",
        "国务院副总理、国务委员、各部部长、各委员会主任、审计长、秘书长的人选"] &&
      groups.contains ["选举","中央军事委员会主席"] &&
      groups.contains ["改变或者撤销","全国人民代表大会常务委员会不适当的决定"] &&
      groups.contains ["全国人民代表大会常务委员会","不适当的决定"] &&
      groups.contains ["设立","及","其制度"] &&
      (groups.contains ["选举","国家监察委员会主任"] == (edition == .amended2018))

private def powers62In (edition : Edition) :=
  (powers.modelAt edition).bind fun model => CongressPowerSelection.derive model.expected

private def legacySelections62 :=
  [Personnel.selectionItem4.expected, Personnel.selectionItem5.expected, Personnel.selectionItem6.expected,
   Personnel.selectionItem7.expected, Personnel.selectionItem8.expected, Personnel.selectionItem9.expected]

private def legacyListed62 :=
  [ListedPowers.listedPairsItem10.expected, ListedPowers.listedPairsItem11.expected,
   ListedPowers.listedPairsItem12.expected, ListedPowers.listedPairsItem13.expected,
   ListedPowers.listedPairsItem14.expected, ListedPowers.listedPairsItem15.expected]

#guard editions62.all fun edition => (powers62In edition).any fun (actor, mode, amendment, oversight, basicLegislation, selection, listed, residual, listedAt) =>
  let personnel := if edition == .amended2018 then legacySelections62
    else legacySelections62.take 3 ++ legacySelections62.drop 4
  actor == npcOrgId && mode == .power &&
    [amendment] == LegislativePowers.constitutionalAmendmentPower.expected &&
    [oversight] == LegislativePowers.superviseConstitutionImplementation.expected &&
    basicLegislation == LegislativePowers.basicLegislationPowers.expected &&
    selection == personnel && listed == legacyListed62 &&
    [residual] == ListedPowers.residualPowerScope.expected &&
    [npcOrgId,npcscOrgId].all fun who =>
      (legacyListed62.flatten ++ [(ListedPowers.Action.change,ListedPowers.Subject.stateBudget),(ListedPowers.Action.approve,ListedPowers.Subject.standingCommitteeDecision)]).all
        fun (action, target) => [FactStatus.established,.negated,.undetermined].all fun status =>
          listedAt who action target status == ListedPowers.listed who action target status

-- 独立核对正式树输出的每个分句，不经旧职权接口拼回条件。
private def nominators62 (clause : GovernedClause CongressActions CongressDetails) :
    List (ClauseKey `nominator) :=
  clause.conditions.flatMap fun branch => branch.values.filterMap fun node =>
    node.binding.bind fun
      | .inr (.inr (.inl nominator)) => some nominator
      | _ => none

private def offices62 (clause : GovernedClause CongressActions CongressDetails) :
    List (ClauseKey `office) :=
  clause.target.values.filterMap fun node => node.binding.bind fun
    | .inr (.inl office) => some office
    | _ => none

private def personnelActions62 (clauses : List (GovernedClause CongressActions CongressDetails)) :
    List (List (ClauseKey `personnelAction)) :=
  clauses.map fun clause => clause.actions.filterMap fun
    | .inr (.inl action) => some action
    | _ => none

private def actualClauses62 :
    GovernedItem CongressActions CongressDetails (ClauseKey `delegation) →
      List (GovernedClause CongressActions CongressDetails)
  | .governed clauses => clauses
  | .openClause _ _ => []

#guard editions62.all fun edition => (powers.modelAt edition).any fun model =>
  let authority := model.expected
  let appointments := (authority.items[4]?.map (actualClauses62 ∘ Prod.snd)).getD []
  let military := (authority.items[5]?.map (actualClauses62 ∘ Prod.snd)).getD []
  (authority.items[4]?.map Prod.fst) == some "（五）" &&
    (authority.items[5]?.map Prod.fst) == some "（六）" &&
    authority.actor == npcOrgId && authority.mode == .power &&
    personnelActions62 appointments == [[⟨⟨"cn.action.decideNominee"⟩⟩], [⟨⟨"cn.action.decideNominee"⟩⟩]] &&
    appointments.map nominators62 == [[⟨⟨"cn.office.president"⟩⟩], [⟨⟨"cn.office.premier"⟩⟩]] &&
    appointments.map offices62 == [[⟨⟨"cn.office.premier"⟩⟩],
      [⟨⟨"cn.office.vicePremier"⟩⟩, ⟨⟨"cn.office.stateCouncillor"⟩⟩, ⟨⟨"cn.office.minister"⟩⟩, ⟨⟨"cn.office.commissionDirector"⟩⟩, ⟨⟨"cn.office.auditorGeneral"⟩⟩, ⟨⟨"cn.office.secretaryGeneral"⟩⟩]] &&
    personnelActions62 military == [[⟨⟨"cn.action.elect"⟩⟩], [⟨⟨"cn.action.decideNominee"⟩⟩]] &&
    military.map nominators62 == [[], [⟨⟨"cn.office.militaryChair"⟩⟩]] &&
    military.map offices62 == [[⟨⟨"cn.office.militaryChair"⟩⟩], [⟨⟨"cn.office.militaryMember"⟩⟩]]

-- 同项的两个分句有不同提名条件。第五项的主席／总理提名也不属于第六项。
#guard editions62.all fun edition => (powers62In edition).any fun (_, _, _, _, _, selection, _, _, _) =>
  match selection[1]?, selection[2]? with
  | some government, some [chair, member] =>
    let premierOnly := fun nominator : Personnel.Nominator =>
      if nominator == .premier then FactStatus.established else .undetermined
    chair == ⟨npcOrgId, .elect, .militaryChair, none⟩ &&
    member == ⟨npcOrgId, .decideNominee, .militaryMember, some .militaryChair⟩ &&
    chair.nominationEvidence premierOnly == .established &&
    member.nominationEvidence premierOnly == .undetermined &&
      government.any (fun power => power.office == .premier && power.nomination == some .president) &&
      government.any (fun power => power.office == .vicePremier && power.nomination == some .premier) &&
      government.all (·.nomination != some .militaryChair)
  | _, _ => false

-- 同一不适当判断只影响常委会决定，不扩张到预算。
#guard editions62.all fun edition => (powers62In edition).any fun (_, _, _, _, _, _, _, _, listedAt) =>
  [FactStatus.established,.negated,.undetermined].all fun status =>
    listedAt npcOrgId .change .standingCommitteeDecision status == status &&
      listedAt npcOrgId .approve .stateBudget status == .established

#guard (powers.modelAt .amended1980).isNone
#guard editions62.all fun requested => editions62.all fun supplied =>
  ((powers.retainedSyntax supplied).join).any fun tree =>
    (powers.retainedSource.evaluate requested tree).isSome ==
      ((requested == .amended2018) == (supplied == .amended2018))


private def clauseTokens62 (tree : ClauseTree CnLaw.LegalModel.ReviewTypeBinding) : List String :=
  tree.grammar.filterMap fun row =>
    match row.1 with
    | .inl text => some text
    | .inr _ => none

-- 原文字节保持不变，把第六项的选举与提名分句拆成两个同级项。
#guard ((powers.retainedSyntax .amended2018).join).any fun tree =>
  let split := tree.fold fun label (members : List (ClauseTree CnLaw.LegalModel.ReviewTypeBinding)) =>
    let reassigned := members.flatMap fun child =>
      if (String.join (clauseTokens62 child)).startsWith "（六）选举中央军事委员会主席；" then
        match child.children with
        | number :: first :: separator :: rest =>
          [RoseTree.node child.value [number,first,separator], RoseTree.node child.value rest]
        | _ => [child]
      else [child]
    RoseTree.node label reassigned
  (clauseTokens62 tree) == (clauseTokens62 split) && ClauseTree.grammar tree != ClauseTree.grammar split &&
    (powers.retainedSource.evaluate .amended2018 split).isNone

-- 保留「选举」的原文叶子，把它移到监察委职位名词内部以改变支配关系。
#guard ((powers.retainedSyntax .amended2018).join).any fun tree =>
  let misbound := tree.fold fun label (members : List (ClauseTree CnLaw.LegalModel.ReviewTypeBinding)) =>
    match members with
    | [verb, office] =>
      if String.join (clauseTokens62 verb) == "选举" && String.join (clauseTokens62 office) == "国家监察委员会主任" then
        RoseTree.node label [RoseTree.node office.value (verb :: office.children)]
      else RoseTree.node label members
    | _ => RoseTree.node label members
  (clauseTokens62 tree) == (clauseTokens62 misbound) && ClauseTree.grammar tree != ClauseTree.grammar misbound &&
    (powers.retainedSource.evaluate .amended2018 misbound).isNone

-- One address resolves one actual item, including its internal semicolon.
#guard (editionFamily.reference? .amended2018).any fun ref =>
  (article62.reviewProjection.findSource? ref (.ordinary 62) "1[1].5").any fun item =>
    item.quotation.startsWith "（五）根据中华人民共和国主席的提名" &&
      item.quotation.contains '；' && item.quotation.endsWith "秘书长的人选；"

private def moveFirstItemAddress (destination : LawSource.ArticlePosition) : ArticleProjection :=
  ⟨article62.reviewProjection.sentences.map fun row =>
    let changed := row.tree.fold fun label children =>
      let next := match label with
        | .phrase category kind =>
          let review := category.review.map fun note =>
            if note.sourceAddress == some (62, .sentence "1" 1 [1]) then
              { note with sourceAddress := some (62, destination) }
            else note
          .phrase { category with review } kind
        | other => other
      RoseTree.node next children
    { row with tree := changed }⟩

#guard (moveFirstItemAddress (.sentence "1" 1 [2])).locatedSources?.isNone
#guard (moveFirstItemAddress (.sentence "2" 1 [1])).locatedSources?.isNone
CNLAW-END-TESTS -/
