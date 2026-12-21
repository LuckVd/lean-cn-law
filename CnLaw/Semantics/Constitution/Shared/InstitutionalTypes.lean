import CnLaw.Kernel.ObjectId

/-! Data types for authored institutional clauses and their compatibility readers. -/

open CnLaw.Objects

namespace CnLaw.Semantics.Constitution.CongressComposition

/-- The two separate matters reserved by Article 59. -/
inductive ReservedElectionMatter where
  | deputyNumbers | selectionMethod
  deriving DecidableEq

end CnLaw.Semantics.Constitution.CongressComposition

namespace CnLaw.Semantics.Constitution.StandingCommitteeComposition

/-- A representation assessment checks the standard named by the source. -/
inductive RepresentationStandard where
  | eachMinority | appropriateness
  deriving DecidableEq

end CnLaw.Semantics.Constitution.StandingCommitteeComposition

namespace CnLaw.Semantics.Constitution.StandingCommitteePowers

/-- The different actions conferred on the Standing Committee by the numbered items. -/
inductive StandingCommitteeOperation where
  | enactStatute
  | amendStatute
  | supplementEnactedLawPart
  | amendEnactedLawPart
  | reviewAdjustment
  | approveAdjustment
  | superviseInstitutionalWork
  | annulStateCouncilInstrument
  | annulLocalInstrument
  | chooseCabinetNominee
  | chooseMilitaryNominee
  | decideForeignRepresentativeAppointment
  | decideTreatyAction
  | prescribeRankSystems
  | prescribeAwards
  | decideAwards
  | decideSpecialPardon
  | decideStateOfWar
  | decideMobilization
  | decideEmergencyStatus
  | interpretConstitution
  | superviseConstitutionImplementation
  | interpretStatute
  | appointAndRemoveSupervisionOfficials
  | appointAndRemoveCourtOfficials
  | appointAndRemoveProcuratorialOfficials
  | approveProvincialProcuratorAppointmentOrRemoval
  deriving DecidableEq, Repr

/-- The procedural and material qualifiers that are kept with their source branch. -/
inductive StandingCommitteeDetail where
  | enactingBody
  | congressInRecess
  | boundedRecessPeriod
  | outsideReservedLegislation
  | partialLegislativeAction
  | partialExtent
  | basicPrinciples
  | principlesOfSameLaw
  | conflictWithBasicPrinciples
  | nationalEconomy
  | socialDevelopment
  | economicAndSocialDevelopmentPlan
  | stateBudget
  | implementationOfPlanOrBudget
  | courseOfImplementation
  | makeAdjustment
  | adjustmentProposal
  | institutionalWork
  | conflictingInstrument
  | administrativeRegulation
  | stateCouncilDecision
  | stateCouncilOrder
  | localStatePowerOrgan
  | localRegulation
  | localResolution
  | nominationForThisAppointment
  | personToBeChosen
  | otherMilitaryMembers
  | supervisionDeputyDirector
  | supervisionMember
  | supremeCourtDeputyPresident
  | supremeCourtJudge
  | supremeCourtJudicialCommittee
  | supremeCourtJudicialCommitteeMember
  | militaryCourt
  | militaryCourtPresident
  | supremeProcuratorateCommittee
  | militaryProcuratorate
  | provincialProcuratorate
  | plenipotentiaryRepresentativeAbroad
  | underlyingAppointmentAndRemoval
  | foreignCounterparty
  | concludedWithForeignState
  | treaty
  | importantAgreement
  | agreement
  | approvalOfAgreement
  | abrogationOfAgreement
  | militaryPersonnel
  | diplomaticPersonnel
  | rankSystem
  | specialRankSystem
  | awardBestowal
  | nationalAward
  | nationalMedal
  | honoraryTitle
  | specialPardon
  | encounterTrigger
  | stateAsAffectedParty
  | byArmedAttack
  | armedAttack
  | mustPerformTreaty
  | internationalTreatyContext
  | preventAggression
  | aggression
  | collectivePreventionTreaty
  | qualifyingCircumstance
  | stateOfWar
  | declarationOfStateOfWar
  | nationalMobilization
  | partialMobilization
  | entireCountry
  | individualProvincialRegions
  | martialLaw
  | entryIntoEmergency
  | emergencyStatus
  | grantByCongress
  | province
  | autonomousRegion
  | directMunicipality
  | exclusionStart
  | mandatedEnactment
  | otherLaws
  | preposedLegislativeObject
  | exceptionToPower
  | prohibitedConflict
  | sameBoundLaw
  | requiredAdjustment
  | additionalApprovalClause
  | otherSpecialRanks
  | ifCircumstance
  | alternativeTriggers
  | requiredTreatyPerformance
  | collectiveInternationalPrevention
  | alternativeExtent
  | onlyDelegatedOtherPowers
  deriving DecidableEq, Repr

inductive StandingCommitteeDelegatedBasis where
  | grantedByCongress
  deriving DecidableEq, Repr

end CnLaw.Semantics.Constitution.StandingCommitteePowers

namespace CnLaw.Semantics.Constitution.PresidentialDomesticPowers

/-- The distinct domestic effects named in Article 80, including the historical replacement. -/
inductive DomesticAct where
  | promulgate | appointOrRemove | awardHonor | issuePardon | publishMartialLaw
  | announceEmergency | announceWarState | issueMobilization
  deriving DecidableEq, Repr

end CnLaw.Semantics.Constitution.PresidentialDomesticPowers

namespace CnLaw.Semantics.Constitution.StateCouncilOrganization

/-- Wording of the listed office does not assign unnamed incumbents or an exact headcount. -/
inductive SeatScope where
  | listed
  | unspecifiedNumber
  | eachDepartment
  deriving DecidableEq

end CnLaw.Semantics.Constitution.StateCouncilOrganization

namespace CnLaw.Semantics.Constitution.StateCouncilPowers

inductive CouncilOperation where
  | alter
  | appointRemove
  | approve
  | assess
  | conclude
  | decide
  | enact
  | examineAndDetermine
  | implement
  | issue
  | lead
  | manage
  | prepare
  | prescribe
  | protect
  | revoke
  | rewardDiscipline
  | safeguard
  | submit
  | train
  deriving DecidableEq, Repr

inductive CouncilDetail where
  | administrativeBody
  | administrativeMeasure
  | administrativePersonnel
  | administrativeRegulation
  | administrativeWork
  | agreement
  | allLocalLevels
  | allocation
  | autonomousCounty
  | autonomousPrefecture
  | autonomousRegion
  | autonomyRights
  | bill
  | central
  | city
  | civilAffairs
  | competence
  | county
  | culture
  | decision
  | defenseDevelopment
  | delegate
  | developmentPlan
  | duty
  | ecologicalCivilization
  | economicWork
  | education
  | emergencyStatus
  | entry
  | equalRights
  | establishment
  | ethnicAffairs
  | ethnicAutonomousAreas
  | ethnicMinorities
  | familyPlanning
  | foreignAffairs
  | foreignState
  | health
  | historicalAdministrativeSupervision
  | inappropriate
  | instruction
  | interest
  | judicialAdministration
  | lawful
  | localAdministrativeOrgan
  | localLevels
  | martialLaw
  | municipality
  | nationalEconomy
  | nationalScope
  | nonExhaustive
  | notWithin
  | order
  | other
  | overseasChinese
  | partialTerritory
  | proper
  | province
  | publicSecurity
  | publication
  | relativesOfOverseasChinese
  | returnedOverseasChinese
  | right
  | rule
  | science
  | society
  | specific
  | sports
  | staffing
  | stateAdministrativeOrgan
  | stateBudget
  | statutoryRule
  | task
  | territorialDivision
  | treaty
  | unified
  | urbanRuralDevelopment
  | within
  | work
  deriving DecidableEq, Repr

inductive CouncilDelegatedBasis where
  | legislativeGrant
  deriving DecidableEq, Repr

end CnLaw.Semantics.Constitution.StateCouncilPowers

namespace CnLaw.Semantics.Constitution.StateCouncilAccountability

/-- The addressee, two actions and conditioning legislature are independent. -/
structure AccountabilityBranch where
  addressee : CnLaw.Objects.ObjectRef
  responsibility : ObjectId
  report : ObjectId
  work : ObjectId
  recessOf : Option CnLaw.Objects.ObjectRef
  deriving DecidableEq

end CnLaw.Semantics.Constitution.StateCouncilAccountability
