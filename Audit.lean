import AMVerification
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Data.Json

/-! This audit groups declarations by Lean's recorded defining module, including
generated names and private names present in the imported environment. It emits
one JSON record per theorem, one per module, and a final summary. -/
open Lean Elab Command

run_cmd do
  let modules : Array Name := #[`AbsolutePartial, `Alternating, `Atomless, `BoundedCake, `ChildExits, `ChildGroups, `ChildHoldings, `CompileTrim, `Complexity, `Connected, `ConnectedBudget, `ConnectedCuts, `ConnectedDriver, `ConnectedFinalAudit, `ConnectedGapOrder, `ConnectedGaps, `ConnectedHoldings, `ConnectedLengths, `ConnectedOffer, `ConnectedOffers, `ConnectedPacking, `ConnectedPost, `ConnectedProtocol, `ConnectedRound, `ConnectedScale, `ConnectedSupply, `ConnectedSurvey, `ContestBatch, `ContestQuery, `CoreAssignment, `CoreAudit, `CoreBounded, `CoreDistribution, `CoreGridFacts, `CoreGridGeometry, `CorePhysicalFacts, `CorePhysicalResult, `CoreQueryCeiling, `CutterGap, `CutterGrid, `Discrepancy, `DiscrepancyHeight, `Divisibility, `ExitBranches, `ExitTests, `ExtractionAttempt, `ExtractionBalances, `ExtractionBatch, `ExtractionCustody, `ExtractionDeficient, `ExtractionDemand, `ExtractionFacts, `ExtractionFamilies, `ExtractionIndex, `ExtractionMarks, `ExtractionOrder, `ExtractionPassProof, `ExtractionPrefix, `ExtractionRegions, `ExtractionRestore, `ExtractionRestoreSound, `ExtractionScan, `ExtractionSnapshots, `ExtractionStrips, `ExtractionTables, `FourAward, `FourBatch, `FourCheapGrid, `FourCollect, `FourCommon, `FourCompactBase, `FourCompactCore, `FourCompactFinish, `FourCompactPhases, `FourCoordinates, `FourCorrection, `FourCrop, `FourDecision, `FourEndValues, `FourExternal, `FourFinal, `FourFinishChoice, `FourFinishGraph, `FourGaps, `FourGuarded, `FourInventory, `FourLeaf, `FourLedger, `FourMarks, `FourOrder, `FourPartition, `FourPhase, `FourPhases, `FourPieces, `FourProbe, `FourRotation, `FourRoundQueries, `FourRunner, `FourScan, `FourSelect, `FourSequence, `FourSets, `FourShape, `FourSnapshot, `FourStage, `FourSupport, `FourTerminalGrid, `FourTrace, `FourView, `FourWitness, `GapCount, `GapScan, `GoLeft, `GoLeftAnchors, `GoLeftBank, `GoLeftChoose, `GoLeftClose, `GoLeftCommit, `GoLeftControl, `GoLeftCoverage, `GoLeftCustody, `GoLeftDriver, `GoLeftExecution, `GoLeftFinal, `GoLeftFreeState, `GoLeftFreeTable, `GoLeftFreeze, `GoLeftGroup, `GoLeftLand, `GoLeftLaunch, `GoLeftLayout, `GoLeftLedgerInventory, `GoLeftMain, `GoLeftMove, `GoLeftPhysical, `GoLeftPool, `GoLeftPoolQuery, `GoLeftRanks, `GoLeftRefund, `GoLeftRun, `GoLeftSolvent, `GoLeftStart, `GoLeftStock, `GoLeftSums, `GoLeftTables, `GoLeftTerminal, `GoLeftTrace, `GoLeftTransaction, `Graph, `GraphExchange, `InsertRecord, `InterpolateRule, `IntervalLists, `Isomorphic, `Liabilities, `LiftScan, `LiveMarks, `Main, `MainArchive, `MainBaseBook, `MainBounds, `MainBranchProof, `MainCharge, `MainCompact, `MainCompactBudget, `MainComplete, `MainControl, `MainCore, `MainCoreChecked, `MainCutterMemory, `MainDispute, `MainFinalSweep, `MainGap, `MainGapLog, `MainGoLeftAPI, `MainHeadroom, `MainHeld, `MainInactive, `MainPermanent, `MainPrefix, `MainPrefixTree, `MainRestart, `MainRounds, `MainScheduleCost, `MainScheduleProof, `MainSnapshots, `MainState, `MainSweep, `MainSweepAll, `MainTests, `MainUnit, `MainWitness, `MarkWindow, `MarkedGeometry, `Obstructions, `OperationalConnected, `OperationalCost, `OperationalSharp, `OperationalSweep, `OperationalTrace, `Ownership, `PaperCounting, `Physical, `PhysicalTarget, `PoolTables, `Proportional, `QueryContinuation, `QueryPost, `RawValuation, `RecordQuery, `RecordState, `RecordTree, `RecordTrim, `RelativeConnected, `RelativeCore, `RelativeCosts, `RelativeSweep, `Reserve, `ReserveExit, `ReserveTable, `ResidueGrid, `ResidueLift, `ResidueMass, `ResidueProgram, `ResidueQueries, `ResidueTable, `RootMeasured, `RootRecords, `Selfridge, `SelfridgeAlloc, `SelfridgeBlocks, `SelfridgeChoiceProof, `SelfridgeGeometry, `SelfridgeLeaf, `SelfridgeQueries, `SelfridgeScraps, `SelfridgeValues, `SelfridgeVerified, `SubCoreActual, `SubCoreAdmission, `SubCoreAdvance, `SubCoreBinding, `SubCoreBudget, `SubCoreChanges, `SubCoreChild, `SubCoreConfig, `SubCoreContinuation, `SubCoreEntry, `SubCoreExpand, `SubCoreFinish, `SubCoreFirst, `SubCoreGood, `SubCoreGuard, `SubCoreLast, `SubCoreLoop, `SubCoreLoopStart, `SubCoreMachine, `SubCoreMargins, `SubCoreOutsider, `SubCorePhysical, `SubCorePositions, `SubCorePrices, `SubCoreProgram, `SubCoreProgress, `SubCoreRoster, `SubCoreRound, `SubCoreScan, `SubCoreSemantics, `SubCoreSigned, `SubCoreStageShape, `SubCoreTransfer, `SuffixCut, `Target, `Trimming, `WitnessComplete, `WitnessMarkingRow, `WitnessMeasures, `WitnessOpening, `WitnessPopulation, `WitnessPreference, `WitnessQueryCost]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let selected : Std.HashSet Name := .ofList modules.toList
  let env := (← getEnv).setExporting false
  let moduleNames := env.header.moduleNames
  for m in modules do
    unless moduleNames.contains m do
      throwError "unimported audit module {m}"
  let owned : Array (Name × Name) := env.constants.fold (init := #[]) fun acc n _ =>
    match env.getModuleIdxFor? n with
    | none => acc
    | some idx =>
      let m := moduleNames[idx.toNat]!
      if selected.contains m then acc.push (m, n) else acc
  let ordered := owned.qsort fun x y =>
    if x.1 == y.1 then Name.lt x.2 y.2 else Name.lt x.1 y.1
  let mut totalTheorems := 0
  let mut failures := 0
  for m in modules do
    let mut seen := 0
    let mut theorems := 0
    for (owner, n) in ordered do
      if owner == m then
        seen := seen + 1
        let some info := env.find? n | throwError "unresolved project declaration {n}"
        let axs ← Lean.collectAxioms n
        let unexpected := axs.filter fun ax => !allowed.contains ax
        let isAxiom := match info with | .axiomInfo _ => true | _ => false
        let isTheorem := match info with | .thmInfo _ => true | _ => false
        if isAxiom || !unexpected.isEmpty then
          failures := failures + 1
          IO.println <| (Json.mkObj [("kind", "failure"), ("module", toJson m),
            ("name", toJson n), ("axiomDeclaration", toJson isAxiom),
            ("unexpected", toJson unexpected)]).compress
        if isTheorem then
          theorems := theorems + 1
          IO.println <| (Json.mkObj [("kind", "theorem"), ("module", toJson m),
            ("name", toJson n), ("axioms", toJson axs)]).compress
    totalTheorems := totalTheorems + theorems
    IO.println <| (Json.mkObj [("kind", "module"), ("module", toJson m),
      ("declarations", toJson seen), ("theorems", toJson theorems)]).compress
  IO.println <| (Json.mkObj [("kind", "summary"), ("modules", toJson modules.size),
    ("declarations", toJson owned.size), ("theorems", toJson totalTheorems),
    ("failures", toJson failures)]).compress
  unless failures == 0 do
    throwError "axiom audit rejected {failures} project declarations"
  unless totalTheorems > 0 do
    throwError "axiom audit found zero project theorems"

