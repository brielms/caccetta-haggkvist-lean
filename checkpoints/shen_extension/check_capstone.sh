#!/usr/bin/env bash
# Run from the lean-ch repository root.
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"

replay_capstone() {
  local base="${CH_FRONTIER_DIR:-.lake/ch-frontier}"
  mkdir -p "$base"
  local receipt
  receipt=$(mktemp -d "$base/replay.XXXXXXXX")
  local log="$receipt/Capstone.log"
  local status=0
  CH_CATALOG_TRACE_FILE="${CH_CATALOG_TRACE_FILE:-$receipt/catalog.trace}" \
    lake env lean checkpoints/shen_extension/Capstone.lean 2>&1 | tee "$log" || status=$?
  if ((status != 0)); then
    if python checkpoints/shen_extension/report_family_frontier.py "$log" > "$receipt/frontier.tmp"; then
      mv "$receipt/frontier.tmp" "$receipt/frontier.json"
      echo "Exact open contexts indexed in $receipt/frontier.json"
    else
      rm -f -- "$receipt/frontier.tmp"
      echo "Check the Lean diagnostics in $log" >&2
    fi
  fi
  echo "Lean replay log in $log"
  return "$status"
}

if [[ ${1:-} == --replay ]]; then
  replay_capstone
  exit
fi

# Compile one checkpoint file to its .olean unless it is already up to date.
# module_keys.py gives each file a key over its source, its project imports,
# the toolchain and the manifest; the key of the last good compile is kept
# beside the .olean. An unchanged key means the same inputs, so the file is
# skipped. Set CH_REBUILD=1 to compile everything.
declare -A ch_key=()
while read -r key_path key_value; do
  ch_key[$key_path]=$key_value
done < <(python checkpoints/shen_extension/module_keys.py | tr -d '\r')
compiled=0
skipped=0
compiled_files=()
build_start=$SECONDS

# On GitHub Actions, report results as check-run annotations, which anyone can
# read through the public API without signing in (job logs need credentials).
# Annotation text must escape %, CR and LF; properties also escape : and ,.
ci_escape() { local s=${1//%/%25}; s=${s//$'\r'/%0D}; printf '%s' "${s//$'\n'/%0A}"; }
ci_summary() { [[ -n ${GITHUB_STEP_SUMMARY:-} ]] && printf '%s\n' "$1" >> "$GITHUB_STEP_SUMMARY" || true; }
ci_failed=
ci_lean_error() {
  local src=$1 log=$2 line msg
  # Lean prints `<file>:<line>:<col>: error: <message>`; take the first one.
  line=$(grep -m1 -E '^[^ ]+:[0-9]+:[0-9]+: error' "$log" || true)
  if [[ $line =~ :([0-9]+):[0-9]+:\ error:?\ ?(.*)$ ]]; then
    msg=${BASH_REMATCH[2]}
    line=${BASH_REMATCH[1]}
  else
    msg=$(grep -m1 -v '^[[:space:]]*$' "$log" || echo "lean exited with an error")
    line=1
  fi
  msg=${msg:0:300}
  echo "::error file=$src,line=$line,title=Lean::$(ci_escape "$msg")"
  ci_summary "**Lean error** in \`$src\` line $line: $msg"
  ci_failed=1
}
if [[ -n ${GITHUB_ACTIONS:-} ]]; then
  # Any other failing command (for example a `lake build`) gets one annotation too.
  trap '[[ -n $ci_failed ]] || echo "::error title=check_capstone.sh::command failed at line $LINENO: $(ci_escape "$BASH_COMMAND")"' ERR
fi

compile() {
  local src=$1
  local out=".lake/build/lib/lean/${src%.lean}.olean"
  local key=${ch_key[$src]:-}
  if [[ -z $key ]]; then
    echo "No content key for $src" >&2
    return 1
  fi
  if [[ -z ${CH_REBUILD:-} && -f $out && -f $out.key && $(<"$out.key") == "$key" ]]; then
    skipped=$((skipped + 1))
    return 0
  fi
  rm -f -- "$out.key"
  mkdir -p "$(dirname "$out")"
  if [[ -n ${GITHUB_ACTIONS:-} ]]; then
    local log status=0
    log=$(mktemp)
    lake env lean -o "$out" "$src" > "$log" 2>&1 || status=$?
    cat "$log"
    if ((status != 0)); then
      ci_lean_error "$src" "$log"
      return "$status"
    fi
  else
    lake env lean -o "$out" "$src"
  fi
  printf '%s' "$key" > "$out.key"
  compiled=$((compiled + 1))
  compiled_files+=("$src")
}

# After a good build on GitHub Actions: one notice with the count and time, and
# one listing the public theorems whose axioms a `#guard_msgs` check pinned in
# the files compiled this time.
ci_report() {
  [[ -n ${GITHUB_ACTIONS:-} ]] || return 0
  local elapsed=$((SECONDS - build_start)) src names=()
  echo "::notice title=Compiled::$compiled new files in ${elapsed}s ($skipped up to date)"
  ci_summary "Compiled $compiled new checkpoint files in ${elapsed}s; $skipped were up to date."
  for src in "${compiled_files[@]}"; do
    # A guarded check is a `#guard_msgs` line followed by `#print axioms <name>`.
    while read -r name; do
      names+=("$name")
    done < <(grep -A1 '^#guard_msgs' "$src" | sed -n 's/^#print axioms[[:space:]]\+\([^[:space:]]\+\).*/\1/p')
  done
  if ((${#names[@]})); then
    local list
    list=$(printf '%s, ' "${names[@]}")
    list=${list%, }
    echo "::notice title=Axioms::$(ci_escape "${#names[@]} guarded theorems use no axioms beyond [propext, Classical.choice, Quot.sound]: ${list:0:900}")"
    ci_summary "Guarded theorems with no axioms beyond [propext, Classical.choice, Quot.sound]: $list"
  fi
}

lake build LeanCH.BR.BRWeightedInverseTransport LeanCH.BR.BRWeightedBallExit LeanCH.BR.BRFiniteWalk LeanCH.BR.BRFiveCutoff OAI.Combinatorics.SecondNeighborhood.Main LeanCH.BR.BRWeightedUnitCoreExtension LeanCH.BR.BRWeightedFoldBoundary LeanCH.BR.BRWeightedCycleStructure LeanCH.BR.BRWeightedExtremalCompetitors LeanCH.BR.BRDeficiencyRigidity LeanCH.BR.BRWeightedOutUniformSaturation LeanCH.BR.BRWeightedRetainedHeadTransfer LeanCH.BR.BRDonorWalks LeanCH.BR.BRRegionCycle LeanCH.BR.BRCirculantReturnCapacity
# LeanCH modules used by the script-compiled checkpoints.
# Building them here makes the checkpoint sequence work on a fresh checkout.
lake build \
  LeanCH.BR.BRHalfBallWindow LeanCH.BR.BRTwoBallEquality \
  LeanCH.BR.BRWeightedThirdExterior LeanCH.BR.BRWeightedPressureFrontier \
  LeanCH.BR.Triangle24 LeanCH.BR.BRRichMissGeometry LeanCH.BR.BRTightCycleReversal \
  LeanCH.BR.BRWeightedStrictAtomFloor LeanCH.BR.BRUnitCoreExtensionGeometry \
  LeanCH.BR.BRWeightedExtremalExchange LeanCH.BR.BRWeightedNativePressureRepair \
  LeanCH.BR.BRFiniteSimplexAlternative LeanCH.BR.BRWeightedSplitTransfer \
  LeanCH.BR.BRq5All LeanCH.BR.BR96 LeanCH.BR.BR37Z LeanCH.BR.BR37 \
  LeanCH.BR.BRq3FSE4 LeanCH.CompromiseNine LeanCH.CompromiseTenTwoException \
  LeanCH.BR.BRCompletionConflict LeanCH.BR.BRWeightedExactRepairProfile
mkdir -p .lake/build/lib/lean/checkpoints/shen_extension/dot_tensor_research
for module in CommonTensorClosure ThirdStrip PrefixTensor ThirdStripEndpoints DotTwoPassShellTransport_20261117 FourthStrip FourthStripFlat FourthStripTop DotClonePairCompletion_20261118 DotFourthSourceAdapters_20261118 DotFourthPrefixQuadratic_20261118 DotFourthStripClosure_20261118 StripTransfer ContainerTransfer RectangleTransfer LabelledReachTensor CommonSuccessorTensor NearTotalTensor FifthStrip FifthStripEndpoints FifthStripIteration FifthStripCommonSuccessors MixedCloneTensor FifthStripMixedClone VariableCutoff VariablePaidTensor ShellTrafficTensor SixthStripTraffic FirstDeficientTensor CumulativeDeficitTensor SharedHeadTriangle SharedHeadEndpoints MinimalCutReturns RecursiveCutTransitions TerminalTransport CutReturnIncidence SharedHeadFeedback SharedHeadNonedges SharedHeadPairTransfer TransitionGraph InducedPrimeTransition CircularPhaseTransition CenterTableTransition DeleteRepairUnlock dot_tensor_research/DotFullReturnCut_20261118 CenterTablePaidReturn TransversalExchange ParentIntersection RootedKernelTransition SeymourTransition ReachTransition MinimumOrderProfile dot_tensor_research/DotKernelSharedHead_20261118 TightCycleSuccessor TightRowLink TightRowCapstone HalfRowsSink SecondNeighbourTransport UnitRowPacking PuncturedSeymourBank BankReturnRectangles FiveParentDeletion FiveParentPayment FiveParentEndpoint WeightedHost TransitionClosure TransitionClosureStatic RecursiveDeficitLevels RecursivePackingFrontier RecursivePrivateCompletion BlockSlack IrregularBlockPacking HalfRowsThree HalfLawSupply TightProfileGeneral UnitStateBoundary PrivateCompletionOrder dot_tensor_research/DotOriginalStarReturn_20261118 OneHeadHeavyRows OneHeadPivotLoops UnitBatchComponents PivotLoopNativeOrder PivotTriangleContraction TwoReplacementContraction TwoReplacementNearMiss ClosedHeadIntersection RecursiveHeadTransition FourLabelRecursiveHost SponsoredHeadPool FreeSecondHeadGap UnitLoopCapstone DenseArcRectangle DenseArcPayment RecursiveFourReturns ColumnBlockerEscape DistinctUnmatchedRows ColumnRecurrence RadiusColumnRecurrence ThresholdReturn WeightedColumnEscape FourReturnEscape PaidLayerDescent CommonExitReplacement RootFourCyclePacking TwoBankDescent CoverBankRecurrence RemoteBankDeletion SeparatedReturnBank ReturnBankOrder RootFirstArcReturns FirstArcRecurrence DisjointRootFourCycles PuncturedRootReturns BankDescentFrontier ReturnArcRecurrence CutoffDegreeRank ShortestCyclePacking ShortestCycleClasses ShortestCyclePeeling ShortestCycleDescent RootedCycleLayers CoreExchange CycleClassFrontier ClassParentBanks SaturatedCycleClasses ShortestCycleWeights WeightedOneVertexSplit WeightedSplitInduction TrianglePunctureClass TriangleMinimumPuncture MinimumPunctureIncidence PunctureDualExtension PunctureCycleLoop PunctureFrontier CycleSquareTensor CycleSquareBalance SquareFiberPressure MarkedSquareFrontier AnchoredShiftFlow ShortestCycleFiberModule AnchoredExteriorColumn MinimumRootColumn AllCutoffPacketEscape RootedSplice PunctureBypass PunctureWeightCoverage PuncturedDistance PunctureReceiverFrontier MandatoryTwoStep ComparableColumnCut LightColumnPacking TwoSidedPuncture LayeredPathCertificate ShortestReturnCertificate EqualColumnRepair JointBlockerCycle MultiPivotRepair MandatoryExcursion BlockerHeadRouting ConsecutiveBlockerPool RoutedPoolEscape MinimumPairEscape PairEscapeTransition PairWithdrawal ClassPunctureRecurrence MarkedCyclePeeling FirstPacketBarrier CriticalCycleFamily PrivateArcEndpoints TwoCycleTransfer JointCycleFamilyBarrier PaidCycleFamilyOrbit TransferHeadChoices CyclePhaseFork ProtectedHeadPayment CycleWithdrawal NativePaidHeadFork GlobalFamilyDual RecipientBalance CycleFanDistance CycleSlotOrbit EqualizerTransfer PairedFamilyLoop FullCycleTransfer FullFamilySchedule RecurrentRecipient ShortSplitExterior PairingPressure OpposedPairPrices ChargedLabelOrbit PunctureLawMixture PunctureParentFlow PunctureDiscrepancy DisjointCutCapacity OpposedExteriorCapacity PunctureFlowCapstone CanonicalCycleLaw ResidualRepairOrbit ClosedArcDrift PaidArcTrajectory TwoCutReplacement TwoCutParentBanks TwoCutVariation RawTransferBill ChargedRepairFiber RawRepairAlternative CoupledArcTrajectory FlatChildClosure FlatChildExchange FlatExchangeCycle FlatExchangeIntervals FlatExchangeChain FlatExchangeOverlap FlatExchangeTriangle FlatOrbitSaturation FlatPairedExcursion FlatReturnLayers FlatMinimumExterior FlatBankRectangle FlatTightTraffic FlatTransientReturn FlatOverlapDescent FlatCycleFamilyCompletion FlatPairCover CycleCoverWeights UniversalSlackPair SlackPairOrbit SlackBoundaryBanks StoppedParentHall FiniteHorizonHall CyclePortMatching CyclePortCollision CyclePortNative NativeSharedSegment PinnedReturn CoupledSegmentPorts SharedArcExpansion SharedArcGrid NativeCycleConnectivity SharedArcBarrier SharedArcInduction SharedArcBudget SharedArcAffordablePaths SharedArcMinimalPacket SharedArcPacketPrices SharedArcPacketReturns SharedArcPacketDescent SharedArcTailExchange SharedArcComponentExchange SharedArcFlatResponse SharedArcFlatCut SharedArcFlatChain SharedArcCover SharedArcFlatArithmetic InverseOffDiagonal InversePacketDeletion SharedArcStrictParent PacketDeletionProfile SharedArcReachMargin SharedArcSingleCorridor PacketCompression SharedArcCompression PacketReturnMass OneExchange SharedArcExchangeReturn PacketLoopElimination PacketLoopTest SharedArcLoopTest SharedArcLoopClosure SharedArcPivot SharedArcPivotPaths SharedArcPunctureExpansion SharedArcIntervalPuncture SharedArcProductReach SharedArcPivotLoopSums SharedArcPivotChoice SharedArcPivotDetour SharedArcPivotSpread StrictSubgraphInverse SharedArcFlatBudget SharedArcPivotGate SharedArcPivotFold SharedArcCleanRecurrence StrictReturnLayers PairedReturnCuts ForwardShortcutLayers ForwardMerge RankedMerge TwoReceiverIntersection SharedArcFlatTransport IntervalArcRecurrence TriangleIntervalResponse SingleArcReturnProfile SingleArcNeighbourWitness SingleArcAlternative PuncturedSquareRoles MinimumOrbitEscape TriangleReachableRoles MarkedRolePayment; do
  compile "checkpoints/shen_extension/$module.lean"
done
exchange_dir=checkpoints/puncture_law_20261119
mkdir -p ".lake/build/lib/lean/$exchange_dir"
compile "$exchange_dir/FlatExchange.lean"
compile "checkpoints/shen_extension/SingleArcDoubleExchange.lean"
for module in PunctureLaw DeckFactorization HeirExit HeirRound HeirLaw RehomeExits ClosedSetExit; do
  compile "$exchange_dir/$module.lean"
done
for module in SingleArcModuleBoundary SingleArcSwitchSign SingleArcPunctureSign SingleArcLocalSignExample SharedArcPivotMerge StrictFlatSubsetMerge StrictMergeSignControl SingleArcTensorMerge FlatPeelReach ReachInversePrices PunctureWalkCertificate OneStepColumnMerge EndpointLayerWitness ReturnRowPrices EndpointLayerControl SingleArcResidualSource SingleArcHeirMidpoint SingleArcMidpointSign SingleArcCycleParents SingleArcCycleControl SingleArcCyclePrices SingleArcCyclePivot SingleArcCycleHead SingleArcCycleBalance BalancedSecondNeighborhood SingletonSecondNeighbors SingleArcCycleSlope SingleArcCycleSparse CycleHitMass SingleArcCommonTilt SingleArcCommonParent CommonParentRepair CornerResidualJoint CornerHeadRecurrence CornerBlockPayment CornerBlockExchange CornerBlockSubstitution CornerBlockInterval CornerBlockRegular CornerBlockTower CornerTowerPayment; do
  compile "checkpoints/shen_extension/$module.lean"
done
for module in PairedArcAudit CommonParentHeadRepair CommonParentReplay CommonParentEndpointPath CommonParentEndpointReplay EndpointPrivateRows; do
  compile "checkpoints/shen_extension/$module.lean"
done
pair_dir=checkpoints/pair_tilt_20261119
mkdir -p ".lake/build/lib/lean/$pair_dir"
for module in PairTilt DeadExitInterval TwoExitBlockers; do
  compile "$pair_dir/$module.lean"
done
for module in PortParentInvariant LabelledLeakageCapacity LabelledLeakageControl SoleExitWeightGap TwoExitOverlapCap TwoHeadRepairLanes TwoHeadRepairReplay TwoHeadRepairReroot OneParentReroot RerootTerminalRows TwoHeadForcedMiss ParentReturnDeposit TwoParentWithdrawalDual TwoParentReturnPivot TwoParentOpposedBanks TwoParentOldWeight TwoParentReturnCapacity SparseParentDual NativeReturnAccounts TwoParentReverseCharge ReturnSponsorMass MissedFreshCut LateTargetReach ReturnTargetReach ReturnTargetCycles CrossValueOmissions ReturnCycleOmissions ReturnSuffixCover OmittedCycleProgress RestorationAtGate SharedExitReturn MenuEscapeGrowth LastArcGatePayment LastArcPriceTransport LastArcCompetitor LastArcDistanceConflict LastArcSeparatorSink LastArcMergePayment LastArcReturnMenu LastArcHeadDeposit LastArcMenuPayment CycleSpread EndpointBills ThirdPrice DepositTrace AttachmentLaws BoundaryReceiverWitness ReceiverMixture ReceiverRetry ReceiverRetryMerge ReceiverTwoLoss ReceiverBank CorridorOriginalBills ReceiverBankPrice ReceiverSharedBank IndependentReturnGeometry ReturnIncidenceAntichain CHRootExclusions CHRuleCatalog CHExitSuppliers CHContextCatalog; do
  compile "checkpoints/shen_extension/$module.lean"
done
compile "$pair_dir/SwappedParentRoom.lean"
for module in EvenCutoffDescent OneLossCutoffDescent LastArcParameterControls CutoffCapstoneEntry TwoHeadAncestorReplay FeederPrivateHeadDescent FeederPrivateHeadRepair FeederProtectedReceiver FeederDegreeSignature FeederComparisonClosure FeederCyclePeriod FeederReceiverMultiplicity FeederCycleSpill FeederJoinedComparisons FeederNativeDirections FeederRetainedIncidence FeederStrictReplay; do
  compile "checkpoints/shen_extension/$module.lean"
done
# Fixed-degree endpoint files, in dependency order.
lake build LeanCH.BR.BRHighPairGrowth LeanCH.BR.BRHighTwoPredecessor LeanCH.BR.BRNearBoundaryRows LeanCH.BR.BRsubTripleLayers LeanCH.BR.BR96 LeanCH.BR.BR45KillC LeanCH.BR.BRAcyclicPair
degree_dir=checkpoints/shen_extension/dot_tensor_research
degree_modules=(
  DotDegreeSevenQ8_20261121
  DotDegreeSevenQ7Mixed_20261121
  DotDegreeSevenQ7EndpointProfile_20261121
  DotDegreeSevenQ7EndpointProfileUnique_20261121
  DotDegreeSevenQ7PrefixTwinBudget_20261121
  DotDegreeSevenQ7RecipientPacking_20261121
  DotDegreeSevenQ6Growth_20261121
  DotDegreeSevenLowCutoffs_20261121
  DotDegreeSevenQ5Order33_20261121
  DotTightParentCarrier_20261118
  DotDegreeSeven_20261121
  DotDegreeSevenFourEndpoints_20261121
  DotDegreeSevenQ4LocalGuarded_20261121
  DotDegreeSevenQ5Prefix_20261121
  DotDegreeSevenQ5BankGeometry_20261121
  DotDegreeSevenQ5SpillGeometry_20261121
  DotDegreeSevenQ5Charges_20261121
  DotDegreeSevenQ5SameBank_20261121
  DotDegreeSevenQ5EscortMultiplicity_20261121
  DotDegreeSevenQ4Multiplicity_20261121
  DotDegreeSevenQ5EscortFrames_20261121
  DotDegreeSevenQ4GuardPayment_20261121
  DotDegreeSevenQ4LocalTransport_20261121
  DotDegreeSevenQ6Order41Profile_20261121
  DotDegreeSevenQ6Order42Budget_20261121
  DotDegreeSevenQ4Order28Budget_20261121
  DotDegreeSevenQ4SameBank_20261121
  DotDegreeSevenQ4Order28Assembly_20261121
  DotDegreeSevenQ4EndpointVerified_20261121
  DotDegreeSevenThreeEndpoints_20261121
  DotDegreeSevenQ6SpillBanks_20261121
  DotDegreeSevenQ6EndpointConstructors_20261121
  DotDegreeSevenQ6EndpointAssembly_20261121
  DotDegreeSevenQ6EndpointCyclic_20261121
  DotDegreeSevenQ6EndpointAcyclic_20261121
  DotDegreeSevenQ6EndpointNative_20261121
  DotDegreeSevenQ6EndpointFinal_20261121
  DotDegreeSevenTwoEndpoints_20261121
  DotDegreeSevenQ7PackedEndpoint_20261121
  DotDegreeSevenQ5BankPacking_20261121
  DotDegreeSevenQ5Order34_20261121
  DotDegreeSevenQ5EscortBudget_20261121
  DotDegreeSevenQ5EscortMultiplicityFull_20261121
  DotDegreeSevenQ5EndpointAssemblyFrames_20261121
  DotDegreeSevenQ5EndpointAssembly_20261121
  DotDegreeSevenQ5BankPropagation_20261121
  DotDegreeSevenQ5EndpointSeam_20261121
  DotDegreeSevenQ5ExactSupport_20261121
  DotDegreeSevenQ5ExactCarriers_20261121
  DotDegreeSevenQ5ExactReturnBank_20261121
  DotDegreeSevenQ5ExactLayers_20261121
  DotDegreeSevenQ5ExactSeven_20261121
  DotDegreeSevenQ5ExactGoodSpill_20261121
  DotDegreeSevenQ5ExactGoodReturn_20261121
  DotDegreeSevenQ5ExactSixShape_20261121
  DotDegreeSevenQ5EndpointAssemblyAcyclic_20261121
  DotDegreeSevenQ5EndpointAssemblyNoSink_20261121
  DotDegreeSevenQ5ExactEndpoint_20261121
  DotDegreeSevenQ5EndpointAssemblyFinal_20261121
  DegreeSevenVerified_20261121
  DotDegreeSixQ4EscortTransfer_20261121
  DotDegreeSixQ5Local_20261121
  DotDegreeSixQ5Floors_20261121
  DotDegreeSixQ5Bank_20261121
  DotDegreeSixQ5Budget_20261121
  DotDegreeSixCapstone_20261121
  DotDegreeSixVerified_20261121
  SingleOmissionPacking
  DiagonalEight
)
for module in "${degree_modules[@]}"; do
  compile "$degree_dir/$module.lean"
done
compile "checkpoints/shen_extension/SevenDegreeCapstoneEntry.lean"
compile "checkpoints/shen_extension/TightBankDegreeTransfer.lean"
compile "checkpoints/shen_extension/VerifiedDegreeFrontier.lean"
prefix_modules=(
  DotDegreeEightFrontier_20261121
  DotDegreeSevenQ7EndpointProfileTraits_20261121
  DotDegreeSevenQ7EndpointProfileBasins_20261121
  DotDegreeSevenQ7EndpointProfileBudget_20261121
  DotDegreeSevenQ7EndpointProfileOmissions_20261121
  DotDegreeSevenQ7EndpointProfileActive_20261121
  DotDegreeSevenQ7EndpointProfileClose_20261121
  DotDegreeSevenQ7GrowthProof_20261121
  DotDegreeSevenQ7GrowthProofSingleton_20261121
  DotDegreeSevenQ7EndpointProfileCapstone_20261121
  DotDegreeEightPairCover_20261121
  DotDegreeEightMoments_20261121
  DotDegreeEightGram_20261121
  DotDegreeEightOrder51_20261121
  DotDegreeEightNarrowed_20261121
)
for module in "${prefix_modules[@]}"; do
  compile "$degree_dir/$module.lean"
done
compile "checkpoints/shen_extension/PrefixOrderFrontier.lean"
compile "$degree_dir/PhysicalBankRouting.lean"
for module in CycleExteriorPacking ParentCutPacking PrefixDegreeGrowth RecursivePackingRules CHForwardCatalog; do
  compile "checkpoints/shen_extension/$module.lean"
done
compile "$degree_dir/DegreeEightParentCuts.lean"
compile "checkpoints/shen_extension/ParentCutFrontier.lean"
compile "checkpoints/shen_extension/PackingForwardRules.lean"
compile "$degree_dir/DegreeEightPaperInterface.lean"
lake build LeanCH.BR.CH.Side.ScFinsetEnumeration
for module in OneSpareGrowth OneSpareTurns OneSpareBankPacking SharedSuccessorEquality PrivateHeadClone OneSpareTightRow OneSpareBoundary OneSpareForwardRules OneSpareBoundaryForward LocalBallTransfer GuardedLayerGrowth GuardedMixedOrder LightRowRadius SharedLayerBarrier BankReachTransfer SharedBankLedger ChildAncestorPairs GuardedFamilyRules GuardedDegreeFrontier CHFamilyDeclarations CHFamilyWorklist FamilyLoopLedger MixedFragmentEscape HeadSlotRules PeriodicDebit RootFamilyEntry FreshMenuExitRules RankedExteriorParents RankedCommonBank RankedHeadChoices RankedArcMenus RankedUnitWindow RankedMenuThreshold RankedNativeContraction RankedContractionEntry RankedUnitDescent RemoteHeadRectangle RankedLiveSources RankedContractionReplayTest MarkedRepairReplayTest WakeAfterPremiseTest; do
  compile "checkpoints/shen_extension/$module.lean"
done
for module in RemoteParentPacking FundedCascade NativeCascade BypassRepair BypassDegreeDescent BypassBankReplay BypassCloneCover BypassTwoStepRow JointShortcut JointShortcutReplay SharedParentFirstHops BackwardBallBank LoneRow LoneRowCatalog WeightedJoint InsertionTests WeightedJointCatalog InsertionTestCatalog RetainedMixedCapacity RetainedRadiusLayers MinimalPowerDescent MinimumDegreeFrontier TopOvershootProfiles BoundaryHub NativeDistance AnchoredDebt ShortfallBridge RootRegularBridge ShortfallBankReplay ReachLedger ReachLedgerCatalog StrictCount ParentBankPeel SignatureRestoration BankExitRanks ReachDescentCatalog RegularFirstLayer MixedRadiusCompletion SharedHeadSuppliers StrictPairBanks FifthStripLedger ReachCompletionCatalog ReverseReachPayment ReachSlotMatching PricedReachAssignments ParentReachCapacity ReservedReachDebt OldCorridorCapacity GuardedProfileBudget InheritedProfileWindow RetainedLayerCapacity RetainedLayerOrders ConsecutiveShellBanks FullRowEscape ShellBankOrders EqualShellEscape SecondShellClasses CycleRowMultiplicity ShellCycleSupply EqualShellRows ShortCycleBalance ShellProfileCapacity BalancedShellOrder SinkReturnAncestors SinkLayerWindow SinkTransit EqualLayerTransit RootLayerTransit FullRowsOnShortestCycle CyclePrefixGrowth OneOmissionSinkBank OneOmissionTransit OneOmissionExpansion RetainedShellScores WidePrefixCapacity WideShellOrder ExpandedBankRows MixedBankSupply MixedShellUniform ClosedHeadBank ReturnBankEscape SinkBankReturn UniformSinkExclusion ThinRowTurn CommonBankPath UniformShellTurn UniformProfileCapacity SymmetricUniformProfile PhysicalCycleStock PhysicalCycleStockShells PhysicalCycleStockOrigins PhysicalCycleStockReplay PhysicalCycleStockDag PhysicalCycleStockFullLayers PhysicalCycleStockOverlap PhysicalCycleStockClassLedger PhysicalCycleStockMiddle PhysicalCycleStockPrimary PhysicalCycleStockChain PhysicalCycleStockAnchors PhysicalCycleStockWitnessReplay SecondaryCycleCohort MixedBankPayments CycleLayerTransport MixedBankScore MixedBankProfile WideBankEscape EqualMixedShells TallBankTransfer TallBankTransferBudget TallBankTransferReplay TallBankTransferFibre TallBankTransferStrong TallBankTransferWitness TallBankTransferStrongReplay TallBankTransferWitnessReplay RecipientUnionAudit RecipientUnionReplay SparseCycleReturns OneSpareCycleBudget OneSpareShellEscape ExtremalSinkReturn SingleOmissionOrigin SingleOmissionPartition BoundaryOneOmission BoundaryPrefixRank MixedRadiusPrefix OddBoundaryLayers OddShellOrder DiagonalShellTransfer TerminalLayerReturns ShellTransferCatalog ShellBankFrontier CyclicFirstLayer ProfileSinkReturns UniqueSinkReturnCapacity SinkDepthCover LowShellCycleSelection LowShellWholeCycle LowShellRecovery CycleClaimLedger AcyclicClaimPayment SharedCycleContacts UnpaidCycleClaims MarkedCycleDeficit WeakBankCompression CycleDeficitReplay CommonBankCapacity ExclusiveRouteCapacity RoutedCycleLedger GlobalCycleDeficit WidePrimaryReceipt CyclePaymentSchedule ReturningSinkBudget WideShortCycleExit WideMiddleBank WidePrimaryPayment NarrowPrimaryFrontier FullPrimaryPayment FullPrimaryComplete MeasuredCycleBudget ProperPrimaryFrontier ShortShellPayer CompleteBankScore SecondShellTransfer ShortShellSwitchReplay SwitchFamilyEntry ResidualShellDebt SwitchBooking SecondaryBookingBill SecondaryBookingPayment RoutedAccountBalance BookedSecondaryRoute BookedPrimaryArrivals SparseBankGate MixedPayerMark MixedPayerEntry CohortBalance MixedContactBill ContactBallShrink SharedExceptionGuard MixedOmissionPayment OmissionFamilyEntry MixedClaimTransfer MixedResidualDebt RecoverRoutedStock RecoveredCyclePayment TransferFamilyEntry PartialRouteSupply SimultaneousShellPayments RemainingPayerEntry FirstCyclePrefixPrice ShortFirstStock ShortFirstRecovery ExceptionalFirstBill BookedShortPrice ShortFirstFrontier TwoLayerParentCapacity ShortLargeSecondEscape MarkedMiddlePrice PureMiddleFrontier PureMiddleEntry FedMiddleTiers UniqueMiddleClaim MiddleReturnBudgets SameExteriorMiddle SameExteriorPayment CompleteWidthFrontier CompleteAccount CompleteAccountEntry ArrivalParentReserve CompleteArrivalBill PayIncomingAccounts DirectAccountEntry SecondHeadReturnGate ExteriorSinkContacts ExteriorSinkClaims ExteriorSinkPayment CyclicExteriorEntry PrefixReturnSize StrongDirectBudget OneExtraSecondShell PrimaryShellEntry SharedShellSuccessor PrimaryContactBudget FullSuccessorContact PrimaryContactClosure PrimaryContactSearch ProjectedQuotaTransfer SymbolicQuotaSweep QuotaProjectionReplay QuotaBankPromotion MixedDeletionCover QuotaLibraryPromotion FragmentScoreEquality PuncturedFragmentBudget FlatFragmentReplay FragmentHeadTransfer InheritedHeadBudget UniformFragmentFamily UniformPowerReplay PowerReceiverBudget LastShellRetention RenewedFragmentBudget RenewedShellExit FragmentTransitionCatalog OpposedPowerRows NativePowerBank NativeBankDescent ErasedPowerWitness LoneReturnedHeadReplay ShellDeficitTransfer FlatDeletionBank ShortRowHeadExit ErasedQuotaFrontier FlatTurnMatrix CompromiseQuotaTransfer CompromiseQuotaReplay AvoidedHeadQuota BoundaryRectangleReplay RectangleShellFloor BoundaryQuotaLift RectangleMissingHeads MarkedRectangleRows LabelledCompromiseRecipe CompromiseReceiverReplay PhysicalReceiverRows ReceiverColumnBudget ReceiverFullHead ReceiverSourceFrontier BoundaryShortRowReturn ReceiverReturnFork ReceiverBankReplay ReceiverReadyReplay ReceiverReturnCapacity ReceiverTightReturns ReceiverTurnCounts RetainedShortfall BoundaryDebtColumns ReceiverParentDebt ReceiverLastArcCut ReceiverShortcutPrice ReceiverCommonRepair ReceiverFullBankCover ReceiverCoveredColumns ReceiverCoverCatalog ReceiverMenuRepair ReceiverOneCover ReceiverOneCoverReplay CoverageContradictions ReceiverProtectedMenu BoundaryTightParentReach BoundaryParentQuota ReceiverRemoteBalance ReceiverPrivateReturn ReceiverPrivateReturnReplay ReceiverPrivatePacking ReceiverAlignedReplay ReceiverNeutralQuota ReceiverPrivateExits ReceiverMarkedRoot ShellExcessFork RootLowerQuotas RootLowerQuotasTest ReceiverMarkedRootTest BankAverage WideCutoffOrder FloorInduction; do
  compile "checkpoints/shen_extension/$module.lean"
done

# Layer-shape laws for balls after the root, free in r and q.
for module in SinkDepthReturn WideLayerReturn LayerExcess TightLayerShapes TightWideBanks TightWideCases; do
  compile "checkpoints/shen_extension/$module.lean"
done

for module in SharedBankOrderTransfer DistinctReceiverBudget RecursivePrefixBudget SingleExitProfile RenewedPrefixWitness WideQuotaWindow Wide2Cycle Wide2Ring Wide2Acyclic TightPeel ShapeClimbRoot ShapeClimbDead ShapeClimb WindowSchedule WindowBreakpoint CumulativeDeficitSharp SixthStripSharp ExcessStepFront ExcessStepPeel FrontLayers ExcessDrop ShapeClimbDead2 ReachCapacity ShapeClimbDead3 ShapeClimbAt ShapeClimbAt3 FourthStripTopAll FifthStripAllCore FifthStripAllTop FifthStripAllDense FifthStripAllCell FifthStripAllCellsA FifthStripAllCellsB FifthStripAllCellsC FifthStripAllCellsD FifthStripAllCellsE FifthStripAllCellsF FifthStripAllCellsG FifthStripAllCellsH FifthStripAll FifthStripAllParity RigidHost RigidNext RigidSecondCap FlatPersist RigidFalse FifthStripAllEven TightPair DipCost RigidDip ShapeClimbFast TightWindow ShapeClimbTight ShapeClimbMono LoopCollar HostTwo CollarLedger CollarBound ShapeClimbFat ShapeClimbX FlatAtCutoff TubeAtCutoff FlatRule BankCount ShapeClimbAvoid CollarTwo TightBound TightRule CollarRowDips CollarRowDips2 CollarRowDips3 CollarRule ThinSuppliers FatShort ThinBound ThinRule NineFive LawA ThirtySix ThirtySixClose EqualLayers FourR TopRow TopRowFat TopRowFloors6 Profile54 FragmentBudget OneHead Supplier54 Supplier54Close Close54 SupplierFat54 SupplierRow AncestorRow RowBanks Close54Final FullRow BankPrice Floors7Row Close62 Profiles72 Profiles72II Close72 Close72Final BankPriceRow Close63Laws Close63 TightFloors TightRule2 DegreeNineReach CoverageRules PublicResults PrefixPromotion; do
  compile "checkpoints/shen_extension/$module.lean"
done

# Two Seymour vertices in every sinkless oriented graph, the flat bank, and
# the two-deficit results built on them.
for module in FlatSeymourVertex TwoSeymourDeficit TwoSeymourEndgame TwoSeymourVertices FlatTwoWitnesses TiedDual TwoDeficitBasics TwoDeficits LoneSelection TwoMarks; do
  compile "checkpoints/shen_extension/$module.lean"
done

for module in JointPairCounting JointBankGeometry JointBankConstruction JointBankChoice \
    JointBankPrivateHeads JointBankParentChoice JointBankBinaryReturn JointBankOrderReplay PairPowerOrder PairPowerDomination PairPowerTransfer PairPowerDeletion PairPowerReservoir PairPowerGrowth PairPowerBank \
    JointBankPairLoad PairCoverMixing BankAncestorCover CutDeficit PairBankSpare; do
  compile "checkpoints/shen_extension/$module.lean"
done

for module in JointBankFreshDiamond JointBankFreshRepair JointBankFreeTargets JointBankLockedPair JointBankTargetablePair; do
  compile "checkpoints/shen_extension/$module.lean"
done

for module in TripleBankFreeRepair OneArcReturnBudget ReturnSignature CriticalReturnPool PairReturnOverlap TripleBankSelection \
    TripleBankMenu GlobalTripleChoice TripleMomentArithmetic TripleBankCuts; do
  compile "checkpoints/shen_extension/$module.lean"
done

for module in LoneRowBudget SharedRepairHead RotatedBank ThreeTightParents \
    TightParentNeutral ThreeParentOverlap RotatedNeutral ThreeParentFreePromotion; do
  compile "checkpoints/shen_extension/$module.lean"
done

for module in TripleMomentCount TripleColumnTangent SelectedMenuGrowth SelectedMenuMoment; do
  compile "checkpoints/shen_extension/$module.lean"
done

for module in CloneTargetPayment FiveCommonHeads BankFiveCommonHeads FiveReturnIncidence; do
  compile "checkpoints/shen_extension/$module.lean"
done

for module in VacantTargetPayment ThreeParentVacantPayment VacantPoolBudget \
    RotatedPaymentCore RotatedPairPayment BankRotatedPayment; do
  compile "checkpoints/shen_extension/$module.lean"
done

for module in ExactFiveInternalHead ExactFiveTriple UnitBankHall; do
  compile "checkpoints/shen_extension/$module.lean"
done

for module in BankKernelSAT CleanSwapKernel CleanSwapTransport CleanBankTransition SelectedCleanBank; do
  compile "checkpoints/shen_extension/$module.lean"
done

for module in TwoPathReturnBudget FourCycleMarkedReturns FourCycleReturnSlack BankWalkReturnBudget WitnessTargetChoice ReverseTargetBudget ReverseDonors TwoRowSharedBlockers MaximalBankTwoRows RotatedLockedRows RotatedThreeRows FourLayerReversal LabelledTrianglePatch FourLayerSharedSource FourTargetPayment FourTargetChoice TwoSinkPayer; do
  compile "checkpoints/shen_extension/$module.lean"
done

compile "checkpoints/shen_extension/BankRefinementReplay.lean"
compile "checkpoints/shen_extension/BankRefinementReplayTest.lean"

for module in CommonHeadLastCut CommonHeadTwoLayerCut CommonHeadCutCore CommonHeadCutDepth CommonHeadCutReplay CommonHeadCutReplayTest; do
  compile "checkpoints/shen_extension/$module.lean"
done

for module in CyclicLayerCount CyclicLayerReplay CyclicLayerReplayTest; do
  compile "checkpoints/shen_extension/$module.lean"
done

for module in CommonCoreCompression CommonCoreGrowth CommonCoreReplay CommonCoreReplayTest; do
  compile "checkpoints/shen_extension/$module.lean"
done

compile "checkpoints/shen_extension/ReplacementRowTypes.lean"
compile "checkpoints/shen_extension/NearRowTriangleCount.lean"

compile "checkpoints/shen_extension/LayerWindowReach.lean"
compile "checkpoints/shen_extension/LayerWindowReturn.lean"
compile "checkpoints/shen_extension/LayerWindowPayment.lean"
compile "checkpoints/shen_extension/LayerNativePrefix.lean"
compile "checkpoints/shen_extension/LayerQuotaPrefix.lean"
compile "checkpoints/shen_extension/R10WideTail.lean"
compile "checkpoints/shen_extension/LayerTwoSourcePayment.lean"
compile "checkpoints/shen_extension/LayerClosedTop.lean"
compile "checkpoints/shen_extension/LayerTwoEnded.lean"
compile "checkpoints/shen_extension/LayerThirdPayment.lean"
compile "checkpoints/shen_extension/LayerThirdCircle.lean"
compile "checkpoints/shen_extension/R10FlatClean.lean"
compile "checkpoints/shen_extension/LayerInitialPayment.lean"
compile "checkpoints/shen_extension/LayerBoundaryDistance.lean"
compile "checkpoints/shen_extension/LayerPrefixDegreeSum.lean"
compile "checkpoints/shen_extension/R10FlatDiagonal.lean"
compile "checkpoints/shen_extension/LayerDiagonalPayment.lean"
compile "checkpoints/shen_extension/LayerFourthFloor.lean"
compile "checkpoints/shen_extension/LayerWindowManyTails.lean"
compile "checkpoints/shen_extension/LayerUnitWidePayment.lean"
compile "checkpoints/shen_extension/DelayedDip.lean"
compile "checkpoints/shen_extension/R10FifthPatterns.lean"
compile "checkpoints/shen_extension/LayerFifthFloor.lean"
compile "checkpoints/shen_extension/LayerPaymentAssembly.lean"

# Cubic pair-count region: CH at degree r when r <= q and 1024 r^2 < q^3.
lake build LeanCH.BR.BRWeightedRealDual LeanCH.BR.BRWeightedSmallRow LeanCH.BR.BRWeightedOutUniformContraction \
  LeanCH.BR.BR45Base LeanCH.BR.BR76Residual LeanCH.BR.BRBoundaryDeficiency \
  LeanCH.BR.BRDeficiencyCompletion LeanCH.BR.BRDeficiencyEmbedding LeanCH.BR.BRHalfBallWindowCap \
  LeanCH.BR.BRq2Ball LeanCH.BR.BRq3BallAll LeanCH.BR.BRq4All LeanCH.BR.BRq5All
compile "checkpoints/shen_extension/ShapeClimbDead4.lean"
mkdir -p .lake/build/lib/lean/checkpoints/graph_classes_20261130
compile "checkpoints/graph_classes_20261130/NoOutFork.lean"
compile "checkpoints/graph_classes_20261130/DominanceCycle.lean"
compile "checkpoints/graph_classes_20261130/CommonExitMargin.lean"
compile "checkpoints/graph_classes_20261130/OutForkDefect.lean"
compile "checkpoints/graph_classes_20261130/TerminalClusterDefect.lean"
compile "checkpoints/graph_classes_20261130/RecursiveClusterTower.lean"
compile "checkpoints/graph_classes_20261130/ClusterNonModularity.lean"
compile "checkpoints/graph_classes_20261130/FlatDefectCollapse.lean"
compile "checkpoints/graph_classes_20261130/EntryAndSlackDefect.lean"

compile "checkpoints/tensor_pricing/NeighbourBudget.lean"
compile "checkpoints/tensor_pricing/SpectralPrice.lean"

# Layer-profile laws for near-flat BFS profiles and the climb registry built on them,
# in import order, then the public statement.
ext_files=(
  checkpoints/laws_external_20261130/results/ext_tight_dip_and_window.lean
  checkpoints/laws_external_20261130/results/ext_row_induction.lean
  checkpoints/laws_external_20261130/results/ext_capstone_degree.lean
  checkpoints/graph_classes_20261130/GraphCover.lean
  checkpoints/laws_external_20261130/results/ext_boundary_fan.lean
  checkpoints/laws_external_20261130/results/ext_three_shell_fan.lean
  checkpoints/laws_external_20261130/results/ext_fourth_dip.lean
  checkpoints/laws_external_20261130/results/ext_marked_puncture.lean
  checkpoints/laws_external_20261130/results/ext_retained_segment.lean
  checkpoints/laws_external_20261130/results/ext_depth_region.lean
  checkpoints/laws_external_20261130/results/ext_wide_segment.lean
  checkpoints/laws_external_20261130/results/ext_floor_depth.lean
  checkpoints/laws_external_20261130/results/ext_lawS_f2_diag_return.lean
  checkpoints/laws_external_20261130/results/ext_uniform_far_engine.lean
  checkpoints/r10_20261128/claude_LawS5m.lean
  checkpoints/r10_20261128/claude_LawS6m.lean
  checkpoints/r10_20261128/claude_LawS8m.lean
  checkpoints/r10_20261128/claude_LawS9m.lean
  checkpoints/r10_20261128/claude_LawS10m.lean
  checkpoints/r10_20261128/claude_LawS11m.lean
  checkpoints/r10_20261128/claude_LawS12m.lean
  checkpoints/r10_20261128/claude_LawS13m.lean
  checkpoints/r10_20261128/claude_LawS14m.lean
  checkpoints/r10_20261128/claude_LawS15m.lean
  checkpoints/r10_20261128/claude_LawS16m.lean
  checkpoints/r10_20261128/claude_LawS17m.lean
  checkpoints/r10_20261128/claude_LawS18m.lean
  checkpoints/laws_external_20261130/results/ext_flat_incoming.lean
  checkpoints/r10_20261128/claude_LawS2.lean
  checkpoints/laws_external_20261130/results/ext_diagonal_incoming.lean
  checkpoints/laws_external_20261130/results/ext_flat_top_tail.lean
  checkpoints/laws_external_20261130/results/ext_tail_completion.lean
  checkpoints/laws_external_20261130/results/ext_tail_vector.lean
  checkpoints/laws_external_20261130/results/ext_layer_tail_bounds.lean
  checkpoints/laws_external_20261130/results/ext_padded_suffix.lean
  checkpoints/laws_external_20261130/results/ext_return_shield.lean
  checkpoints/laws_external_20261130/results/ext_diagonal_flat_core.lean
  checkpoints/laws_external_20261130/results/ext_ch_q_le_6.lean
  checkpoints/laws_external_20261130/results/ext_small_region.lean
  checkpoints/laws_external_20261130/results/ext_deep_floor.lean
  checkpoints/laws_external_20261130/results/ext_reach_power.lean
  checkpoints/laws_external_20261130/results/ext_wide_top_core.lean
  checkpoints/laws_external_20261130/results/ext_adjacent_dip.lean
  checkpoints/laws_external_20261130/results/ext_adjacent_dip_pattern.lean
  checkpoints/laws_external_20261130/results/ext_internal_dip.lean
  checkpoints/laws_external_20261130/results/ext_first_shell_discount.lean
  checkpoints/laws_external_20261130/results/ext_one_rise_gap.lean
  checkpoints/laws_external_20261130/results/ext_near_cycle.lean
  checkpoints/laws_external_20261130/results/ext_qplus2_floor.lean
  checkpoints/laws_external_20261130/results/ext_one_rise_gap_return.lean
  checkpoints/laws_external_20261130/results/ext_one_rise_gap_core.lean
  checkpoints/laws_external_20261130/results/ext_two_unit_frontier.lean
  checkpoints/laws_external_20261130/results/ext_next_return.lean
  checkpoints/laws_external_20261130/results/ext_row_wide_discount.lean
  checkpoints/laws_external_20261130/results/ext_shell_packing.lean
  checkpoints/laws_external_20261130/results/ext_shell_packing_bfs.lean
  checkpoints/laws_external_20261130/results/ext_paired_depth.lean
  checkpoints/laws_external_20261130/results/ext_paired_cumulative.lean
  checkpoints/laws_external_20261130/results/ext_strict_core_donors.lean
  checkpoints/laws_external_20261130/results/ext_early_donor_discount.lean
  checkpoints/laws_external_20261130/results/ext_reverse_donor_bank.lean
  checkpoints/laws_external_20261130/results/ext_boundary_donor_bank.lean
  checkpoints/laws_external_20261130/results/ext_completed_inball.lean
  checkpoints/laws_external_20261130/results/ext_return_wide.lean
  checkpoints/laws_external_20261130/results/ext_last_width_keys.lean
  checkpoints/laws_external_20261130/results/ext_separated_cycle.lean
  checkpoints/laws_external_20261130/results/ext_second_rise_discount.lean
  checkpoints/laws_external_20261130/results/ext_discount_pattern.lean
  checkpoints/laws_external_20261130/results/ext_one_rise_gap_cycle.lean
  checkpoints/laws_external_20261130/results/ext_one_rise_gap_pattern.lean
  checkpoints/laws_external_20261130/results/ext_next_return_cycle.lean
  checkpoints/laws_external_20261130/results/ext_one_rise_gap_wide.lean
  checkpoints/laws_external_20261130/results/ext_seventh_wide.lean
  checkpoints/laws_external_20261130/results/ext_seventh_first.lean
  checkpoints/laws_external_20261130/results/ext_first_two_discount.lean
  checkpoints/laws_external_20261130/results/ext_first_two_pattern.lean
  checkpoints/laws_external_20261130/results/ext_next_return_pattern.lean
  checkpoints/laws_external_20261130/results/ext_restart_transfer.lean
  checkpoints/laws_external_20261130/results/ext_restart_pattern.lean
  checkpoints/laws_external_20261130/results/ext_plain_completion.lean
  checkpoints/laws_external_20261130/results/ext_measured_excursions.lean
  checkpoints/laws_external_20261130/results/ext_positive_return.lean
  checkpoints/laws_external_20261130/results/ext_lawS_b3_wide_flat.lean
  checkpoints/laws_external_20261130/results/ext_slack_one_carrier.lean
  checkpoints/laws_external_20261130/results/ext_separated_slack_one.lean
  checkpoints/laws_external_20261130/results/ext_recentered_floor.lean
  checkpoints/r10_20261128/claude_Deep1m.lean
  checkpoints/laws_external_20261130/results/ext_interior_centre.lean
  checkpoints/laws_external_20261130/results/ext_spine_floor.lean
  checkpoints/laws_external_20261130/results/ext_two_wide_half.lean
  checkpoints/laws_external_20261130/results/ext_wide_after_return.lean
  checkpoints/laws_external_20261130/results/ext_weighted_cs_exact.lean
  checkpoints/laws_external_20261130/results/ext_weighted_cs_hx.lean
  checkpoints/laws_external_20261130/results/ext_hx_chvatal_szemeredi.lean
  checkpoints/laws_external_20261130/results/ext_lawS_b_nw_returns.lean
  checkpoints/laws_external_20261130/results/ext_lawS_a1_wide_top2.lean
  checkpoints/r10_20261128/claude_LawS4m.lean
  checkpoints/laws_external_20261130/results/ext_lawS_b4_and_tri.lean
  checkpoints/r10_20261128/claude_LawS.lean
  checkpoints/r10_20261128/claude_Diag2.lean
  checkpoints/r10_20261128/claude_Reg1.lean
  checkpoints/shen_extension/ShapeClimbAt4.lean
  checkpoints/r10_20261128/r10mod/R10Base.lean
  checkpoints/r10_20261128/claude_Sweep2.lean
  checkpoints/r10_20261128/claude_Reg2.lean
  checkpoints/r10_20261128/claude_Reg3.lean
  checkpoints/r10_20261128/claude_Reg4.lean
  checkpoints/r10_20261128/claude_Reg5.lean
  checkpoints/r10_20261128/claude_Reg6.lean
  checkpoints/r10_20261128/claude_Reg7.lean
  checkpoints/r10_20261128/claude_Reg8.lean
  checkpoints/r10_20261128/claude_Reg9.lean
  checkpoints/r10_20261128/claude_Reg10.lean
  checkpoints/r10_20261128/claude_Reg11.lean
  checkpoints/r10_20261128/claude_Reg12.lean
  checkpoints/r10_20261128/claude_Reg13.lean
  checkpoints/r10_20261128/claude_Reg14.lean
  checkpoints/r10_20261128/claude_Reg15.lean
  checkpoints/r10_20261128/claude_Reg16.lean
  checkpoints/r10_20261128/claude_Reg17.lean
  checkpoints/r10_20261128/claude_Reg18.lean
  checkpoints/r10_20261128/claude_Reg19.lean
  checkpoints/r10_20261128/claude_Reg20.lean
  checkpoints/r10_20261128/claude_Reg21.lean
  checkpoints/r10_20261128/claude_Reg22.lean
  checkpoints/r10_20261128/claude_Reg23.lean
  checkpoints/r10_20261128/claude_Sweep2hyp.lean
  checkpoints/r10_20261128/claude_Sweep2hypS.lean
  checkpoints/r10_20261128/claude_SweepFull.lean
  checkpoints/laws_external_20261130/results/ext_restart_climb.lean
  checkpoints/laws_external_20261130/results/ext_registered_return.lean
  checkpoints/laws_external_20261130/results/ext_registered_wide.lean
  checkpoints/laws_external_20261130/results/ext_registered_core.lean
  checkpoints/laws_external_20261130/results/ext_registered_next.lean
  checkpoints/laws_external_20261130/results/ext_registered_cycle.lean
  checkpoints/laws_external_20261130/results/ext_seventh_flat.lean
  checkpoints/laws_external_20261130/results/ext_seventh_flat_pattern.lean
  checkpoints/laws_external_20261130/results/ext_registered_seventh.lean
  checkpoints/laws_external_20261130/results/ext_shell_packing_pattern.lean
  checkpoints/laws_external_20261130/results/ext_registered_packed.lean
  checkpoints/laws_external_20261130/results/ext_shifted_donor_pattern.lean
  checkpoints/laws_external_20261130/results/ext_triangular_targets.lean
  checkpoints/laws_external_20261130/results/ext_triangular_discount.lean
  checkpoints/laws_external_20261130/results/ext_triangular_pattern.lean
  checkpoints/laws_external_20261130/results/ext_registered_donor_window.lean
  checkpoints/laws_external_20261130/results/ext_donor_window_receipt.lean
  checkpoints/laws_external_20261130/results/ext_flat_terminal_donors.lean
  checkpoints/laws_external_20261130/results/ext_flat_wide_banks.lean
  checkpoints/laws_external_20261130/results/ext_flat_wide_bank_pattern.lean
  checkpoints/laws_external_20261130/results/ext_paired_obstruction.lean
  checkpoints/laws_external_20261130/results/ext_registered_wide_banks.lean
  checkpoints/laws_external_20261130/results/ext_reverse_donor_pattern.lean
  checkpoints/laws_external_20261130/results/ext_registered_reverse_bank.lean
  checkpoints/laws_external_20261130/results/ext_terminal_donor_pattern.lean
  checkpoints/laws_external_20261130/results/ext_two_speed_bank.lean
  checkpoints/laws_external_20261130/results/ext_two_speed_pattern.lean
  checkpoints/laws_external_20261130/results/ext_registered_terminal.lean
  checkpoints/laws_external_20261130/results/ext_return_ancestry.lean
  checkpoints/laws_external_20261130/results/ext_return_group.lean
  checkpoints/laws_external_20261130/results/ext_reverse_bank_receipt.lean
  checkpoints/laws_external_20261130/results/ext_terminal_full.lean
  checkpoints/laws_external_20261130/results/ext_terminal_receipt.lean
  checkpoints/laws_external_20261130/results/ext_wide_bank_receipt.lean
  checkpoints/laws_external_20261130/PublicShapeRegistry.lean
)
for src in "${ext_files[@]}"; do
  compile "$src"
done

# Half-depth layer laws, the residual test, covers and the odd allowance, in
# import order, then the public statements.
frontier_files=(
  checkpoints/laws_external_20261130/results/ext_cover.lean
  checkpoints/laws_external_20261130/results/ext_pair_cap.lean
  checkpoints/laws_external_20261130/results/ext_pair_paths.lean
  checkpoints/laws_external_20261130/results/ext_pair_uniform.lean
  checkpoints/laws_external_20261130/results/ext_residual_floor.lean
  checkpoints/r10_20261128/claude_Pair1.lean
  checkpoints/laws_external_20261130/results/ext_pair_theorem.lean
  checkpoints/laws_external_20261130/results/ext_pair_sharp.lean
  checkpoints/laws_external_20261130/results/ext_pair_closed.lean
  checkpoints/laws_external_20261130/results/ext_pair_moments.lean
  checkpoints/laws_external_20261130/results/ext_pair_boundary.lean
  checkpoints/laws_external_20261130/results/ext_pair_constant.lean
  checkpoints/pair_count_20261130/ext_pair_order.lean
  checkpoints/pair_count_20261130/ext_strip_frontier.lean
  checkpoints/pair_count_20261130/PublicPairCount.lean
  checkpoints/laws_external_20261130/results/ext_cover_pair_region.lean
  checkpoints/laws_external_20261130/results/ext_even_terminal_region.lean
  checkpoints/laws_external_20261130/results/ext_excess_area.lean
  checkpoints/laws_external_20261130/results/ext_odd_allowance.lean
  checkpoints/laws_external_20261130/results/ext_p1_reach_clock.lean
  checkpoints/laws_external_20261130/results/ext_p1_source_charge.lean
  checkpoints/r10_20261128/claude_LawS19.lean
  checkpoints/r10_20261128/claude_LawS20.lean
  checkpoints/laws_external_20261130/results/ext_p1_wide_window.lean
  checkpoints/laws_external_20261130/results/ext_p1_wide_step.lean
  checkpoints/laws_external_20261130/results/ext_tail_escape.lean
  checkpoints/laws_external_20261130/results/ext_tail_mass.lean
  checkpoints/laws_external_20261130/results/ext_p1_bounded_mass.lean
  checkpoints/laws_external_20261130/results/ext_p1_one_rise.lean
  checkpoints/laws_external_20261130/results/ext_p1_one_unit.lean
  checkpoints/laws_external_20261130/results/ext_p1_peak_floor.lean
  checkpoints/laws_external_20261130/results/ext_residual_core.lean
  checkpoints/laws_external_20261130/results/ext_residual_order_pair.lean
  checkpoints/laws_external_20261130/results/ext_residual.lean
  checkpoints/laws_external_20261130/results/ext_residual_finite.lean
  checkpoints/laws_external_20261130/PublicFrontier.lean
)
for src in "${frontier_files[@]}"; do
  compile "$src"
done

# Excursion payment, diagonal fans, donor columns and Law (D) under exact growth,
# in import order, then the public statements.
excursion_files=(
  checkpoints/laws_external_20261130/results/ext_cycle_excursion.lean
  checkpoints/laws_external_20261130/results/ext_d3_exact_dominance.lean
  checkpoints/laws_external_20261130/results/ext_dense_private_children.lean
  checkpoints/laws_external_20261130/results/ext_diag_two_fans.lean
  checkpoints/laws_external_20261130/results/ext_donor_columns.lean
  checkpoints/r10_20261128/claude_LawS22.lean
  checkpoints/laws_external_20261130/results/ext_l1_cycle_frame.lean
  checkpoints/laws_external_20261130/results/ext_l1_cycle_geometry.lean
  checkpoints/laws_external_20261130/results/ext_l1_window_cases.lean
  checkpoints/laws_external_20261130/results/ext_l1_window_raised.lean
  checkpoints/laws_external_20261130/results/ext_l1_height_three.lean
  checkpoints/laws_external_20261130/results/ext_p1_local_window.lean
  checkpoints/laws_external_20261130/results/ext_p1_dominant_run.lean
  checkpoints/laws_external_20261130/results/ext_p2_donor_completion.lean
  checkpoints/laws_external_20261130/results/ext_p2_weighted_count.lean
  checkpoints/laws_external_20261130/results/ext_d3_first_subdiagonal.lean
  checkpoints/laws_external_20261130/results/ext_l2_signed.lean
  checkpoints/laws_external_20261130/results/ext_l2_return_cover.lean
  checkpoints/laws_external_20261130/results/ext_l2_triangular_return.lean
  checkpoints/laws_external_20261130/results/ext_l2_deficit_order.lean
  checkpoints/laws_external_20261130/PublicExcursion.lean
)
for src in "${excursion_files[@]}"; do
  compile "$src"
done

# Signed-excess levels, local windows of height three and four, returning rows and
# dense tight boundaries, in import order, then the public statements.
lake build LeanCH.BR.BRWeightedCycleInterface LeanCH.BR.BRForcedOutSaturation LeanCH.BR.BRCyclicRowCap
levels_files=(
  checkpoints/laws_external_20261130/results/ext_dense_binary_control.lean
  checkpoints/laws_external_20261130/results/ext_dense_tight_boundary.lean
  checkpoints/laws_external_20261130/results/ext_dense_first_second.lean
  checkpoints/laws_external_20261130/results/ext_diagonal_carrier.lean
  checkpoints/laws_external_20261130/results/ext_l2_far_incidence.lean
  checkpoints/laws_external_20261130/results/ext_l2_cut_degree.lean
  checkpoints/laws_external_20261130/results/ext_inbox_atd_cut.lean
  checkpoints/laws_external_20261130/results/ext_l1_terminal_window.lean
  checkpoints/laws_external_20261130/results/ext_l1_landing_cone.lean
  checkpoints/laws_external_20261130/results/ext_inbox_atd_predecessor.lean
  checkpoints/laws_external_20261130/results/ext_inbox_pair_credit.lean
  checkpoints/laws_external_20261130/results/ext_l1_two_source_holes.lean
  checkpoints/laws_external_20261130/results/ext_l1_spill_bank.lean
  checkpoints/laws_external_20261130/results/ext_l1_exact_packets.lean
  checkpoints/laws_external_20261130/results/ext_l1_height_frontier.lean
  checkpoints/laws_external_20261130/results/ext_l1_shifted_window.lean
  checkpoints/laws_external_20261130/results/ext_l1_height_four_raised.lean
  checkpoints/laws_external_20261130/results/ext_l1_height_four.lean
  checkpoints/laws_external_20261130/results/ext_l1_four_registered.lean
  checkpoints/laws_external_20261130/results/ext_inbox_window_peak.lean
  checkpoints/laws_external_20261130/results/ext_inbox_graph_window.lean
  checkpoints/laws_external_20261130/results/ext_inbox_window_level.lean
  checkpoints/laws_external_20261130/results/ext_inbox_excursion_trace.lean
  checkpoints/laws_external_20261130/results/ext_inbox_excursion_floor.lean
  checkpoints/laws_external_20261130/results/ext_inbox_excursion_price.lean
  checkpoints/laws_external_20261130/results/ext_inbox_excursion_level.lean
  checkpoints/laws_external_20261130/results/ext_inbox_geometric_trace.lean
  checkpoints/laws_external_20261130/results/ext_inbox_geometric_floor.lean
  checkpoints/laws_external_20261130/results/ext_inbox_geometric_level.lean
  checkpoints/laws_external_20261130/results/ext_inbox_saturation.lean
  checkpoints/laws_external_20261130/results/ext_l1_landing_integral.lean
  checkpoints/laws_external_20261130/results/ext_l1_ancestor_price.lean
  checkpoints/laws_external_20261130/results/ext_l1_terminal_ancestors.lean
  checkpoints/laws_external_20261130/results/ext_l1_adjacent_shadow.lean
  checkpoints/laws_external_20261130/results/ext_l1_long_spill.lean
  checkpoints/laws_external_20261130/results/ext_l1_packet_chain.lean
  checkpoints/laws_external_20261130/results/ext_l1_interior_packet.lean
  checkpoints/laws_external_20261130/results/ext_l1_paid_plateau.lean
  checkpoints/laws_external_20261130/results/ext_l1_displaced_packet.lean
  checkpoints/laws_external_20261130/results/ext_l1_four_terminal.lean
  checkpoints/laws_external_20261130/results/ext_l1_terminal_tail_price.lean
  checkpoints/laws_external_20261130/results/ext_l1_tail_forest.lean
  checkpoints/laws_external_20261130/results/ext_l2_core_capacity.lean
  checkpoints/laws_external_20261130/results/ext_l2_paid_words.lean
  checkpoints/laws_external_20261130/results/ext_l2_zero_restart.lean
  checkpoints/laws_external_20261130/results/ext_l2_last_exception.lean
  checkpoints/laws_external_20261130/results/ext_l2_parent_profile.lean
  checkpoints/laws_external_20261130/results/ext_l2_raw_multiplicity.lean
  checkpoints/laws_external_20261130/results/ext_l2_signed_forward.lean
  checkpoints/laws_external_20261130/results/ext_l2_reciprocal_return.lean
  checkpoints/laws_external_20261130/results/ext_l2_shadow_sink.lean
  checkpoints/laws_external_20261130/results/ext_returning_target.lean
  checkpoints/laws_external_20261130/PublicLevels.lean
)
for src in "${levels_files[@]}"; do
  compile "$src"
done

# Joint levels, the position-dependent pair price, acyclic terminal shells, the retained
# suffix, the all-prefix rule and the successor assembly to CH, in import order, then the
# public statements.
assembly_files=(
  checkpoints/laws_external_20261130/results/ext_inbox_joint_level.lean
  checkpoints/laws_external_20261130/results/ext_inbox_joint_enumerator.lean
  checkpoints/laws_external_20261130/results/ext_inbox_joint_registered.lean
  checkpoints/laws_external_20261130/results/ext_inbox_graph_trace.lean
  checkpoints/laws_external_20261130/results/ext_inbox_ramp_credit.lean
  checkpoints/laws_external_20261130/results/ext_inbox_ramp_joint.lean
  checkpoints/laws_external_20261130/results/ext_inbox_acyclic_discount.lean
  checkpoints/laws_external_20261130/results/ext_inbox_flat_suffix_order.lean
  checkpoints/laws_external_20261130/results/ext_inbox_flat_suffix_cases.lean
  checkpoints/laws_external_20261130/results/ext_inbox_flat_suffix_pattern.lean
  checkpoints/laws_external_20261130/results/ext_inbox_flat_suffix_receipt.lean
  checkpoints/laws_external_20261130/results/ext_inbox_prefix_window.lean
  checkpoints/laws_external_20261130/results/ext_inbox_prefix_returns.lean
  checkpoints/laws_external_20261130/results/ext_inbox_prefix_c2.lean
  checkpoints/laws_external_20261130/results/ext_inbox_prefix_level.lean
  checkpoints/laws_external_20261130/results/ext_inbox_prefix_fast.lean
  checkpoints/laws_external_20261130/results/ext_inbox_prefix_realization.lean
  checkpoints/laws_external_20261130/results/ext_inbox_degree_assembly.lean
  checkpoints/laws_external_20261130/results/ext_inbox_degree_residual.lean
  checkpoints/laws_external_20261130/results/ext_inbox_paired_induction.lean
  checkpoints/laws_external_20261130/results/ext_inbox_paired_tests.lean
  checkpoints/laws_external_20261130/PublicAssembly.lean
)
for src in "${assembly_files[@]}"; do
  compile "$src"
done

lake build LeanCH.CompromiseFrameGrowth LeanCH.CompromiseTenLocal LeanCH.CompromiseSurplus
compile "checkpoints/compromise_generic_20261201/cg_Frame.lean"
compile "checkpoints/compromise_generic_20261201/cg_MixedTransport.lean"
compile "checkpoints/compromise_generic_20261201/cg_FlagExtension.lean"
compile "checkpoints/compromise_generic_20261201/cg_NeighbourhoodBudget.lean"
for module in el_Frame el_SharpTransport el_FourCore el_Eight el_NineNoReturn el_NineReturns el_Remaining el_Order el_ParentThreshold el_FourReturns el_Top el_FlagWeights el_FlagLocal el_FlagPopulation el_FlagFrame el_FlagPattern el_FlagSample el_FlagBridge el_FlagCount1 el_FlagCount2 el_FlagCount3 el_Triangle; do
  compile "checkpoints/compromise_eleven_20261201/$module.lean"
done
compile "checkpoints/compromise_generic_20261201/cg_CyclicPotential.lean"
compile "checkpoints/compromise_generic_20261201/cg_MaxRoot.lean"
compile "checkpoints/compromise_generic_20261201/cg_OrderExtension.lean"
compile "checkpoints/compromise_generic_20261201/cg_FourChecks.lean"
compile "checkpoints/compromise_twelve_20261202/tw_Order.lean"
compile "checkpoints/compromise_generic_20261201/cg_AffineScore.lean"
compile "checkpoints/compromise_generic_20261201/cg_BudgetTable.lean"
compile "checkpoints/compromise_generic_20261201/cg_BudgetSample.lean"
compile "checkpoints/compromise_generic_20261201/cg_BudgetReplay.lean"
compile "checkpoints/compromise_generic_20261201/cg_BudgetArithmetic.lean"
compile "checkpoints/compromise_generic_20261201/cg_RootColours.lean"
compile "checkpoints/compromise_generic_20261201/cg_RootReplay.lean"
compile "checkpoints/compromise_generic_20261201/cg_SecondBudget.lean"
compile "checkpoints/compromise_generic_20261201/cg_TwoGroupTable.lean"
compile "checkpoints/compromise_twelve_20261202/cases/n35_d12_h12_rpooled_table.lean"
compile "checkpoints/compromise_twelve_20261202/cases/n35_d12_h12_rpooled_checks.lean"
compile "checkpoints/compromise_twelve_20261202/cases/n35_d12_h13_rpooled_table.lean"
compile "checkpoints/compromise_twelve_20261202/cases/n35_d12_h13_rpooled_checks.lean"
compile "checkpoints/compromise_twelve_20261202/cases/n36_d12_h14_rpooled_table.lean"
compile "checkpoints/compromise_twelve_20261202/cases/n36_d12_h14_rpooled_checks.lean"
compile "checkpoints/compromise_twelve_20261202/tw_Order35.lean"
compile "checkpoints/compromise_generic_20261201/cg_TripleWitness.lean"
compile "checkpoints/compromise_generic_20261201/cg_TwoGroupArithmetic.lean"
compile "checkpoints/compromise_generic_20261201/cg_TwoGroupReplay.lean"
compile "checkpoints/compromise_twelve_20261202/cases/n36_d12_h13_r0_table.lean"
compile "checkpoints/compromise_twelve_20261202/cases/n36_d12_h13_r0_checks.lean"
compile "checkpoints/compromise_twelve_20261202/cases/n36_d12_h13_r1_table.lean"
compile "checkpoints/compromise_twelve_20261202/cases/n36_d12_h13_r1_checks.lean"
compile "checkpoints/compromise_twelve_20261202/cases/n36_d12_h13_r2_table.lean"
compile "checkpoints/compromise_twelve_20261202/cases/n36_d12_h13_r2_checks.lean"
compile "checkpoints/compromise_twelve_20261202/cases/n36_d12_h13_r3_table.lean"
compile "checkpoints/compromise_twelve_20261202/cases/n36_d12_h13_r3_checks.lean"
compile "checkpoints/compromise_twelve_20261202/cases/n36_d12_h13_r4_table.lean"
compile "checkpoints/compromise_twelve_20261202/cases/n36_d12_h13_r4_checks.lean"
compile "checkpoints/compromise_twelve_20261202/cases/n36_d12_h13_r5_table.lean"
compile "checkpoints/compromise_twelve_20261202/cases/n36_d12_h13_r5_checks.lean"
compile "checkpoints/compromise_twelve_20261202/cases/n36_d12_h13_r6_table.lean"
compile "checkpoints/compromise_twelve_20261202/cases/n36_d12_h13_r6_checks.lean"
compile "checkpoints/compromise_twelve_20261202/cases/n36_d12_h13_r7_table.lean"
compile "checkpoints/compromise_twelve_20261202/cases/n36_d12_h13_r7_checks.lean"
compile "checkpoints/compromise_twelve_20261202/cases/n36_d12_h13_r8_table.lean"
compile "checkpoints/compromise_twelve_20261202/cases/n36_d12_h13_r8_checks.lean"
compile "checkpoints/compromise_twelve_20261202/cases/n36_d12_h13_r9_table.lean"
compile "checkpoints/compromise_twelve_20261202/cases/n36_d12_h13_r9_checks.lean"
compile "checkpoints/compromise_twelve_20261202/cases/n36_d12_h13_r10_table.lean"
compile "checkpoints/compromise_twelve_20261202/cases/n36_d12_h13_r10_checks.lean"
compile "checkpoints/compromise_twelve_20261202/tw_Triangle.lean"
compile "checkpoints/compromise_generic_20261201/cg_OrderRestriction.lean"
compile "checkpoints/compromise_generic_20261201/cg_ConfinedGrowth.lean"
compile "checkpoints/compromise_generic_20261201/cg_PairMoment.lean"
compile "checkpoints/compromise_generic_20261201/cg_FullFour.lean"
compile "checkpoints/compromise_generic_20261201/cg_MomentScore.lean"
compile "checkpoints/compromise_thirteen_20261202/th_Order.lean"
compile "checkpoints/compromise_thirteen_20261202/cases/n38_d13_h14_rpooled_table.lean"
compile "checkpoints/compromise_thirteen_20261202/cases/n38_d13_h14_rpooled_checks.lean"
compile "checkpoints/compromise_thirteen_20261202/cases/n38_d13_h15_rpooled_table.lean"
compile "checkpoints/compromise_thirteen_20261202/cases/n38_d13_h15_rpooled_checks.lean"
compile "checkpoints/compromise_thirteen_20261202/cases/n39_d13_h16_rpooled_table.lean"
compile "checkpoints/compromise_thirteen_20261202/cases/n39_d13_h16_rpooled_checks.lean"
compile "checkpoints/compromise_thirteen_20261202/th_Order38.lean"
compile "checkpoints/compromise_generic_20261201/cg_MomentPopulation.lean"
compile "checkpoints/compromise_generic_20261201/cg_MomentReplay.lean"
compile "checkpoints/compromise_generic_20261201/cg_RootSquares.lean"
compile "checkpoints/compromise_generic_20261201/cg_CofinalDegrees.lean"
compile "checkpoints/compromise_generic_20261201/cg_MaximumExclusion.lean"
compile "checkpoints/compromise_generic_20261201/cg_InductiveRungs.lean"
compile "checkpoints/compromise_generic_20261201/cg_ScoreInterpolation.lean"
compile "checkpoints/compromise_generic_20261201/cg_SlopeScore.lean"
compile "checkpoints/compromise_generic_20261201/cg_ParallelRays.lean"
compile "checkpoints/compromise_thirteen_20261202/moment/n39_d13_h14_rpooled_table.lean"
compile "checkpoints/compromise_thirteen_20261202/moment/n39_d13_h14_rpooled_checks.lean"
compile "checkpoints/compromise_thirteen_20261202/moment/n39_d13_h15_rpooled_table.lean"
compile "checkpoints/compromise_thirteen_20261202/moment/n39_d13_h15_rpooled_checks.lean"
compile "checkpoints/compromise_thirteen_20261202/th_Triangle.lean"
compile "checkpoints/compromise_fourteen_20261202/ft_Order.lean"

compile "checkpoints/compromise_fourteen_20261202/cases/n41_d14_h15_rpooled_table.lean"
compile "checkpoints/compromise_fourteen_20261202/cases/n41_d14_h16_rpooled_table.lean"
compile "checkpoints/compromise_fourteen_20261202/cases/n42_d14_h15_rpooled_table.lean"
compile "checkpoints/compromise_fourteen_20261202/cases/n42_d14_h16_rpooled_table.lean"
compile "checkpoints/compromise_fourteen_20261202/cases/n42_d14_h17_rpooled_table.lean"
compile "checkpoints/compromise_generic_20261201/cg_AsymptoticOrders.lean"
compile "checkpoints/compromise_generic_20261201/rays/n39_d13_h16_rpooled_table.lean"
compile "checkpoints/compromise_fourteen_20261202/cases/n41_d14_h15_rpooled_checks.lean"
compile "checkpoints/compromise_fourteen_20261202/cases/n41_d14_h16_rpooled_checks.lean"
compile "checkpoints/compromise_fourteen_20261202/cases/n42_d14_h15_rpooled_checks.lean"
compile "checkpoints/compromise_fourteen_20261202/cases/n42_d14_h16_rpooled_checks.lean"
compile "checkpoints/compromise_fourteen_20261202/cases/n42_d14_h17_rpooled_checks.lean"
compile "checkpoints/compromise_generic_20261201/rays/n39_d13_h16_rpooled_checks.lean"
compile "checkpoints/compromise_generic_20261201/rays/n39_d13_h16_rpooled_gram.lean"
compile "checkpoints/compromise_generic_20261201/rays/n39_d13_h16_rpooled_slope.lean"
compile "checkpoints/compromise_fourteen_20261202/ft_Order41.lean"
compile "checkpoints/compromise_generic_20261201/cg_UpperRay.lean"
compile "checkpoints/compromise_generic_20261201/rays/n39_d13_h16_rpooled_direction_3001_2001_4001.lean"
compile "checkpoints/compromise_fourteen_20261202/ft_Triangle.lean"
compile "checkpoints/compromise_generic_20261201/cg_UpperCone.lean"
compile "checkpoints/compromise_fifteen_20261202/ff_Order.lean"

compile "checkpoints/compromise_fifteen_20261202/cases/n44_d15_h16_rpooled_table.lean"
compile "checkpoints/compromise_fifteen_20261202/cases/n44_d15_h17_rpooled_table.lean"
compile "checkpoints/compromise_fifteen_20261202/cases/n45_d15_h17_rpooled_table.lean"
compile "checkpoints/compromise_fifteen_20261202/cases/n45_d15_h18_rpooled_table.lean"
compile "checkpoints/compromise_fifteen_20261202/split/n45_d15_h16_r10_table.lean"
compile "checkpoints/compromise_fifteen_20261202/split/n45_d15_h16_r11_table.lean"
compile "checkpoints/compromise_fifteen_20261202/split/n45_d15_h16_r12_table.lean"
compile "checkpoints/compromise_fifteen_20261202/split/n45_d15_h16_r13_table.lean"
compile "checkpoints/compromise_fifteen_20261202/split/n45_d15_h16_r1_table.lean"
compile "checkpoints/compromise_fifteen_20261202/split/n45_d15_h16_r2_table.lean"
compile "checkpoints/compromise_fifteen_20261202/split/n45_d15_h16_r3_table.lean"
compile "checkpoints/compromise_fifteen_20261202/split/n45_d15_h16_r4_table.lean"
compile "checkpoints/compromise_fifteen_20261202/split/n45_d15_h16_r5_table.lean"
compile "checkpoints/compromise_fifteen_20261202/split/n45_d15_h16_r6_table.lean"
compile "checkpoints/compromise_fifteen_20261202/split/n45_d15_h16_r7_table.lean"
compile "checkpoints/compromise_fifteen_20261202/split/n45_d15_h16_r8_table.lean"
compile "checkpoints/compromise_fifteen_20261202/split/n45_d15_h16_r9_table.lean"
compile "checkpoints/compromise_fifteen_20261202/star/n45_d15_h16_r0_data.lean"
compile "checkpoints/compromise_generic_20261201/cg_IntegerMoments.lean"
compile "checkpoints/compromise_generic_20261201/cg_ParentPacking.lean"
compile "checkpoints/compromise_generic_20261201/cg_RationalSectors.lean"
compile "checkpoints/compromise_generic_20261201/cg_SectorCoordinates.lean"
compile "checkpoints/compromise_generic_20261201/cg_SmallHeadTail.lean"
compile "checkpoints/compromise_generic_20261201/cg_SplitExclusion.lean"
compile "checkpoints/compromise_generic_20261201/cg_StarScore.lean"
compile "checkpoints/compromise_generic_20261201/cones/c10_13/n39_d13_h16_rpooled_table.lean"
compile "checkpoints/compromise_fifteen_20261202/cases/n44_d15_h16_rpooled_checks.lean"
compile "checkpoints/compromise_fifteen_20261202/cases/n44_d15_h17_rpooled_checks.lean"
compile "checkpoints/compromise_fifteen_20261202/cases/n45_d15_h17_rpooled_checks.lean"
compile "checkpoints/compromise_fifteen_20261202/cases/n45_d15_h18_rpooled_checks.lean"
compile "checkpoints/compromise_fifteen_20261202/split/n45_d15_h16_r10_checks.lean"
compile "checkpoints/compromise_fifteen_20261202/split/n45_d15_h16_r11_checks.lean"
compile "checkpoints/compromise_fifteen_20261202/split/n45_d15_h16_r12_checks.lean"
compile "checkpoints/compromise_fifteen_20261202/split/n45_d15_h16_r13_checks.lean"
compile "checkpoints/compromise_fifteen_20261202/split/n45_d15_h16_r1_checks.lean"
compile "checkpoints/compromise_fifteen_20261202/split/n45_d15_h16_r2_checks.lean"
compile "checkpoints/compromise_fifteen_20261202/split/n45_d15_h16_r3_checks.lean"
compile "checkpoints/compromise_fifteen_20261202/split/n45_d15_h16_r4_checks.lean"
compile "checkpoints/compromise_fifteen_20261202/split/n45_d15_h16_r5_checks.lean"
compile "checkpoints/compromise_fifteen_20261202/split/n45_d15_h16_r6_checks.lean"
compile "checkpoints/compromise_fifteen_20261202/split/n45_d15_h16_r7_checks.lean"
compile "checkpoints/compromise_fifteen_20261202/split/n45_d15_h16_r8_checks.lean"
compile "checkpoints/compromise_fifteen_20261202/split/n45_d15_h16_r9_checks.lean"
compile "checkpoints/compromise_fifteen_20261202/star/n45_d15_h16_r0_weights.lean"
compile "checkpoints/compromise_generic_20261201/cg_ChainDeficit.lean"
compile "checkpoints/compromise_generic_20261201/cg_CompleteParents.lean"
compile "checkpoints/compromise_generic_20261201/cg_StarSampling.lean"
compile "checkpoints/compromise_generic_20261201/cones/c10_13/n39_d13_h16_rpooled_checks.lean"
compile "checkpoints/compromise_generic_20261201/cones/c10_13/n39_d13_h16_rpooled_direction_10_7_13.lean"
compile "checkpoints/compromise_generic_20261201/cones/c10_13/n39_d13_h16_rpooled_direction_3_2_4.lean"
compile "checkpoints/compromise_fifteen_20261202/ff_Order44.lean"
compile "checkpoints/compromise_fifteen_20261202/star/n45_d15_h16_r0_states0.lean"
compile "checkpoints/compromise_fifteen_20261202/star/n45_d15_h16_r0_states2.lean"
compile "checkpoints/compromise_fifteen_20261202/star/n45_d15_h16_r0_states3.lean"
compile "checkpoints/compromise_fifteen_20261202/star/n45_d15_h16_r0_table.lean"
compile "checkpoints/compromise_generic_20261201/cg_ReturningParents.lean"
compile "checkpoints/compromise_generic_20261201/cg_StarPopulation.lean"
compile "checkpoints/compromise_generic_20261201/cg_ThirteenTenths.lean"
compile "checkpoints/compromise_fifteen_20261202/star/n45_d15_h16_r0_checks.lean"
compile "checkpoints/compromise_generic_20261201/cg_StarRoot.lean"
compile "checkpoints/compromise_generic_20261201/cg_ReturnProfiles.lean"
compile "checkpoints/compromise_fifteen_20261202/ff_TopReduction.lean"
compile "checkpoints/compromise_generic_20261201/cg_ProfileRungs.lean"
compile "checkpoints/compromise_fifteen_20261202/ff_Triangle.lean"
compile "checkpoints/compromise_sixteen_20261202/sx_Order.lean"

compile "checkpoints/compromise_generic_20261201/cones/c7_9/n39_d13_h16_rpooled_table.lean"
compile "checkpoints/compromise_generic_20261201/cones/c7_9/n39_d13_h16_rpooled_checks.lean"
compile "checkpoints/compromise_generic_20261201/cones/c7_9/n39_d13_h16_rpooled_direction_3_2_4.lean"
compile "checkpoints/compromise_generic_20261201/cones/c7_9/n39_d13_h16_rpooled_direction_7_5_9.lean"
compile "checkpoints/compromise_generic_20261201/cg_NineSevenths.lean"

compile "checkpoints/compromise_generic_20261201/cg_ArcThreshold.lean"
compile "checkpoints/compromise_generic_20261201/cg_CommonHeads.lean"
compile "checkpoints/compromise_generic_20261201/cg_ParentExtension.lean"
compile "checkpoints/compromise_generic_20261201/cg_RootExchange.lean"
compile "checkpoints/compromise_generic_20261201/cg_UnderpaidOne.lean"
compile "checkpoints/compromise_generic_20261201/cg_WeightedTails.lean"
compile "checkpoints/compromise_sixteen_20261202/cases/n47_d16_h17_rpooled_table.lean"
compile "checkpoints/compromise_sixteen_20261202/cases/n47_d16_h18_rpooled_table.lean"
compile "checkpoints/compromise_sixteen_20261202/cases/n47_d16_h19_rpooled_table.lean"
compile "checkpoints/compromise_sixteen_20261202/cases/n48_d16_h18_rpooled_table.lean"
compile "checkpoints/compromise_sixteen_20261202/cases/n48_d16_h19_rpooled_table.lean"
compile "checkpoints/compromise_generic_20261201/cg_OrderIndegrees.lean"
compile "checkpoints/compromise_sixteen_20261202/cases/n47_d16_h17_rpooled_checks.lean"
compile "checkpoints/compromise_sixteen_20261202/cases/n47_d16_h18_rpooled_checks.lean"
compile "checkpoints/compromise_sixteen_20261202/cases/n47_d16_h19_rpooled_checks.lean"
compile "checkpoints/compromise_sixteen_20261202/cases/n48_d16_h18_rpooled_checks.lean"
compile "checkpoints/compromise_sixteen_20261202/cases/n48_d16_h19_rpooled_checks.lean"
compile "checkpoints/compromise_sixteen_20261202/sx_Order47.lean"

compile "checkpoints/compromise_generic_20261201/cg_MaximumReturns.lean"

compile "checkpoints/compromise_generic_20261201/cg_RowReplacement.lean"
compile "checkpoints/compromise_generic_20261201/cg_TagScore.lean"
compile "checkpoints/compromise_generic_20261201/cg_WeightedSeymour.lean"
compile "checkpoints/compromise_generic_20261201/cg_CompleteIndegree.lean"
compile "checkpoints/compromise_generic_20261201/cg_DensePairs.lean"
compile "checkpoints/compromise_generic_20261201/cg_SeymourDual.lean"
compile "checkpoints/compromise_generic_20261201/cg_SeymourPartner.lean"
compile "checkpoints/compromise_generic_20261201/cg_SeymourTails.lean"
compile "checkpoints/compromise_generic_20261201/cg_TagChecks.lean"
compile "checkpoints/compromise_generic_20261201/cg_UniversalSmall.lean"
compile "checkpoints/compromise_sixteen_20261202/sx_TopReduction.lean"

compile "checkpoints/compromise_generic_20261201/cg_SeymourThree.lean"
compile "checkpoints/compromise_generic_20261201/cg_TagPopulation.lean"
compile "checkpoints/compromise_sixteen_20261202/split/n48_d16_h17_r10_table.lean"
compile "checkpoints/compromise_sixteen_20261202/split/n48_d16_h17_r11_table.lean"
compile "checkpoints/compromise_sixteen_20261202/split/n48_d16_h17_r12_table.lean"
compile "checkpoints/compromise_sixteen_20261202/split/n48_d16_h17_r13_table.lean"
compile "checkpoints/compromise_sixteen_20261202/split/n48_d16_h17_r14_table.lean"
compile "checkpoints/compromise_sixteen_20261202/split/n48_d16_h17_r1_table.lean"
compile "checkpoints/compromise_sixteen_20261202/split/n48_d16_h17_r2_table.lean"
compile "checkpoints/compromise_sixteen_20261202/split/n48_d16_h17_r3_table.lean"
compile "checkpoints/compromise_sixteen_20261202/split/n48_d16_h17_r4_table.lean"
compile "checkpoints/compromise_sixteen_20261202/split/n48_d16_h17_r5_table.lean"
compile "checkpoints/compromise_sixteen_20261202/split/n48_d16_h17_r6_table.lean"
compile "checkpoints/compromise_sixteen_20261202/split/n48_d16_h17_r7_table.lean"
compile "checkpoints/compromise_sixteen_20261202/split/n48_d16_h17_r8_table.lean"
compile "checkpoints/compromise_sixteen_20261202/split/n48_d16_h17_r9_table.lean"
compile "checkpoints/compromise_generic_20261201/cg_SeymourDeficit.lean"
compile "checkpoints/compromise_generic_20261201/cg_TagFrame.lean"
compile "checkpoints/compromise_sixteen_20261202/split/n48_d16_h17_r10_checks.lean"
compile "checkpoints/compromise_sixteen_20261202/split/n48_d16_h17_r11_checks.lean"
compile "checkpoints/compromise_sixteen_20261202/split/n48_d16_h17_r12_checks.lean"
compile "checkpoints/compromise_sixteen_20261202/split/n48_d16_h17_r13_checks.lean"
compile "checkpoints/compromise_sixteen_20261202/split/n48_d16_h17_r14_checks.lean"
compile "checkpoints/compromise_sixteen_20261202/split/n48_d16_h17_r1_checks.lean"
compile "checkpoints/compromise_sixteen_20261202/split/n48_d16_h17_r2_checks.lean"
compile "checkpoints/compromise_sixteen_20261202/split/n48_d16_h17_r3_checks.lean"
compile "checkpoints/compromise_sixteen_20261202/split/n48_d16_h17_r4_checks.lean"
compile "checkpoints/compromise_sixteen_20261202/split/n48_d16_h17_r5_checks.lean"
compile "checkpoints/compromise_sixteen_20261202/split/n48_d16_h17_r6_checks.lean"
compile "checkpoints/compromise_sixteen_20261202/split/n48_d16_h17_r7_checks.lean"
compile "checkpoints/compromise_sixteen_20261202/split/n48_d16_h17_r8_checks.lean"
compile "checkpoints/compromise_sixteen_20261202/split/n48_d16_h17_r9_checks.lean"
compile "checkpoints/compromise_generic_20261201/cg_MaximumCount.lean"
compile "checkpoints/compromise_generic_20261201/cg_TagRates.lean"
compile "checkpoints/compromise_generic_20261201/cg_TagSamples.lean"
compile "checkpoints/compromise_sixteen_20261202/sx_Positive.lean"
compile "checkpoints/compromise_generic_20261201/cg_TagExclusion.lean"
compile "checkpoints/compromise_generic_20261201/cg_TagRanks.lean"
compile "checkpoints/compromise_generic_20261201/cg_RichRows.lean"
compile "checkpoints/compromise_generic_20261201/cg_TagRungs.lean"
compile "checkpoints/compromise_generic_20261201/cg_MinimumRoot.lean"
compile "checkpoints/compromise_sixteen_20261202/sx_Tagged.lean"

compile "checkpoints/compromise_generic_20261201/cg_TagBlend.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/g0.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/g1.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/g10.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/g106.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/g12.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/g14.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/g15.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/g17.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/g22.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/g24.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/g25.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/g27.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/g28.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/g30.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/g32.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/g33.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/g35.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/g4.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/g42.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/g43.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/g46.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/g47.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/g48.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/g49.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/g5.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/g50.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/g51.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/g52.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/g53.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/g6.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/g64.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/g66.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/g67.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/g68.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/g69.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/g7.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/g70.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/g71.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/g84.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/g85.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/g88.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/g89.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/g9.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/weights.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/data.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/proof0.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/proof1.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/proof10.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/proof106.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/proof12.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/proof14.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/proof15.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/proof17.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/proof22.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/proof24.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/proof25.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/proof27.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/proof28.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/proof30.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/proof32.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/proof33.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/proof35.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/proof4.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/proof42.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/proof43.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/proof46.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/proof47.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/proof48.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/proof49.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/proof5.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/proof50.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/proof51.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/proof52.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/proof53.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/proof6.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/proof64.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/proof66.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/proof67.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/proof68.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/proof69.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/proof7.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/proof70.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/proof71.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/proof84.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/proof85.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/proof88.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/proof89.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/proof9.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/factors.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0000.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0001.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0002.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0003.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0004.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0005.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0011.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0012.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0013.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0014.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0015.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0022.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0023.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0024.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0025.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0033.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0034.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0035.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0044.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0045.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0055.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0111.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0112.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0113.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0114.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0115.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0122.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0123.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0124.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0125.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0133.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0134.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0135.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0144.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0145.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0155.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0222.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0223.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0224.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0225.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0233.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0234.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0235.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0244.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0245.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0255.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0333.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0334.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0335.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0344.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0345.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0355.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0444.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0445.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0455.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p0555.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p1111.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p1112.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p1113.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p1114.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p1115.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p1122.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p1123.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p1124.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p1125.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p1133.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p1134.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p1135.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p1144.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p1145.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p1155.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p1222.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p1223.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p1224.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p1225.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p1233.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p1234.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p1235.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p1244.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p1245.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p1255.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p1333.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p1334.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p1335.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p1344.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p1345.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p1355.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p1444.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p1445.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p1455.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p1555.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p2222.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p2223.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p2224.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p2225.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p2233.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p2234.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p2235.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p2244.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p2245.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p2255.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p2333.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p2334.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p2335.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p2344.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p2345.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p2355.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p2444.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p2445.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p2455.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p2555.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p3333.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p3334.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p3335.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p3344.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p3345.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p3355.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p3444.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p3445.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p3455.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p3555.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p4444.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p4445.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p4455.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p4555.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/p5555.lean"
compile "checkpoints/compromise_sixteen_20261202/tagminimal/checks.lean"
compile "checkpoints/compromise_sixteen_20261202/sx_Triangle.lean"
compile "checkpoints/compromise_seventeen_20261202/sv_Order.lean"

compile "checkpoints/compromise_generic_20261201/cg_FactorPullback.lean"
compile "checkpoints/compromise_generic_20261201/cg_IndependentPacking.lean"
compile "checkpoints/compromise_generic_20261201/cg_MultipleDegrees.lean"
compile "checkpoints/compromise_generic_20261201/cg_PaddedOrders.lean"
compile "checkpoints/compromise_generic_20261201/cg_PairedScore.lean"
compile "checkpoints/compromise_generic_20261201/cg_ProtectedParents.lean"
compile "checkpoints/compromise_generic_20261201/cg_ReturnCeiling.lean"
compile "checkpoints/compromise_generic_20261201/cg_ReturnReplacement.lean"
compile "checkpoints/compromise_generic_20261201/cg_SublinearOrders.lean"
compile "checkpoints/compromise_generic_20261201/cg_TagCharge.lean"
compile "checkpoints/compromise_generic_20261201/cg_WitnessScore.lean"
compile "checkpoints/compromise_seventeen_20261202/cases/n51_d17_h20_rpooled_table.lean"
compile "checkpoints/compromise_seventeen_20261202/cases/n51_d17_h21_rpooled_table.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/h19/weights.lean"
compile "checkpoints/compromise_seventeen_20261202/split/n51_d17_h18_r14_table.lean"
compile "checkpoints/compromise_seventeen_20261202/split/n51_d17_h18_r15_table.lean"
compile "checkpoints/compromise_generic_20261201/cg_PairedChecks.lean"
compile "checkpoints/compromise_generic_20261201/cg_PairedRoots.lean"
compile "checkpoints/compromise_generic_20261201/cg_StrongTags.lean"
compile "checkpoints/compromise_generic_20261201/cg_WitnessReplay.lean"
compile "checkpoints/compromise_seventeen_20261202/cases/n51_d17_h20_rpooled_checks.lean"
compile "checkpoints/compromise_seventeen_20261202/cases/n51_d17_h21_rpooled_checks.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/h19/g0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/h19/g1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/h19/g11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/h19/g15.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/h19/g16.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/h19/g21.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/h19/g22.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/h19/g23.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/h19/g3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/h19/g4.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/h19/g45.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/h19/g46.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/h19/g5.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/h19/g9.lean"
compile "checkpoints/compromise_seventeen_20261202/split/n51_d17_h18_r14_checks.lean"
compile "checkpoints/compromise_seventeen_20261202/split/n51_d17_h18_r15_checks.lean"
compile "checkpoints/compromise_seventeen_20261202/sv_Prefix.lean"
compile "checkpoints/compromise_generic_20261201/cg_PairedInterval.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/h19/data.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/h19/proof0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/h19/proof1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/h19/proof11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/h19/proof15.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/h19/proof16.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/h19/proof21.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/h19/proof22.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/h19/proof23.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/h19/proof3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/h19/proof4.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/h19/proof45.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/h19/proof46.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/h19/proof5.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/h19/proof9.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/h19/factors.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/h19/p0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/h19/p1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/h19/p127.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/h19/p15.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/h19/p21.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/h19/p23.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/h19/p255.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/h19/p3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/h19/p31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/h19/p5.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/h19/p63.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/h19/p7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/h19/p85.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/h19/p87.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/h19/p95.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/h19/checks.lean"
compile "checkpoints/compromise_seventeen_20261202/sv_Order50.lean"

compile "checkpoints/compromise_eleven_20261201/el_AllOrders.lean"
compile "checkpoints/compromise_generic_20261201/cg_FixedPartnerScore.lean"
compile "checkpoints/compromise_generic_20261201/cg_IndegreeSwitch.lean"
compile "checkpoints/compromise_generic_20261201/cg_PartialBudget.lean"
compile "checkpoints/compromise_generic_20261201/cg_RankHoles.lean"
compile "checkpoints/compromise_generic_20261201/cg_ReturnCertificates.lean"
compile "checkpoints/compromise_generic_20261201/cg_ReturnPacking.lean"
compile "checkpoints/compromise_generic_20261201/cg_SharedRange.lean"
compile "checkpoints/compromise_generic_20261201/cg_SpareHead.lean"
compile "checkpoints/compromise_generic_20261201/cg_ThinPreserving.lean"
compile "checkpoints/compromise_generic_20261201/cg_UniformCeiling.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/g0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/g1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/g11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/g18.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/g19.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/g20.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/g21.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/g22.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/g23.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/g3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/g30.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/g31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/g33.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/g34.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/g35.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/g4.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/g45.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/g46.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/g5.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/g6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/g7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/g9.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/g0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/g1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/g11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/g15.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/g16.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/g18.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/g19.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/g20.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/g21.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/g22.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/g23.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/g3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/g30.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/g31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/g33.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/g34.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/g35.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/g4.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/g45.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/g46.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/g5.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/g6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/g7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/g9.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/weights.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/g0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/g1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/g11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/g15.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/g16.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/g18.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/g19.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/g20.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/g21.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/g22.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/g23.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/g3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/g30.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/g31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/g33.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/g34.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/g35.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/g4.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/g45.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/g46.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/g5.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/g6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/g7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/g9.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/weights.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/g0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/g1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/g11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/g15.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/g18.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/g19.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/g20.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/g21.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/g22.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/g23.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/g3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/g30.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/g31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/g33.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/g34.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/g4.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/g45.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/g46.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/g5.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/g6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/g7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/g9.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/weights.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/data.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/data.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/data.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/data.lean"
compile "checkpoints/compromise_seventeen_20261202/split/n51_d17_h18_r10_table.lean"
compile "checkpoints/compromise_seventeen_20261202/split/n51_d17_h18_r11_table.lean"
compile "checkpoints/compromise_seventeen_20261202/split/n51_d17_h18_r12_table.lean"
compile "checkpoints/compromise_seventeen_20261202/split/n51_d17_h18_r13_table.lean"
compile "checkpoints/compromise_seventeen_20261202/split/n51_d17_h18_r6_table.lean"
compile "checkpoints/compromise_seventeen_20261202/split/n51_d17_h18_r7_table.lean"
compile "checkpoints/compromise_seventeen_20261202/split/n51_d17_h18_r8_table.lean"
compile "checkpoints/compromise_seventeen_20261202/split/n51_d17_h18_r9_table.lean"
compile "checkpoints/compromise_generic_20261201/cg_ArcRanks.lean"
compile "checkpoints/compromise_generic_20261201/cg_ExcessMaxima.lean"
compile "checkpoints/compromise_generic_20261201/cg_FixedPartnerReplay.lean"
compile "checkpoints/compromise_generic_20261201/cg_MissingRows.lean"
compile "checkpoints/compromise_generic_20261201/cg_PortScore.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/proof0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/proof1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/proof11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/proof18.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/proof19.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/proof20.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/proof21.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/proof22.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/proof23.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/proof3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/proof30.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/proof31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/proof33.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/proof34.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/proof35.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/proof4.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/proof45.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/proof46.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/proof5.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/proof6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/proof7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/proof9.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/weights.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/data.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/proof0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/proof1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/proof11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/proof15.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/proof16.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/proof18.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/proof19.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/proof20.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/proof21.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/proof22.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/proof23.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/proof3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/proof30.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/proof31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/proof33.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/proof34.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/proof35.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/proof4.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/proof45.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/proof46.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/proof5.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/proof6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/proof7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/proof9.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/data.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/proof0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/proof1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/proof11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/proof15.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/proof16.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/proof18.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/proof19.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/proof20.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/proof21.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/proof22.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/proof23.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/proof3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/proof30.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/proof31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/proof33.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/proof34.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/proof35.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/proof4.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/proof45.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/proof46.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/proof5.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/proof6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/proof7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/proof9.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/data.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/proof0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/proof1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/proof11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/proof15.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/proof18.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/proof19.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/proof20.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/proof21.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/proof22.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/proof23.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/proof3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/proof30.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/proof31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/proof33.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/proof34.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/proof4.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/proof45.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/proof46.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/proof5.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/proof6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/proof7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/proof9.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0000.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0001.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0002.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0003.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0004.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0005.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0011.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0012.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0013.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0014.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0015.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0022.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0023.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0024.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0025.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0033.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0034.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0035.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0044.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0045.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0055.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0111.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0112.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0113.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0114.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0115.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0122.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0123.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0124.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0125.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0133.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0134.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0135.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0144.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0145.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0155.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0222.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0223.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0224.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0225.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0233.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0234.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0235.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0244.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0245.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0255.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0333.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0334.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0335.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0344.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0345.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0355.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0444.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0445.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0455.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p0555.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p1111.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p1112.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p1113.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p1114.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p1115.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p1122.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p1123.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p1124.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p1125.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p1133.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p1134.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p1135.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p1144.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p1145.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p1155.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p1222.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p1223.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p1224.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p1225.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p1233.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p1234.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p1235.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p1244.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p1245.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p1255.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p1333.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p1334.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p1335.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p1344.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p1345.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p1355.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p1444.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p1445.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p1455.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p1555.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p2222.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p2223.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p2224.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p2225.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p2233.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p2234.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p2235.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p2244.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p2245.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p2255.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p2333.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p2334.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p2335.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p2344.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p2345.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p2355.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p2444.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p2445.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p2455.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p2555.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p3333.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p3334.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p3335.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p3344.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p3345.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p3355.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p3444.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p3445.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p3455.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p3555.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p4444.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p4445.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p4455.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p4555.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/p5555.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0000.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0001.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0002.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0003.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0004.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0005.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0011.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0012.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0013.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0014.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0015.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0022.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0023.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0024.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0025.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0033.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0034.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0035.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0044.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0045.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0055.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0111.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0112.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0113.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0114.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0115.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0122.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0123.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0124.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0125.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0133.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0134.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0135.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0144.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0145.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0155.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0222.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0223.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0224.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0225.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0233.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0234.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0235.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0244.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0245.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0255.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0333.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0334.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0335.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0344.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0345.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0355.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0444.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0445.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0455.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p0555.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p1111.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p1112.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p1113.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p1114.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p1115.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p1122.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p1123.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p1124.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p1125.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p1133.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p1134.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p1135.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p1144.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p1145.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p1155.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p1222.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p1223.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p1224.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p1225.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p1233.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p1234.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p1235.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p1244.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p1245.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p1255.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p1333.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p1334.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p1335.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p1344.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p1345.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p1355.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p1444.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p1445.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p1455.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p1555.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p2222.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p2223.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p2224.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p2225.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p2233.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p2234.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p2235.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p2244.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p2245.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p2255.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p2333.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p2334.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p2335.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p2344.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p2345.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p2355.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p2444.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p2445.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p2455.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p2555.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p3333.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p3334.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p3335.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p3344.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p3345.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p3355.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p3444.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p3445.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p3455.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p3555.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p4444.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p4445.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p4455.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p4555.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/p5555.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0000.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0001.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0002.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0003.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0004.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0005.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0011.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0012.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0013.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0014.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0015.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0022.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0023.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0024.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0025.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0033.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0034.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0035.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0044.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0045.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0055.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0111.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0112.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0113.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0114.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0115.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0122.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0123.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0124.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0125.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0133.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0134.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0135.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0144.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0145.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0155.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0222.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0223.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0224.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0225.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0233.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0234.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0235.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0244.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0245.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0255.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0333.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0334.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0335.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0344.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0345.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0355.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0444.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0445.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0455.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p0555.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p1111.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p1112.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p1113.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p1114.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p1115.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p1122.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p1123.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p1124.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p1125.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p1133.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p1134.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p1135.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p1144.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p1145.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p1155.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p1222.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p1223.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p1224.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p1225.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p1233.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p1234.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p1235.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p1244.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p1245.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p1255.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p1333.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p1334.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p1335.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p1344.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p1345.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p1355.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p1444.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p1445.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p1455.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p1555.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p2222.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p2223.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p2224.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p2225.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p2233.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p2234.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p2235.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p2244.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p2245.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p2255.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p2333.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p2334.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p2335.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p2344.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p2345.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p2355.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p2444.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p2445.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p2455.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p2555.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p3333.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p3334.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p3335.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p3344.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p3345.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p3355.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p3444.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p3445.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p3455.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p3555.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p4444.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p4445.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p4455.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p4555.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/p5555.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0000.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0001.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0002.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0003.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0004.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0005.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0011.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0012.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0013.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0014.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0015.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0022.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0023.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0024.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0025.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0033.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0034.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0035.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0044.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0045.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0055.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0111.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0112.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0113.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0114.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0115.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0122.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0123.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0124.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0125.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0133.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0134.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0135.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0144.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0145.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0155.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0222.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0223.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0224.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0225.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0233.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0234.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0235.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0244.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0245.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0255.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0333.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0334.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0335.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0344.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0345.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0355.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0444.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0445.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0455.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p0555.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p1111.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p1112.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p1113.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p1114.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p1115.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p1122.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p1123.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p1124.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p1125.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p1133.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p1134.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p1135.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p1144.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p1145.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p1155.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p1222.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p1223.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p1224.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p1225.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p1233.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p1234.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p1235.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p1244.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p1245.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p1255.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p1333.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p1334.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p1335.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p1344.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p1345.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p1355.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p1444.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p1445.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p1455.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p1555.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p2222.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p2223.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p2224.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p2225.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p2233.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p2234.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p2235.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p2244.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p2245.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p2255.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p2333.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p2334.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p2335.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p2344.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p2345.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p2355.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p2444.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p2445.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p2455.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p2555.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p3333.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p3334.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p3335.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p3344.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p3345.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p3355.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p3444.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p3445.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p3455.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p3555.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p4444.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p4445.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p4455.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p4555.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/p5555.lean"
compile "checkpoints/compromise_seventeen_20261202/split/n51_d17_h18_r10_checks.lean"
compile "checkpoints/compromise_seventeen_20261202/split/n51_d17_h18_r11_checks.lean"
compile "checkpoints/compromise_seventeen_20261202/split/n51_d17_h18_r12_checks.lean"
compile "checkpoints/compromise_seventeen_20261202/split/n51_d17_h18_r13_checks.lean"
compile "checkpoints/compromise_seventeen_20261202/split/n51_d17_h18_r6_checks.lean"
compile "checkpoints/compromise_seventeen_20261202/split/n51_d17_h18_r7_checks.lean"
compile "checkpoints/compromise_seventeen_20261202/split/n51_d17_h18_r8_checks.lean"
compile "checkpoints/compromise_seventeen_20261202/split/n51_d17_h18_r9_checks.lean"
compile "checkpoints/compromise_seventeen_20261202/sv_Ceiling.lean"
compile "checkpoints/compromise_generic_20261201/cg_PortReplay.lean"
compile "checkpoints/compromise_generic_20261201/cg_ZeroArcOrder.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/data.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/factors.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/p0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/p1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/p10.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/p106.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/p107.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/p11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/p111.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/p127.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/p15.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/p170.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/p171.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/p175.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/p191.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/p2.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/p22.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/p23.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/p255.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/p26.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/p27.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/p3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/p31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/p42.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/p43.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/p47.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/p5.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/p6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/p63.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/p7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/p90.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/p91.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/p95.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/factors.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/p0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/p1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/p10.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/p106.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/p107.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/p11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/p111.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/p127.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/p15.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/p170.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/p171.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/p175.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/p191.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/p2.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/p21.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/p22.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/p23.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/p255.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/p26.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/p27.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/p3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/p31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/p42.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/p43.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/p47.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/p5.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/p6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/p63.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/p7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/p86.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/p87.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/p90.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/p91.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/p95.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/factors.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/p0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/p1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/p10.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/p106.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/p107.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/p11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/p111.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/p127.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/p15.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/p170.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/p171.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/p175.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/p191.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/p2.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/p21.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/p22.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/p23.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/p255.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/p26.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/p27.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/p3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/p31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/p42.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/p43.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/p47.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/p5.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/p6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/p63.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/p7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/p85.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/p86.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/p87.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/p90.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/p91.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/p95.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t10/checks.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t7/checks.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t8/checks.lean"
compile "checkpoints/compromise_seventeen_20261202/paired/t9/checks.lean"
compile "checkpoints/compromise_generic_20261201/cg_PairedLocal.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/factors.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/p0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/p1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/p10.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/p106.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/p107.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/p11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/p111.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/p127.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/p15.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/p170.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/p171.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/p175.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/p191.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/p2.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/p255.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/p26.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/p27.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/p3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/p31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/p42.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/p43.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/p47.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/p6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/p63.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/p7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r2/checks.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r3/checks.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/r4/checks.lean"
compile "checkpoints/compromise_generic_20261201/cg_PairedCells.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/fixed8/checks.lean"
compile "checkpoints/compromise_seventeen_20261202/sv_TwoReturns.lean"
compile "checkpoints/compromise_generic_20261201/cg_PairedCosts.lean"
compile "checkpoints/compromise_seventeen_20261202/sv_Shared8.lean"
compile "checkpoints/compromise_generic_20261201/cg_PairedAxis.lean"
compile "checkpoints/compromise_generic_20261201/cg_PairedRates.lean"
compile "checkpoints/compromise_generic_20261201/cg_PairedReplay.lean"
compile "checkpoints/compromise_generic_20261201/cg_PairedLocalInterval.lean"
compile "checkpoints/compromise_seventeen_20261202/sv_Overlap10.lean"
compile "checkpoints/compromise_seventeen_20261202/sv_Overlap7.lean"
compile "checkpoints/compromise_seventeen_20261202/sv_Overlap8.lean"
compile "checkpoints/compromise_seventeen_20261202/sv_Overlap9.lean"
compile "checkpoints/compromise_generic_20261201/cg_SparsePositive.lean"
compile "checkpoints/compromise_seventeen_20261202/sv_Zero.lean"

compile "checkpoints/compromise_generic_20261201/cg_CommonParentBound.lean"
compile "checkpoints/compromise_generic_20261201/cg_ExtremalPartner.lean"
compile "checkpoints/compromise_generic_20261201/cg_PortCounts.lean"
compile "checkpoints/compromise_generic_20261201/cg_ThinCommonHeads.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/g0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/g1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/g11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/g18.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/g19.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/g20.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/g21.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/g22.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/g23.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/g3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/g30.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/g31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/g33.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/g34.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/g35.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/g4.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/g45.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/g46.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/g5.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/g6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/g7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/g9.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/weights.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/g0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/g1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/g11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/g18.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/g19.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/g20.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/g21.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/g22.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/g23.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/g3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/g30.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/g31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/g33.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/g34.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/g35.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/g4.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/g45.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/g46.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/g5.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/g6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/g7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/g9.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/weights.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/g0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/g1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/g11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/g18.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/g19.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/g20.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/g21.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/g22.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/g23.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/g3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/g30.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/g31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/g33.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/g34.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/g35.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/g4.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/g45.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/g46.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/g5.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/g6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/g7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/g9.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/weights.lean"
compile "checkpoints/compromise_seventeen_20261202/split/n51_d17_h18_r5_table.lean"
compile "checkpoints/compromise_generic_20261201/cg_IndependentOverlap.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/data.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/proof0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/proof1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/proof11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/proof18.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/proof19.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/proof20.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/proof21.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/proof22.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/proof23.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/proof3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/proof30.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/proof31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/proof33.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/proof34.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/proof35.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/proof4.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/proof45.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/proof46.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/proof5.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/proof6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/proof7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/proof9.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/data.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/proof0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/proof1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/proof11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/proof18.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/proof19.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/proof20.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/proof21.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/proof22.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/proof23.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/proof3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/proof30.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/proof31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/proof33.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/proof34.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/proof35.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/proof4.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/proof45.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/proof46.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/proof5.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/proof6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/proof7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/proof9.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/data.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/proof0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/proof1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/proof11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/proof18.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/proof19.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/proof20.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/proof21.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/proof22.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/proof23.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/proof3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/proof30.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/proof31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/proof33.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/proof34.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/proof35.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/proof4.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/proof45.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/proof46.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/proof5.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/proof6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/proof7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/proof9.lean"
compile "checkpoints/compromise_seventeen_20261202/split/n51_d17_h18_r5_checks.lean"
compile "checkpoints/compromise_seventeen_20261202/sv_PortFrame.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/factors.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/p0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/p1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/p10.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/p106.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/p107.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/p11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/p111.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/p127.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/p15.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/p170.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/p171.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/p175.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/p191.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/p2.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/p255.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/p26.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/p27.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/p3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/p31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/p42.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/p43.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/p47.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/p6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/p63.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/p7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/factors.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/p0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/p1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/p10.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/p106.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/p107.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/p11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/p111.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/p127.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/p15.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/p170.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/p171.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/p175.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/p191.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/p2.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/p255.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/p26.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/p27.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/p3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/p31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/p42.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/p43.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/p47.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/p6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/p63.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/p7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/factors.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/p0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/p1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/p10.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/p106.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/p107.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/p11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/p111.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/p127.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/p15.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/p170.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/p171.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/p175.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/p191.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/p2.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/p255.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/p26.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/p27.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/p3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/p31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/p42.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/p43.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/p47.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/p6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/p63.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/p7.lean"
compile "checkpoints/compromise_seventeen_20261202/sv_PartnerDegree.lean"
compile "checkpoints/compromise_seventeen_20261202/sv_Positive.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band3_4/checks.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band5_8/checks.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/band9_16/checks.lean"
compile "checkpoints/compromise_seventeen_20261202/sv_Band3_4.lean"
compile "checkpoints/compromise_seventeen_20261202/sv_Band5_8.lean"
compile "checkpoints/compromise_seventeen_20261202/sv_Band9_16.lean"
compile "checkpoints/compromise_seventeen_20261202/sv_SharedTwo.lean"

compile "checkpoints/compromise_generic_20261201/cg_ConditionalPorts.lean"
compile "checkpoints/compromise_generic_20261201/cg_IncidentWitness.lean"
compile "checkpoints/compromise_generic_20261201/cg_PairedWedge.lean"
compile "checkpoints/compromise_generic_20261201/cg_PartnerCells.lean"
compile "checkpoints/compromise_generic_20261201/cg_PartnerDeficit.lean"
compile "checkpoints/compromise_generic_20261201/cg_PartnerInjection.lean"
compile "checkpoints/compromise_generic_20261201/cg_PartnerPaths.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/g0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/g1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/g11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/g18.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/g19.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/g20.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/g21.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/g22.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/g23.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/g3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/g30.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/g31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/g33.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/g34.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/g35.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/g4.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/g45.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/g46.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/g5.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/g6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/g7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/g9.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/weights.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/g0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/g1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/g11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/g18.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/g19.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/g20.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/g21.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/g22.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/g23.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/g3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/g30.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/g31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/g33.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/g34.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/g35.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/g4.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/g45.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/g46.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/g5.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/g6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/g7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/g9.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/weights.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/g0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/g1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/g11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/g18.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/g19.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/g20.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/g21.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/g22.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/g23.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/g3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/g30.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/g31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/g33.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/g34.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/g35.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/g4.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/g45.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/g46.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/g5.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/g6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/g7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/g9.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/weights.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/g0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/g1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/g11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/g18.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/g19.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/g20.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/g21.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/g22.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/g23.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/g3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/g30.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/g31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/g33.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/g34.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/g35.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/g4.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/g45.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/g46.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/g5.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/g6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/g7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/g9.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/weights.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/g0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/g1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/g11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/g18.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/g19.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/g21.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/g22.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/g23.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/g3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/g30.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/g31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/g33.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/g34.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/g35.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/g4.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/g45.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/g46.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/g5.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/g6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/g7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/g9.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/weights.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/g0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/g1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/g11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/g18.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/g19.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/g20.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/g21.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/g22.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/g23.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/g3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/g30.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/g31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/g33.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/g34.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/g35.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/g4.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/g45.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/g46.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/g5.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/g6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/g7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/g9.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/weights.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/g0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/g1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/g11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/g18.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/g19.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/g20.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/g21.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/g22.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/g23.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/g3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/g30.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/g31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/g33.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/g34.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/g35.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/g4.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/g45.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/g46.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/g5.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/g6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/g7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/g9.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/weights.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/g0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/g1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/g11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/g18.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/g19.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/g20.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/g21.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/g22.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/g23.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/g3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/g30.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/g31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/g33.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/g34.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/g35.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/g4.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/g45.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/g46.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/g5.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/g6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/g7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/g9.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/weights.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/g0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/g1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/g11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/g18.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/g19.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/g20.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/g21.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/g22.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/g23.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/g3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/g30.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/g31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/g33.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/g34.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/g35.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/g4.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/g45.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/g46.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/g5.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/g6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/g7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/g9.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/weights.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/g0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/g1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/g11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/g18.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/g19.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/g20.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/g21.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/g22.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/g23.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/g3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/g30.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/g31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/g33.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/g34.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/g35.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/g4.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/g45.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/g46.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/g5.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/g6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/g7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/g9.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/weights.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/g0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/g1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/g11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/g18.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/g19.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/g20.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/g21.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/g22.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/g23.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/g3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/g30.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/g31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/g33.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/g34.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/g35.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/g4.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/g45.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/g46.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/g5.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/g6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/g7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/g9.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/weights.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/g0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/g1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/g11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/g18.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/g19.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/g20.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/g21.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/g22.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/g23.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/g3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/g30.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/g31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/g33.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/g34.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/g35.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/g4.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/g45.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/g46.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/g5.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/g6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/g7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/g9.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/weights.lean"
compile "checkpoints/compromise_generic_20261201/cg_CommonHeadNeutrals.lean"
compile "checkpoints/compromise_generic_20261201/cg_PartnerProfile.lean"
compile "checkpoints/compromise_generic_20261201/cg_VisiblePartners.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/data.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/proof0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/proof1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/proof11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/proof18.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/proof19.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/proof20.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/proof21.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/proof22.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/proof23.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/proof3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/proof30.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/proof31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/proof33.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/proof34.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/proof35.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/proof4.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/proof45.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/proof46.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/proof5.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/proof6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/proof7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/proof9.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/data.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/proof0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/proof1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/proof11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/proof18.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/proof19.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/proof20.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/proof21.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/proof22.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/proof23.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/proof3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/proof30.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/proof31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/proof33.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/proof34.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/proof35.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/proof4.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/proof45.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/proof46.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/proof5.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/proof6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/proof7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/proof9.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/data.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/proof0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/proof1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/proof11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/proof18.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/proof19.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/proof20.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/proof21.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/proof22.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/proof23.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/proof3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/proof30.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/proof31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/proof33.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/proof34.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/proof35.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/proof4.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/proof45.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/proof46.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/proof5.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/proof6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/proof7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/proof9.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/data.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/proof0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/proof1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/proof11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/proof18.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/proof19.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/proof20.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/proof21.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/proof22.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/proof23.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/proof3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/proof30.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/proof31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/proof33.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/proof34.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/proof35.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/proof4.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/proof45.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/proof46.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/proof5.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/proof6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/proof7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/proof9.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/data.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/proof0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/proof1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/proof11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/proof18.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/proof19.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/proof21.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/proof22.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/proof23.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/proof3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/proof30.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/proof31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/proof33.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/proof34.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/proof35.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/proof4.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/proof45.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/proof46.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/proof5.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/proof6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/proof7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/proof9.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/data.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/proof0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/proof1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/proof11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/proof18.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/proof19.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/proof20.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/proof21.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/proof22.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/proof23.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/proof3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/proof30.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/proof31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/proof33.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/proof34.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/proof35.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/proof4.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/proof45.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/proof46.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/proof5.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/proof6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/proof7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/proof9.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/data.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/proof0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/proof1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/proof11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/proof18.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/proof19.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/proof20.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/proof21.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/proof22.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/proof23.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/proof3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/proof30.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/proof31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/proof33.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/proof34.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/proof35.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/proof4.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/proof45.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/proof46.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/proof5.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/proof6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/proof7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/proof9.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/data.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/proof0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/proof1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/proof11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/proof18.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/proof19.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/proof20.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/proof21.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/proof22.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/proof23.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/proof3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/proof30.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/proof31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/proof33.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/proof34.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/proof35.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/proof4.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/proof45.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/proof46.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/proof5.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/proof6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/proof7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/proof9.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/data.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/proof0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/proof1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/proof11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/proof18.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/proof19.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/proof20.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/proof21.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/proof22.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/proof23.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/proof3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/proof30.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/proof31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/proof33.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/proof34.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/proof35.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/proof4.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/proof45.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/proof46.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/proof5.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/proof6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/proof7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/proof9.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/data.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/proof0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/proof1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/proof11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/proof18.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/proof19.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/proof20.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/proof21.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/proof22.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/proof23.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/proof3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/proof30.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/proof31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/proof33.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/proof34.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/proof35.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/proof4.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/proof45.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/proof46.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/proof5.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/proof6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/proof7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/proof9.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/data.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/proof0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/proof1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/proof11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/proof18.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/proof19.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/proof20.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/proof21.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/proof22.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/proof23.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/proof3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/proof30.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/proof31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/proof33.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/proof34.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/proof35.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/proof4.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/proof45.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/proof46.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/proof5.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/proof6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/proof7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/proof9.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/data.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/proof0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/proof1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/proof11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/proof18.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/proof19.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/proof20.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/proof21.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/proof22.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/proof23.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/proof3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/proof30.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/proof31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/proof33.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/proof34.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/proof35.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/proof4.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/proof45.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/proof46.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/proof5.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/proof6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/proof7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/proof9.lean"
compile "checkpoints/compromise_seventeen_20261202/sv_RowParents.lean"
compile "checkpoints/compromise_generic_20261201/cg_CommonHeadCarrier.lean"
compile "checkpoints/compromise_generic_20261201/cg_FirstCeilingPartners.lean"
compile "checkpoints/compromise_generic_20261201/cg_PartnerEnvelope.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/factors.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/p0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/p1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/p10.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/p106.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/p107.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/p11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/p111.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/p127.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/p15.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/p170.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/p171.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/p175.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/p191.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/p2.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/p255.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/p26.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/p27.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/p3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/p31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/p42.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/p43.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/p47.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/p6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/p63.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/p7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/factors.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/p0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/p1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/p10.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/p106.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/p107.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/p11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/p111.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/p127.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/p15.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/p170.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/p171.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/p175.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/p191.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/p2.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/p255.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/p26.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/p27.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/p3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/p31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/p42.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/p43.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/p47.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/p6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/p63.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/p7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/factors.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/p0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/p1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/p10.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/p106.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/p107.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/p11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/p111.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/p127.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/p15.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/p170.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/p171.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/p175.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/p191.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/p2.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/p255.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/p26.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/p27.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/p3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/p31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/p42.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/p43.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/p47.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/p6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/p63.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/p7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/factors.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/p0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/p1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/p10.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/p106.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/p107.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/p11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/p111.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/p127.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/p15.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/p170.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/p171.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/p175.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/p191.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/p2.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/p255.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/p26.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/p27.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/p3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/p31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/p42.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/p43.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/p47.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/p6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/p63.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/p7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/factors.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/p0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/p1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/p10.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/p106.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/p107.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/p11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/p111.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/p127.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/p15.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/p170.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/p171.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/p175.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/p191.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/p2.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/p255.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/p26.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/p27.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/p3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/p31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/p42.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/p43.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/p47.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/p6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/p63.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/p7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/factors.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/p0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/p1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/p10.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/p106.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/p107.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/p11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/p111.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/p127.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/p15.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/p170.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/p171.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/p175.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/p191.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/p2.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/p255.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/p26.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/p27.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/p3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/p31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/p42.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/p43.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/p47.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/p6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/p63.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/p7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/factors.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/p0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/p1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/p10.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/p106.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/p107.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/p11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/p111.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/p127.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/p15.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/p170.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/p171.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/p175.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/p191.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/p2.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/p255.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/p26.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/p27.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/p3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/p31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/p42.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/p43.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/p47.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/p6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/p63.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/p7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/factors.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/p0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/p1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/p10.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/p106.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/p107.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/p11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/p111.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/p127.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/p15.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/p170.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/p171.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/p175.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/p191.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/p2.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/p255.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/p26.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/p27.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/p3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/p31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/p42.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/p43.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/p47.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/p6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/p63.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/p7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/factors.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/p0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/p1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/p10.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/p106.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/p107.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/p11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/p111.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/p127.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/p15.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/p170.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/p171.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/p175.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/p191.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/p2.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/p255.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/p26.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/p27.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/p3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/p31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/p42.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/p43.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/p47.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/p6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/p63.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/p7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/factors.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/p0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/p1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/p10.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/p106.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/p107.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/p11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/p111.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/p127.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/p15.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/p170.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/p171.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/p175.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/p191.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/p2.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/p255.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/p26.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/p27.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/p3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/p31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/p42.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/p43.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/p47.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/p6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/p63.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/p7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/factors.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/p0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/p1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/p10.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/p106.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/p107.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/p11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/p111.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/p127.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/p15.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/p170.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/p171.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/p175.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/p191.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/p2.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/p255.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/p26.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/p27.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/p3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/p31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/p42.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/p43.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/p47.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/p6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/p63.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/p7.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/factors.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/p0.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/p1.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/p10.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/p106.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/p107.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/p11.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/p111.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/p127.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/p15.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/p170.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/p171.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/p175.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/p191.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/p2.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/p255.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/p26.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/p27.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/p3.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/p31.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/p42.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/p43.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/p47.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/p6.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/p63.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/p7.lean"
compile "checkpoints/compromise_generic_20261201/cg_SaturatedPartner.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end14/checks.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/end15/checks.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/one16_18/checks.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths11_11/checks.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z0/checks.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths12z1/checks.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths1_4/checks.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths5_6/checks.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths7_8/checks.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/paths9_10/checks.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two0_13/checks.lean"
compile "checkpoints/compromise_seventeen_20261202/compact/two14_18/checks.lean"
compile "checkpoints/compromise_seventeen_20261202/sv_SoleHead.lean"
compile "checkpoints/compromise_seventeen_20261202/sv_PathCounting.lean"
compile "checkpoints/compromise_seventeen_20261202/sv_ProfileFrame.lean"
compile "checkpoints/compromise_seventeen_20261202/sv_Cover.lean"
compile "checkpoints/compromise_seventeen_20261202/sv_Triangle.lean"
compile "checkpoints/compromise_eighteen_20261202/et_Order.lean"

compile "checkpoints/compromise_generic_20261201/cg_DeletionWitness.lean"
compile "checkpoints/triangle_arbitrary_20261202/cofinal/LexPower.lean"
compile "checkpoints/triangle_arbitrary_20261202/cofinal/WeightedGrid.lean"
compile "checkpoints/triangle_arbitrary_20261202/cofinal/RegularQuotients.lean"
compile "checkpoints/triangle_arbitrary_20261202/cofinal/Seventeen.lean"
compile "checkpoints/triangle_arbitrary_20261202/cofinal/RationalEquivalence.lean"
compile "checkpoints/triangle_arbitrary_20261202/payment/ThreeSupport.lean"
compile "checkpoints/triangle_arbitrary_20261202/payment/SupportClosure.lean"
compile "checkpoints/triangle_arbitrary_20261202/payment/PortCapacity.lean"
compile "checkpoints/triangle_arbitrary_20261202/extremal/BundleSwitch.lean"
compile "checkpoints/triangle_arbitrary_20261202/extremal/RankSaturation.lean"
compile "checkpoints/triangle_arbitrary_20261202/deletion/ParentCover.lean"

compile "checkpoints/compromise_eighteen_20261202/affine/h22/n54_d18_h22_rpooled_table.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/h21/g0.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/h21/g1.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/h21/g11.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/h21/g15.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/h21/g16.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/h21/g21.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/h21/g22.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/h21/g23.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/h21/g3.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/h21/g4.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/h21/g45.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/h21/g46.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/h21/g5.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/h21/g9.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/h21/weights.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/n53h19/g0.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/n53h19/g1.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/n53h19/g11.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/n53h19/g15.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/n53h19/g16.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/n53h19/g21.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/n53h19/g22.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/n53h19/g23.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/n53h19/g3.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/n53h19/g4.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/n53h19/g45.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/n53h19/g46.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/n53h19/g5.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/n53h19/g9.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/n53h19/weights.lean"
compile "checkpoints/compromise_generic_20261201/cg_MixedPadding.lean"
compile "checkpoints/triangle_arbitrary_20261202/deletion/IncompatibleWeights.lean"
compile "checkpoints/compromise_eighteen_20261202/affine/h22/n54_d18_h22_rpooled_checks.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/h21/data.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/h21/proof0.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/h21/proof1.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/h21/proof11.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/h21/proof15.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/h21/proof16.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/h21/proof21.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/h21/proof22.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/h21/proof23.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/h21/proof3.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/h21/proof4.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/h21/proof45.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/h21/proof46.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/h21/proof5.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/h21/proof9.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/n53h19/data.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/n53h19/proof0.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/n53h19/proof1.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/n53h19/proof11.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/n53h19/proof15.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/n53h19/proof16.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/n53h19/proof21.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/n53h19/proof22.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/n53h19/proof23.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/n53h19/proof3.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/n53h19/proof4.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/n53h19/proof45.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/n53h19/proof46.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/n53h19/proof5.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/n53h19/proof9.lean"
compile "checkpoints/compromise_eighteen_20261202/et_Padding.lean"
compile "checkpoints/triangle_arbitrary_20261202/deletion/NearRegular.lean"
compile "checkpoints/triangle_arbitrary_20261202/payment/SquarePorts.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/h21/factors.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/h21/p0.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/h21/p1.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/h21/p127.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/h21/p15.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/h21/p21.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/h21/p23.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/h21/p255.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/h21/p3.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/h21/p31.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/h21/p5.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/h21/p63.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/h21/p7.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/h21/p85.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/h21/p87.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/h21/p95.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/n53h19/factors.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/n53h19/p0.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/n53h19/p1.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/n53h19/p127.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/n53h19/p15.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/n53h19/p21.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/n53h19/p23.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/n53h19/p255.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/n53h19/p3.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/n53h19/p31.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/n53h19/p5.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/n53h19/p63.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/n53h19/p7.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/n53h19/p85.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/n53h19/p87.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/n53h19/p95.lean"
compile "checkpoints/triangle_arbitrary_20261202/deletion/FixedShortfall.lean"
compile "checkpoints/triangle_arbitrary_20261202/extremal/BandSaturation.lean"
compile "checkpoints/triangle_arbitrary_20261202/payment/SquareBridge.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/h21/checks.lean"
compile "checkpoints/compromise_eighteen_20261202/compact/n53h19/checks.lean"
compile "checkpoints/triangle_arbitrary_20261202/Frontier.lean"
compile "checkpoints/triangle_arbitrary_20261202/payment/FourSupport.lean"
compile "checkpoints/compromise_eighteen_20261202/et_Order53.lean"

# Degree-18 maximum-indegree and return-count bounds at order 54.
compile "checkpoints/compromise_generic_20261201/cg_CompletedReturns.lean"
compile "checkpoints/compromise_eighteen_20261202/et_Ceiling.lean"
compile "checkpoints/compromise_eighteen_20261202/max20/ZeroMaxima.lean"
r18=checkpoints/compromise_eighteen_20261202
compile "$r18/max20/Palette.lean"
compile "$r18/max20/Window.lean"
compile "$r18/max20/PackedReplay.lean"
for folder in "$r18"/compact/r{3..8} "$r18"/max20/packed "$r18"/compact/h20r{1..5}; do
  for src in "$folder"/g[0-9]*.lean "$folder"/weights.lean "$folder"/data.lean \
      "$folder"/proof[0-9]*.lean "$folder"/factors.lean "$folder"/p[0-9]*.lean "$folder"/checks.lean; do
    compile "$src"
  done
done
for sub in r{9..16} h20r{6..15}; do
  folder="$r18/affine/$sub"
  for src in "$folder"/*_table.lean "$folder"/*_checks.lean; do
    compile "$src"
  done
done
compile "$r18/max20/PackedCase.lean"
compile "$r18/et_Return19.lean"
compile "$r18/et_Return20.lean"
compile "$r18/max20/Exclude20.lean"
compile "checkpoints/compromise_generic_20261201/cg_SimultaneousReturns.lean"
compile "checkpoints/triangle_arbitrary_20261202/ShellSegment.lean"
compile "checkpoints/triangle_arbitrary_20261202/ShellReturns.lean"
compile "checkpoints/compromise_eighteen_20261202/et_Shell.lean"

compile "checkpoints/triangle_arbitrary_20261202/payment/SquareInduction.lean"
compile "checkpoints/triangle_arbitrary_20261202/deletion/SquareObstruction.lean"
compile "checkpoints/triangle_arbitrary_20261202/deletion/PrimeSupport.lean"
compile "checkpoints/triangle_arbitrary_20261202/deletion/PrimeColumns.lean"
compile "checkpoints/triangle_arbitrary_20261202/deletion/ColumnBalance.lean"
compile "checkpoints/triangle_arbitrary_20261202/StrongFrontier.lean"

# Plan A strip kernel (graded ball laws, ABCZ harmonic potential, blow-up transfer)
# and core-surplus boosted pair-count frontiers (V1: r >= 80, q >= r + 10; V2: r >= 43, q >= r + 2, 37 open cells).
lake build LeanCH.BR.BRq3Base LeanCH.BR.BRWideFirstFunnel LeanCH.BR.BR66Cycle
for src in \
  checkpoints/kernel_20261201/kn_GradedKernelBase.lean \
  checkpoints/kernel_20261201/PublicGradedKernel.lean \
  checkpoints/kernel_20261201/kn_PairBoost.lean \
  checkpoints/kernel_20261201/v2certs/Defs.lean; do
  compile "$src"
done
v2_shards=(
  checkpoints/kernel_20261201/v2certs/Exc01.lean
  checkpoints/kernel_20261201/v2certs/Exc02.lean
  checkpoints/kernel_20261201/v2certs/Exc03.lean
  checkpoints/kernel_20261201/v2certs/Exc04.lean
  checkpoints/kernel_20261201/v2certs/Direct01.lean
  checkpoints/kernel_20261201/v2certs/Direct02.lean
  checkpoints/kernel_20261201/v2certs/Direct03.lean
  checkpoints/kernel_20261201/v2certs/Direct04.lean
  checkpoints/kernel_20261201/v2certs/Direct05.lean
  checkpoints/kernel_20261201/v2certs/Direct06.lean
  checkpoints/kernel_20261201/v2certs/Direct07.lean
  checkpoints/kernel_20261201/v2certs/Direct08.lean
  checkpoints/kernel_20261201/v2certs/Direct09.lean
  checkpoints/kernel_20261201/v2certs/Direct10.lean
  checkpoints/kernel_20261201/v2certs/Direct11.lean
  checkpoints/kernel_20261201/v2certs/Direct12.lean
  checkpoints/kernel_20261201/v2certs/Direct13.lean
  checkpoints/kernel_20261201/v2certs/Direct14.lean
  checkpoints/kernel_20261201/v2certs/Direct15.lean
  checkpoints/kernel_20261201/v2certs/Direct16.lean
  checkpoints/kernel_20261201/v2certs/Direct17.lean
  checkpoints/kernel_20261201/v2certs/Direct18.lean
  checkpoints/kernel_20261201/v2certs/Direct19.lean
  checkpoints/kernel_20261201/v2certs/Direct20.lean
  checkpoints/kernel_20261201/v2certs/Direct21.lean
  checkpoints/kernel_20261201/v2certs/Direct22.lean
  checkpoints/kernel_20261201/v2certs/Direct23.lean
  checkpoints/kernel_20261201/v2certs/Direct24.lean
  checkpoints/kernel_20261201/v2certs/Direct25.lean
  checkpoints/kernel_20261201/v2certs/Direct26.lean
  checkpoints/kernel_20261201/v2certs/Direct27.lean
  checkpoints/kernel_20261201/v2certs/Direct28.lean
  checkpoints/kernel_20261201/v2certs/Direct29.lean
)
for ((i = 0; i < ${#v2_shards[@]}; i += 2)); do
  compile "${v2_shards[i]}" &
  p1=$!
  if (( i + 1 < ${#v2_shards[@]} )); then
    compile "${v2_shards[i+1]}" &
    p2=$!
    wait "$p1"
    wait "$p2"
  else
    wait "$p1"
  fi
done
for src in \
  checkpoints/kernel_20261201/kn_PairBoostV2Certs.lean \
  checkpoints/kernel_20261201/kn_PairBoostV2.lean \
  checkpoints/kernel_20261201/PublicPairBoost.lean \
  checkpoints/PublicFrontier.lean; do
  compile "$src"
done

# Complete above-the-diagonal Caccetta-Haggkvist theorem (all q >= r, zero open cells).
lake build LeanCH.BR.BRq2 LeanCH.BR.BRq3Base
for src in \
  checkpoints/above_diagonal/Core.lean \
  checkpoints/above_diagonal/DPFloor.lean \
  checkpoints/subdiagonal/RetainedJump.lean \
  checkpoints/above_diagonal/RelV.lean \
  checkpoints/above_diagonal/WideTopExcursion.lean \
  checkpoints/above_diagonal/AnalyticTail.lean \
  checkpoints/above_diagonal/CertsDefs.lean; do
  compile "$src"
done
above_diag_shards=(
  checkpoints/above_diagonal/certs/Shard01.lean
  checkpoints/above_diagonal/certs/Shard02.lean
  checkpoints/above_diagonal/certs/Shard03.lean
  checkpoints/above_diagonal/certs/Shard04.lean
  checkpoints/above_diagonal/certs/Shard05.lean
  checkpoints/above_diagonal/certs/Shard06.lean
  checkpoints/above_diagonal/certs/Shard07.lean
  checkpoints/above_diagonal/certs/Shard08.lean
)
for src in "${above_diag_shards[@]}"; do
  compile "$src"
done
for src in \
  checkpoints/above_diagonal/FiniteCerts.lean \
  checkpoints/above_diagonal/AboveDiagonalAll.lean; do
  compile "$src"
done

for module in RowPacking Order Winding CapstoneEntry BlockExits FanRing FanRingOne ExteriorExcursion CycleSpliceDescent CycleAnchorWindow EndpointChoiceControl TightTen; do
  compile "checkpoints/subdiagonal/$module.lean"
done

# Exact finite-n flag-algebra sum-of-squares proofs (q = 3 triangle bounds:
# N = 5 gives 1721/5000 = 0.3442; N = 6 gives 171/500 = 0.3420 and 17/50 = 0.3400,
# improving HKN 0.3465 by 49.4% of the remaining gap to 1/3).
lake build LeanCH.BR.CH.Conjecture
flag_sos_files=(
  checkpoints/flag_sos_20261202/FlagSOSBase.lean
  checkpoints/flag_sos_20261202/CanonBase.lean
  checkpoints/flag_sos_20261202/TriFreeCanon5.lean
  checkpoints/flag_sos_20261202/FlagSOSN5.lean
  checkpoints/flag_sos_20261202/Canon6Base.lean
  checkpoints/flag_sos_20261202/Canon6Data.lean
  checkpoints/flag_sos_20261202/TriFreeCanon6_0.lean
  checkpoints/flag_sos_20261202/TriFreeCanon6_1.lean
  checkpoints/flag_sos_20261202/TriFreeCanon6_2.lean
  checkpoints/flag_sos_20261202/TriFreeCanon6_3.lean
  checkpoints/flag_sos_20261202/TriFreeCanon6.lean
  checkpoints/flag_sos_20261202/FlagSOSN6Base.lean
  checkpoints/flag_sos_20261202/FlagSOSN6Data.lean
  checkpoints/flag_sos_20261202/FlagSOSN6Eval_0.lean
  checkpoints/flag_sos_20261202/FlagSOSN6Eval_1.lean
  checkpoints/flag_sos_20261202/FlagSOSN6Eval_2.lean
  checkpoints/flag_sos_20261202/FlagSOSN6Eval_3.lean
  checkpoints/flag_sos_20261202/FlagSOSN6.lean
  checkpoints/flag_sos_20261202/FlagSOSN6T4Base.lean
  checkpoints/flag_sos_20261202/FlagSOSN6T0Base.lean
  checkpoints/flag_sos_20261202/FlagSOSN6T4_17_50Data.lean
  checkpoints/flag_sos_20261202/FlagSOSN6T4_17_50Eval_0.lean
  checkpoints/flag_sos_20261202/FlagSOSN6T4_17_50Eval_1.lean
  checkpoints/flag_sos_20261202/FlagSOSN6T4_17_50Eval_2.lean
  checkpoints/flag_sos_20261202/FlagSOSN6T4_17_50Eval_3.lean
  checkpoints/flag_sos_20261202/FlagSOSN6T4_17_50.lean
  checkpoints/flag_sos_20261202/PublicFlagSOS.lean
  checkpoints/flag_sos_20261202/DistFlagN3Base.lean
  checkpoints/flag_sos_20261202/DistFlagN3_q4.lean
  checkpoints/flag_sos_20261202/DistFlagN3_q5.lean
  checkpoints/flag_sos_20261202/DistFlagN3_q6.lean
  checkpoints/flag_sos_20261202/DistFlagN3_q7.lean
  checkpoints/flag_sos_20261202/DistFlagN3_q8.lean
  checkpoints/flag_sos_20261202/PublicDistFlagN3.lean
)
for src in "${flag_sos_files[@]}"; do
  compile "$src"
done

# Triangle row, including results using the strip kernel above.
compile "checkpoints/triangle_arbitrary_20261202/extremal/OppositePaths.lean"
compile "checkpoints/triangle_arbitrary_20261202/NeutralRectangle.lean"
compile "checkpoints/triangle_arbitrary_20261202/extremal/OppositeCut.lean"
compile "checkpoints/triangle_arbitrary_20261202/extremal/RankClass.lean"
compile "checkpoints/triangle_arbitrary_20261202/payment/HarmonicSupport.lean"
compile "checkpoints/triangle_arbitrary_20261202/payment/ModularSupport.lean"
compile "checkpoints/triangle_arbitrary_20261202/payment/FivePrices.lean"
compile "checkpoints/triangle_arbitrary_20261202/payment/SixSupport.lean"
compile "checkpoints/triangle_arbitrary_20261202/payment/SkewVariance.lean"
compile "checkpoints/triangle_arbitrary_20261202/payment/SupportSquare.lean"
compile "checkpoints/triangle_arbitrary_20261202/cofinal/VoltageCompression.lean"
compile "checkpoints/triangle_arbitrary_20261202/cofinal/VoltageObstruction.lean"
compile "checkpoints/triangle_arbitrary_20261202/cofinal/ForcedPattern.lean"
compile "checkpoints/triangle_arbitrary_20261202/cofinal/ProjectionBudget.lean"
compile "checkpoints/triangle_arbitrary_20261202/RectangleFrontier.lean"

compile "checkpoints/triangle_arbitrary_20261202/deletion/DeletionCost.lean"
compile "checkpoints/compromise_eighteen_20261202/et_FourDeletion.lean"
compile "checkpoints/triangle_arbitrary_20261202/deletion/CopiedHeads.lean"
compile "checkpoints/compromise_eighteen_20261202/low19/PositiveMass.lean"
compile "checkpoints/compromise_eighteen_20261202/low19/PositiveIncome.lean"
for src in AlternatingSupport MarkedPayment TightPayment FloorDescent AmbientPayment; do
  compile "checkpoints/triangle_arbitrary_20261202/payment/$src.lean"
done

compile "checkpoints/triangle_arbitrary_20261202/deletion/CopyCut.lean"
for src in RootedTriple MinimumAnchor BlockerRepair ParentCycle BlockedLayers FourCopies BranchingParents ParentSetBudget BlockerClosure BlockerExchange BlockerLayers BlockerTriples ParentRestore; do
  compile "checkpoints/triangle_arbitrary_20261202/deletion/$src.lean"
done
compile "checkpoints/triangle_arbitrary_20261202/extremal/CommonHeadRows.lean"
for src in MinimumReceiver ReceiverFork OrdinaryTransfer; do
  compile "checkpoints/triangle_arbitrary_20261202/payment/$src.lean"
done
for src in PathIncomeLaw CellBudget PortBalance PortRow CellSpec PairedColor Profile TripleCount Overlap{7..11} Zero; do
  compile "$r18/low19/$src.lean"
done

echo "Checkpoint files: $compiled compiled, $skipped up to date."
ci_report

if [[ ${1:-} == --build-only ]]; then
  exit 0
fi

replay_capstone
