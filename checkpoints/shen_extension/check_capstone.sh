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
  local lean_options=()
  case "$src" in
    */CHRootExclusions*.lean|*/CHRuleCatalog*.lean|*/CHLinearClosure.lean|*/CHForwardCatalog.lean|*/PackingForwardRules.lean|*/CatalogRuleRegistration.lean|*/CatalogSync*.lean|*/CatalogLinearReplayTest.lean|*/CatalogFamilyPayments*.lean|*/IntegratedGraphRules*.lean|*/BankGain.lean|*/TopOrder.lean|checkpoints/gate6/*.lean|checkpoints/above_diagonal/Core.lean)
      lean_options=(-DwarningAsError=true) ;;
  esac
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
    lake env lean "${lean_options[@]}" -o "$out" "$src" > "$log" 2>&1 || status=$?
    cat "$log"
    if ((status != 0)); then
      ci_lean_error "$src" "$log"
      return "$status"
    fi
  else
    lake env lean "${lean_options[@]}" -o "$out" "$src"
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
for module in PortParentInvariant LabelledLeakageCapacity LabelledLeakageControl SoleExitWeightGap TwoExitOverlapCap TwoHeadRepairLanes TwoHeadRepairReplay TwoHeadRepairReroot OneParentReroot RerootTerminalRows TwoHeadForcedMiss ParentReturnDeposit TwoParentWithdrawalDual TwoParentReturnPivot TwoParentOpposedBanks TwoParentOldWeight TwoParentReturnCapacity SparseParentDual NativeReturnAccounts TwoParentReverseCharge ReturnSponsorMass MissedFreshCut LateTargetReach ReturnTargetReach ReturnTargetCycles CrossValueOmissions ReturnCycleOmissions ReturnSuffixCover OmittedCycleProgress RestorationAtGate SharedExitReturn MenuEscapeGrowth LastArcGatePayment LastArcPriceTransport LastArcCompetitor LastArcDistanceConflict LastArcSeparatorSink LastArcMergePayment LastArcReturnMenu LastArcHeadDeposit LastArcMenuPayment CycleSpread EndpointBills ThirdPrice DepositTrace AttachmentLaws BoundaryReceiverWitness ReceiverMixture ReceiverRetry ReceiverRetryMerge ReceiverTwoLoss ReceiverBank CorridorOriginalBills ReceiverBankPrice ReceiverSharedBank IndependentReturnGeometry ReturnIncidenceAntichain; do
  compile "checkpoints/shen_extension/$module.lean"
done
mkdir -p .lake/build/lib/lean/checkpoints/graph_classes_20261130
compile "checkpoints/graph_classes_20261130/NoOutFork.lean"
compile "checkpoints/graph_classes_20261130/DominanceCycle.lean"
compile "checkpoints/graph_classes_20261130/CommonExitMargin.lean"
compile "checkpoints/graph_classes_20261130/OutForkDefect.lean"
compile "checkpoints/graph_classes_20261130/TerminalClusterDefect.lean"
compile "checkpoints/graph_classes_20261130/RecursiveClusterTower.lean"
compile "checkpoints/graph_classes_20261130/ClusterNonModularity.lean"
compile "checkpoints/fisher_ssnc/GrowthRecurrence.lean"
compile "checkpoints/fisher_ssnc/GrowthCoefficient.lean"
compile "checkpoints/fisher_ssnc/Fisher.lean"
for module in CHRootExclusionsCore CHRuleCatalogCore CHExitSuppliers CHContextCatalog; do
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
compile "checkpoints/shen_extension/CHLinearClosure.lean"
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

compile "checkpoints/shen_extension/BankGain.lean"
compile "checkpoints/shen_extension/TopOrder.lean"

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
compile "checkpoints/graph_classes_20261130/FlatDefectCollapse.lean"
compile "checkpoints/graph_classes_20261130/EntryAndSlackDefect.lean"
compile "checkpoints/graph_classes_20261130/CleanParentIdentities.lean"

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

lake build LeanCH.CompromiseFrameGrowth LeanCH.CompromiseTenLocal LeanCH.CompromiseSurplus \
  LeanCH.CHWeightSeparation LeanCH.CompromiseWeighted
compile "checkpoints/compromise_generic_20261201/cg_Frame.lean"
compile "checkpoints/compromise_generic_20261201/cg_MixedTransport.lean"
for module in el_Frame el_SharpTransport el_FourCore el_Eight el_NineNoReturn el_NineReturns el_Remaining el_Order el_ParentThreshold; do
  compile "checkpoints/compromise_eleven_20261201/$module.lean"
done
compile "checkpoints/compromise_generic_20261201/cg_CyclicPotential.lean"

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

for module in RowPacking Order Winding CapstoneEntry BlockExits FanRing FanRingOne ExteriorExcursion \
  CycleSpliceDescent CycleAnchorWindow EndpointChoiceControl TightTen; do
  compile "checkpoints/subdiagonal/$module.lean"
done

# Exact finite-n zero-blowup N = 4 layered-ball + co-in-ball distance flag-algebra bound
# (q = 4: 21 * n <= 80 * r, alpha = 0.26250, n / r >= 3.8095).
lake build LeanCH.BR.CH.Conjecture
for src in \
  checkpoints/dist_flag_n4_20261203/DistFlagN4Base.lean \
  checkpoints/dist_flag_n4_20261203/DistFlagN4_q4Data.lean; do
  compile "$src"
done
dist_flag_n4_shards=(
  checkpoints/dist_flag_n4_20261203/DistFlagN4_q4Eval_0.lean
  checkpoints/dist_flag_n4_20261203/DistFlagN4_q4Eval_1.lean
  checkpoints/dist_flag_n4_20261203/DistFlagN4_q4Eval_2.lean
  checkpoints/dist_flag_n4_20261203/DistFlagN4_q4Eval_3.lean
  checkpoints/dist_flag_n4_20261203/DistFlagN4_q4Eval_4.lean
  checkpoints/dist_flag_n4_20261203/DistFlagN4_q4Eval_5.lean
  checkpoints/dist_flag_n4_20261203/DistFlagN4_q4Eval_6.lean
  checkpoints/dist_flag_n4_20261203/DistFlagN4_q4Eval_7.lean
)
for ((i = 0; i < ${#dist_flag_n4_shards[@]}; i += 2)); do
  compile "${dist_flag_n4_shards[i]}" &
  p1=$!
  if (( i + 1 < ${#dist_flag_n4_shards[@]} )); then
    compile "${dist_flag_n4_shards[i+1]}" &
    p2=$!
    wait "$p1"
    wait "$p2"
  else
    wait "$p1"
  fi
done
for src in \
  checkpoints/dist_flag_n4_20261203/DistFlagN4_q4.lean \
  checkpoints/dist_flag_n4_20261203/PublicDistFlagN4.lean; do
  compile "$src"
done

# Universal zero-blowup distance flag-algebra bounds (q = 3, 5, 6):
#   q = 3 (N = 4): 17 * n <= 49 * r (alpha = 0.34694, n / r <= 2.8824)
#   q = 5 (N = 3): 43 * n <= 200 * r (alpha = 0.21500, n / r <= 4.6512)
#   q = 6 (N = 3):  9 * n <= 50 * r (alpha = 0.18000, n / r <= 5.5556)
compile "checkpoints/dist_flag_univ_20261203/DistFlagUnivBase.lean"
compile "checkpoints/dist_flag_univ_20261203/DistFlagUniv_q5.lean" &
p1=$!
compile "checkpoints/dist_flag_univ_20261203/DistFlagUniv_q6.lean" &
p2=$!
wait "$p1"
wait "$p2"
for src in \
  checkpoints/dist_flag_univ_20261203/DistFlagUniv_q3Data.lean \
  checkpoints/dist_flag_univ_20261203/DistFlagUniv_q3.lean \
  checkpoints/dist_flag_univ_20261203/PublicDistFlagUniv.lean; do
  compile "$src"
done

# Count opposite two-step paths and exclude graphs with no neutral K3,3.
compile "checkpoints/compromise_generic_20261201/cg_NeighbourhoodBudget.lean"
compile "checkpoints/compromise_generic_20261201/cg_MaxRoot.lean"
compile "checkpoints/compromise_eleven_20261201/el_FlagWeights.lean"
compile "checkpoints/compromise_eleven_20261201/el_FlagLocal.lean"
compile "checkpoints/compromise_generic_20261201/cg_FourChecks.lean"
compile "checkpoints/compromise_generic_20261201/cg_BudgetTable.lean"
compile "checkpoints/compromise_generic_20261201/cg_RootColours.lean"
compile "checkpoints/compromise_generic_20261201/cg_RowReplacement.lean"
compile "checkpoints/triangle_arbitrary_20261202/extremal/OppositePathsCore.lean"
compile "checkpoints/triangle_arbitrary_20261202/NeutralRectangle.lean"

# Finite flag bounds and their lexicographic strengthening.
flag_sos_files=(
  checkpoints/flag_sos_20261202/FlagSOSBase.lean
  checkpoints/flag_sos_20261202/TriangleAmplification.lean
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

compile "checkpoints/tensor_pricing/NeighbourBudget.lean"
compile "checkpoints/tensor_pricing/SpectralPrice.lean"

# Weighted second neighborhoods. Later modules use the earlier Fisher lifts.
for module in Fisher SullivanBridge Substitution Saturation SafeCompletion LocalHeads Circle NearMatching Nash PrincipalNash NashClasses NashQClasses ArcDeletion FourWay FractionalStar TerminalTournament ForkSupport SeymourCompatibility SevenHole SeymourHomotopy ImbalancedCore MixedCertificates FisherInduction ForkMissingStar ForkQuantitative FisherObstructions ForkMatching MatchingCancellation InRound RelaxedDeletion MixedRigidity EndpointInverse; do
  compile "checkpoints/fisher_ssnc/$module.lean"
done
compile "checkpoints/fisher_ssnc/TwoCellSmallRow.lean"

# Weighted generalized Seymour and the all-q minimax bound.
for module in GrowthBalls GrowthDeletion GeneralizedSeymour AllQGrowth OutdegreeGrowth EndpointCone EndpointCuts PruningSeeds EndpointDistributions EndpointLocalCuts EndpointMixtures EndpointArithmetic; do
  compile "checkpoints/fisher_ssnc/$module.lean"
done

# Four-vertex triangle certificate with all three-root subset cuts available.
compile "checkpoints/fisher_ssnc/CdfDistFlagData.lean"
compile "checkpoints/fisher_ssnc/CdfDistFlag.lean"
for module in CdfLaw CdfMoment CdfRoot CdfVarianceFlagData CdfVarianceFlag; do
  compile "checkpoints/fisher_ssnc/$module.lean"
done

# Five-vertex triangle certificate. Each shard checks its orbit sums and rooted cuts.
for module in FiveTypes FiveCuts FiveSym FiveBound FiveData FiveGram FiveCheck FiveOrbit FiveCatalog; do
  compile "checkpoints/fisher_ssnc/$module.lean"
done
for i in 0 2 4 6; do
  compile "checkpoints/fisher_ssnc/FiveEval$i.lean" &
  p1=$!
  compile "checkpoints/fisher_ssnc/FiveEval$((i+1)).lean" &
  p2=$!
  wait "$p1"
  wait "$p2"
done
compile "checkpoints/fisher_ssnc/FiveTriangle.lean"

for module in CatalogSyncStructuralBounds CHRootExclusions CHRuleCatalog CatalogRuleRegistration CatalogSyncBridges CatalogSyncEndpoint \
  CatalogSyncNative CatalogSyncFisher CatalogSyncGraphClasses CatalogSyncOrderLaws CatalogSyncFisherLaws CatalogSyncFisherCarriers CatalogSyncFisherGeometry CatalogSyncStructure CatalogLinearReplayTest CatalogSyncReplayTest; do
  compile "checkpoints/shen_extension/$module.lean"
done

for module in CatalogFamilyPayments CatalogFamilyPaymentsTest IntegratedGraphRules IntegratedGraphRulesTest; do
  compile "checkpoints/shen_extension/$module.lean"
done

compile "checkpoints/gate6/InverseSignCritical.lean"
compile "checkpoints/gate6/InverseSignCofactor.lean"
compile "checkpoints/gate6/LabelledEqualizer.lean"
compile "checkpoints/gate6/ShellConnectivity.lean"
compile "checkpoints/gate6/DegreeSevenShell.lean"
compile "checkpoints/gate6/DegreeSevenSixHost.lean"
compile "checkpoints/gate6/DegreeSevenExceptional.lean"
compile "checkpoints/gate6/MissedTargetCounting.lean"
compile "checkpoints/gate6/MissedTargetReplay.lean"
compile "checkpoints/gate6/MissedTargetReplayTest.lean"
compile "checkpoints/gate6/ReplayCatalog.lean"
compile "checkpoints/gate6/ReplayCatalogTest.lean"

# Additional graph-family proofs checked before the capstone replay.
lake build LeanCH.CompromiseTenSubsetCount
compile "checkpoints/shen_extension/BankRule.lean"
compile "checkpoints/shen_extension/CompletedDegreeClimb.lean"
compile "checkpoints/shen_extension/ExcessDelay.lean"
compile "checkpoints/shen_extension/FragmentPattern.lean"
compile "checkpoints/shen_extension/InDegreeFloor.lean"
compile "checkpoints/shen_extension/LawL2.lean"
compile "checkpoints/shen_extension/PivotPriceBarrier.lean"
compile "checkpoints/shen_extension/RankedThinning.lean"
compile "checkpoints/shen_extension/ShapeClimbMono4.lean"
compile "checkpoints/shen_extension/TopRowFloors.lean"
compile "checkpoints/shen_extension/WeightedSeymourWitness.lean"
compile "checkpoints/flag_sos_20261202/WitnessedFlagBase.lean"
compile "checkpoints/shen_extension/CompromiseTenTransfer.lean"
compile "checkpoints/shen_extension/FlatParentColumns.lean"
compile "checkpoints/shen_extension/LawL2Proof.lean"
compile "checkpoints/shen_extension/RankedReachPrice.lean"
compile "checkpoints/shen_extension/CrossedReturnRepair.lean"
compile "checkpoints/shen_extension/FlatBalanceTest.lean"
compile "checkpoints/shen_extension/RankedThinningReplayTest.lean"
compile "checkpoints/shen_extension/FlatBackward.lean"
compile "checkpoints/shen_extension/FlatParentColumnsReplayTest.lean"
compile "checkpoints/shen_extension/ReturnPruning.lean"
compile "checkpoints/shen_extension/FlatOutside.lean"
compile "checkpoints/shen_extension/ReturnParentCounting.lean"
compile "checkpoints/shen_extension/FlatDefective.lean"
compile "checkpoints/shen_extension/ReturnParentWidth.lean"
compile "checkpoints/shen_extension/FlatAllDefective.lean"
compile "checkpoints/shen_extension/ReturnRectangleDensity.lean"
compile "checkpoints/shen_extension/CrossedReturnRepairBoundaryTest.lean"
compile "checkpoints/shen_extension/FlatFloor.lean"
compile "checkpoints/shen_extension/ReturnPruningReplayTest.lean"
compile "checkpoints/shen_extension/FlatLevels.lean"
compile "checkpoints/shen_extension/FlatSecondLayer.lean"
compile "checkpoints/shen_extension/FlatGrowth.lean"

echo "Checkpoint files: $compiled compiled, $skipped up to date."
ci_report

if [[ ${1:-} == --build-only ]]; then
  exit 0
fi

replay_capstone
