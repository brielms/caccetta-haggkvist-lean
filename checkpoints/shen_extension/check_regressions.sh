#!/usr/bin/env bash
# Run from the repository root after check_capstone.sh --build-only.
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
src=checkpoints/shen_extension
# Parse the live entry under its complete import vocabulary before replaying the individual fixtures.
# A new imported notation can otherwise change the tokenization of the existing proof.
parse_check=$(mktemp --suffix=.lean)
trap 'rm -f -- "$parse_check"' EXIT
sed -n '/^import /p' "$src/Capstone.lean" > "$parse_check"
cat >> "$parse_check" <<'EOF'
run_cmd do
  discard <| Lean.Parser.testParseFile (← Lean.getEnv) "checkpoints/shen_extension/Capstone.lean"
EOF
printf '\nChecking capstone syntax with all imports\n'
lake env lean -DwarningAsError=true "$parse_check"
strict_opts=(-DautoImplicit=false -DrelaxedAutoImplicit=false -Dweak.linter.style.whitespace=true -Dlinter.deprecated=true)
for module in PackingForwardReplay FamilyWorklistReplay HeadSlotReplay MarkedRepairReplayTest \
  RankedContractionReplayTest WakeAfterPremiseTest RootLowerQuotasTest ReceiverMarkedRootTest DistinctReceiverReplayTest RecursivePrefixReplayTest CatalogLinearReplayTest CatalogSyncReplayTest \
  CatalogFamilyPaymentsTest IntegratedGraphRulesTest; do
  printf '\nChecking %s\n' "$module"
  lake env lean "${strict_opts[@]}" "$src/$module.lean"
done
printf '\nChecking the Gate 6 missed-target rules on labelled graphs\n'
lake env lean "${strict_opts[@]}" -DwarningAsError=true checkpoints/gate6/MissedTargetReplayTest.lean
for check in --list --checks --audit-guards --shen-window; do
  printf '\nRunning root catalog %s\n' "$check"
  lake env lean --run "$src/RunCHRuleCatalog.lean" "$check"
done
