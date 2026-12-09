#!/usr/bin/env python3
"""Parallel DAG builder, strictness enforcer, and hygiene checker for the CH Capstone.

Automatically discovers the exact transitive import closure of:
  - checkpoints/shen_extension/Capstone.lean
  - checkpoints/shen_extension/RunCHRuleCatalog.lean
  - docs/CoverageMap.lean
  - regression tests in checkpoints/shen_extension/check_regressions.sh

Builds all required LeanCH / vendored OAI modules via `lake build`, then compiles
every checkpoint module in parallel topological order using content keys (including
compiler flags) so unchanged files are skipped and changed/flagged files are rebuilt.

Usage:
  python3 tools/build_capstone.py [--jobs N] [--strict] [--warning-as-error]
  python3 tools/build_capstone.py --check-clean
  python3 tools/build_capstone.py --audit --out audit_out/ [--jobs N]
"""
from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import json
import os
import re
import subprocess
import sys
import time
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(".").resolve()
SKIP_DIRS = {".lake", ".git"}
IMPORT_RE = re.compile(r"^\s*(?:public\s+|private\s+|meta\s+)*import\s+(?:all\s+)?(.+)$", re.M)

# High-RAM decide+kernel / heavy files that must run solo on 16 GB CI runners to prevent OOM.
HEAVY_MEM_PATTERNS = (
    "above_diagonal/certs/Shard",
    "above_diagonal/AnalyticTail.lean",
    "FlagSOSN6",
    "FlagSOSN5.lean",
    "TriFreeCanon6_",
    "TriFreeCanon5.lean",
    "Canon6Data.lean",
    "DistFlagN3_q",
    "DistFlagN4_q4",
    "DistFlagUniv_q",
    "FifthStripAllCells",
    "FifthStripLedger.lean",
    "DegreeNineReach.lean",
    "PublicResults.lean",
    "ThirtySix.lean",
    "CatalogSyncNative.lean",
    "CatalogSyncGraphClasses.lean",
    "CatalogSyncFisherLaws.lean",
    "Flag5RationalSOSClosure.lean",
    "subdiagonal/SubdiagCerts.lean",
    "subdiagonal/BiregPAltCerts.lean",
    "subdiagonal/GeneralSubdiagCerts.lean",
    "subdiagonal/RootStratifiedAllQ.lean",
    "subdiagonal/GeneralCertSoundness.lean",
    "subdiagonal/GeneralSubdiagAll.lean",
    "subdiagonal/RootStratifiedQ2.lean",
    "subdiagonal/TiltedBallWalkQ2.lean",
    "subdiagonal/ParabolaCollarRelV.lean",
    "subdiagonal/UniformSubdiagDelta.lean",
    "subdiagonal/Subdiag3Struct.lean",
    "subdiagonal/TiltedBallWalkQ3Odd.lean",
    "subdiagonal/TiltedBallWalkDelta.lean",
    "subdiagonal/Route1BConservation.lean",
    "subdiagonal/EvenSubdiag3.lean",
    "subdiagonal/EvenSubdiag3Uncond.lean",
    "subdiagonal/ParabolicBackwardJump.lean",
    "subdiagonal/TentKernelParabolic.lean",
    "subdiagonal/TentKernelEvenCone.lean",
    "breakthroughs_20261207/WholePieGlobalBounds.lean",
    "breakthroughs_20261207/WholePieClosures.lean",
)


def is_heavy_mem(rel: str) -> bool:
    return any(pat in rel for pat in HEAVY_MEM_PATTERNS)


# Modules that have always been built with -DwarningAsError=true.
STRICT_CATALOG_PATTERNS = (
    "/CHRootExclusions",
    "/CHRuleCatalog",
    "/CHLinearClosure.lean",
    "/CHForwardCatalog.lean",
    "/PackingForwardRules.lean",
    "/CatalogRuleRegistration.lean",
    "/CatalogSync",
    "/CatalogLinearReplayTest.lean",
    "/CatalogFamilyPayments",
    "/IntegratedGraphRules",
    "/BankGain.lean",
    "/TopOrder.lean",
    "checkpoints/gate6/",
    "checkpoints/above_diagonal/Core.lean",
    "checkpoints/subdiagonal/",
    "checkpoints/breakthroughs_20261207/",
)

# Baseline compiler flags enforced on every checkpoint file (mirrors lakefile.toml).
DEFAULT_FLAGS = [
    "-DautoImplicit=false",
    "-DrelaxedAutoImplicit=false",
    "-Dweak.linter.style.whitespace=true",
    "-Dlinter.deprecated=true",
]

# Additional opt-in audit linters enabled via --strict.
STRICT_FLAGS = [
    "-Dlinter.unusedVariables=true",
    "-Dweak.linter.unusedSectionVars=true",
    "-Dweak.linter.unusedSimpArgs=true",
    "-Dweak.linter.unnecessarySimpa=true",
    "-Dweak.linter.unnecessarySeqFocus=true",
]


def ci_escape(s: str) -> str:
    return s.replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")


def ci_summary(line: str) -> None:
    p = os.environ.get("GITHUB_STEP_SUMMARY")
    if p:
        with open(p, "a", encoding="utf-8") as f:
            f.write(line + "\n")


def read_text_lf(path: Path) -> bytes:
    return path.read_bytes().replace(b"\r\n", b"\n")


def get_src_dirs() -> tuple[list[str], list[str]]:
    lakefile = (ROOT / "lakefile.toml").read_text(encoding="utf-8")
    extra = re.findall(r'^srcDir\s*=\s*"([^"]+)"', lakefile, re.M)
    return ["."] + extra, [d.rstrip("/") for d in extra]


def discover_modules() -> tuple[dict[str, str], list[str], list[str]]:
    src_dirs, vendor_dirs = get_src_dirs()
    mod_to_path: dict[str, str] = {}
    all_lean: list[str] = []
    for p in ROOT.rglob("*.lean"):
        if SKIP_DIRS.intersection(p.parts):
            continue
        rel = p.relative_to(ROOT).as_posix()
        all_lean.append(rel)
        for src in src_dirs:
            prefix = "" if src == "." else src.rstrip("/") + "/"
            if rel.startswith(prefix):
                mod_to_path.setdefault(rel[len(prefix):-5].replace("/", "."), rel)
    return mod_to_path, sorted(all_lean), vendor_dirs


def entry_files() -> list[str]:
    here = "checkpoints/shen_extension"
    entries = [
        f"{here}/Capstone.lean",
        f"{here}/RunCHRuleCatalog.lean",
        "docs/CoverageMap.lean",
        "checkpoints/gate6/MissedTargetReplayTest.lean",
        "checkpoints/subdiagonal/SubdiagonalAll.lean",
        "checkpoints/breakthroughs_20261207/CirculationEntropy.lean",
        "checkpoints/breakthroughs_20261207/FanTargetZeroBackarcAllDelta.lean",
        "checkpoints/breakthroughs_20261207/GlobalCirculationBounds.lean",
        "checkpoints/breakthroughs_20261207/LoopedRingBallQuad.lean",
        "checkpoints/breakthroughs_20261207/NoAcyclicDrop.lean",
        "checkpoints/breakthroughs_20261207/NoAcyclicDropAllDepth.lean",
        "checkpoints/breakthroughs_20261207/TwoLayerEvenGrowth.lean",
        "checkpoints/breakthroughs_20261207/UniversalLocalConservation.lean",
        "checkpoints/breakthroughs_20261207/UniversalSecondIn.lean",
        "checkpoints/breakthroughs_20261207/WholePieGlobalBounds.lean",
        "checkpoints/breakthroughs_20261207/WholePieClosures.lean",
        "checkpoints/breakthroughs_20261207/QuantumBallQuad.lean",
        "checkpoints/breakthroughs_20261207/QuantumBallWoodbury.lean",
        "checkpoints/breakthroughs_20261207/QuantumBallIrregularWoodbury.lean",
        "checkpoints/breakthroughs_20261207/QuantumBallSpecBQ.lean",
        "checkpoints/breakthroughs_20261207/QuantumBallAllQGeodesic.lean",
        "checkpoints/breakthroughs_20261207/RegularAvgSecondNbhd.lean",
        "checkpoints/breakthroughs_20261207/RegularAvgSecondNbhdR5.lean",
        "checkpoints/breakthroughs_20261207/GlobalNonlinearLoopedClosure.lean",
        "checkpoints/breakthroughs_20261207/GlobalLoopedTowerClosure.lean",
        "checkpoints/breakthroughs_20261207/FullCHDirectWiring.lean",
        "checkpoints/breakthroughs_20261207/AllQRkSeymour.lean",
        "checkpoints/breakthroughs_20261207/SubSPNTowerClosure.lean",
        "checkpoints/breakthroughs_20261207/PosNormUSQInduction.lean",
        "checkpoints/breakthroughs_20261207/DegCH3Closure.lean",
        "checkpoints/breakthroughs_20261207/CDContractionClosure.lean",
        "checkpoints/breakthroughs_20261207/PosNormUSQHalf2.lean",
        "checkpoints/breakthroughs_20261207/DegCH3Confinement.lean",
        "checkpoints/breakthroughs_20261207/NonRegularCH3EightThirds.lean",
        "checkpoints/breakthroughs_20261207/LiteralCHCapstoneAttack.lean",
        "checkpoints/breakthroughs_20261207/MasterSymDiffCH3.lean",
    ]
    reg_path = ROOT / here / "check_regressions.sh"
    if reg_path.exists():
        script = reg_path.read_text(encoding="utf-8").replace("\\\n", " ")
        for words in re.findall(r"for module in ([^;]*);", script):
            entries += [f"{here}/{w}.lean" for w in words.split()]
    return [e for e in dict.fromkeys(entries) if (ROOT / e).exists()]


def build_graph(mod_to_path: dict[str, str], entries: list[str]) -> tuple[set[str], dict[str, list[str]]]:
    seen: set[str] = set()
    deps: dict[str, list[str]] = {}
    todo = list(entries)
    while todo:
        rel = todo.pop()
        if rel in seen:
            continue
        fp = ROOT / rel
        if not fp.exists():
            continue
        seen.add(rel)
        src = fp.read_text(encoding="utf-8", errors="replace")
        d = []
        for line in IMPORT_RE.findall(src):
            for name in line.split():
                if name in mod_to_path:
                    dep = mod_to_path[name]
                    d.append(dep)
                    if dep not in seen:
                        todo.append(dep)
        deps[rel] = sorted(set(d))
    return seen, deps


def compute_keys(
    files: set[str],
    deps: dict[str, list[str]],
    flags_tag: str,
) -> dict[str, str]:
    base = hashlib.sha256()
    for name in ("lean-toolchain", "lake-manifest.json", "lakefile.toml"):
        base.update(name.encode() + b"\0" + read_text_lf(ROOT / name) + b"\0")
    if flags_tag:
        base.update(b"flags\0" + flags_tag.encode() + b"\0")

    keys: dict[str, str] = {}
    sys.setrecursionlimit(10000)

    def key_of(rel: str, stack: tuple[str, ...] = ()) -> str:
        if rel in keys:
            return keys[rel]
        if rel in stack:
            sys.exit(f"Import cycle through {rel}")
        h = base.copy()
        h.update(read_text_lf(ROOT / rel))
        for dep in deps.get(rel, ()):
            h.update(dep.encode() + b"=" + key_of(dep, stack + (rel,)).encode() + b"\0")
        keys[rel] = h.hexdigest()
        return keys[rel]

    for rel in sorted(files):
        key_of(rel)
    return keys


def flags_for(rel: str, strict: bool, warn_as_err: bool) -> list[str]:
    opts: list[str] = list(DEFAULT_FLAGS)
    if strict:
        opts.extend(STRICT_FLAGS)
    if warn_as_err or any(pat in rel for pat in STRICT_CATALOG_PATTERNS):
        opts.append("-DwarningAsError=true")
    return opts


def count_warnings(text: str) -> Counter:
    counts: Counter = Counter()
    for line in text.splitlines():
        if re.search(r":\s*warning(?:\([^)]*\))?:", line) or line.startswith("warning:"):
            if "missing space in the source" in line:
                counts["whitespace"] += 1
            elif "has been deprecated" in line:
                counts["deprecated"] += 1
            elif "is not explicitly referenced" in line or "unused variable" in line:
                counts["unusedVariables"] += 1
            elif "automatically included section variable" in line:
                counts["unusedSectionVars"] += 1
            elif "Unused tactic linter" in line or "would suffice" in line or "already closes the goal" in line:
                counts["unusedTactic"] += 1
            elif "This simp argument is unused" in line:
                counts["unusedSimpArgs"] += 1
            else:
                counts["other"] += 1
    return counts


def compile_checkpoint(
    rel: str,
    key: str,
    lean_opts: list[str],
    rebuild: bool,
    env: dict[str, str],
    mem_mb: int | None = None,
    threads: int | None = None,
) -> dict:
    out = ROOT / ".lake/build/lib/lean" / (rel[:-5] + ".olean")
    key_file = Path(str(out) + ".key")
    if not rebuild and out.exists() and key_file.exists():
        if key_file.read_text(encoding="utf-8").strip() == key:
            return {"file": rel, "status": "skipped", "sec": 0.0, "warnings": Counter(), "output": ""}
    if key_file.exists():
        key_file.unlink()
    out.parent.mkdir(parents=True, exist_ok=True)
    cmd = ["lean"]
    if mem_mb is not None:
        cmd.extend(["-M", str(mem_mb)])
    if threads is not None:
        cmd.extend(["-j", str(threads)])
    cmd.extend([*lean_opts, "-o", str(out), rel])
    t0 = time.time()
    r = subprocess.run(
        cmd,
        cwd=str(ROOT),
        env=env,
        capture_output=True,
        text=True,
    )
    dt = time.time() - t0
    combined = (r.stdout or "") + (r.stderr or "")
    if r.returncode != 0:
        return {"file": rel, "status": "failed", "rc": r.returncode, "sec": dt, "warnings": Counter(), "output": combined}
    key_file.write_text(key, encoding="utf-8")
    return {"file": rel, "status": "compiled", "sec": dt, "warnings": count_warnings(combined), "output": combined}


# Retired / subsumed paths that must never be reintroduced into main.
RETIRED_PREFIXES = (
    "checkpoints/r10_20261128/",
    "checkpoints/pair_count_20261130/",
    "checkpoints/compromise_",
    "checkpoints/fisher_ssnc/FiveTriangle.lean",
    "checkpoints/fisher_ssnc/CdfDistFlag.lean",
    "checkpoints/fisher_ssnc/CdfVarianceFlag.lean",
    "checkpoints/dist_flag_univ_20261203/DistFlagUniv_q3.lean",
    "checkpoints/kernel_20261201/PublicPairBoost.lean",
    "checkpoints/kernel_20261201/PublicGradedKernel.lean",
    "checkpoints/shen_extension/CompromiseTenTransfer.lean",
    "checkpoints/shen_extension/CatalogSyncOrderLaws.lean",
    "LeanCH/CompromiseNine.lean",
    "LeanCH/BR/Triangle24.lean",
    "LeanCH/BR/CH8.lean",
    ".github/workflows/compromise.yml",
)

FORBIDDEN_CODE_PATTERNS = (
    ("sorry/admit/native_decide", re.compile(r"(?<!\.)\b(?:sorry|admit|native_decide)\b")),
    ("axiom declaration", re.compile(r"^\s*(?:private\s+|protected\s+)?axiom\b", re.M)),
    ("autoImplicit escape", re.compile(r"^\s*set_option\s+(?:weak\.)?(?:autoImplicit|relaxedAutoImplicit)\s+true\b", re.M)),
    ("linter escape", re.compile(r"^\s*set_option\s+(?:weak\.)?(?:linter\.style\.whitespace|linter\.deprecated)\s+false\b", re.M)),
    ("warningAsError escape", re.compile(r"^\s*set_option\s+warningAsError\s+false\b", re.M)),
)


def strip_lean_comments(src: str) -> str:
    """Remove Lean block comments (`/- ... -/`, supporting one level of nesting) and `--` line comments."""
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
            else:
                if ch == '"':
                    in_str = False
                i += 1
        else:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "-":
                while i < n and src[i] != "\n":
                    i += 1
            elif ch == '"':
                in_str = True
                out.append(ch)
                i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def check_hygiene(all_lean: list[str], closure: set[str]) -> int:
    errors: list[str] = []
    allowed = closure | {"LeanCH.lean", "LeanCH/Basic.lean"}
    orphans = sorted(set(all_lean) - allowed)
    if orphans:
        errors.append(f"Found {len(orphans)} orphan .lean file(s) outside the capstone closure:")
        errors.extend(f"  {f}" for f in orphans[:40])

    # Check retired/subsumed sprawl paths
    retired_hits = [
        f for f in all_lean
        if any(f.startswith(p) if p.endswith("/") or p.endswith("_") else f == p for p in RETIRED_PREFIXES)
    ]
    if (ROOT / ".github/workflows/compromise.yml").exists():
        retired_hits.append(".github/workflows/compromise.yml")
    if retired_hits:
        errors.append(f"Found {len(retired_hits)} retired/subsumed file(s) that must not be reintroduced:")
        errors.extend(f"  {f}" for f in retired_hits[:20])

    # Check soundness & linter-escape traps across every Lean file
    code_hits: list[str] = []
    for rel in all_lean:
        clean = strip_lean_comments((ROOT / rel).read_text(encoding="utf-8", errors="replace"))
        for label, pat in FORBIDDEN_CODE_PATTERNS:
            for m in pat.finditer(clean):
                ln = clean.count("\n", 0, m.start()) + 1
                code_hits.append(f"  {rel}:{ln}: forbidden {label} ({m.group(0).strip()})")
                if os.environ.get("GITHUB_ACTIONS"):
                    print(f"::error file={rel},line={ln},title=Lean Hygiene::{ci_escape(label)}")
    if code_hits:
        errors.append(f"Found {len(code_hits)} soundness/hygiene violation(s):")
        errors.extend(code_hits[:30])

    if errors:
        print("\n".join(errors), file=sys.stderr)
        return 1
    print(f"Clean: all {len(all_lean)} .lean files belong to the capstone + regression closure, with 0 soundness/linter escapes and 0 retired files.")
    return 0


def run_build(args: argparse.Namespace) -> int:
    mod_to_path, all_lean, vendor_dirs = discover_modules()
    entries = entry_files()
    closure, deps = build_graph(mod_to_path, entries)

    if args.check_clean:
        return check_hygiene(all_lean, closure)

    env = os.environ.copy()
    env["PATH"] = os.path.expanduser("~/.elan/bin") + os.pathsep + env.get("PATH", "")

    # 1. Build LeanCH and vendored OAI modules via `lake build`.
    def is_lake_file(rel: str) -> bool:
        return rel.startswith("LeanCH/") or any(rel.startswith(vd + "/") for vd in vendor_dirs)

    def lake_mod_name(rel: str) -> str:
        for vd in vendor_dirs:
            if rel.startswith(vd + "/"):
                return rel[len(vd) + 1:-5].replace("/", ".")
        return rel[:-5].replace("/", ".")

    def mem_avail_mb() -> str:
        try:
            for line in Path("/proc/meminfo").read_text(encoding="utf-8").splitlines():
                if line.startswith("MemAvailable:"):
                    return f"{int(line.split()[1]) // 1024}MB"
        except Exception:
            pass
        return "?"

    lake_files = {f for f in closure if is_lake_file(f)}
    imported_by_lake = {d for f in lake_files for d in deps.get(f, ()) if d in lake_files}
    lake_roots = sorted(lake_files - imported_by_lake)
    lake_mods = [lake_mod_name(f) for f in lake_roots]

    t_start = time.time()
    # Fast-path: if all LeanCH/OAI targets are already cached and up to date, skip batching.
    probe = subprocess.run(
        ["lake", "build", "--no-build", *lake_mods],
        cwd=str(ROOT), env=env, capture_output=True, text=True,
    )
    if probe.returncode == 0:
        lake_dt = int(time.time() - t_start)
        print(f"[build] Stage 1 (lake build): all {len(lake_files)} LeanCH/OAI modules already up to date ({lake_dt}s).", flush=True)
        if os.environ.get("GITHUB_ACTIONS"):
            print(f"::notice title=Stage 1 (lake build)::All {len(lake_files)} modules up to date in {lake_dt}s")
    else:
        # Partition the Lake DAG into batches each covered by at most `args.jobs` directed chains.
        # By Dilworth's theorem, max antichain width <= args.jobs, guaranteeing Lake can never spawn
        # more than `args.jobs` concurrent `lean` processes (preventing 16 GB CI runner OOM).
        ldeps = {f: {d for d in deps.get(f, ()) if d in lake_files} for f in lake_files}
        built_lake: set[str] = set()
        batches: list[tuple[list[str], int]] = []
        max_width = max(1, args.jobs)
        while len(built_lake) < len(lake_files):
            unbuilt = lake_files - built_lake
            ready_lake = sorted(f for f in unbuilt if ldeps[f] <= built_lake)
            if not ready_lake:
                sys.exit("Cycle detected in LeanCH/OAI dependency graph")
            chains = [[r] for r in ready_lake[:max_width]]
            batch = set(ready_lake[:max_width])
            while True:
                progressed = False
                for ch in chains:
                    tail = ch[-1]
                    cands = sorted(
                        f for f in (unbuilt - batch)
                        if tail in ldeps[f] and ldeps[f] <= (built_lake | batch)
                    )
                    if cands:
                        ch.append(cands[0])
                        batch.add(cands[0])
                        progressed = True
                if not progressed:
                    break
            batches.append(([lake_mod_name(ch[-1]) for ch in chains], len(batch)))
            built_lake |= batch

        print(
            f"[build] Stage 1 (lake build): building {len(lake_files)} LeanCH/OAI modules in "
            f"{len(batches)} Dilworth chain batches (max concurrency <= {max_width})...",
            flush=True,
        )
        done_lake = 0
        for b_idx, (batch_mods, b_count) in enumerate(batches, 1):
            tail_lines: list[str] = []
            proc = subprocess.Popen(
                ["lake", "build", *batch_mods], cwd=str(ROOT), env=env,
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, bufsize=1,
            )
            assert proc.stdout is not None
            for line in proc.stdout:
                print(line, end="", flush=True)
                tail_lines.append(line.rstrip("\r\n"))
                if len(tail_lines) > 40:
                    tail_lines.pop(0)
            lb_rc = proc.wait()
            if lb_rc != 0:
                if os.environ.get("GITHUB_ACTIONS"):
                    err_tail = " | ".join(l for l in tail_lines[-10:] if l.strip())[:800]
                    print(
                        f"::error title=lake build failed (batch {b_idx}/{len(batches)}, rc={lb_rc})::"
                        f"{ci_escape(f'targets={batch_mods}: ' + (err_tail or 'lake build exited non-zero'))}"
                    )
                    ci_summary(f"**lake build failed** at batch {b_idx}/{len(batches)} (`{batch_mods}`, rc={lb_rc}): `{err_tail[:400]}`")
                return lb_rc
            done_lake += b_count
            if b_idx % 15 == 0 or b_idx == len(batches):
                dt_now = int(time.time() - t_start)
                print(f"[build {dt_now}s] Stage 1 batch {b_idx}/{len(batches)} ({done_lake}/{len(lake_files)} modules, avail={mem_avail_mb()})", flush=True)
                if os.environ.get("GITHUB_ACTIONS") and b_idx < len(batches):
                    print(f"::notice title=Stage 1 progress::Batch {b_idx}/{len(batches)} ({done_lake}/{len(lake_files)} modules, {dt_now}s, avail={mem_avail_mb()})")
        lake_dt = int(time.time() - t_start)
        if os.environ.get("GITHUB_ACTIONS"):
            print(f"::notice title=Stage 1 (lake build)::Succeeded in {lake_dt}s ({len(batches)} batches, {len(lake_files)} modules, avail={mem_avail_mb()})")

    # Resolve Lake's LEAN_PATH/PATH once so parallel checkpoint compiles invoke `lean` directly.
    lean_env_out = subprocess.check_output(
        ["lake", "env", sys.executable, "-c", "import os, json; print('LEAN_ENV_JSON:' + json.dumps(dict(os.environ)))"],
        cwd=str(ROOT), env=env, text=True,
    )
    lean_env_line = next(l for l in reversed(lean_env_out.splitlines()) if l.startswith("LEAN_ENV_JSON:"))
    lean_env = json.loads(lean_env_line[len("LEAN_ENV_JSON:"):])

    # 2. Compute content keys matching module_keys.py (plus strict tag if non-default flags active).
    # Keep default keys 100% compatible with module_keys.py and replay_inputs.py!
    if args.strict or args.warning_as_error:
        flags_tag = f"strict={args.strict},wae={args.warning_as_error}"
        keys = compute_keys(closure, deps, flags_tag)
    else:
        mk = subprocess.run(
            [sys.executable, "checkpoints/shen_extension/module_keys.py"],
            cwd=str(ROOT), capture_output=True, text=True, check=True,
        )
        keys = dict(line.split() for line in mk.stdout.splitlines() if line.strip())

    skip_entries = {
        "checkpoints/shen_extension/Capstone.lean",
        "checkpoints/shen_extension/RunCHRuleCatalog.lean",
        "docs/CoverageMap.lean",
    }
    ckpt_files = {f for f in closure if f.startswith("checkpoints/") and not is_lake_file(f) and f not in skip_entries}

    # Build DAG structures for parallel scheduling
    rem_deps: dict[str, set[str]] = {}
    rev_deps: dict[str, list[str]] = defaultdict(list)
    for f in ckpt_files:
        ds = {d for d in deps.get(f, ()) if d in ckpt_files}
        rem_deps[f] = ds
        for d in ds:
            rev_deps[d].append(f)

    ready = sorted(f for f, ds in rem_deps.items() if not ds)
    rebuild = bool(os.environ.get("CH_REBUILD"))
    compiled_files: list[str] = []
    skipped = 0
    total_warns: Counter = Counter()
    failed: list[dict] = []

    print(f"[build] Scheduling {len(ckpt_files)} checkpoint modules with jobs={args.jobs}...", flush=True)
    dynamic_heavy: set[str] = {f for f in ckpt_files if is_heavy_mem(f)}
    retried_solo: set[str] = set()
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        in_flight: dict[concurrent.futures.Future, str] = {}

        def submit_ready() -> None:
            while ready and len(in_flight) < args.jobs and not failed:
                # Never overlap heavy-memory files with any other compile (prevents 16 GB CI runner OOM).
                if any(x in dynamic_heavy for x in in_flight.values()):
                    return
                # Prefer a non-heavy file if workers are already running; run heavy files solo when idle.
                pick_idx = None
                for idx, cand in enumerate(ready):
                    if cand not in dynamic_heavy:
                        pick_idx = idx
                        break
                if pick_idx is None:
                    if in_flight:
                        return
                    pick_idx = 0
                f = ready.pop(pick_idx)
                opts = flags_for(f, args.strict, args.warning_as_error)
                heavy = f in dynamic_heavy
                mem_mb = (14000 if heavy else 6144) if os.environ.get("GITHUB_ACTIONS") else None
                threads = 2 if os.environ.get("GITHUB_ACTIONS") else None
                fut = pool.submit(compile_checkpoint, f, keys[f], opts, rebuild, lean_env, mem_mb, threads)
                in_flight[fut] = f
                if heavy:
                    print(f"[build] Running heavy module solo (-M {mem_mb}): {f}", flush=True)
                    return

        submit_ready()
        while in_flight:
            done_futs, _ = concurrent.futures.wait(
                in_flight.keys(), return_when=concurrent.futures.FIRST_COMPLETED
            )
            for fut in done_futs:
                f = in_flight.pop(fut)
                res = fut.result()
                if res["status"] == "skipped":
                    skipped += 1
                elif res["status"] == "compiled":
                    compiled_files.append(f)
                    total_warns.update(res["warnings"])
                    if res["output"].strip():
                        print(res["output"], end="" if res["output"].endswith("\n") else "\n", flush=True)
                    if len(compiled_files) % 25 == 0:
                        print(f"[build {time.time()-t_start:.0f}s] {len(compiled_files)} compiled, {skipped} up to date (avail={mem_avail_mb()})", flush=True)
                    if os.environ.get("GITHUB_ACTIONS") and len(compiled_files) % 300 == 0:
                        print(f"::notice title=Stage 2 progress::{len(compiled_files)}/{len(ckpt_files)} checkpoints compiled in {int(time.time()-t_start)}s (avail={mem_avail_mb()})")
                else:
                    # If a parallel file hit the 6 GB -M cap, automatically promote it to solo (-M 14000) once!
                    if (
                        f not in dynamic_heavy
                        and f not in retried_solo
                        and "excessive memory consumption" in res["output"]
                    ):
                        dynamic_heavy.add(f)
                        retried_solo.add(f)
                        ready.append(f)
                        print(f"[build] Promoting {f} to solo (-M 14000) after 6 GB parallel memory cap", flush=True)
                        if os.environ.get("GITHUB_ACTIONS"):
                            print(f"::warning file={f},line=1,title=Auto-solo retry::Exceeded 6 GB parallel cap; re-queued solo with -M 14000")
                        continue
                    failed.append(res)
                    print(res["output"], file=sys.stderr, flush=True)
                    if os.environ.get("GITHUB_ACTIONS"):
                        m = re.search(r":(\d+):\d+:\s*error(?:\([^)]*\))?:\s*(.*)", res["output"])
                        ln = m.group(1) if m else "1"
                        msg = m.group(2) if m else "lean exited with an error"
                        print(f"::error file={f},line={ln},title=Lean::{ci_escape(msg)}")
                        ci_summary(f"**Lean error** in `{f}` line {ln}: {msg}")
                    continue

                for nxt in rev_deps[f]:
                    rem_deps[nxt].discard(f)
                    if not rem_deps[nxt]:
                        ready.append(nxt)
            if not failed:
                ready.sort()
                submit_ready()

    elapsed = int(time.time() - t_start)
    if failed:
        print(f"[build] FAILED ({len(failed)} file(s) errored) after {elapsed}s.", file=sys.stderr)
        return 1

    fail_cats = {c.strip() for c in args.fail_on_warnings.split(",") if c.strip()}
    bad_warns = {c: total_warns[c] for c in sorted(fail_cats) if total_warns[c] > 0}
    if bad_warns:
        w_str = ", ".join(f"{k}={v}" for k, v in bad_warns.items())
        print(f"[build] FAILED due to disallowed warnings in compiled checkpoints: {w_str}", file=sys.stderr)
        if os.environ.get("GITHUB_ACTIONS"):
            print(f"::error title=Disallowed Lean Warnings::{ci_escape(w_str)}")
            ci_summary(f"**Failed on disallowed warnings:** {w_str}")
        return 1

    print(f"Checkpoint files: {len(compiled_files)} compiled, {skipped} up to date ({elapsed}s).")
    if os.environ.get("GITHUB_ACTIONS"):
        print(f"::notice title=Compiled::{len(compiled_files)} new files in {elapsed}s ({skipped} up to date)")
        ci_summary(f"Compiled {len(compiled_files)} checkpoint files in {elapsed}s ({args.jobs} workers); {skipped} were up to date.")
        if total_warns:
            w_str = ", ".join(f"{k}={v}" for k, v in total_warns.most_common())
            print(f"::warning title=Lean Warnings::{ci_escape(w_str)}")
            ci_summary(f"Warnings across newly compiled checkpoints: {w_str}")
        else:
            ci_summary("Warnings across newly compiled checkpoints: 0")

        # Report guarded axiom checks in newly compiled files
        guarded = []
        for f in compiled_files:
            lines = (ROOT / f).read_text(encoding="utf-8", errors="replace").splitlines()
            for idx, line in enumerate(lines):
                if line.startswith("#guard_msgs") and idx + 1 < len(lines):
                    m = re.match(r"^#print axioms\s+(\S+)", lines[idx + 1])
                    if m:
                        guarded.append(m.group(1))
        if guarded:
            glist = ", ".join(guarded)
            print(f"::notice title=Axioms::{ci_escape(f'{len(guarded)} guarded theorems use no axioms beyond [propext, Classical.choice, Quot.sound]: {glist[:900]}')}")
            ci_summary(f"Guarded theorems verified: {glist}")

    return 0


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, default=max(1, min(os.cpu_count() or 2, 3)))
    ap.add_argument("--strict", action="store_true", help="Enable autoImplicit=false and whitespace/unused linters on all files")
    ap.add_argument("--warning-as-error", action="store_true", help="Treat all Lean warnings as errors globally")
    ap.add_argument("--fail-on-warnings", default="deprecated", help="Comma-separated warning categories that fail the build (default: deprecated)")
    ap.add_argument("--check-clean", action="store_true", help="Fail if orphan/retired .lean files or soundness/linter escapes exist")
    args = ap.parse_args()
    return run_build(args)


if __name__ == "__main__":
    sys.exit(main())
