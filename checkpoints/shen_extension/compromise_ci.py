"""Plan, compile and join the complete compromise and triangle-arbitrary Lean corpus.

Run from the repository root. The normal proof build supplies the join's external
objects. The reflection shards need only the small Lake prerequisite closure.
"""
import argparse
from collections import Counter
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from functools import lru_cache
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
from urllib.error import URLError
from urllib.parse import urlencode
from urllib.request import Request, urlopen

from replay_inputs import import_line, module_map, vendor_dirs

LIB = Path(".lake/build/lib/lean")
PREFIXES = ("checkpoints.compromise_", "checkpoints.triangle_arbitrary_")
SHARDS = 64
TOOL = Path(__file__)
WORKFLOW = Path(".github/workflows/compromise.yml")
PROTOCOL = "compromise-v1"
BASE_NAME = "compromise-join-base"
SHARD_PREFIX = "compromise-shard-"
JOIN_PREFIX = "compromise-join-"
FINAL_NAME = "compromise-verified"


def digest(obj):
    return hashlib.sha256(json.dumps(obj, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def dump(path, obj):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(obj, sort_keys=True, separators=(",", ":")), encoding="utf-8")


def load(path):
    return json.loads(path.read_text(encoding="utf-8"))


def publish_output(name, value):
    if path := os.environ.get("GITHUB_OUTPUT"):
        with open(path, "a", encoding="utf-8") as out:
            print(f"{name}={value}", file=out)


def module_path(name):
    return Path(*name.split("."))


def belongs(name):
    return name.startswith(PREFIXES)


def make_plan():
    paths = module_map()
    targets = sorted(m for m in paths if belongs(m))
    if not targets:
        raise ValueError("No compromise modules found in the checkout")
    # Reuse the same transitive source/toolchain keys as the ordinary build.
    keys_output = subprocess.check_output([sys.executable, TOOL.with_name("module_keys.py")], text=True)
    keys = dict(line.rsplit(" ", 1) for line in keys_output.splitlines())
    deps, cost, reductions = {}, {}, {}

    def read(m):
        if m in deps:
            return
        src = Path(paths[m]).read_text(encoding="utf-8")
        deps[m] = sorted({k for row in import_line.findall(src) for k in row.split() if k in paths})
        if belongs(m):
            reductions[m] = len(re.findall(r"\bdecide\s+\+kernel\b", src))
            # Files with large tables also take time to elaborate/import.
            cost[m] = 8 + reductions[m] + len(src.encode()) // 2048
        for k in deps[m]:
            read(k)

    for m in targets:
        read(m)

    @lru_cache(None)
    def closure(m):
        return frozenset({m}).union(*(closure(k) for k in deps[m]))

    # Reflection proofs that use a normal, script-built checkpoint belong
    # after the normal build. The existing certificate corpus only needs
    # Lake modules here; this also accommodates future cross-corpus imports.
    heavy = {m for m in targets if reductions[m] and not any(
        k.startswith("checkpoints.") and not belongs(k) for k in closure(m))}
    worker_closure = set().union(*(closure(m) for m in heavy))
    workers = {m for m in worker_closure if belongs(m)}
    join = set(targets) - workers
    all_deps = set().union(*(closure(m) for m in targets))
    external = all_deps - set(targets)
    worker_base = sorted(worker_closure - workers)
    join_base = sorted(external)
    needed_at_join = set().union(*(closure(m) for m in join)) & workers
    tips = workers - {k for m in workers for k in deps[m] if k in workers}
    packs = {m: closure(m) & workers for m in tips}
    weights = {m: sum(cost[k] for k in group) for m, group in packs.items()}
    count = min(SHARDS, max(1, len(tips)))
    groups = [set() for _ in range(count)]
    loads = [0] * count
    for m in sorted(tips, key=lambda x: (-weights[x], x)):
        # Assign an entire proof and its prerequisites together. When projected
        # loads tie, prefer the bin that already contains more of this closure.
        options = []
        for i, group in enumerate(groups):
            extra = sum(cost[k] for k in packs[m] - group)
            options.append((loads[i] + extra, extra, i))
        updated, _, idx = min(options)
        groups[idx].update(packs[m])
        loads[idx] = updated
    assert set.union(*groups) == workers
    assert not workers or all(groups)
    owners = {}
    for i, group in enumerate(groups):
        for m in group:
            owners.setdefault(m, i)
    frequency = Counter(m for group in groups for m in group)
    # Common prerequisites are downward-closed because every worker receives
    # a complete dependency closure. Verify them once before the matrix.
    shared = sorted(m for m, uses in frequency.items() if uses >= 8)
    assert all(k not in workers or k in shared for m in shared for k in deps[m])
    schema = digest([PROTOCOL, TOOL.read_text(encoding="utf-8"), WORKFLOW.read_text(encoding="utf-8"),
                     WORKFLOW.with_name("replay.yml").read_text(encoding="utf-8")])
    result = {
        "schema": schema, "targets": targets, "paths": {m: paths[m] for m in sorted(all_deps)},
        "keys": {m: keys[paths[m]] for m in sorted(all_deps)},
        "deps": {m: deps[m] for m in targets}, "worker_base": worker_base, "join_base": join_base,
        "slots": [sorted(g) for g in groups], "owners": owners, "join": sorted(join), "shared": shared,
        "join_imports": sorted(needed_at_join), "weights": loads,
        "reductions": sum(reductions.values()), "work_reductions": sum(sum(reductions[m] for m in g) for g in groups),
    }
    result["identity"] = digest([schema, [(m, result["keys"][m]) for m in targets]])
    return result


def artifacts_for(root, name):
    base = root / module_path(name)
    olean = base.with_suffix(".olean")
    if not olean.is_file():
        raise FileNotFoundError(f"Missing prerequisite {olean}")
    return [olean, *(p for suffix in (".olean.private", ".olean.server", ".ir")
                     if (p := base.with_suffix(suffix)).is_file())]


def write_bundle(target, root, modules, meta):
    target.parent.mkdir(parents=True, exist_ok=True)
    with tarfile.open(target, "w:gz", compresslevel=1) as archive:
        with tempfile.TemporaryDirectory() as tmp:
            metadata = Path(tmp) / "receipt.json"
            dump(metadata, meta)
            archive.add(metadata, arcname="receipt.json")
        for name in sorted(modules):
            for f in artifacts_for(root, name):
                archive.add(f, arcname="lib/" + f.relative_to(root).as_posix())


def read_bundle(bundle, root, accept, allowed, select=None):
    """Admit exactly the verified object names advertised by a matching receipt."""
    with tarfile.open(bundle, "r:gz") as archive:
        meta = json.load(archive.extractfile("receipt.json"))
        if not accept(meta):
            raise ValueError(f"Receipt mismatch in {bundle}")
        admitted = list(allowed(meta))
        if any(not re.fullmatch(r"(?:checkpoints|LeanCH|OAI)(?:\.[A-Za-z0-9_]+)+", m) for m in admitted):
            raise ValueError(f"Invalid module name in {bundle}")
        names = {module_path(m).as_posix(): m for m in admitted}
        seen = set()
        for entry in archive.getmembers():
            if entry.name == "receipt.json":
                continue
            match = re.fullmatch(r"lib/(.+?)(\.olean(?:\.private|\.server)?|\.ir)", entry.name)
            if not match or not entry.isfile() or match[1] not in names:
                raise ValueError(f"Unexpected member {entry.name} in {bundle}")
            name = names[match[1]]
            if match[2] == ".olean":
                seen.add(name)
            if select is not None and not select(meta, name):
                continue
            path = root / entry.name.removeprefix("lib/")
            path.parent.mkdir(parents=True, exist_ok=True)
            with archive.extractfile(entry) as inp, path.open("wb") as out:
                shutil.copyfileobj(inp, out)
        if seen != set(names.values()):
            raise ValueError(f"Incomplete objects in {bundle}")
        return meta


def base_receipt(plan, mode):
    return {"kind": mode, "schema": plan["schema"], "identity": plan["identity"]}


def build_worker_base(plan):
    names = plan["worker_base"]
    if names:
        subprocess.run(["lake", "build", *names], check=True)


def pack_input(plan, mode, dest):
    names = plan[mode]
    if mode == "join_base":
        # A Lake object is maintained by Lake. For script-built checkpoint
        # modules also require the normal build's matching transitive input key.
        for m in names:
            if m.startswith("checkpoints.") and not any(plan["paths"][m].startswith(v + "/") for v in vendor_dirs):
                stamp = LIB / module_path(m).with_suffix(".olean.key")
                if not stamp.is_file() or stamp.read_text().strip() != plan["keys"][m]:
                    raise ValueError(f"Unbuilt or stale checkpoint dependency {m}")
    write_bundle(dest, LIB, names, base_receipt(plan, mode))


def unpack_input(plan, mode, source):
    read_bundle(source, LIB, lambda rec: rec == base_receipt(plan, mode), lambda _: plan[mode])


def compile_modules(plan, needed, cached):
    """Compile each ready file deterministically, up to two concurrent Lean processes."""
    needed = set(needed)
    base_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], text=True).strip()
    # Lean 4.35 chooses the first root owning the top-level namespace. All
    # project checkpoints and their imports must reside in the same tree.
    env = dict(os.environ, LEAN_PATH=base_path)
    keys = plan["keys"]
    ready_cached = {m for m in needed if cached.get(m) == keys[m]
                    and (LIB / module_path(m).with_suffix(".olean")).is_file()}
    remaining = needed - ready_cached
    done = set(ready_cached)
    print(f"Checking {len(needed)} modules, {len(done)} verified objects reused.", flush=True)

    def one(m):
        output = LIB / module_path(m).with_suffix(".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        cmd = ["lean", "-DwarningAsError=true", "-o", str(output), plan["paths"][m]]
        p = subprocess.run(cmd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if p.returncode:
            print(p.stdout, flush=True)
            msg = (p.stdout.strip().splitlines() or ["Lean failed"])[0][:400]
            msg = msg.replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")
            print(f"::error file={plan['paths'][m]}::{msg}", flush=True)
            raise RuntimeError(f"Lean exited {p.returncode} in {m}")
        if p.stdout.strip():
            print(p.stdout.strip(), flush=True)

    active = {}
    with ThreadPoolExecutor(max_workers=2) as pool:
        while remaining or active:
            for m in sorted(remaining):
                if len(active) == 2:
                    break
                if all(k not in needed or k in done for k in plan["deps"][m]):
                    remaining.remove(m)
                    active[pool.submit(one, m)] = m
            if not active:
                raise ValueError(f"Unresolved prerequisite in {sorted(remaining)[:4]}")
            finished, _ = wait(active, return_when=FIRST_COMPLETED)
            for future in finished:
                m = active.pop(future)
                future.result()
                done.add(m)
                if len(done) % 25 == 0 or done == needed:
                    print(f"Verified {len(done)}/{len(needed)} (last {m}).", flush=True)
    return len(ready_cached)


def restore_prior(plan, archive, group, needed):
    """Optional incremental restore from the same repository's verified workflow."""
    if not archive or not archive.is_file():
        return {}
    # Only matching transitive keys may be materialized into the canonical
    # namespace tree. The compiler never sees incompatible donor objects.
    def acceptable(r):
        return (r.get("kind") == "worker" and r.get("schema") == plan["schema"]
                and r.get("slot") == group and r.get("repository") == os.environ.get("GITHUB_REPOSITORY"))
    try:
        def current(r, m):
            return m in needed and r["objects"][m] == plan["keys"][m]
        prior = read_bundle(archive, LIB, acceptable, lambda r: r["objects"], current)
        return {m: key for m, key in prior["objects"].items() if current(prior, m)}
    except (ValueError, KeyError, OSError, tarfile.TarError) as exc:
        print(f"No matching incremental certificate bundle: {exc}", flush=True)
        return {}


def candidate_run(exact, identity):
    """An exact completion requires a green run; an incremental shard requires its own green job."""
    token, repo = os.getenv("GH_TOKEN"), os.getenv("GITHUB_REPOSITORY")
    if not token or not repo:
        return None
    head = os.getenv("GITHUB_SHA", "")
    run_id = os.getenv("GITHUB_RUN_ID")
    base = f"https://api.github.com/repos/{repo}/actions"

    def get(url):
        req = Request(url, headers={"Authorization": f"Bearer {token}", "User-Agent": "CH-compromise-checks"})
        with urlopen(req, timeout=15) as response:
            return json.load(response)

    try:
        name = f"{FINAL_NAME}-{identity}" if exact else "compromise-plan"
        artifacts = get(f"{base}/artifacts?{urlencode({'name':name, 'per_page':100})}")["artifacts"]
        donors = {a["workflow_run"]["id"] for a in artifacts if a.get("workflow_run")
                  and a["name"] == name and not a["expired"]}
        if not donors:
            return None
        params = {"status": "success" if exact else "completed", "per_page": 60}
        if exact:
            params["head_sha"] = head
        runs = get(f"{base}/workflows/replay.yml/runs?{urlencode(params)}")["workflow_runs"]
        for run in runs:
            if run["id"] not in donors or str(run["id"]) == run_id or run.get("event") not in ("push", "workflow_dispatch"):
                continue
            if (run.get("head_repository") or {}).get("full_name") != repo:
                continue
            branch = run.get("head_branch", "")
            if branch != "main" and not branch.startswith("verify/"):
                continue
            if exact and run.get("head_sha") != head:
                continue
            # The receipt name includes every source and process input. A
            # completed verify run may be reused on main only for the same SHA.
            if exact:
                return run["id"]
            jobs = get(f"{base}/runs/{run['id']}/jobs?per_page=100")["jobs"]
            green = {}
            for job in jobs:
                match = re.fullmatch(r"(?:.+ / )?Certificate shard (\d+)", job.get("name", ""))
                if match and job.get("conclusion") == "success":
                    green[int(match[1])] = run["id"]
            if green:
                return green
    except (URLError, KeyError, ValueError, OSError) as exc:
        print(f"Trusted prior run unavailable; checking from source ({exc}).", flush=True)
    return None


def stage_info(plan, target):
    target.mkdir(parents=True, exist_ok=True)
    exact = candidate_run(True, plan["identity"]) if os.getenv("GITHUB_REF") == "refs/heads/main" else None
    prior = {} if exact else (candidate_run(False, plan["identity"]) or {})
    info = {"exact": exact, "sha": os.getenv("GITHUB_SHA"), "identity": plan["identity"]}
    dump(target / "plan.json", plan)
    dump(target / "run.json", info)
    publish_output("reused", "true" if exact else "false")
    publish_output("exact", str(exact or ""))
    publish_output("matrix", json.dumps({"include": [
        {"slot": i, "prior": str(prior.get(i, ""))} for i in range(len(plan["slots"]))]}))
    publish_output("identity", plan["identity"])
    if not exact:
        build_worker_base(plan)
        pack_input(plan, "worker_base", target / "worker-base.tar.gz")
        compile_modules(plan, plan["shared"], {})
        write_bundle(target / "shared.tar.gz", LIB, plan["shared"], base_receipt(plan, "shared"))


def unpack_shared(plan, input_dir):
    read_bundle(input_dir / "shared.tar.gz", LIB, lambda r: r == base_receipt(plan, "shared"),
                lambda _: plan["shared"])


def receipt(plan, slot, covered, objects):
    return {"kind": "worker", "schema": plan["schema"], "identity": plan["identity"], "slot": slot,
            "sha": os.getenv("GITHUB_SHA"), "repository": os.getenv("GITHUB_REPOSITORY"),
            "covered": {m: plan["keys"][m] for m in sorted(covered)},
            "objects": {m: plan["keys"][m] for m in sorted(objects)}}


def run_worker(plan, input_dir, slot, prior, dest):
    names = plan["slots"][slot]
    unpack_input(plan, "worker_base", input_dir / "worker-base.tar.gz")
    own_checks = sorted(set(names) - set(plan["shared"]))
    cached = restore_prior(plan, prior, slot, set(own_checks))
    unpack_shared(plan, input_dir)
    compile_modules(plan, own_checks, cached)
    # Preserve every verified object in the incremental archive, but transmit
    # only one copy of each object actually needed by the join.
    owner_objects = [m for m in plan["join_imports"] if plan["owners"][m] == slot and m not in plan["shared"]]
    write_bundle(dest / "worker.tar.gz", LIB, own_checks, receipt(plan, slot, names, own_checks))
    write_bundle(dest / "join.tar.gz", LIB, owner_objects, receipt(plan, slot, names, owner_objects))


def run_join(plan, input_dir, artifacts, dest, previous):
    info = load(input_dir / "run.json")
    if info["exact"]:
        proof = load(previous)
        if (proof.get("identity") != plan["identity"] or proof.get("sha") != os.environ.get("GITHUB_SHA")
                or proof.get("repository") != os.environ.get("GITHUB_REPOSITORY")
                or proof.get("source_keys") != {m: plan["keys"][m] for m in plan["targets"]}):
            raise ValueError("The earlier completion receipt does not describe this exact commit")
        proof["prior_verified_run"] = info["exact"]
        dump(dest, proof)
        return
    unpack_input(plan, "join_base", artifacts / BASE_NAME / "join-base.tar.gz")
    unpack_shared(plan, input_dir)
    covered = set()
    for slot, names in enumerate(plan["slots"]):
        owner_objects = [m for m in plan["join_imports"] if plan["owners"][m] == slot and m not in plan["shared"]]
        path = artifacts / (JOIN_PREFIX + str(slot)) / "join.tar.gz"
        expected = receipt(plan, slot, names, owner_objects)
        rec = read_bundle(path, LIB, lambda r: r == expected, lambda r: r["objects"])
        covered.update(rec["covered"])
    compile_modules(plan, plan["join"], {})
    covered.update(plan["join"])
    if covered != set(plan["targets"]):
        raise ValueError("The completed worker and join manifests do not cover every source")
    dump(dest, {"identity": plan["identity"], "schema": plan["schema"], "sha": os.getenv("GITHUB_SHA"),
                "repository": os.getenv("GITHUB_REPOSITORY"), "run": os.getenv("GITHUB_RUN_ID"),
                "modules": len(covered), "kernel_reductions": plan["reductions"],
                "source_keys": {m: plan["keys"][m] for m in sorted(covered)}})
    print(f"Verified all {len(covered)} compromise and triangle modules.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    s = parser.add_subparsers(dest="cmd", required=True)
    p = s.add_parser("plan"); p.add_argument("--out", type=Path)
    p = s.add_parser("prepare"); p.add_argument("directory", type=Path)
    p = s.add_parser("pack-base"); p.add_argument("archive", type=Path)
    p = s.add_parser("worker"); p.add_argument("directory", type=Path); p.add_argument("slot", type=int)
    p.add_argument("archive", type=Path); p.add_argument("--prior", type=Path)
    p = s.add_parser("join"); p.add_argument("directory", type=Path); p.add_argument("artifacts", type=Path)
    p.add_argument("report", type=Path); p.add_argument("--previous", type=Path)
    args = parser.parse_args()
    if args.cmd in ("prepare", "plan", "pack-base"):
        plan = make_plan()
        print(f"{len(plan['targets'])} sources, {len(plan['slots'])} shards, {len(plan['join'])} join modules.")
        if args.cmd == "prepare":
            stage_info(plan, args.directory)
        elif args.cmd == "pack-base":
            pack_input(plan, "join_base", args.archive)
        elif args.out:
            dump(args.out, plan)
        return
    plan = load(args.directory / "plan.json")
    if args.cmd == "worker":
        run_worker(plan, args.directory, args.slot, args.prior, args.archive)
    else:
        run_join(plan, args.directory, args.artifacts, args.report, args.previous)


if __name__ == "__main__":
    main()
