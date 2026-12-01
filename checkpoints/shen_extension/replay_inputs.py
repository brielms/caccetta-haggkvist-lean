"""Decide whether a push to main needs the full capstone replay.

The slow CI job runs the regression replays, the coverage-map check and the
full capstone replay. Their result depends only on

  * the Lean files those checks read and everything they import inside the
    project (the "replay closure"),
  * the non-Lean files they read: scripts and data in this directory,
    docs/, evidence/, the Lake configuration, the toolchain and the workflow,
  * the replay part of check_capstone.sh (everything before the compile list).

A push that changes none of these cannot change the replay's outcome, provided
the build step still produces every compiled file the replay imports; the
`--check-oleans` mode checks that after every build.

Usage, from the repository root:
  python checkpoints/shen_extension/replay_inputs.py --changed BASE
      Print `full` or `skip` on the first line, then the reason. BASE is a
      commit whose full replay passed. Any doubt (missing BASE, failed diff)
      gives `full`.
  python checkpoints/shen_extension/replay_inputs.py --check-oleans
      Exit 1 unless every project file the replay imports has a compiled
      .olean whose content key matches the current source.
"""
import re
import subprocess
import sys
from pathlib import Path

root = Path(".")
here = "checkpoints/shen_extension"
skip = {".lake", ".git"}
src_dirs = ["."] + re.findall(
    r'^srcDir\s*=\s*"([^"]+)"', (root / "lakefile.toml").read_text(encoding="utf-8"), re.MULTILINE)
vendor_dirs = [src.rstrip("/") for src in src_dirs if src != "."]
import_line = re.compile(r"^\s*(?:public\s+|private\s+|meta\s+)*import\s+(?:all\s+)?(.+)$", re.MULTILINE)

# Non-Lean inputs of the slow job. A path matches when it starts with one of these.
NON_LEAN_PREFIXES = ("docs/", "evidence/", "lakefile.toml", "lake-manifest.json", "lean-toolchain",
                     ".github/workflows/replay.yml")
# check_capstone.sh above this line is the replay; below it is the compile list.
BUILD_MARKER = "# Compile one checkpoint file"


def module_map():
    module = {}
    for path in root.rglob("*.lean"):
        if skip.intersection(path.parts):
            continue
        posix = path.as_posix()
        for src in src_dirs:
            prefix = "" if src == "." else src.rstrip("/") + "/"
            if posix.startswith(prefix):
                module.setdefault(posix[len(prefix):-len(".lean")].replace("/", "."), posix)
    return module


def entry_files():
    """The Lean files the slow job runs directly."""
    entries = [f"{here}/Capstone.lean", "docs/CoverageMap.lean", f"{here}/RunCHRuleCatalog.lean"]
    script = (root / here / "check_regressions.sh").read_text(encoding="utf-8").replace("\\\n", " ")
    for words in re.findall(r"for module in ([^;]*);", script):
        entries += [f"{here}/{word}.lean" for word in words.split()]
    return entries


def closure():
    module = module_map()
    seen, todo = set(), list(entry_files())
    while todo:
        path = todo.pop()
        if path in seen:
            continue
        seen.add(path)
        source = (root / path).read_text(encoding="utf-8")
        for line in import_line.findall(source):
            for name in line.split():
                if name in module:
                    todo.append(module[name])
    return seen


def git(*args):
    return subprocess.run(["git", *args], check=True, stdout=subprocess.PIPE, text=True).stdout


def replay_part(rev):
    text = git("show", f"{rev}:{here}/check_capstone.sh")
    return text.split(BUILD_MARKER, 1)[0]


def changed(base):
    try:
        git("cat-file", "-e", f"{base}^{{commit}}")
        names = git("diff", "--name-only", base, "HEAD").split()
    except (subprocess.CalledProcessError, FileNotFoundError):
        return "full", f"cannot diff against {base!r}"
    if not names:
        return "skip", f"no file changed since {base[:7]}"
    lean = closure()
    for name in names:
        if name.endswith(".lean"):
            if name in lean:
                return "full", f"{name} is imported by the replay"
        elif name == f"{here}/check_capstone.sh":
            try:
                if replay_part(base) != replay_part("HEAD"):
                    return "full", "the replay part of check_capstone.sh changed"
            except subprocess.CalledProcessError:
                return "full", "cannot compare check_capstone.sh"
        elif name.startswith(here + "/") or name.startswith(NON_LEAN_PREFIXES):
            return "full", f"{name} is read by the replay"
    return "skip", f"{len(names)} changed files since {base[:7]}, none read by the replay"


def check_oleans():
    keys = dict(line.split() for line in subprocess.run(
        [sys.executable, f"{here}/module_keys.py"], check=True, stdout=subprocess.PIPE,
        text=True).stdout.splitlines())
    entries = set(entry_files())
    missing = []
    for path in sorted(closure() - entries):
        stem = path[:-len(".lean")]
        vendored = [src for src in vendor_dirs if path.startswith(src + "/")]
        if vendored:
            stem = stem[len(vendored[0]) + 1:]
        olean = root / ".lake/build/lib/lean" / (stem + ".olean")
        if not olean.exists():
            missing.append(f"{path}: no .olean")
        elif path.startswith("checkpoints/") and not vendored:
            # check_capstone.sh writes the content key of each compile beside the .olean.
            key_file = Path(str(olean) + ".key")
            if not key_file.exists() or key_file.read_text().strip() != keys.get(path):
                missing.append(f"{path}: .olean is stale")
    for line in missing[:20]:
        print(line)
    if missing:
        print(f"{len(missing)} replay inputs are not built by check_capstone.sh --build-only")
        return 1
    print(f"All {len(closure()) - len(entries)} replay imports are built and current.")
    return 0


if __name__ == "__main__":
    if sys.argv[1:2] == ["--changed"] and len(sys.argv) == 3:
        verdict, reason = changed(sys.argv[2])
        print(verdict)
        print(reason)
    elif sys.argv[1:] == ["--check-oleans"]:
        sys.exit(check_oleans())
    else:
        sys.exit(__doc__)
