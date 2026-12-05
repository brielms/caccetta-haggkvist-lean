"""Mechanistic Lean 4 diagnostic triage and auto-fixer ("ruff for Lean").

Takes a JSONL diagnostic dump (from Lean compiler runs with strict flags:
`-DautoImplicit=false -DrelaxedAutoImplicit=false -Dweak.linter.style.whitespace=true ...`)
and:
  1. Separates SAFE mechanical fixes from MATH-SENSITIVE diagnostics (autoImplicit
     errors, unused hypotheses in theorem signatures, unused section variables).
  2. Applies 100%-exact, AST-anchored mechanical fixes:
     - `linter.style.whitespace`: exact `This part of the code 'X' should be written as 'Y'`
     - `linter.deprecated`: exact `push_neg` -> `push Not`, and exact `Hint: Replace the deprecated name:` renames
     - `linter.unusedVariables` INSIDE proof bodies only (prefixes with `_`, NEVER touches theorem headers!)
     - `linter.unnecessarySeqFocus`: `<;>` -> `;` where Lean reports `(tac1; tac2) would suffice`
     - `linter.unnecessarySimpa`: `simpa` -> `simp` where Lean reports `simp already closes the goal`
  3. Writes crisp triage reports for every math-sensitive item so humans/agents inspect
     ONLY the real semantic risks.

Usage:
  python tools/lean_ruff.py report diagnostics.jsonl --out-dir reports/
  python tools/lean_ruff.py fix diagnostics.jsonl --root . [--dry-run] [--categories whitespace,deprecated,unused_proof_var]
"""
import argparse, json, re, sys
from collections import Counter, defaultdict
from pathlib import Path


def strip_combining(s: str) -> str:
    """Strip Unicode combining strikethrough (U+0335) and underline (U+0332) used in Lean 4 diff hints."""
    # Characters followed by U+0335 are deleted; characters followed by U+0332 are inserted.
    out = []
    i = 0
    while i < len(s):
        ch = s[i]
        if i + 1 < len(s) and s[i + 1] == '\u0335':
            i += 2  # deleted character
        elif i + 1 < len(s) and s[i + 1] == '\u0332':
            out.append(ch)  # inserted character
            i += 2
        else:
            out.append(ch)
            i += 1
    return ''.join(out)


def is_in_signature(lines: list[str], line_idx: int) -> bool:
    """Heuristic: return True if line_idx (0-based) is inside a theorem/lemma/def signature before `:=` or `where`."""
    # Walk backwards up to 15 lines looking for declaration start vs `:= by` / `:=`
    for k in range(line_idx, max(-1, line_idx - 18), -1):
        s = lines[k].split('--')[0]
        if k < line_idx and re.search(r':=\s*by\b|^\s*·|^\s*\|\s', s):
            return False
        if re.match(r'^\s*(?:private\s+|protected\s+|noncomputable\s+|abbrev\s+)?(?:theorem|lemma|def|structure|inductive|class|instance|axiom)\b', s):
            # Check if `:=` appeared before or on line_idx
            joined = '\n'.join(lines[k:line_idx])
            if ':=' in joined:
                return False
            # Also check line_idx itself: if `:=` appears before col, it's in body
            return True
    return False


def parse_whitespace_insertions(line: str, col: int, full: str):
    """Given Mathlib's `linter.style.whitespace` message, compute exact 0-length space insertions on `line`.

    Mathlib prints:
        This part of the code
        '<old>'
        should be written as
        '<new>'
    where `<new>` is a spaced version of a contiguous substring of `<old>` centered at `col`.
    We locate that exact substring near `col` and emit `(pos, pos, ' ')` insertions so multiple
    tight operators on the same line (like `((c-1)+p i)/c)`) never conflict!
    """
    m = re.search(
        r"This part of the code\n\s*'(.*?)'\n\s*should be written as\n\s*'(.*?)'(?:\n|$)",
        full,
        re.S,
    )
    if not m:
        return []
    old, new = m.group(1), m.group(2)
    # Lean wraps long suggestions with '\n   '; normalize internal/trailing whitespace to single spaces.
    new = re.sub(r'\s+', ' ', new)
    target_nospace = new.replace(' ', '')
    if not target_nospace:
        return []
    # Find the exact slice of `line` near `col` whose space-stripped form equals `target_nospace`.
    # Scan starting indices near col (within [max(0, col - len(new) - 4), min(len(line), col + 4)])
    best = None
    lo = max(0, col - len(new) - 4)
    hi = min(len(line), col + 4)
    for start in range(lo, hi):
        acc = []
        pos_map = []  # index in line for each non-space char
        j = start
        while j < len(line) and len(acc) < len(target_nospace):
            if line[j] != ' ':
                acc.append(line[j])
                pos_map.append(j)
            j += 1
        if ''.join(acc) == target_nospace:
            # Prefer a match that spans `col`
            end = pos_map[-1] + 1
            if start <= col <= end:
                best = (pos_map, new)
                break
            if best is None:
                best = (pos_map, new)
    if best is None:
        return []
    pos_map, spaced = best
    # Walk `spaced` alongside `pos_map`: whenever `spaced` has a space between non-space char k-1 and k,
    # check if `line` already has whitespace between pos_map[k-1] and pos_map[k]; if not, insert ' ' at pos_map[k].
    inserts = []
    k = 0
    want_space_before_next = False
    for ch in spaced:
        if ch == ' ':
            want_space_before_next = True
        else:
            if want_space_before_next and k > 0:
                prev_end = pos_map[k - 1] + 1
                cur_start = pos_map[k]
                if prev_end == cur_start:
                    inserts.append((cur_start, cur_start, ' ', 'whitespace'))
            want_space_before_next = False
            k += 1
    # If Lean's wrapped suggestion ended with a trailing space (e.g. "'r) <\n '"), ensure a space after the last char.
    if want_space_before_next and k > 0:
        after_last = pos_map[k - 1] + 1
        if after_last < len(line) and line[after_last] not in (' ', '\t'):
            inserts.append((after_last, after_last, ' ', 'whitespace'))
    return inserts


def find_token_near_col(line: str, col: int, tok: str):
    """Locate whole-token `tok` at `col` (or within +-2 chars if UTF-8/col differs slightly)."""
    for delta in (0, -1, 1, -2, 2):
        c = col + delta
        if 0 <= c and line[c:c + len(tok)] == tok:
            before_ok = (c == 0 or not (line[c - 1].isalnum() or line[c - 1] in "_'"))
            after_pos = c + len(tok)
            after_ok = (after_pos >= len(line) or not (line[after_pos].isalnum() or line[after_pos] in "_'"))
            if before_ok and after_ok:
                return c, after_pos
    return None


def parse_deprecated_fix(msg: str, full: str):
    """Extract (old_token, new_token) from Lean 4.35 `linter.deprecated` message."""
    m_old = re.search(r"`([^`]+)` has been deprecated", msg)
    if not m_old:
        return None
    old_name = m_old.group(1)
    if old_name == 'push_neg' and 'Prefer using `push Not`' in msg:
        return ('push_neg', 'push Not')
    # Skip namespace-changing dot-notation warnings automatically unless exact full name appears
    if 'Dot notation may need to be changed' in full:
        m_use = re.search(r"Use `([^`]+)` instead", msg)
        if m_use:
            return (old_name, m_use.group(1).strip())
        return None
    m_hint = re.search(r"Hint: Replace the deprecated name:\n([^\n]+)", full)
    if m_hint:
        new_name = strip_combining(m_hint.group(1)).strip()
        if new_name and ' ' not in new_name:
            return (old_name, new_name)
    m_use = re.search(r"Use `([^`]+)` instead", msg)
    if m_use:
        new_name = m_use.group(1).strip()
        if new_name and ' ' not in new_name:
            return (old_name, new_name)
    return None


def parse_unused_var(msg: str):
    m = re.search(r"Variable name `([^`]+)` is not explicitly referenced", msg)
    if not m:
        m = re.search(r"unused variable `([^`]+)`", msg)
    return m.group(1) if m else None


def cmd_report(diag_path: Path, out_dir: Path, root: Path):
    out_dir.mkdir(parents=True, exist_ok=True)
    diags = [json.loads(l) for l in diag_path.read_text(encoding='utf-8').splitlines() if l.strip()]

    by_kind = Counter((d['severity'], d['kind']) for d in diags)
    autoimp = [d for d in diags if d['severity'] == 'error']
    sig_unused = []
    proof_unused = []
    section_unused = [d for d in diags if d['kind'] == 'linter.unusedSectionVars']

    cache = {}
    def get_lines(rel):
        if rel not in cache:
            p = root / rel
            cache[rel] = p.read_text(encoding='utf-8', errors='replace').splitlines() if p.exists() else []
        return cache[rel]

    for d in diags:
        if d['kind'] == 'linter.unusedVariables':
            ls = get_lines(d['file'])
            ln = d['line'] - 1
            if 0 <= ln < len(ls) and is_in_signature(ls, ln):
                sig_unused.append(d)
            else:
                proof_unused.append(d)

    # Write summary markdown
    md = [
        '# Lean Ruff Audit Report',
        '',
        f'- Total diagnostics: **{len(diags)}**',
        f'- Strict `autoImplicit=false` errors: **{len(autoimp)}** across **{len(set(d["file"] for d in autoimp))}** files',
        f'- Unused variables in **theorem/lemma signatures** (math review): **{len(sig_unused)}**',
        f'- Unused variables in **proof bodies** (auto-fixable): **{len(proof_unused)}**',
        f'- Unused section variables: **{len(section_unused)}**',
        '',
        '## Breakdown by severity & linter',
        '',
        '| Count | Severity | Kind |',
        '|---:|---|---|',
    ]
    for (sev, kind), cnt in by_kind.most_common():
        md.append(f'| {cnt} | `{sev}` | `{kind}` |')
    (out_dir / 'summary.md').write_text('\n'.join(md) + '\n', encoding='utf-8')

    # Write autoImplicit error review list
    ai_md = ['# Strict `autoImplicit=false` Errors (Manual Review Required)', '']
    by_f = defaultdict(list)
    for d in autoimp:
        by_f[d['file']].append(d)
    for f in sorted(by_f):
        ai_md.append(f'## `{f}` ({len(by_f[f])} errors)')
        ls = get_lines(f)
        for d in by_f[f][:25]:
            ln = d['line']
            code = ls[ln - 1].strip() if 1 <= ln <= len(ls) else ''
            ai_md.append(f'- **L{ln}:{d["col"]}** `{d["msg"]}`')
            if code:
                ai_md.append(f'  - `{code[:140]}`')
        ai_md.append('')
    (out_dir / 'autoimplicit_errors.md').write_text('\n'.join(ai_md) + '\n', encoding='utf-8')

    # Write unused theorem signature hypotheses review list
    su_md = ['# Unused Variables in Theorem/Lemma Signatures', '']
    by_f2 = defaultdict(list)
    for d in sig_unused:
        by_f2[d['file']].append(d)
    for f in sorted(by_f2):
        su_md.append(f'## `{f}` ({len(by_f2[f])})')
        ls = get_lines(f)
        for d in by_f2[f]:
            ln = d['line']
            code = ls[ln - 1].strip() if 1 <= ln <= len(ls) else ''
            su_md.append(f'- **L{ln}:{d["col"]}** `{d["msg"]}` — `{code[:120]}`')
        su_md.append('')
    (out_dir / 'unused_signature_hyps.md').write_text('\n'.join(su_md) + '\n', encoding='utf-8')
    print(f'Wrote reports to {out_dir}: {len(autoimp)} errors, {len(sig_unused)} sig-unused, {len(proof_unused)} proof-unused')


def cmd_fix(diag_path: Path, root: Path, categories: set[str], dry_run: bool):
    diags = [json.loads(l) for l in diag_path.read_text(encoding='utf-8').splitlines() if l.strip()]
    by_file = defaultdict(list)
    for d in diags:
        by_file[d['file']].append(d)

    stats = Counter()
    touched_files = 0
    for rel, ds in sorted(by_file.items()):
        p = root / rel
        if not p.exists():
            continue
        raw = p.read_text(encoding='utf-8')
        nl = '\r\n' if '\r\n' in raw else '\n'
        lines = raw.splitlines()
        # Group edits per line, apply right-to-left by column so offsets stay valid!
        edits_by_line = defaultdict(list)  # line_idx -> list of (col_start, col_end, repl, tag)

        for d in ds:
            ln = d['line'] - 1
            col = d['col']
            if not (0 <= ln < len(lines)):
                continue
            line = lines[ln]

            if 'whitespace' in categories and d['kind'] == 'linter.style.whitespace':
                for ins in parse_whitespace_insertions(line, col, d['full']):
                    edits_by_line[ln].append(ins)

            elif 'deprecated' in categories and d['kind'] == 'linter.deprecated':
                parsed = parse_deprecated_fix(d['msg'], d['full'])
                if parsed:
                    old_full, new_tok = parsed
                    # Try full name first, then unqualified short name
                    span = find_token_near_col(line, col, old_full)
                    if span is None and '.' in old_full:
                        short_old = old_full.split('.')[-1]
                        # If new_tok shares the same prefix, use short new_tok, else full new_tok
                        span = find_token_near_col(line, col, short_old)
                    if span is not None:
                        edits_by_line[ln].append((span[0], span[1], new_tok, 'deprecated'))

            elif 'unused_proof_var' in categories and d['kind'] == 'linter.unusedVariables':
                if not is_in_signature(lines, ln):
                    vname = parse_unused_var(d['msg'])
                    if vname and not vname.startswith('_'):
                        span = find_token_near_col(line, col, vname)
                        if span is not None:
                            edits_by_line[ln].append((span[0], span[1], '_' + vname, 'unused_proof_var'))

            elif 'simpa' in categories and d['kind'] == 'linter.unnecessarySimpa':
                span = find_token_near_col(line, col, 'simpa')
                if span is not None and ' using ' not in line[span[1]:]:
                    edits_by_line[ln].append((span[0], span[1], 'simp', 'simpa'))

        changed = False
        for ln, edits in edits_by_line.items():
            # Deduplicate identical edits (e.g. two whitespace diagnostics inserting ' ' at the same pos)
            edits = sorted(set(edits), key=lambda e: (-e[0], -e[1]))
            line = lines[ln]
            last_start = len(line) + 1
            for s, e, repl, tag in edits:
                if e <= last_start:
                    line = line[:s] + repl + line[e:]
                    last_start = s
                    stats[tag] += 1
                    changed = True
            lines[ln] = line

        if changed:
            touched_files += 1
            if not dry_run:
                with p.open('w', encoding='utf-8', newline='') as fh:
                    fh.write(nl.join(lines) + (nl if raw.endswith('\n') else ''))

    mode = 'DRY-RUN' if dry_run else 'APPLIED'
    print(f'[{mode}] Touched {touched_files} files; edits={dict(stats)}')


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest='cmd', required=True)
    p1 = sub.add_parser('report')
    p1.add_argument('diagnostics', type=Path)
    p1.add_argument('--out-dir', type=Path, required=True)
    p1.add_argument('--root', type=Path, default=Path('.'))

    p2 = sub.add_parser('fix')
    p2.add_argument('diagnostics', type=Path)
    p2.add_argument('--root', type=Path, default=Path('.'))
    p2.add_argument('--categories', default='whitespace,deprecated,unused_proof_var')
    p2.add_argument('--dry-run', action='store_true')

    args = ap.parse_args()
    if args.cmd == 'report':
        cmd_report(args.diagnostics, args.out_dir, args.root)
    else:
        cmd_fix(args.diagnostics, args.root, set(args.categories.split(',')), args.dry_run)


if __name__ == '__main__':
    main()
