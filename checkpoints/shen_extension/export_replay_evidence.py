"""Export the final named contexts and tracked catalog activity from one capstone replay."""
import argparse
import csv
import hashlib
import json
import re
from collections import Counter, defaultdict
from html import escape
from pathlib import Path


STATUSES = ("added", "remembered", "verbatim", "reducible", "unproved")
MARKER = re.compile(r"^(CH-RULE(?:-SLOTS|-FACT)?) (\S+) (\S+) (.*)$")
SLOTS = re.compile(r"required=#?\[([\d,\s]*)\] indexed=#?\[([\d,\s]*)\]")


def write_tsv(path, header, rows):
    with path.open("w", encoding="utf-8", newline="") as stream:
        writer = csv.writer(stream, delimiter="\t")
        writer.writerow(header)
        writer.writerows(rows)


def export_rules(lines, output):
    registered = set()
    expected = None
    counts = defaultdict(Counter)
    gaps = defaultdict(set)
    with (output / "rule-events.tsv").open("w", encoding="utf-8", newline="") as stream:
        writer = csv.writer(stream, delimiter="\t")
        writer.writerow(["log_line", "case_prefix", "full_goal_tag", "tracked_rule", "event", "detail"])
        for i, line in enumerate(lines):
            if line.startswith("CH-RULE-REGISTERED-COUNT "):
                expected = int(line.split()[-1])
                continue
            if line.startswith("CH-RULE-REGISTERED "):
                registered.add(line.split(maxsplit=1)[1])
                continue
            match = MARKER.match(line)
            if not match:
                continue
            kind, tag, name, detail = match.groups()
            count = counts[name]
            if kind == "CH-RULE":
                if detail not in STATUSES:
                    raise ValueError(f"Unrecognized rule status on line {i+1}: {detail}")
                event = detail
                count[event] += 1
            else:
                stop = i+1
                while stop < len(lines) and lines[stop].startswith(" "):
                    stop += 1
                detail = "\n".join([detail, *lines[i+1:stop]])
                if kind == "CH-RULE-FACT":
                    event = "conclusion"
                else:
                    event = "initial index"
                    slots = SLOTS.fullmatch(" ".join(detail.split()))
                    if not slots:
                        raise ValueError(f"Unrecognized slot event on line {i+1}")
                    required, indexed = (set(map(int, re.findall(r"\d+", x))) for x in slots.groups())
                    gaps[name].add(tuple(sorted(required-indexed)))
            writer.writerow([i+1, tag.split("._@.")[0], tag, name, event, detail])

    complete = expected is not None
    if complete and (len(registered) != expected or not counts.keys() <= registered):
        raise ValueError("The tracked registry count, names, and rule events disagree")
    names = sorted(registered | counts.keys())
    rows = []
    for name in names:
        count = counts[name]
        patterns = sorted(gaps[name])
        if count["added"]:
            result = "emitted a conclusion"
        elif sum(count.values()):
            result = "complete match recorded; no new conclusion"
        elif () in patterns:
            result = "all required slots indexed in a round; no complete match recorded"
        elif patterns:
            result = "partially indexed; no complete match recorded"
        else:
            result = "no index or match event recorded"
        rows.append([name, result, *(count[s] for s in STATUSES), json.dumps(patterns)])
    write_tsv(output / "rules.tsv",
              ["tracked_rule", "observed_result", *STATUSES, "missing_slot_patterns_in_recorded_initial_indexes"], rows)
    return {"tracked_registered": expected, "rules_in_table": len(names),
            "with_slots_or_matches": sum(bool(gaps[n]) or bool(counts[n]) for n in names),
            "with_complete_match": sum(bool(counts[n]) for n in names),
            "emitting_facts": sum(counts[n]["added"] > 0 for n in names),
            "registry_coverage": "all tracked registrations" if complete else "observed names only"}


def export_leaves(frontier, lines, digest, output):
    leaves = frontier["leaves"]
    if frontier["sha256"] != digest or frontier["open_leaves"] != len(leaves):
        raise ValueError("Frontier index does not match this Capstone.log")
    result = []
    for index, leaf in enumerate(leaves):
        name = leaf["case"]
        start, goal = leaf["context_line"]-1, leaf["goal_line"]-1
        end = leaves[index+1]["context_line"]-1 if index+1 < len(leaves) else len(lines)
        if not (0 <= start < goal < end <= len(lines) and lines[start] == f"case {name}" and lines[goal].startswith("⊢ ")):
            raise ValueError(f"Invalid context range for {name}")
        stop = goal+1
        while stop < end and lines[stop].startswith(" "):
            stop += 1
        filename = f"leaves/{index+1:03}.txt"
        (output/filename).write_text("\n".join(lines[start:stop])+"\n", encoding="utf-8")
        result.append((name, filename, start+1, goal+1, "\n".join([lines[goal][2:], *lines[goal+1:stop]])))
    write_tsv(output/"leaves.tsv", ["case", "context_file", "context_line", "goal_line", "goal"], result)
    return result


def export(receipt, summary_file=None):
    log = receipt/"Capstone.log"
    data = log.read_bytes()
    digest = hashlib.sha256(data).hexdigest()
    lines = data.decode("utf-8-sig").splitlines()
    output = receipt/"inspection"
    (output/"leaves").mkdir(exist_ok=True, parents=True)
    summary = export_rules(lines, output)
    frontier_path = receipt/"frontier.json"
    leaves = []
    if frontier_path.is_file():
        leaves = export_leaves(json.loads(frontier_path.read_text(encoding="utf-8")), lines, digest, output)
    summary.update(capstone_log_sha256=digest, open_leaves=len(leaves) if frontier_path.is_file() else None)
    (output/"summary.json").write_text(json.dumps(summary, indent=2)+"\n", encoding="utf-8")

    leaf_count = summary["open_leaves"]
    leaf_text = "No verified frontier index was produced" if leaf_count is None else f"{leaf_count} open leaves"
    scope = (f'{summary["tracked_registered"]} tracked registrations' if summary["tracked_registered"] is not None
             else f'{summary["rules_in_table"]} tracked names observed; no complete registry manifest')
    headline = (f'{leaf_text}. {scope}. {summary["with_complete_match"]} rules matched and '
                f'{summary["emitting_facts"]} emitted facts.')
    links = "".join(f'<li><a href="{path}">{escape(name)}</a></li>' for name,path,*_ in leaves)
    (output/"index.html").write_text(
        '<!doctype html><html lang="en"><meta charset="utf-8"><title>Capstone replay evidence</title>'
        '<main><h1>Capstone replay evidence</h1><p>'+escape(headline)+'</p>'
        '<p><a href="rules.tsv">Rule outcomes and missing slot patterns</a> · '
        '<a href="rule-events.tsv">Rule events and emitted types</a> · <a href="../Capstone.log">Lean log</a></p>'
        '<p>Slot numbers refer to the theorem binders. Indexing records candidate input shapes. '
        'A complete match requires compatible witnesses. Goal tags keep branch-local and ancestor events distinct.</p>'
        '<h2>Final contexts</h2><ol>'+links+'</ol></main></html>\n',encoding="utf-8")
    if summary_file:
        with summary_file.open("a",encoding="utf-8") as f:
            f.write(f"\n### Capstone replay evidence\n\n{headline}\n\n"
                    "Download the **capstone-replay** artifact and open `inspection/index.html` "
                    "inside the replay directory.\n")
    return summary


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("receipt", type=Path, help="Directory containing Capstone.log and, if available, frontier.json")
    parser.add_argument("--summary-file", type=Path, help="Append a short report to GITHUB_STEP_SUMMARY")
    args = parser.parse_args()
    print(json.dumps(export(args.receipt, args.summary_file), sort_keys=True))
