"""Regression tests for the offline exporter; standard-library only."""
import csv
import hashlib
import json
from pathlib import Path
import tempfile
import unittest

from export_replay_evidence import export


class ReplayEvidenceTest(unittest.TestCase):
    def test_complete_registry_zero_firing_and_distinct_siblings(self):
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp)
            lines = ["CH-RULE-REGISTERED-COUNT 3", "CH-RULE-REGISTERED A", "CH-RULE-REGISTERED B",
                     "CH-RULE-REGISTERED C", "CH-RULE-SLOTS root A required=[2,", " 4] indexed=[4]",
                     "CH-RULE root B unproved", "Capstone.lean:1:2: error: unsolved goals",
                     "case neg.inl", "a✝ : Prop", "⊢ a✝", "case neg.inr", "b : Prop", "⊢ b"]
            data = ("\n".join(lines)+"\n").encode("utf-8")
            (path/"Capstone.log").write_bytes(data)
            frontier = {"sha256": hashlib.sha256(data).hexdigest(), "open_leaves": 2,
                        "leaves": [{"case": "neg.inl", "context_line": 9, "goal_line": 11},
                                   {"case": "neg.inr", "context_line": 12, "goal_line": 14}]}
            (path/"frontier.json").write_text(json.dumps(frontier), encoding="utf-8")
            result = export(path)
            self.assertEqual((result["tracked_registered"],result["with_complete_match"],result["emitting_facts"]),(3,1,0))
            self.assertEqual((path/"inspection/leaves/001.txt").read_text(encoding="utf-8"),"case neg.inl\na✝ : Prop\n⊢ a✝\n")
            with (path/"inspection/rules.tsv").open(encoding="utf-8",newline="") as f:
                rules={r["tracked_rule"]:r for r in csv.DictReader(f,delimiter="\t")}
            self.assertEqual(rules["A"]["missing_slot_patterns_in_recorded_initial_indexes"],"[[2]]")
            self.assertEqual(rules["B"]["unproved"],"1")
            self.assertEqual(rules["C"]["observed_result"],"no index or match event recorded")
            frontier["sha256"]="some other replay"
            (path/"frontier.json").write_text(json.dumps(frontier),encoding="utf-8")
            with self.assertRaises(ValueError):
                export(path)

    def test_missing_index_and_missing_manifest_are_unknown(self):
        with tempfile.TemporaryDirectory() as temp:
            path=Path(temp)
            (path/"Capstone.log").write_text("Capstone.lean:1:1: error: unexpected token\n",encoding="utf-8")
            result=export(path)
            self.assertIsNone(result["open_leaves"])
            self.assertIsNone(result["tracked_registered"])
            self.assertEqual(result["rules_in_table"],0)


if __name__ == "__main__":
    unittest.main()
