Completed all three deliverables.

- [report.md](research/dag_ch/astra_datg100_tight_twin_free_mincut_peeling_strike13_allq/report.md) — full proofs and closure scorecard
- [verify_astra_datg100.py](research/dag_ch/astra_datg100_tight_twin_free_mincut_peeling_strike13_allq/verify_astra_datg100.py) — standalone exact verifier
- [final_msg.md](research/dag_ch/astra_datg100_tight_twin_free_mincut_peeling_strike13_allq/final_msg.md) — concise summary

### Main results

- **Gate 17 refinement.** Reduced literal CH to excluding a specific one-arc configuration in prime tight graphs with injective incoming and outgoing neighborhoods.
- **Atom exclusion.** Every forward minimum-cut fragment of a least-order literal counterexample has at least \(2q+2\) vertices.
- **Unconditional degree window.** Established the order bound for \(q\ge2d-4\), together with the extension \(h=2d-q\ge5,\ 40h^2\le d\).
- **Weighted certificates.** Two criteria with positive-equality characterizations and infinite separating families in both directions.

### Verification

| Metric | Result |
|---|---:|
| Exit code | 0 |
| Wall time | 5.32 s |
| Peak RSS | 33,932 KiB |
| Warnings | 0 |
| Bytecode caches | 0 |

**Full all-\(q\) CH remains open.** The unrestricted \(d\le2q+1\) window remains unproved here. The report also establishes why unrestricted separation from the P83 repaired-profile test is impossible and specifies the restricted comparisons achieved. The universal proofs are mathematical, with no new Lean formalization.