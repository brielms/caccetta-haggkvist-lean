## DATG #103 — Strike #16

**The degree-four counting boundary is closed for every \(q\ge3\).** Any free graph with minimum outdegree at least four and order at most \(4q+1\) must have exactly \(4q+1\) vertices and both degrees four everywhere. Consequently, the minimum-failure \(r=0\) branch requires \(d\ge5\).

Other results include:

- **Signed obstruction:** An exact packing criterion, a return-shell exclusion, simultaneous-exchange inequalities and lexicographic indegree rigidity.
- **Zero diagonal:** A four-exception lifting theorem with determinant at most 88, subject to an explicit degree moment. Equal minima force \(E\ge3q\) for every \(q\ge4\).
- **Positive tightness:** Three arbitrary weight levels on either side are impossible at order \(2q+1\).
- **Weighted CH:** Two constructive all-\(q\) criteria with positive-equality characterizations and strict separations in both directions.

**Remaining open:** Universal Strike #9 (10.1) for \(d\ge5\), the full zero-diagonal branch, and one surviving \(q=3,\ E=6\) degree profile. No weighted CH counterexample was found.

### Deliverables

- [Full mathematical report](research/dag_ch/astra_datg103_signed_three_value_r0_and_phi_max_strike16_allq/report.md)
- [Standalone exact verifier](research/dag_ch/astra_datg103_signed_three_value_r0_and_phi_max_strike16_allq/verify_astra_datg103.py)
- [Concise summary](research/dag_ch/astra_datg103_signed_three_value_r0_and_phi_max_strike16_allq/final_msg.md)

### Verification

| Metric | Result |
|---|---:|
| Exit code | **0** |
| Wall time | 39.00 s |
| Peak RSS | 28,364 KiB |
| Warnings | 0 |
| Bytecode artifacts | 0 |
| Floating-point arithmetic | 0 |

All exact checks passed using the requested command. The mathematical proofs are documented in the report. No Lean verification is claimed.