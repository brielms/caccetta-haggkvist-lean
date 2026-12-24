[Research report](research/dag_ch/astra_c4_ch3_ch4_pker_pe_allq/report.md) · [Standalone verifier](research/dag_ch/astra_c4_ch3_ch4_pker_pe_allq/verify_astra_c4_slot2.py)

## Results

| Target | Verdict |
|---|---|
| General `PKER(4,1)` and `PKER(3,3/2)` | **[OPEN]** No counterexample found |
| Strong-quadratic Sion PE | **[PROVED]** All interval orders, Ferrers staircases, weighted crowns and their substitution closure |
| Weighted tournaments through six vertices | **[PROVED]** 32,768/32,768 six-vertex tournaments covered |
| Composite Abelian `C1-3(*)` | **[PROVED]** All finite Abelian groups, including mixed nonperiodic inputs |
| Pure unweighted `PB(k)` | **[PROVED]** All 3-regular `QFree(k)` digraphs, every \(k\ge2\) |
| Unrestricted CH(3), CH(4), CH(q) | **[OPEN]** |

I also constructed exact **[OBSTRUCTION]** examples showing that all three global degree moments can vanish simultaneously on strongly connected, non-Eulerian `QFree(4)` graphs at both target parameters. These examples are not kernels.

## Verification

**`EXIT=0` · zero warnings · `PASS`**

- 77,824 kernel masks per parameter, with zero non-Eulerian positive kernels in the tested families.
- 291 polynomial rank checks per parameter covering arbitrary layer counts and independent cell sizes.
- 1,116,370 cycle-power tests.
- 840 interval-order and 246 crown checks.
- 60 additional exact rational poset witnesses.
- 168,299 Abelian triples and 54 larger mixed examples.
- 7,782 power-ball root checks across 116 graph directions.

The report contains mathematical proofs and Lean formalization interfaces. The new results remain **formally unverified**. No Lean, Lake or Colab job was run, and both deliverables are confined to the requested directory.