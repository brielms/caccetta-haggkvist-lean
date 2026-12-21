**Turn 5 complete. CH(3) remains open.** Theorem L now has a stronger replacement criterion, and the universal FREE conjecture is disproved.

- [dag_turn5.md](./dag_turn5.md) — complete proofs, barriers and remaining closure target.
- [dag_turn5_lab.py](./dag_turn5_lab.py) — exact diagnostics, successfully executed.

### New theorems proved

- **Theorem M.** Vertex-saving replacements gain the entire excess \(\Lambda-1\).
- **Theorem N.** Greedy advancement is exact after removing dominated knots. At a maximum-indegree root, every hypothetical first failure must exhibit an explicit blocked cut, equation (83).
- **Theorem Q.** Full-set equality admits an exact descent by \(\Lambda-1\). A second consecutive replacement must reproduce the graph. A third is impossible.
- **Non-prefix replacements.** Equation (95) permits overlapping incoming sets and bypasses a genuine first-step obstruction on Mirror14, saving two vertices.

### Exact diagnostics

| Test | Result |
|---|---:|
| Rooted subsets checked | 82,222 |
| Corrected greedy discrepancies | 0 |
| Raw greedy failures at the requested threshold | 2 |
| Replayed hard cuts passing FREE | 43/43 |
| Additional hard cuts passing FREE | 49/49 |

**FREE is nevertheless killed.** The seven-vertex example has unrestricted optimum \(3\) and FREE optimum \(37894/12531>3\). A separate saturated prime parent with prime deletion gives \(4102/1353>3\). Neither parent has both equalizers positive.

### Highest-leverage Turn 6 strike

Attack the compulsory blocked cut (83) using the overlapping replacement system (95) and exact overlap identity (96). The remaining task is to force a vertex-saving assignment at the raised threshold \(Q+\Lambda-1\).