Completed both deliverables.

- [Wave 11 strategic and mathematical report](research/dag_ch/astra_wave10_v11_strategy/report.md)
- [Standalone deterministic verifier](research/dag_ch/astra_wave10_v11_strategy/verify_v11_strategy.py)

### Principal results

| Result | Status |
|---|---|
| Weighted M-EQC2 on every tournament | **PROVED** |
| Weighted M-EQC2 on every DAG | **PROVED** |
| Exact finite-\(\lambda\) reformulation for \(\lambda>1\) | **PROVED** |
| Arbitrary-subset deletion for PB and L16-sym | **PROVED** |
| Weighted L02 on all three requested asymmetric circulants | **PROVED, computer-assisted** |
| Common-dual power descent for every composite factorization | **OBSTRUCTION** |
| Three higher-radius game constructions surviving D21 | **CONJECTURE** globally |

The report also corrects HR-T1(4)'s pointwise limiting formula and ends with four prioritized, non-overlapping Wave 11 strike specifications.

**Verification passed** — `python3 -B -W error`, exit code `0`, zero warnings, empty stderr. The verifier uses only the Python standard library.

The universal results are mathematical proofs awaiting independent review and Lean formalization. Unrestricted CH(3), weighted-Eulerian CH(4), and general all-\(q\) CH remain open.

Neither protected directory was modified. No Colab VM was started.