Completed both deliverables.

- [Mathematical report](research/dag_ch/astra_w5_1_twin_classification_kappa_d2_and_subquad_deficit/report.md)
- [Exact verification script](research/dag_ch/astra_w5_1_twin_classification_kappa_d2_and_subquad_deficit/verify_astra_w5_1.py)

### Research results

| Target | Outcome |
|---|---|
| **1A** | Partial. At \(q=3\), either kind of repeated neighborhood forces a two-sided twin pair with \(D-1\) common predecessors and additional fragment restrictions. |
| **1B** | **Proved for all \(q\ge3\).** The regular classification is \(C_{qt+1}^{1,\ldots,t}[C_{2q+1}^{1,2}]\), with \(D-2=(2q+1)t\). Both neighborhood maps are injective. |
| **2A** | Proved a connectivity-free all-\(q\) bound involving total indegree deficit. At three, improved the regular bound to \(b-1\le0.17325(D-1)\). |
| **2B** | Proved stationary-return, matrix and codegree exclusion criteria. |
| **3A–3B** | **Proved pure MASTER-DNN extensions for every \(q\ge3\)**, including unrestricted empty entrances at three. No PSD correction is required. |

### Verification

The prescribed command passed with **exit code 0, zero warnings, 16,776 KiB peak resident memory**, and no `__pycache__`.

The report separates mathematical proofs from finite regression checks. The remaining nonregular exceptional case, optimal asymptotic graph bound, and unrestricted `TightTwinFree q` remain open. No new Lean formalization was performed.