Completed both deliverables.

- [report.md](research/dag_ch/astra_w2_3_frontier3_global_fpm_and_lpcob/report.md)
- [verify_astra_w2_3.py](research/dag_ch/astra_w2_3_frontier3_global_fpm_and_lpcob/verify_astra_w2_3.py)

**Main results**

| Target | Proved sufficient condition |
|---|---|
| Regular \(G_T\) FPM | \(\min c_e\ge 5r/18\approx0.27778r\), sufficiently large orders |
| Shadow coverage and \((*_{\rm DUAL})\) | \(\min c_e\ge0.288r\), sufficiently large orders |
| Both matching conclusions | \(\min c_e\ge\min(0.3115r,0.306r+1)\), every order |
| Averaged `LP_cob` | \(\min c_e\ge0.124995n\), sufficiently large orders, without regularity |

The report also establishes two-sided rotational perturbation results, sparse-exception extensions and exact separations between the three LP and binary optima.

**Verification passed:** exit 0, 0 warnings, 2.89 seconds, 22,960 KiB peak RSS, no `__pycache__`.

No counterexample was found. Universal closure remains open. The asymptotic results are mathematical proofs supported by exact arithmetic checks, without Lean verification.