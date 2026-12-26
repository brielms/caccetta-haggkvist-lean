**DATG #108 resolves B3 negatively for every \(q\ge5\).** The four-petal \(C_8\) test passes, but an affine-incidence junction gives an exact rational forward separator at every diameter \(d\ge4\).

The same graphs pass unrestricted Gate 2 with \(K=0\).

### Closure scorecard

| Target | Result |
|---|---|
| Worst forward DNN optimum | Proved \(q(\inf c_F-1)\to-1\). |
| Intrinsic PSD constructions | Two constructions, including strong prime families with \(c_P<1<c_F\). |
| Unrestricted Gate 2 | Proved for all sinkless graphs without short alternative walks along arcs. |
| First-order improvement | Proved under a bounded local coloring condition. |
| Universal reduction | The unrestricted infimum is unchanged on strong primes of arbitrarily high connectivity without cycle covers. |

**Exact verification passed.** Exit code 0, zero warnings, 5.40 seconds, 36,336 KiB peak RSS, and no bytecode cache. The verifier checked 2,237,923 primal entries. Large separators were verified by exhaustive pair classes. None of 4,950 unrestricted Gram probes separated.

**Remaining open:** unrestricted Gate 2, a first-order improvement for arbitrary sinkless graphs, and all-\(q\) CH. No Lean formalization is claimed.

### Deliverables

- [Mathematical report](research/dag_ch/astra_datg108_global_gate2_master_dnn_intrinsic_psd_strike20_allq/report.md)
- [Standalone exact verifier](research/dag_ch/astra_datg108_global_gate2_master_dnn_intrinsic_psd_strike20_allq/verify_astra_datg108.py)
- [Executive summary](research/dag_ch/astra_datg108_global_gate2_master_dnn_intrinsic_psd_strike20_allq/final_msg.md)