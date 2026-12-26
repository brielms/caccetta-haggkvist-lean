**Wave 5 Slot 4 extended unrestricted bare closure from \(q=10\) through \(q=14\).**

| \(q\) | Certified lower bound for \(c^*_{\rm bare}\) |
|---:|---:|
| 11 | \(101/100\) |
| 12 | \(20141/20000\) |
| 13 | \(1251/1250\) |
| 14 | \(50067/50000\) |

The report also establishes:

- The first two-cut scalar wall at \(q=11\), with exact cost \(999/1000\). The new long-return inequality excludes it.
- Strict all-\(q\) closure under hereditary width \(\max(3,\lfloor q/200\rfloor)\).
- New MASTER-DNN certificates for prime digraphs with sinkless cyclic out-neighborhoods at \(q=3,4\).
- No separator across 288 exact dual rays on 32 prime instances. Independent primal certificates cover every tested instance.

**Verification passed** with exit code 0, zero warnings, 16,192 KiB peak memory, and no bytecode cache.

[Mathematical report](./research/dag_ch/astra_w5_4_allq_bare_omega_and_cyclic_out_master_dnn/report.md) · [Exact verification script](./research/dag_ch/astra_w5_4_allq_bare_omega_and_cyclic_out_master_dnn/verify_astra_w5_4.py)

**Remaining open:** unrestricted bare closure for \(q\ge15\) and universal MASTER-DNN closure at \(q=3,4\). These results have exact Python certificates but no Lean formalization.