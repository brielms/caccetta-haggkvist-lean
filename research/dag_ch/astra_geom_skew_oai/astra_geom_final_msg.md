**PROVED — Both Lead A and Lead B are false**, even for strongly connected, directed-triangle-free graphs.

| Exact counterexample | Result |
|---|---|
| 12 weighted vertices | \(d_v^2>l_vs_v\) everywhere |
| 40 unweighted vertices | Same strict product failure |
| 60 unweighted vertices | \(2d_v-l_v-s_v=1\) everywhere |
| Every fixed \(t>0\) | A family refuting both leads, even additively |

The 12-vertex example has exact maximum squared-graph cycle mean \(\log(1364/1369)<0\). The constant potential \(\psi=1\) certifies failure.

**OPEN — Unrestricted CH(3) remains unresolved.** The report identifies the missing gap term and proves a local result for the saturated-graph approach.

- [Full mathematical report](research/dag_ch/astra_geom_skew_oai/astra_geom_report.md)
- [Exact verification lab](research/dag_ch/astra_geom_skew_oai/astra_geom_lab.py)

**Verification passed with `EXIT=0`** under the requested interpreter and warning settings. No Lean files were modified.