**W17-Q1 is false.** I found an infinite family of weighted TT-free trees with \(B_2(y_B)>0\). At \(s=4096\), both proposed witness rules fail while the optimized objective remains nonpositive.

**Proved for all \(s\ge1\):**
- `(QUAD-PE)` on every directed path and cycle, including \(P_5\), \(C_6\), and arbitrary lengths.
- A stronger prescribed-sum inequality supporting arbitrary nested substitutions.
- `(QUAD-PE)` on all three-layer TT-free DAGs and graphs branching only at sources and sinks.
- New prime irregular CH(3) certificates, including a Rényi-2 separation at \(N=3d+3\).

**Still open:** General TT-free `(QUAD-PE)`, unrestricted PE, CH(3), and CH(4).

[Mathematical report](research/dag_ch/astra_u5_all_s_quadpe_and_beyond_ttfree_ch3/report.md) · [Exact Python verifier](research/dag_ch/astra_u5_all_s_quadpe_and_beyond_ttfree_ch3/verify_astra_u5.py)

Verification passed in **14.606 seconds**, with exit code 0, zero warnings, and no bytecode cache. No Lean verification was performed, as requested.