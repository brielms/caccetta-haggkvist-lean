Completed Pillar 29 with **eight all-\(q\) theorems** and a standalone exact-arithmetic verifier.

- [report.md](research/dag_ch/astra_datg29_directed_markov_semigroups_bakry_emery_mlsi_allq/report.md)
- [verify_astra_datg29.py](research/dag_ch/astra_datg29_directed_markov_semigroups_bakry_emery_mlsi_allq/verify_astra_datg29.py)

### Principal results

- Exact finite- and infinite-dimensional Bakry–Émery curvature formulas for tight intervals and lexicographic substitutions.
- Sharp diagonal heat-kernel bounds with directed-cycle rigidity.
- Exact Nash profiles, Poincaré formulas and converging rational bounds for MLSI constants.
- Nonreversible examples exhibiting linear-time relaxation versus quadratic-time reversible relaxation.
- Weighted CH criteria using entropy dissipation, curvature and commutators.
- Strong graphs with identical curvature functions, LLY minimum, MLSI constant, spectral gap and centered heat norms, yet different weighted-game equality status.

The report also corrects a premise in the research agenda. Missing returns determine diagonal heat coefficients through order \(q\), while ultracontractivity can distinguish graphs at order two.

### Verification

| Check | Result |
|---|---:|
| Exit code | 0 |
| Warnings | 0 |
| Runtime | 1.81 seconds |
| Peak RSS | 17,424 KiB |
| `__pycache__` artifacts | 0 |

All exact finite checks passed under the requested interpreter and flags.

**Remaining open problems** include unrestricted weighted CH and the optimal universal curvature ceiling. The report proves an \(O(\log q/q)\) ceiling against an explicit \(\Omega(1/q)\) construction.