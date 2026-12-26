**Pillar 19 is complete.** All three deliverables are in the requested directory.

- [report.md](research/dag_ch/astra_datg19_polyhedral_tropical_ehrhart_lorentzian_allq/report.md) — mathematical chapter with proofs and 38 numbered formulas.
- [verify_astra_datg19.py](research/dag_ch/astra_datg19_polyhedral_tropical_ehrhart_lorentzian_allq/verify_astra_datg19.py) — standalone exact-arithmetic verifier.
- [final_msg.md](research/dag_ch/astra_datg19_polyhedral_tropical_ehrhart_lorentzian_allq/final_msg.md) — concise research summary.

### Main all-\(q\) results

- Exact polyhedral substitution, face, Hilbert basis, volume and Ehrhart formulas, with closed evaluations for cyclic classes.
- A tropical rank characterization of complete cyclic blow-ups implying weighted CH.
- Numerical blocking integrality classification and simultaneous complementary-minor constraints on hypothetical minimal counterexamples.
- Mixed-volume and Lorentzian inequalities, a rooted-tree CH criterion, and four explicit obstruction families.

### Mandatory verification

| Check | Result |
|---|---:|
| Exit code | **0** |
| Warnings | **0** |
| Wall time | **10.80 s** |
| Peak RSS | **35,864 KiB** |
| `__pycache__` | **0** |

The verifier passed eight complete Hilbert basis comparisons, 206 score Ehrhart comparisons, 125 tropical rank tests, 602 mixed-coefficient checks and 1,177 coordinate Hessian checks.

**Unrestricted all-\(q\) CH remains open.** The paper identifies the remaining inverse-matrix obstruction explicitly. General substitution formulas use finite enumerators. These results are mathematical proofs supported by exact finite checks, without a claim of Lean formalization.