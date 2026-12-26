Completed **Pillar 18** with all three requested deliverables.

- [Mathematical report](research/dag_ch/astra_datg18_directed_expanders_mixing_cutoff_allq/report.md)
- [Exact Python verifier](research/dag_ch/astra_datg18_directed_expanders_mixing_cutoff_allq/verify_astra_datg18.py)
- [Results summary](research/dag_ch/astra_datg18_directed_expanders_mixing_cutoff_allq/final_msg.md)

### Principal all-\(q\) results

- **Exact eigenvalue minimum** of \(\rho_2=1/d\) for uniform \(d\)-out-regular walks with unrestricted order, attained even with equal indegree.
- Exact short-walk mixing certificates for weighted CH, including an equivalence on saturated graphs.
- A reduction showing that **any positive universal \(\sigma_2\) threshold** guaranteeing weighted CH would resolve unrestricted weighted CH.
- Exact line-digraph spectral transfer, prime nonnormal separation families, and cutoff profiles for interval substitutions and memory lifts.

### Mandatory verification

| Check | Result |
|---|---:|
| Exit code | **0** |
| Warnings | **0** |
| Wall time | **7.08 s** |
| Peak RSS | **21,816 KiB** |
| Python cache artifacts | **0** |

The verifier includes 7,858 vertex splits, 32 line determinant polynomials, 11,100 mixing inequalities and 174 transport dual certificates.

**Scope:** Unrestricted all-\(q\) CH remains open. The report distinguishes mathematical proofs, exact finite checks and unresolved questions. The random-permutation sharpness comparison explicitly invokes the Bordenave–Collins theorem. No Lean certification is claimed.