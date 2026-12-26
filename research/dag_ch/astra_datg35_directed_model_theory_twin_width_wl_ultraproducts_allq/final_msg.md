Completed both deliverables.

- [report.md](research/dag_ch/astra_datg35_directed_model_theory_twin_width_wl_ultraproducts_allq/report.md) — Nine theorems with proofs, references and scope limitations.
- [verify_astra_datg35.py](research/dag_ch/astra_datg35_directed_model_theory_twin_width_wl_ultraproducts_allq/verify_astra_datg35.py) — Standalone exact-arithmetic verifier.

**Principal results**

- Exact twin-width \(\operatorname{tww}(I(qd+1,d))=\min(2,q-1)\).
- Weighted CH for several structural-width classes, including directed treewidth at most one and underlying treewidth at most two.
- Exact homomorphism bounds, covering laws and interval-substitution core classification.
- FO and MSO₁ blindness to tightness. Two requested separations are impossible because stable directed 1-WL determines the exact value and sufficiently large Hanf balls detect tightness.
- Łoś–Loeb transfer, quantitative minimal-failure bounds and finite witness extraction.

**Verification passed**

| Check | Result |
|---|---:|
| Exit code | 0 |
| Warnings | 0 |
| `__pycache__` | 0 |
| Runtime | 8.807 seconds |
| Peak RSS | 40,276 KiB |

The verifier checked 30 interval contractions, 11 substitutions, 704 heterogeneous endomorphisms and 29,403 guard assignments, alongside rational minimax and logical-equivalence certificates.

Unrestricted all-\(q\) CH and the general fixed-width threshold question remain open. The mathematical results are paper proofs with independent finite checks, without Lean certification.