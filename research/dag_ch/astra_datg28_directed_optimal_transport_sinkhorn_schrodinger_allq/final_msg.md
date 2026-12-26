Completed Pillar 28 with **eight all-\(q\) theorems** and a standalone exact-arithmetic verifier.

- [Mathematical report](research/dag_ch/astra_datg28_directed_optimal_transport_sinkhorn_schrodinger_allq/report.md)
- [Python verifier](research/dag_ch/astra_datg28_directed_optimal_transport_sinkhorn_schrodinger_allq/verify_astra_datg28.py)

### Principal results

- Corrected the positive-diagonal scaling premise and established the exact support criterion.
- Derived a Schrödinger bridge characterization of the weighted CH game, scaling certificates, and tight-family rigidity.
- Proved exact substitution laws for capacity, scaling, bridges, permanents and directed Wasserstein transport.
- Established a sharp round-trip inequality using total variation and maximum vertex imbalance.
- Developed multistep entropy–transport CH criteria and strong blindness pairs with identical scaling invariants but distinct weighted game values.

### Verification

| Check | Result |
|---|---:|
| Exact test groups | 7/7 passed |
| Exit code | 0 |
| Warnings | 0 |
| Runtime | 1.00 s |
| Peak RSS | 18,068 KiB |
| `__pycache__` artifacts | 0 |

The prescribed command passed. The paper distinguishes universal mathematical proofs from finite computational checks.

**Unrestricted all-\(q\) CH remains open.** The results provide sufficient criteria, exact characterizations and obstructions to several proposed approaches.