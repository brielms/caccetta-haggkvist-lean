Completed both Pillar 47 deliverables.

- [report.md](./research/dag_ch/astra_datg47_noncommutative_geometry_connes_spectral_triples_allq/report.md) — Eight theorems with proofs, covering spectral triples, differential calculi, distances, weighted CH criteria and simultaneous spectral blindness.
- [verify_astra_datg47.py](./research/dag_ch/astra_datg47_noncommutative_geometry_connes_spectral_triples_allq/verify_astra_datg47.py) — Standalone exact-arithmetic verifier.

**Principal results**

- All-degree incidence calculus and explicit adjacency cohomology on tight intervals.
- Three weighted CH criteria, including a fourth-moment spectral-action test.
- An all-\(q\) strong, prime, nonnormal family satisfying these criteria.
- All-\(q\) blindness pairs beyond reversal, preserving all three Dirac spectra and every form and junk dimension while separating weighted equality from strict slack.

**Verification passed**

| Check | Result |
|---|---:|
| Exit code | 0 |
| Warnings | 0 |
| Runtime | 8.07 s |
| Peak RSS | 18.1 MiB |
| `__pycache__` | 0 |

The construction uses tail-labeled incidence. General operator-norm distances receive exact algebraic specifications, with closed formulas for selected families. Irrational distances require algebraic certificates beyond rational LP alone.

**Unrestricted all-\(q\) CH remains open.** The verifier checks finite instances of the mathematical proofs. No Lean certification is claimed.