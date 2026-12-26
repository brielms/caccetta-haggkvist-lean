Completed both Pillar 32 deliverables.

- [report.md](research/dag_ch/astra_datg32_derived_directed_sheaves_and_categorified_allq/report.md) — eight main theorems with proofs.
- [verify_astra_datg32.py](research/dag_ch/astra_datg32_derived_directed_sheaves_and_categorified_allq/verify_astra_datg32.py) — standalone exact-arithmetic verifier.

### Principal results

- Exact interval global dimension, Ext, Hochschild cohomology and Grothendieck groups.
- A substitution formula for Ext and a cycle criterion for infinite global dimension.
- Derived pushforward, base change and voltage-cover descent spectral sequences.
- A rank-two positive-cone weighted CH criterion with equality rigidity and strong prime rank-one separations.
- Nonisomorphic fundamental categories with Morita-equivalent algebras, different minimum outdegrees and different exact game values.

**The cylinder calculation corrects an important premise.** Global dimension is exactly two when the field characteristic does not divide the loop period \(k\), and infinite otherwise. Periodic extensions occur in the cyclic group-algebra summand. Vertex Ext vanishes above degree two in every characteristic.

### Verification

| Check | Result |
|---|---:|
| Exit code | 0 |
| Warnings | 0 |
| Bytecode caches | 0 |
| Runtime | 1.91 s |
| Peak RSS | 17,072 KiB |
| Substitution comparisons | 1,114 |
| Cylinder short walks | 40,321 |
| Prime-module pair closures | 22,224 |

All exact checks passed using the requested interpreter and flags.

The results apply uniformly to every \(q\ge2\). Unrestricted weighted CH remains open.