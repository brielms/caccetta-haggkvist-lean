Completed **Pillar 20** for all \(q\ge2\).

- [Research report](research/dag_ch/astra_datg20_directed_homotopy_dspaces_fundamental_cat_allq/report.md)
- [Exact Python verifier](research/dag_ch/astra_datg20_directed_homotopy_dspaces_fundamental_cat_allq/verify_astra_datg20.py)
- [Summary](research/dag_ch/astra_datg20_directed_homotopy_dspaces_fundamental_cat_allq/final_msg.md)

**Principal result.** Acyclicity of the universal directed cover implies weighted CH, with exact equality rigidity. Positive ordered-group labels suffice without the proposed numerical ratio bound. Prefix cancellation also suffices.

The chapter establishes substitution and trace-space formulas, directed gluing theorems, and explicit strong prime families with arbitrary positive-loop periods.

Two necessary distinctions are documented. Unit cubes preserve path length, so shortcuts require additional directed disks. Higher trace-space formulas concern the specified combinatorial model.

### Verification

| Check | Result |
|---|---:|
| Exit code | 0 |
| Warnings | 0 |
| Wall time | 13.21 s |
| Peak RSS | 134,312 KiB |
| Bytecode caches | 0 |

The exact checks include 101,353 substitution words, 94,439 interval trace cells, 80 prime examples and an exhaustive 727-path cancellation calculation.

**Unrestricted all-\(q\) CH remains open.** The report separates mathematical proofs, finite computations, counterexamples and remaining gaps. No Lean certification is claimed.