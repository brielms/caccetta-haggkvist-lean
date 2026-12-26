Completed both Pillar 13 deliverables.

- [Mathematical report]( /mnt/c/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/astra_datg13_directed_persistance_magnitude_homology_and_spectral_sequences_allq/report.md)
- [Exact-arithmetic verifier]( /mnt/c/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/astra_datg13_directed_persistance_magnitude_homology_and_spectral_sequences_allq/verify_astra_datg13.py)

### Principal results

For every \(q\ge2,\ d\ge1\), the report derives

\[
\boxed{
P_{I(qd+1,d)}(x,t)=
\frac{(qd+1)(1+xt)}
{1-(d-1)xt-dx^2t^{q+1}}
}
\]

It also establishes the higher spectral-sequence pages, a general substitution formula with a finite correction, the precise first-return comparison, and two conditional weighted all-\(q\) CH theorems.

A particularly useful finding is that the tight interval and matching cycle substitution have identical unlabelled magnitude homology in every bidegree. Rooted magnitude homology distinguishes them.

### Verification

| Check | Result |
|---|---|
| Required command | Passed |
| Exit code | 0 |
| Warnings | 0 |
| Peak memory | 90,136,576 bytes |
| `__pycache__` | None |

**Unrestricted all-\(q\) CH remains open.** The report distinguishes general paper proofs, finite exact calculations, conditional CH results and remaining conjectures. No Lean certification is claimed.