Completed Pillar 25 with nine theorems and a standalone exact-arithmetic verifier.

- [report.md](research/dag_ch/astra_datg25_directed_hypergraphs_tensors_and_higher_spectral_allq/report.md)
- [verify_astra_datg25.py](research/dag_ch/astra_datg25_directed_hypergraphs_tensors_and_higher_spectral_allq/verify_astra_datg25.py)

**Principal results**

- Exact tensor substitution laws and interval Perron formulas, with finite algebraic formulas for general signed spectra.
- Infinite adjacency-cospectral families separated by every rooted path \(H\)-radius above order two, and by cubic simplex \(H\)- and \(Z\)-radii.
- Simultaneous tensor spectral blindness despite different weighted game values.
- A sharp all-\(q\) weighted CH inequality for sinkless graphs of girth \(g>q\):
  \[
  v_q(D)\ge1\implies
  v_q(D)\le \frac1g+q\Lambda_k(D)^{1/(k-1)}.
  \]
- First-return packing certificates and directed uniform hypergraph CH equivalences.

**Verification**

| Metric | Result |
|---|---:|
| Exact indexed cases | 752 passed |
| Exit code | 0 |
| Warnings | 0 |
| Runtime | 7.099 seconds |
| Peak RSS | 30,140 KiB |
| `__pycache__` directories | 0 |

The general spectral formulas use ordered algebraic roots rather than elementary radicals. Unrestricted CH remains open. The universal results are mathematical proofs supported by exact finite checks, without Lean formalization.