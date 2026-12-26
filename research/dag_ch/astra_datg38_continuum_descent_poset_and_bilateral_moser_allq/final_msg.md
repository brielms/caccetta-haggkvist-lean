Completed Pillar 38 with eight all-\(q\) theorems.

- [Mathematical report](research/dag_ch/astra_datg38_continuum_descent_poset_and_bilateral_moser_allq/report.md)
- [Exact-arithmetic verifier](research/dag_ch/astra_datg38_continuum_descent_poset_and_bilateral_moser_allq/verify_astra_datg38.py)

**Main results**

- The sharp supremum of \(|D|/(\int L+\int C/(q-1))\) over finite strong graphs is \(q-1\), for both uniform and nonuniform positive weights.
- The stronger inequality \(|D|\le\int L\) fails even on doubly regular strong graphs.
- The original corridor has exact deficit
  \[
  |D|-\int L=\frac{3q-1}{(3q+2)^2}.
  \]
- Stationary and exact dual densities can both leave a strictly positive marked-arc correction.
- The two-sided minimum-cut tower yields weighted CH sufficient conditions without symmetry assumptions.

**Verification passed** for \(2\le q\le8\), covering 116 weighted inputs, 70 exact minimax games and 298,632 enumerated admissible subsets.

| Check | Result |
|---|---:|
| Exit code | 0 |
| Warnings | 0 |
| Bytecode caches | 0 |
| Runtime | 7.07 seconds |
| Peak RSS | 39,352 KiB |

The general regular-maximizer inequality remains unresolved. The report identifies the remaining obstruction explicitly.