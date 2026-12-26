**Partial closure achieved. Both unrestricted targets remain open.** I found no counterexample to `LP_cob` or `(*_DUAL)`.

| All-\(n\) result | Verdict |
|---|---|
| `LP_cob` for arbitrary simultaneous reversals of the longest \(k+1\) rotational steps, with \(k=O(r^{2/3})\) under the explicit bound | Proved |
| `LP_cob` for all round tournaments, including unequal transitive rotational blowups | Proved |
| Regular triangle-shadow coverage when \(c_3^{\min}\ge 5r/16\) | Proved |
| Undirected \(G_T\) fractional perfect matching when \(c_3^{\min}\ge 0.312499r\) | Proved |
| Asymptotic sharpness of \(5/16\) for the local perfect-matching method | Proved |

The report also establishes reductions to prime, diameter-two hosts and identifies why allowing arbitrary perturbations at both ends of a rotational ordering recovers the full conjecture.

**Verification passed** in 7.738 seconds with exit code 0, zero warnings, exact rational arithmetic and no `__pycache__`. These are paper proofs without Lean compilation.

- [Full report and proofs](research/dag_ch/astra_u3_frontier3_lpcob_weighted_eulerian_ch4/report.md)
- [Standalone verifier](research/dag_ch/astra_u3_frontier3_lpcob_weighted_eulerian_ch4/verify_astra_u3.py)

Only the two requested deliverables were written.