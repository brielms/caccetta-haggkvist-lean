**Outcome 2 achieved — sharp all-degree structural obstructions**, together with two general-graph reductions.

- **Hall:** Globally optimized scalar row priorities fail, even with arbitrary column-specific monotone responses. The obstruction has a quantitative gap on regular QFree(4) graphs of unbounded degree.
- **Detuning:** Proved arbitrarily deep generic detuning obstructions, with exactly \(r^2\) positive Smith exponents equal to \(L+1\), over every characteristic.
- **Vandermonde:** Established a sharp threshold where preserving common left moments forces a kernel, even with an unrestricted opposite factor.
- **CH(4):** Reduced the full weighted-Eulerian conjecture to prime, nearly regular graphs with logarithmically many exceptional vertices and uncovered two-ball pairs.

**Verification passed — EXIT=0, zero warnings.**

| Check | Result |
|---|---:|
| Eulerian graphs tested | 9,779 |
| QFree(4) graphs | 1,137 |
| Hall flow calls | 20,758 |
| Hall counterexamples | 0 |
| Truncated modular rank checks | 264/264 |
| Moment identities | 9,402/9,402 |
| Exact optimal transport costs | 28/28 |

[Full report and proofs](research/dag_ch/astra_c5_eulerian_qfree4_closure/report.md) · [Standalone verifier](research/dag_ch/astra_c5_eulerian_qfree4_closure/verify_astra_c5_eulerian.py)

**Still open:** General weighted-Eulerian CH(4), both Hall conjectures, EQC(2), and unrestricted coupled detuning. The obstructions invalidate specific proof strategies. They do not refute the underlying conjectures.

Only the requested directory was modified. No Lean, Lake, or Colab jobs were run.