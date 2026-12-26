**Wave 5 Slot 2 delivered two major all-order closures.**

- **Unweighted PB(k) holds for every doubly 4-regular `QFree(k)` digraph, for all \(k\ge2\).** The argument also establishes explicit sufficient radius thresholds for degrees 5–13.
- **SVB-3 is impossible on every `QFree(3)` graph with maximum outdegree at most three.** A separate theorem establishes rigidity at arbitrary minimum degree under additional girth and indegree hypotheses, with a classification of the equality graphs.

The report also includes weighted interval and parity results, a common dual for both D84 families, and a signed-energy cut extension.

**Exact verification passed.**

| Check | Result |
|---|---:|
| Game instances with exact duals | 18,813 |
| Labeled five-vertex oriented graphs | 59,049 |
| In-domain counterexamples | 0 |
| Runtime | 17.17 s |
| Peak memory | 126,316 KiB |
| Exit code / warnings / bytecode caches | 0 / 0 / 0 |

**Deliverables**

- [Mathematical report](research/dag_ch/astra_w5_2_pure_pb_k_and_allq_gbar_unification/report.md)
- [Deterministic exact-arithmetic verifier](research/dag_ch/astra_w5_2_pure_pb_k_and_allq_gbar_unification/verify_astra_w5_2.py)

**Important convention correction.** The direct unrestricted CH(4) matrix bridge uses \(2M(1)=\overline G_4\). The half-parameter bridge gives the Eulerian row conclusion.

Unrestricted PB, both standalone parity-exclusion conjectures, unrestricted pure-skew nonpositivity, and general SVB-3 remain open. The new proofs are mathematical and have not been formalized in Lean.