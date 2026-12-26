Completed both deliverables in the requested directory.

- [report.md](research/dag_ch/astra_u4_non_eulerian_ch4_and_doubly_reg_allq/report.md)
- [verify_astra_u4.py](research/dag_ch/astra_u4_non_eulerian_ch4_and_doubly_reg_allq/verify_astra_u4.py)

**The decisive finding is that \((*_{Q4})\) is false in both degree regimes.** Infinite counterexample families include \(230>225\) arcs at \((x,r,d)=(30,7,11)\) and \(3005>2998\) at the proposed \(s/d=0.725\) threshold.

| Target | Verdict |
|---|---|
| Eulerian and non-Eulerian global packing | Proved for a broad class of regular blocks with arbitrary sparse inter-block links, including shrinking zero-far-cut buffers |
| Unrestricted \(CH(4)\) | Open |
| Doubly regular \(CH(3)\) | Already established through the repository’s Seymour theorem |
| Back-arc repair | Proved a residual-capacity lifting theorem and integral packing families crossing \(0.75d\) |
| Universal `OutDom-Max-TauStar-3` | Open. Proved that even its minimum-cut version implies unrestricted \(CH(3)\) |
| Degree-Turán replacement | Conditional cut exclusion through \(0.75d\) under explicit structural hypotheses |

**Verification passed** under both requested Python interpreters, with exit code `0`, zero warnings, zero bytecode caches, and runtimes of 3.47s and 3.16s. No Lean, Lake, Git, or Colab commands were run.