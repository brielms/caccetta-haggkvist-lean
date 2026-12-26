# DATG Pillar 71 — Results

**Pillar 60’s bipartite exception is eliminated unconditionally, for every \(q\ge2\) and every order residue.**

Writing \(h=\lfloor q/2\rfloor+1\), the report proves

\[
\boxed{v_q(D)\le1}
\]

for every bipartite \(\mathrm{QFree}(q)\) digraph, with sharp bounds

\[
\max_{\text{sinkless}}v_q(D)=\frac{q+1}{2h},
\qquad
\max\alpha\beta=\frac1{h^2}.
\]

Consequently, **every (P9) tuple is unrealizable**, and a lexicographic minimum at \(n\equiv1\pmod q\) requires at least three stable directed 1-WL colors.

### Further results

- **All finite two-orbit actions:** weighted CH closure, using [DeVos’s critical product classification](https://arxiv.org/pdf/1301.0096#page=24).
- **Three colors:** path reduction, two explicit dual certificates, equality rigidity and prime separation families.
- **All residues:** stronger necessary conditions for minimum counterexamples.
- **Theorem 7.4:** even restricted symmetric two-color closure at any prescribed residue is equivalent to regular directed CH.

General non-bipartite two- and three-color closure remains unresolved. The report identifies the remaining realizability gap explicitly.

### Deliverables

- [Research monograph](research/dag_ch/astra_datg71_two_cell_bipartite_and_low_color_quotient_ch_allq/report.md)
- [Exact Python verifier](research/dag_ch/astra_datg71_two_cell_bipartite_and_low_color_quotient_ch_allq/verify_astra_datg71.py)
- [Saved final summary](research/dag_ch/astra_datg71_two_cell_bipartite_and_low_color_quotient_ch_allq/final_msg.md)

### Verification

| Requirement | Result |
|---|---:|
| Exit code | 0 |
| Runtime | 13.50 s |
| Peak RSS | 29,156 KiB |
| Warnings | 0 |
| Bytecode caches | 0 |
| Third-party dependencies | 0 |

The verifier completed 20,668 bipartite graph checks, 49,238 three-cell game checks and 1,047 prescribed-residue calculations. The universal results rest on the mathematical proofs in the monograph.