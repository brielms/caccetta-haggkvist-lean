# DATG 107 · Strike 19

**Frontier B breaks the square-root barrier.** The report proves \(n\ge qd+1\), with unrestricted indegrees, whenever

\[
\boxed{
q\ge2d-7
\quad\text{or}\quad
162q\ge277d-280
\quad\text{or}\quad
(q\ge180,\ d\le q+3).
}
\]

The last range reaches the linear gap \(h=q+6\). In the earlier quadratic formulation, \(17h^2<81d\) suffices for \(h\ge5\), replacing \(40h^2\le d\).

**Frontier A remains partly open.** The report classifies deficient-cover graphs at order \(2q+2\), establishes multi-site compression bounds and eliminates all exterior variables in P97 (7.2). Any \(J_q\) breach requires a strict majority of the rim in the relevant interacting components. No breach was found across 152,128 placement classes. The unrestricted Hermitian test for \(q>2\) remains unresolved, and the universal \(Q_1\) order bound stays at \(2q+1\).

**Frontier C** supplies two parameter-free weighted certificates with exact positive-equality characterizations and opposite strict separations on infinite strong, prime, two-sided irregular, nonnormal families for every cutoff.

### Verification

| Check | Result |
|---|---:|
| Exit code | 0 |
| Warnings | 0 |
| Floating-point arithmetic | 0 |
| Bytecode caches | 0 |
| Wall time | 14.04 s |
| Peak RSS | 25,624 KiB |

### Deliverables

- [Mathematical report and closure scorecard](research/dag_ch/astra_datg107_single_coord_q1_order_2q2_and_shen_subquadratic_window_strike19_allq/report.md)
- [Standalone exact verifier](research/dag_ch/astra_datg107_single_coord_q1_order_2q2_and_shen_subquadratic_window_strike19_allq/verify_astra_datg107.py)
- [Executive summary](research/dag_ch/astra_datg107_single_coord_q1_order_2q2_and_shen_subquadratic_window_strike19_allq/final_msg.md)

The new results are mathematical arguments with exact finite checks. No new Lean formalization or unrestricted all-\(q\) CH closure is claimed.