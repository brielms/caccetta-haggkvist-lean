Turn 12 Track A is complete. The exact verification lab passed with exit code 0.

- [Full mathematical treatise](dag_turn12_trackA.md)
- [Executive summary](turn12_trackA_report.md)
- [Exact verification and adversarial lab](dag_turn12_trackA_lab.py)

**PROVED**
- Any uniform lower bound on \(E_i\) tending to zero with positive excess suffices for all-\(q\) CH, even restricted to strong prime graphs.
- An exact arbitrary-outer substitution formula and a new commutator obstruction.
- All-weight \(\Gamma\le0\) on six non-interval controls, including `Mirror14`, `Best14`, `Prime10`, and `base10`.
- Arbitrary-depth interval substitution closure, an exact subset-deletion identity, and a curvature reduction to one candidate per ordered head partition.

**BARRIER / KILLED**

The independent-block family `base10[1 ← Kbar_m]` forces the linear compensation constant to be at least
\[
\frac{256433679}{378265966}\approx0.677919.
\]
Short-cycle controls defeat every finite compensation constant.

**OPEN**

The proposed \(9/5\) compensation survived the 3-free tests. The universal compensated law, unrestricted \(J_3\), and CH itself remain unproved. No \(q\)-free counterexample to these surviving laws was certified.