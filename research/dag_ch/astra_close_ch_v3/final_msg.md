**Full unrestricted CH remains open.** I obtained three unconditional advances toward the Capstone.

| Front | Result |
|---|---|
| Goal 15 | Improved the weighted-Eulerian CH(4) constant from \(2/\sqrt3\approx1.1547\) to **\(1.124490<9/8\)**. Also proved \(d<5n/18\) for regular graphs. |
| Goal 16 | Proved an arbitrary-depth winding obstruction requiring nonzero alternating rectangles with a shared \(q-1\)-edge prefix. |
| Host tower | Reduced the universal embedding depth from \(O(Nq)\) to **\(O(q(1+\log^*N))\)**, with matching dependence on \(N\) for fixed \(q\). |

The exact computation for \(q=3,\ k=6\) found **22,299 active vertices and 9,612,344 arcs**.

**Verification passed** with exit code 0 and no warnings. All computations used exact arithmetic. No Lean verification was performed, as requested.

- [Mathematical report](research/dag_ch/astra_close_ch_v3/report.md)
- [Exact verification script](research/dag_ch/astra_close_ch_v3/verify_close_v3.py)

**Surviving gap:** Equation (18) in the report isolates the remaining all-\(q\) coefficient inequality on the restricted family. At depth \(2q\), the winding obstruction has exactly one unit of slack, but I have not excluded supports exceeding \(1/q\). The sharp weighted-Eulerian constant \(1\) also remains unproved.