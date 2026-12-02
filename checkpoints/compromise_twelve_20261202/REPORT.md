# Degree twelve on the triangle row

## 2 December — verified through order 34

[The Lean replay](tw_Order.lean) proves the triangle theorem for minimum outdegree twelve at **every order 25 through 34**, with exit zero, no warnings and exactly the standard three axioms. Its general theorem takes any d ≥ 11 with ceiling n/d equal to three and n ≤ d + 22. It uses the degree-eleven order bound inside the existing labelled deletion rule.

**Order 35.** A maximum-indegree root has h = 12 or h = 13. Using three vertex colours and the [free joint budget](../compromise_generic_20261201/cg_MaxRoot.lean), the detached Colab job found positive integer certificates in both cases. The minima on the matrix columns were 99,900 and 99,804. See the [log](order35.log), [h = 12 data](duals/n35_d12_h12_rpooled.json) and [h = 13 data](duals/n35_d12_h13_rpooled.json). The graph statement at 35 awaits a kernel replay of the certificates and the graph-to-certificate bridge.

**Order 36.** On the same model, h = 14 has a certificate with the neutral labels pooled. Individual return counts at h = 12 and h = 13 have integer certificates in every case except h = 13, zero returns. The base relaxation admits a fractional feasible point there. Adding the underpayment bound on the sum of the row indegrees still permits a fractional point. Applying the joint budget to the neutral vertices as a second group is being tested. See the [pooled](order36_pooled.log), [h = 12](order36_h12.log), [h = 13](order36_h13.log), [h = 14](order36_h14.log) and [underpayment](order36_underpaid.log) runs. The stronger solver cases are research evidence.

**Restart.** The Colab CLI session is `tri12-maxroot`. Its detached jobs use `/content/tri12-run.{pid,log,rc}`, per-case `/content/tri12-split-{12,13,14}.{log,rc}`, and `/content/tri12-duals/`. The common [probe](../compromise_generic_20261201/root_budget_flags.py) emits explicit signed equality weights and nonnegative inequality weights. Replay against the actual labelled graph and the guarded theorem is required to close either order. All work is on `verify/compromise-nine-tower`.
