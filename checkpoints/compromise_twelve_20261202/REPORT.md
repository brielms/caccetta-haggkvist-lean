# Degree twelve on the triangle row

## 2 December — Lean verifies order 35

[The unconditional theorem](tw_Order35.lean) compiled with zero warnings and the standard axiom guard. Every positive order through 35 with minimum outdegree at least twelve has a directed cycle of length at most three. At order 35 the maximum indegree is twelve or thirteen. For each value a pooled four-label certificate passed the Lean kernel. The [graph bridge](../compromise_generic_20261201/cg_RootReplay.lean) proves that its population inequalities hold in the actual graph. Source extension gives all smaller orders. The [previous branch build](https://github.com/brielms/caccetta-haggkvist-lean/actions/runs/46830373625) passed the theorem through order 34 and the general maximum-root lemmas.

The only outstanding order on this rung is 36. The positive-return tables and the zero-return table are checked separately on the durable Colab session. The zero-return certificate uses a budget conditional on a labelled arc into each group. Its arithmetic and its connection to the real graph are the remaining additional proof obligations.

## 2 December — integer certificate for the last numerical case at order 36

The remaining maximum-indegree-13, zero-return case has a positive integer certificate. Here every neutral vertex has all twelve heads among the neutral vertices and parents. Apply the same joint budget first to the rows and then to the neutrals. A row must hit a neutral since it cannot point to itself or a parent. Adding the two inequalities and rounding gives an upper bound of twelve on each row indegree. For a parent with a labelled head in one of the two groups, the corresponding budget also applies.

The [certificate](duals/n36_d12_h13_r0_underpaid.json) has minimum matrix column 99,866. The search allowed a global underpayment constraint, but its multiplier is zero. All 83 nonzero inequality weights are of four kinds: 34 indegree caps, 19 row-group budgets, 20 neutral-group budgets and 10 rounded row ceilings. The other weights multiply signed equalities. See the [Colab log](order36_double_budget.log). Thus there are integer data for every mathematically necessary maximum-root case at both outstanding orders. These data still need kernel verification against the actual graph.

The three pooled tables for order 35 and for order 36 with maximum indegree 14 have already passed their finite Lean orientation checks on Colab. The ten split tables for maximum indegree 13 and positive returns are running under `/content/tri12-ten.{pid,log,rc}` in the same named session. The [generic checker](../compromise_generic_20261201/cg_FourChecks.lean) permits arbitrary four-label scores and colour limits. The [arithmetic definitions](../compromise_generic_20261201/cg_BudgetTable.lean) leave all population sizes free.

## 2 December — verified through order 34

[The Lean replay](tw_Order.lean) proves the triangle theorem for minimum outdegree twelve at **every order 25 through 34**, with exit zero, no warnings and exactly the standard three axioms. Its general theorem takes any d ≥ 11 with ceiling n/d equal to three and n ≤ d + 22. It uses the degree-eleven order bound inside the existing labelled deletion rule.

**Order 35.** A maximum-indegree root has h = 12 or h = 13. Using three vertex colours and the [free joint budget](../compromise_generic_20261201/cg_MaxRoot.lean), the detached Colab job found positive integer certificates in both cases. The minima on the matrix columns were 99,900 and 99,804. See the [log](order35.log), [h = 12 data](duals/n35_d12_h12_rpooled.json) and [h = 13 data](duals/n35_d12_h13_rpooled.json). The graph statement at 35 awaits a kernel replay of the certificates and the graph-to-certificate bridge.

**Order 36.** On the same model, h = 14 has a certificate with the neutral labels pooled. Individual return counts at h = 12 and h = 13 have integer certificates in every case except h = 13, zero returns. The base relaxation admits a fractional feasible point there. Adding the underpayment bound on the sum of the row indegrees still permits a fractional point. Applying the joint budget to the neutral vertices as a second group is being tested. See the [pooled](order36_pooled.log), [h = 12](order36_h12.log), [h = 13](order36_h13.log), [h = 14](order36_h14.log) and [underpayment](order36_underpaid.log) runs. The stronger solver cases are research evidence.

**Restart.** The Colab CLI session is `tri12-maxroot`. Its detached jobs use `/content/tri12-run.{pid,log,rc}`, per-case `/content/tri12-split-{12,13,14}.{log,rc}`, and `/content/tri12-duals/`. The common [probe](../compromise_generic_20261201/root_budget_flags.py) emits explicit signed equality weights and nonnegative inequality weights. Replay against the actual labelled graph and the guarded theorem is required to close either order. All work is on `verify/compromise-nine-tower`.
