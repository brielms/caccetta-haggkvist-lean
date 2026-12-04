# Degree fourteen on the triangle row

## Full degree verified

Lean 4.35.0 verified [degree_fourteen_triangle](ft_Triangle.lean) for every positive order through 42 and minimum outdegree at least fourteen. This includes every triangle-row order from 29 through 42. The final theorem compiled with zero warnings and the guarded axioms `[propext, Classical.choice, Quot.sound]`.

At order 42 the packing bound allows only fifteen, sixteen and seventeen parents at a maximum-indegree vertex. The finite checks for all three cases exited zero with empty logs on the named Colab VM. See the [top-order kernel receipt](tri14-top-receipt.log). Source extension covers every smaller positive order. [Degree fifteen](../compromise_fifteen_20261202/REPORT.md) continues the climb.

## 2 December — verified through 41, all top-order certificates found

[Lean verifies every positive order through 41](ft_Order41.lean). At order 42 the maximum root has fifteen, sixteen or seventeen parents. At fifteen parents, a [semidefinite search](../compromise_generic_20261201/sdp_factors.py) suggested 153 integer weight vectors. A separate linear solver selected 69 and the [exact integer certificate](tri14-sdp.dual.json) has minimum 9,998,279,364 across 1,429 patterns. At sixteen parents the [twenty-square certificate](tri14-42-16.dual.json) passed its kernel replay. At seventeen parents the [linear certificate](tri14-42-17.dual.json) passed its kernel replay, along with both order-41 cases. See the [order-41 and linear receipt](tri14-linear-receipt.log).

A second [common table](tri14-region-h.dual.json) has positive score at both extremes, fifteen and seventeen parents. Its 80 squares give minimum 9,995,494,152 across both endpoints. The full order-42 proof uses the separate certificates. The last running finite check is the fifteen-parent case on `tri13-maxroot` at `/content/tri14-kernel-n42_d14_h15_rpooled.{pid,log,rc}`. The theorem waiting for that module is `ft_Triangle.lean`.

[Lean verifies every positive order through 40](ft_Order.lean) at minimum outdegree at least fourteen. The theorem passed with zero warnings and the standard axiom guard. Restriction to 39 vertices loses at most one neighbour at order 40. At order 41 the only possible maximum indegrees under the regular exclusion are fifteen and sixteen. At order 42 they are fifteen, sixteen and seventeen. Source extension from order 42 covers the entire rung once all three top-order cases have passed Lean.

The pooled square searches use the existing named Colab session `tri13-maxroot` and separate files `/content/tri14-{41-15,41-16,42-15,42-16,42-17}.{pid,log,rc}`. Each exact certificate is saved with suffix `.dual.json`. The [inductive reduction](../compromise_generic_20261201/cg_InductiveRungs.lean) needs lower rungs through degree five here.
