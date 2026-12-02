# Degree fifteen on the triangle row

## Closed through order 45

Lean verified the [unconditional theorem](ff_Triangle.lean) for every loopless digraph on 1 through 45 vertices with minimum outdegree at least 15. It gives a directed cycle of length at most three. The graph theorem exited zero, printed no warnings and passed its exact axiom guard for propext, Classical.choice and Quot.sound.

At 45 vertices the maximum indegree is 16, 17 or 18 in a reduced counterexample. [The two higher cases](tri15-n45-partial-receipt.log) use a 39-square certificate and a linear certificate. At maximum indegree sixteen, thirteen neutral vertices remain. [Lean replayed all thirteen positive return counts](tri15-positive-receipt.log). Counts 1 and 13 have certificates named tri15-split, and counts 2 through 12 have certificates named tri15-separate.

[The zero-return replay](tri15-star-receipt.log) checked 953 four-vertex patterns and 11,269 integer neighbourhood states. The [exact certificate](tri15-star-all.dual.json) combines 105 squares with polynomials of degree at most three in the incidence counts around a single vertex. Its minimum integer score is 9,989,609,560. The [graph identity](../compromise_generic_20261201/cg_StarRoot.lean) and [order reduction](ff_TopReduction.lean) connect the finite inequalities to the cycle theorem.

The graph proof uses the order-specific partition 1+15+13+16=45. Sample-to-population transfer and [case assembly](../compromise_generic_20261201/cg_ReturnProfiles.lean) retain free parameters. Durable Colab session tri13-maxroot produced both finite receipts using Lean 4.35.0. The next active rung is [degree sixteen](../compromise_sixteen_20261202/REPORT.md).

Earlier certificates remain available for [orders through 43](ff_Order.lean) and [orders through 44](ff_Order44.lean).
