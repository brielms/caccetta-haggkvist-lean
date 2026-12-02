# Degree sixteen on the triangle row

Degree fifteen is closed at all orders through 45. Lean verified the [one-vertex lift](sx_Order.lean) for every positive order through 46 with the standard axiom guard. The remaining top order is 48, where 3h+84 ≤ 144 gives h ≤ 20. The general 10h+9 < 208 bound improves this to h ≤ 19, and h > 16 in the maximum-root reduction. Thus the outstanding cases are h = 17, 18 and 19 at 48 vertices. A theorem at order 48 propagates to all smaller positive orders. At 47 the initial packing bound gives 3h+84 ≤ 141 and the same three indegrees remain.

The durable Colab session is tri13-maxroot. Initial pooled searches use /content/tri16-{47,48}-{17,18,19}.{log,rc}; signed certificates have suffix .dual.json. The full degree-sixteen theorem remains open.

The pooled search produced exact certificates for (n,h) = (47,17), (47,18), (48,18) and (48,19), with 10, 4, 47 and 15 square factors respectively. Their Lean replays use /content/tri16-kernel-n*. At (47,19) the SDP reported infeasible and an exact linear replay is under investigation. At (48,17) the pooled search gave zero slack. There are fourteen neutrals. Positive-return searches use /content/tri16-split-*.log and the integer zero-return search uses /content/tri16-star.log.
