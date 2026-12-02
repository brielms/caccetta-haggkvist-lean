# Degree sixteen on the triangle row

## Verified through order 47

Lean verified [the degree-sixteen theorem through 47](sx_Order47.lean) with zero warnings and the standard axiom guard. A source added at 47 vertices raises the indegree of a prescribed vertex by one at order 48. The [general transfer](../compromise_generic_20261201/cg_ParentExtension.lean) preserves all outdegrees, the forbidden cycles and the induced-set test. The [order-48 certificate replays](tri16-pooled-receipt.log) cover maximum indegrees 18 and 19. The uniform bound 7h+5 < 144 excludes 20 and above. The earlier [degree-fifteen lift](sx_Order.lean) gives every order through 46.

## Remaining case at order 48

The only remaining maximum indegree is 17. Of the other vertices, sixteen are heads of the root, seventeen are parents, and fourteen are neutral. An integer certificate is on disk for every positive number of returning neutrals. Counts 1, 2 and 4 use tri16-direct-1, tri16-cone-2 and tri16-cone-4. Other positive counts use tri16-split. The [one-return certificate](tri16-direct-1.log) was recovered directly from the rounded semidefinite dual. It has 551 squares and a positive integer margin across 2,668 patterns. The [four-return certificate](tri16-cone-4.log) has 75 squares across 4,154 patterns. Positive-case Lean replays run on tri13-maxroot under /content/tri16-return-*.{log,rc}.

The zero-return case is open. The [basic whole-neighbourhood SDP](tri16-star-cone.log) reached zero separation slack with 953 sample patterns and 14,487 integer neighbourhood states. Neither this run nor the four-label common-head search supplied an exclusion. The new [edge capacity](../compromise_generic_20261201/cg_ArcThreshold.lean), [weighted tail bound](../compromise_generic_20261201/cg_WeightedTails.lean) and [common-head packing inequality](../compromise_generic_20261201/cg_CommonHeads.lean) are Lean theorems with free graph parameters.

For restart, reattach to tri13-maxroot via colab-cli. The zero-return jobs use /content/tri16-{charge,threshold,weighted,combined,state-all,swap,richcharge,five}.{log,rc}. The swap probe assumes that every maximum-indegree vertex has zero returns after all fourteen positive cases have been excluded. It exchanges an ordered pair of maximum roots. The charge probe uses the [underpaid maximum-root reduction](../compromise_generic_20261201/cg_UnderpaidOne.lean). The final obligation is an actual graph exclusion at zero returns together with the positive replay results, followed by the unconditional axiom guard through 48. Degree seventeen follows closure.
