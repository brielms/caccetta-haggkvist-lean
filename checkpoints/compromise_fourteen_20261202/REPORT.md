# Degree fourteen on the triangle row

[Lean verifies every positive order through 40](ft_Order.lean) at minimum outdegree at least fourteen. The theorem passed with zero warnings and the standard axiom guard. Restriction to 39 vertices loses at most one neighbour at order 40. At order 41 the only possible maximum indegrees under the regular exclusion are fifteen and sixteen. At order 42 they are fifteen, sixteen and seventeen. Source extension from order 42 covers the entire rung once all three top-order cases have passed Lean.

The pooled square searches use the existing named Colab session `tri13-maxroot` and separate files `/content/tri14-{41-15,41-16,42-15,42-16,42-17}.{pid,log,rc}`. Each exact certificate is saved with suffix `.dual.json`. The [inductive reduction](../compromise_generic_20261201/cg_InductiveRungs.lean) needs lower rungs through degree five here.
