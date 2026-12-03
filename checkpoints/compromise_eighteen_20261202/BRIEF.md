# Degree eighteen on the triangle row

Prove in Lean that every loopless digraph of positive order at most 54 and minimum outdegree at least 18 contains a directed cycle of length at most three. Use the degree-17 theorem at order 51 to settle orders through 52 by deletion and source padding. At order 54 a hypothetical counterexample has a maximum indegree from 19 through 22. First test whether the degree-17 integer tables still separate the larger three indegrees. Excluding them at order 54 would also settle order 53 by padding.

At indegree 19 the root has sixteen neutral vertices. Split by how many share a head with the root. For two adjacent maxima with zero returns, the overlap interval is 7 through 11. Test whether one certificate can cover all such overlaps across degrees. For a single returning partner, use the degree-free path bound, the exact description of the common head's row at equality, and the total deficit count.

Run computational probes and finite replays only through durable, named colab-cli sessions. Record results, exit status, assumptions and the exact remaining graph obligation in REPORT.md. Keep all work on verify/compromise-nine-tower. Count the rung only after the full graph theorem passes its axiom guard.
