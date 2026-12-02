# Order 54, outdegree 18, maximum indegree 20

All return counts 1 through 15 have integer certificates in the archived `tri18-snapshot-tri13-maxroot.tgz` under `C:/Users/briel/ch-local-runs/tri11-frame-continuation`. The fresh [integer audit](audit.py) reproduced the exact minima on every admissible sample. The [manifest](positive-tables.jsonl) lists the filenames, SHA256 digests, palettes' combined sample counts, square counts and minima. Counts 1–3 use the witnessed row budget. Counts 4–15 use the ordinary budget. The coordinator handles their Lean replay.

At zero returns, the overlap of adjacent zero-return maxima would have to satisfy both (9<t) and (t+9<18). Thus two such vertices are nonadjacent. Their disjoint closed out-neighbourhoods each contain 19 vertices, so there are at most two in the graph of order 54. [Generic width and packing proof](ZeroMaxima.lean).

Under the positive-return exclusions, every maximum has zero returns. Fix one of them. The second maximum, if present, is a neutral. Every third neutral at the first maximum is adjacent to the second, since an independent triple containing two zero-return vertices would need 57 vertices. A non-neighbour of either maximum cannot share a head with it. [Four-vertex flag probe](few_max.py).

| Number of maxima | Admissible samples | Integer squares | Minimum column score |
| --- | ---: | ---: | ---: |
| One | 953 | 248 | 1080194057198005090635141844 |
| Two | 1666 | 423 | 352265547672010486697893224 |

These scores use only the two zero-return budgets, vertex degrees and the preceding restrictions. Both integer duals are preserved under `C:/Users/briel/ch-local-runs/tri11-frame-continuation/tri18-zero-{0,1}-caps.dual.json`. The remaining obligation is to replay the two counted certificates in Lean or find a certificate in an existing Lean score. Independently capping the rows and the parents at 19 while allowing all neutral vertices indegree 20 leaves zero semidefinite slack in all three tested budget variants.

For a restart, the dedicated durable Colab CLI runtime is `tri18-max20-descent`. The positive audit is `/content/audit.log`. The exact zero tables and their per-case logs and exit markers live under `/content/tri18-max20/few-*-caps.*`. The launch PIDs and exit markers are `/content/{zero,few,fewB,fewC,fewD,tagged}.{pid,rc}`. The latest trials compare a conditional neutral ceiling and the previously formalized rich-tag score.
