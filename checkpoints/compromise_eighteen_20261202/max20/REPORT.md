# Order 54, outdegree 18, maximum indegree 20

All return counts 1 through 15 have integer certificates in the archived `tri18-snapshot-tri13-maxroot.tgz` under `C:/Users/briel/ch-local-runs/tri11-frame-continuation`. The fresh [integer audit](audit.py) reproduced the exact minima on every admissible sample. The [manifest](positive-tables.jsonl) lists the filenames, SHA256 digests, palettes' combined sample counts, square counts and minima. Counts 1–3 use the witnessed row budget. Counts 4–15 use the ordinary budget. The coordinator handles their Lean replay.

At zero returns, the overlap of adjacent zero-return maxima would have to satisfy both (9<t) and (t+9<18). Thus two such vertices are nonadjacent. Their disjoint closed out-neighbourhoods each contain 19 vertices, so there are at most two in the graph of order 54. [Generic width and packing proof](ZeroMaxima.lean).

Under the positive-return exclusions, every maximum has zero returns. Fix one of them. The second maximum, if present, is a neutral. Every third neutral at the first maximum is adjacent to the second, since an independent triple containing two zero-return vertices would need 57 vertices. A non-neighbour of either maximum cannot share a head with it. [Four-vertex flag probe](few_max.py).

| Number of maxima | Admissible samples | Integer squares | Minimum column score |
| --- | ---: | ---: | ---: |
| One | 953 | 248 | 1080194057198005090635141844 |
| Two | 1666 | 423 | 352265547672010486697893224 |

These scores use only the two zero-return budgets, vertex degrees and the preceding restrictions. Both integer duals are preserved under `C:/Users/briel/ch-local-runs/tri11-frame-continuation/tri18-zero-{0,1}-caps.dual.json`. Independently capping the rows and the parents at 19 while allowing all neutral vertices indegree 20 leaves zero semidefinite slack in all three tested budget variants.

A single tagged score then covered both cases at once. The only additional restrictions on a sorted four-vertex palette are that tags 1 and 5 cannot occur and tag 3 occurs at most once. The exact minimum is 399357540884993410936778992 on 1,666 samples, using 423 integer square factors across 20 Gram blocks. The Lean kernel checked every coefficient, every Gram block, and the checked palette family with zero diagnostics. [Replay receipt](receipt.log), [table](packed/checks.lean) and [Gram proof](packed/factors.lean). The full checked source and object archive is `C:/Users/briel/ch-colab-cache/tri18-zero-packed-checked.tgz`. The numerical dual is `C:/Users/briel/ch-local-runs/tri11-frame-continuation/tri18-zero-packed.dual.json`. A second certificate using the unrestricted strong tagged model has 4,384 samples and 1,068 factors, with minimum 142056554585488602431498910.

Lean verified the generic width proof, the [tagged-score sum](Window.lean), the [graph-to-palette proof](PackedReplay.lean), and the theorem [ceiling19_of_zero_returns](PackedCase.lean), with zero diagnostics and the three standard axioms. Thus the entire zero-return obstruction at maximum 20 has a checked graph proof whenever every maximum has zero returns. The witnessed positive-count tables 1–3 also passed Lean. [Exclude20](Exclude20.lean) derives the unconditional ceiling 19 from the fifteen positive-count exclusions. Its combined verification awaits the remaining positive-return replays.

For a restart, the dedicated durable Colab CLI runtime is `tri18-max20-descent`. The positive audit is `/content/audit.log`. The early zero tables and their exit markers live under `/content/tri18-max20/few-*-caps.*`. The packed replay completed with `/content/replay.rc=0`. The [ten affine table replays](positive_affine.sh) run under `/content/affines.{pid,log,rc}` with per-file evidence in `/content/positive-affine`. An independent [shared-weight probe](positive_interval.py) tests all counts 1–15 by evaluating each legal sample only at the two endpoints of its feasible count interval. Its PID, log and exit marker are `/content/interval1_15.{pid,log,rc}`.

The shared positive-count probe evaluated 8,308 endpoint columns. The solver hit its 240-second limit, and the integer column minima for all three proposed roundings were negative. The checked positive-count proof uses the fifteen individual tables.
