# Stage §5.33 — Lean verification blocked

I added both requested source files and left existing Lean modules unchanged. **Neither module is Lean-verified.**

| Module | Lines | Public theorems | Compile time | External `.olean` bytes |
|---|---:|---:|---|---|
| [60 · TripleCoverRigidityAndCalibratedDiag](LeanCH/DATG/TripleCoverRigidityAndCalibratedDiag.lean) | 1,258 | 27 | Lean did not start | No file |
| [61 · FundamentalCatCyclicLayerAndPathMass](LeanCH/DATG/FundamentalCatCyclicLayerAndPathMass.lean) | 1,504 | 18 | Lean did not start | No file |

Both builds and the namespace-aware `#print axioms` audit exited **1** with `WSL ERROR: UtilBindVsockAnyPort:307: socket failed 1`. I tried both the requested `--build-olean` form and the installed wrapper’s `FILE MODULE` form. Lean produced no diagnostics or axiom results, so **0 of 45** theorems have confirmed axiom dependencies.

### Static audit

- **0** forbidden patterns in both modules.
- **0** collisions among 3,610 explicit public names across 83 DATG files.
- **0** `.olean` files under `LeanCH/`.
- **0** remaining temporary audit files.

### Mathematical findings

**The unrestricted fractional triple-cover claim is false.** At \(q=3\), replace each vertex of a directed four-cycle by a directed four-cycle and join consecutive blocks completely. With the root in block zero, per-vertex prices \((0,3/4,9/16,3/4)\) give every center at least 3 and total cost \(33/4<9\). I checked all 11 centers, girth 4 and outdegree 5 using exact arithmetic. Module 60 includes this counterexample, the integral bound and a fractional bound under a packing hypothesis.

The rigidity argument uses minimum order among all weighted failures, as in Pillar 22. A literal failure yields such a weighted failure. Rigidity for the original literal graph or under induced minimality alone remains unproved.

Module 61 assumes both \(\pi\) and \(w\) are probability laws, as required by Pillar 25 (22).

[Saved stage report](research/dag_ch/astra_stage533_pure_datg_lean/final_msg.md)