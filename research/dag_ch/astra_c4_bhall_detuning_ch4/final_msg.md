## Closure verdict

**[PROVED]** Four substantive advances, with complete paper proofs in the report.

| Target | Result |
|---|---|
| Regular `CH(4)` | Degrees **7 and 8** closed, giving \(n\ge29\) and \(n\ge33\) respectively |
| `3A-C1b` | **All ranks, all characteristics**, both scaled and independent commutants |
| `3A-C1c` | Every rank-two support, including nonrectangular supports |
| `C3-NA` | All finite groups, extended to vertex-transitive oriented graphs via [Hamidoune’s theorem](https://arxiv.org/abs/0902.1680) |

**[OBSTRUCTION]** `C3-SS` fails already at \(L=2\). Every clause of `S1-C2` fails, with explicit 17- and 31-vertex counterexamples.

**[OPEN]** General Eulerian `BHall`, weighted-Eulerian `CH(4)`, universal `M-EQC2`, and unrestricted detuning with transitive triangles.

## Verification

`python3 -B -W error` **PASS — EXIT=0, zero warnings.**

- 468 adversarial half-Hall graphs, 101,048 demand units, zero violations.
- 151,876 non-Abelian product inequalities passed.
- 9,735 TT-free graphs passed.
- 2,080 full-rank certificates across two primes. One singular first specialization required a successful retest.
- 15 symbolic support-shrinkage counterexamples verified.

## Deliverables

- [Complete proof report](research/dag_ch/astra_c4_bhall_detuning_ch4/report.md)
- [Standalone exact verifier](research/dag_ch/astra_c4_bhall_detuning_ch4/verify_astra_c4_slot1.py)

The proofs include Lean formalization guidance. No Lean, Lake, or Colab commands were run. All edits stayed inside the requested directory.