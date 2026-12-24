**Outcome 2 achieved — [OBSTRUCTION] Sharp all-degree atom-descent barrier.**

For every minimum fragment \(S\), with exterior \(T\) and \(e\) outgoing neighbors of \(u\) outside \(S\), I proved
\[
|B_k^+(u)|\ge |B_k^{D[S],+}(u)|+ke-[(k-1)e-|T|]_+.
\]

The loss is **exactly attainable** on unique minimum atoms of regular QFree\((k)\) graphs, for every \(k\ge2\) and arbitrarily large degrees. Even perfect internal growth at every radius can leave the global ball short by \(\Theta(d)\).

I also constructed overlapping minimum atoms and irregular graphs where every tested normalized boundary minimizer misses all PB and OAI witnesses.

### Deliverables

- [Report with complete proofs and Lean formalization notes](research/dag_ch/astra_c5_atoms_allq_pb_oai/report.md)
- [Deterministic Python verifier](research/dag_ch/astra_c5_atoms_allq_pb_oai/verify_astra_c5_atoms.py)

### Verification

| Check | Result |
|---|---:|
| Regular graphs | 57 |
| Regular root transfers | 28,404 |
| Internally good roots failing to lift | 168 |
| Exact saturated identities | 2,413 |
| Exhaustive deletion sets | 14,235 |
| Irregular radius certificates | 460 |
| Large-degree blowup tests | 1,040 |
| PB counterexamples found | 0 |

**`python3 -B -W error` — EXIT=0, zero warnings.**

**[OPEN]** Goals 10 and 4 and general regular CH remain unresolved. The report identifies the additional same-root surplus and reentry information needed to overcome the exact obstruction.

No Lean files were modified. No Lean, Lake, or Colab jobs were launched.