# Stage §5.35 — Verified

Both new Lean 4.35 modules compiled through the required single-lock Windows wrapper with **exit code 0, zero warnings and zero errors**.

| Module | Lines | Public theorems | Compile time | External `.olean` bytes |
|---|---:|---:|---:|---:|
| `ReverseGeodesicWidthAndQuiverCH` | 2,801 | 61 | 49.600122947 s | 7,516,048 |
| `BallPinTowerTwoOrbitAndCapacityCH` | 2,667 | 70 | 53.568824787 s | 6,405,064 |
| **Total** | **5,468** | **131** | **103.169 s** | **13,921,112** |

Module 64 covers reverse-chain rigidity and substitution, structural width, directed 1-WL compression, failure margins and quiver criteria.

Module 65 covers ball-pin duality, exact worst-cost identities, two-orbit CH, operator moments, sharp Kemeny rigidity, harmonic capacity and directed modulus.

The finite/tame application uses the formal nonwildness hypothesis `¬ PowerWild K q D`, supported by an explicit fully faithful exact representation embedding. The general representation-type classification remains outside the formalization.

## Mandatory self-audit

| Check | Result |
|---|---|
| Namespace-aware `#print axioms` | **131/131 passed** |
| Axiom audit duration | 285.627554876 s |
| Forbidden patterns | 0 |
| Public name collisions across 87 DATG files | 0 |
| Public declarations scanned | 3,951 |
| `.olean` files under `LeanCH/` | 0 |
| Remaining temporary `_audit_*.lean` files | 0 |
| Existing Lean modules modified | 0 |

Every audited theorem depends exclusively on the permitted axioms `[propext, Classical.choice, Quot.sound]`.

Both compiled objects reside in `C:/Users/briel/ch-datg-oleans/LeanCH/DATG/`.

The final report is saved at `research/dag_ch/astra_stage535_pure_datg_lean/final_msg.md`.