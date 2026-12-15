# Elementary `CH(3)` Through Order `n ≤ 47`

Standalone, certificate-free Lean 4 proof of the Caccetta–Häggkvist conjecture at
cutoff `q = 3` (`n ≤ 3r`) for all orders `n ≤ 47`, plus extended rounded-order
ranges depending on `n mod 3`, and the elementary cubic degree bound
`171351 / 500000 = 0.342702`.

## Verified theorems

Public entrypoint: [`PublicCH3Through47.lean`](PublicCH3Through47.lean).

- `literal_CH3_through_47`: every loopless digraph of order `1 ≤ n ≤ 47` with
  minimum outdegree `r ≥ 1` and `n ≤ 3r` has a directed cycle of length at most
  `⌈n / r⌉`. No assumption on indegrees or regularity is used.
- `literal_CH3_of_rounded_orders`: extends `n ≤ 3r` to the residue-dependent
  ranges below (with `r₀ = ⌈n / 3⌉`, covering every `r ≥ r₀`):

| Residue class | Verified order range | Max `r₀ = ⌈n / 3⌉` |
|---|---:|---:|
| `n ≡ 0 (mod 3)` (`n = 3r₀`) | `n ≤ 45` | `15` |
| `n ≡ 2 (mod 3)` (`n = 3r₀ − 1`) | `n ≤ 83` | `28` |
| `n ≡ 1 (mod 3)` (`n = 3r₀ − 2`) | `n ≤ 121` | `41` |

  The first uncovered pair is `(n, r) = (48, 16)`.
- `literal_CH3_of_integer_ratio`: general rational row-expansion test with a
  purely arithmetic local premise.
- `order_342702` / `literal_CH3_342702` / `literal_CH3_of_cubic`: elementary
  weighted-pruning cubic degree bound `2α³ − 7α² + 8α − 2 ≤ 0` (`α ≈ 0.3427012`,
  verified rational cutoff `171351 / 500000 = 0.342702`).

## Proof outline

1. **Two-price conflict pruning** (`PathCuts`, `PathLift`, `PathCorners`,
   `PathCost`, `PathWeighted`, `PathTags`, `PathClose`, `PathRatio`):
   applies ordered-pair conflict pruning from the vendored
   `OAI.SeymourSecondNeighborhood.Pruning` library on a blowup of two tagged
   vertex copies (endpoint price `1`, intermediate price `t ≥ 0`) to obtain
   `2t · pairMass w (arrows D) ≤ (1 + t²) · pairMass w (gaps D) + 2 · budget w b`.
2. **Cubic degree bound** (`PathLocal`, `PathCubic`, `PathDegree`):
   inducting inside each out-neighborhood with matching ratio `t = 1 − α` forces
   `2α³ − 7α² + 8α − 2 ≤ 0` at a smallest weighted outgoing fraction, yielding
   `500000 r + 171351 ≤ 171351 n` for every nonempty `3`-free digraph of minimum
   outdegree `r`.
3. **Integer-ratio amplification inside rows** (`IntegralRows`, `RowOrders`):
   trimming to an `r`-out-regular `3`-free spanning subgraph and applying the
   integral rounding of `500000 d + 171351 ≤ 171351 m` inside subsets `T ⊆ N⁺(i)`
   of size `1 ≤ m ≤ r` yields strictly stronger expansion ratios `t = 9/13`
   (`r ≤ 15`), `t = 19/28` (`r ≤ 28`, closing `n ≤ 47` and `n ≡ 2 (mod 3)`
   through `83`), and bootstrapping `n ≤ 47` gives `t = 27/40` (`r ≤ 41`,
   closing `n ≡ 1 (mod 3)` through `121`).

## Verify

```bash
lake env lean checkpoints/ch3_through_47/PublicCH3Through47.lean
```
