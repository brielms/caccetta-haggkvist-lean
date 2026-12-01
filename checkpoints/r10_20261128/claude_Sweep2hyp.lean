import checkpoints.r10_20261128.claude_Sweep2

/-!
# HYPOTHETICAL measurement: which unproved profile law would fill the middle floor (claude, 29 Nov)

NOT a registration; none of these patterns has a `SoundX` theorem. They are candidate laws, measured
on top of `allPat` (the six old laws + claude_Reg1) to see which one fills the floors. `E j` is the
prefix excess `Σ_{i ≤ j} (|L i| - r)` (slot `i` is layer `i + 1`).
* `H1` (unit return): `E 1 … E k ∈ {0, 1}`, `E k = 0`, `|L (k+1)| ≤ r - 1`.
* `H2` (return): `E 1 … E k ≥ 0`, `E k = 0`, `|L (k+1)| ≤ r - 1`.
* `H3` (cumulative floor, Law U in r-form): `E 1 … E k ≥ 0`, `|L (k+1)| + E k ≤ r - 1`.
-/

namespace LeanCH.BR.ClaudeSweep2
open ShapeClimbDead

def exc (r : ℕ) (ws : List ℕ) (last j : ℕ) : ℤ :=
  ((List.range j).map (fun i => (slot ws last i : ℤ) - r)).sum

def hypPat (h q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool :=
  (List.range (ws.length + 1)).any fun k =>
    decide (1 ≤ k ∧ k < q) && (List.range (k + 1)).all (fun j => decide (0 ≤ exc r ws last j)) &&
    (if h = 1 then (List.range (k + 1)).all (fun j => decide (exc r ws last j ≤ 1)) &&
        decide (exc r ws last k = 0 ∧ slot ws last k + 1 ≤ r)
     else if h = 2 then decide (exc r ws last k = 0 ∧ slot ws last k + 1 ≤ r)
     else decide ((slot ws last k : ℤ) + exc r ws last k + 1 ≤ r))

def rowHyp (q r : ℕ) : String :=
  let n := floorsWith allPat q r
  let f h := floorsWith (fun q r ws l => allPat q r ws l || hypPat h q r ws l) q r
  let a := f 1
  let b := f 2
  let c := f 3
  s!"q={q} r={r} qr={q*r} full={fullFloors q r} new={ShapeClimbMono.boundOf q r n} H1={ShapeClimbMono.boundOf q r a} {a} H2={ShapeClimbMono.boundOf q r b} {b} H3={ShapeClimbMono.boundOf q r c} {c}"

end LeanCH.BR.ClaudeSweep2
