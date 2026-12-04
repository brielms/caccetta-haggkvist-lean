import checkpoints.flag_sos_20261202.TriFreeCanon6_0
import checkpoints.flag_sos_20261202.TriFreeCanon6_1
import checkpoints.flag_sos_20261202.TriFreeCanon6_2
import checkpoints.flag_sos_20261202.TriFreeCanon6_3

/-!
# Pure-Kernel Inductive Canonical Completeness for `N = 6` (`|M_6| = 6,583`)

Combines the four pure-kernel layer-`5 → 6` parts (`317 × 243 = 77,031` extension
checks, zero `native_decide`) to prove that every triangle-free oriented graph on
`Fin 6` is isomorphic to one of the `6,583` canonical bitmasks in `canon6Tree`.
-/

namespace LeanCH.FlagSOS

private def wit5All (idx ext : Nat) : Nat :=
  if idx < 80 then (wit5Part0Tree.get idx).get ext
  else if idx < 160 then (wit5Part1Tree.get (idx - 80)).get ext
  else if idx < 240 then (wit5Part2Tree.get (idx - 160)).get ext
  else (wit5Part3Tree.get (idx - 240)).get ext

/-- Every triangle-free oriented graph on `Fin 6` is isomorphic to one of the `6,583`
canonical bitmasks stored in `canon6Tree`. -/
theorem triFree6_isomorphic_to_canon : ∀ H : FinDigraph 6, H.TriFree →
    ∃ idx < 6583, ∃ π : Equiv.Perm (Fin 6), H.permute π = ofMask 6 (canon6Tree.get idx) := by
  refine layer5to6_of_checkExt5Fast canon6Tree wit5All (fun idx hidx ext hext => ?_)
  unfold wit5All
  by_cases h0 : idx < 80
  · simp only [h0, ↓reduceIte]
    simpa using check5_part0 idx (by omega) h0 ext hext
  · by_cases h1 : idx < 160
    · simp only [h0, h1, ↓reduceIte]
      exact check5_part1 idx (by omega) h1 ext hext
    · by_cases h2 : idx < 240
      · simp only [h0, h1, h2, ↓reduceIte]
        exact check5_part2 idx (by omega) h2 ext hext
      · simp only [h0, h1, h2, ↓reduceIte]
        exact check5_part3 idx (by omega) hidx ext hext

end LeanCH.FlagSOS
