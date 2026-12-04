import checkpoints.flag_sos_20261202.TriFreeCanon5

/-!
# Fast Pure-Kernel Inductive Canonicalization Step `k = 5 → 6`

Optimizes `CanonBase.layer_step` for the `317 × 243 = 77,031` one-vertex extensions
from `Fin 5` to `Fin 6` (yielding all `6,583` canonical 6-vertex triangle-free oriented
graphs) with zero `native_decide`:
  1. Packed single-`Nat` witness `w = w1 + 8192 * w2` (`w2 = 0` gives an explicit triangle
     `(i, j)` checked in 3 edge lookups; `w2 > 0` gives `(tidx, packed_perm)`).
  2. O(1) bitmask permutation verifier `isPerm6Fast` proved sound via surjectivity on `Fin 6`.
  3. Unrolled `all6` edge check with pre-extracted base-3 digits of `ext`.
-/

namespace LeanCH.FlagSOS

/-- Fast unrolled `∀ i < 6, f i = true`. -/
@[inline] def all6 (f : Nat → Bool) : Bool :=
  f 0 && f 1 && f 2 && f 3 && f 4 && f 5

lemma forall_lt6_of_all6 {f : Nat → Bool} (h : all6 f = true) : ∀ i < 6, f i = true := by
  intro i hi
  unfold all6 at h
  simp only [Bool.and_eq_true] at h
  interval_cases i
  · exact h.1.1.1.1.1
  · exact h.1.1.1.1.2
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

/-- Fast O(1) check that packed 3-bit-per-digit `p` encodes a permutation of `Fin 6`. -/
def isPerm6Fast (p : Nat) : Bool :=
  let p0 := p &&& 7
  let p1 := (p >>> 3) &&& 7
  let p2 := (p >>> 6) &&& 7
  let p3 := (p >>> 9) &&& 7
  let p4 := (p >>> 12) &&& 7
  let p5 := (p >>> 15) &&& 7
  decide (p0 < 6) && decide (p1 < 6) && decide (p2 < 6) &&
  decide (p3 < 6) && decide (p4 < 6) && decide (p5 < 6) &&
  (((1 <<< p0) ||| (1 <<< p1) ||| (1 <<< p2) ||| (1 <<< p3) ||| (1 <<< p4) ||| (1 <<< p5)) == 63)

private lemma testBit_one_shift (a k : Nat) (ha : a < 6) (hk : k < 6) :
    (1 <<< a).testBit k = decide (a = k) := by
  interval_cases a <;> interval_cases k <;> decide

private lemma testBit_63 (k : Nat) (hk : k < 6) : (63 : Nat).testBit k = true := by
  interval_cases k <;> decide

private def permAt6Fast (p i : Nat) : Nat :=
  match i with
  | 0 => p &&& 7
  | 1 => (p >>> 3) &&& 7
  | 2 => (p >>> 6) &&& 7
  | 3 => (p >>> 9) &&& 7
  | 4 => (p >>> 12) &&& 7
  | _ => (p >>> 15) &&& 7

private lemma permAt_eq_shift (p i : Nat) (hi : i < 6) :
    permAt p i = permAt6Fast p i := by
  unfold permAt permAt6Fast
  interval_cases i <;> rfl

/-- Extract an `Equiv.Perm (Fin 6)` from `isPerm6Fast p = true`. -/
noncomputable def perm6OfFast (p : Nat) (h : isPerm6Fast p = true) : Equiv.Perm (Fin 6) := by
  unfold isPerm6Fast at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, hmask⟩
  have hlt : ∀ i : Fin 6, permAt p i.val < 6 := by
    intro i
    rw [permAt_eq_shift p i.val i.isLt]
    unfold permAt6Fast
    rcases i with ⟨iv, hiv⟩
    interval_cases iv
    · exact of_decide_eq_true h0
    · exact of_decide_eq_true h1
    · exact of_decide_eq_true h2
    · exact of_decide_eq_true h3
    · exact of_decide_eq_true h4
    · exact of_decide_eq_true h5
  let f : Fin 6 → Fin 6 := fun i => ⟨permAt p i.val, hlt i⟩
  have hsurj : Function.Surjective f := by
    intro k
    have hbit : (((1 <<< (p &&& 7)) ||| (1 <<< ((p >>> 3) &&& 7)) ||| (1 <<< ((p >>> 6) &&& 7)) |||
        (1 <<< ((p >>> 9) &&& 7)) ||| (1 <<< ((p >>> 12) &&& 7)) ||| (1 <<< ((p >>> 15) &&& 7))).testBit k.val) = true := by
      rw [hmask]; exact testBit_63 k.val k.isLt
    simp only [Nat.testBit_or, Bool.or_eq_true] at hbit
    rw [testBit_one_shift _ _ (of_decide_eq_true h0) k.isLt,
        testBit_one_shift _ _ (of_decide_eq_true h1) k.isLt,
        testBit_one_shift _ _ (of_decide_eq_true h2) k.isLt,
        testBit_one_shift _ _ (of_decide_eq_true h3) k.isLt,
        testBit_one_shift _ _ (of_decide_eq_true h4) k.isLt,
        testBit_one_shift _ _ (of_decide_eq_true h5) k.isLt] at hbit
    rcases hbit with ((((h' | h') | h') | h') | h') | h'
    · exact ⟨⟨0, by omega⟩, Fin.ext (of_decide_eq_true h')⟩
    · exact ⟨⟨1, by omega⟩, Fin.ext (of_decide_eq_true h')⟩
    · exact ⟨⟨2, by omega⟩, Fin.ext (of_decide_eq_true h')⟩
    · exact ⟨⟨3, by omega⟩, Fin.ext (of_decide_eq_true h')⟩
    · exact ⟨⟨4, by omega⟩, Fin.ext (of_decide_eq_true h')⟩
    · exact ⟨⟨5, by omega⟩, Fin.ext (of_decide_eq_true h')⟩
  exact Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hsurj)

lemma perm6OfFast_val (p : Nat) (h : isPerm6Fast p = true) (i : Fin 6) :
    (perm6OfFast p h i).val = permAt p i.val := rfl

/-- Pre-extracted edge reader for `ofExt 5 m ext` avoiding repeated `3 ^ i` divisions. -/
@[inline] def extEdge5Fast (m e0 e1 e2 e3 e4 i j : Nat) : Bool :=
  if i < 5 then
    if j < 5 then maskEdge 5 m i j
    else if j == 5 then
      (match i with | 0 => e0 | 1 => e1 | 2 => e2 | 3 => e3 | _ => e4) == 1
    else false
  else if i == 5 then
    if j < 5 then
      (match j with | 0 => e0 | 1 => e1 | 2 => e2 | 3 => e3 | _ => e4) == 2
    else false
  else false

lemma extEdge5Fast_eq (m ext i j : Nat) :
    extEdge5Fast m (ext % 3) ((ext / 3) % 3) ((ext / 9) % 3) ((ext / 27) % 3) ((ext / 81) % 3) i j =
    extEdge 5 m ext i j := by
  unfold extEdge5Fast extEdge
  by_cases hi : i < 5
  · by_cases hj : j < 5
    · simp [hi, hj]
    · by_cases hj5 : j == 5
      · simp only [hi, ↓reduceIte, hj, hj5]
        interval_cases i <;> simp
      · simp [hi, hj, hj5]
  · by_cases hi5 : i == 5
    · by_cases hj : j < 5
      · simp only [hi, ↓reduceIte, hi5, hj]
        interval_cases j <;> simp
      · simp [hi, hi5, hj]
    · simp [hi, hi5]

/-- Fast check for one packed witness `w = w1 + 8192 * w2` at `k = 5 → 6`. -/
def checkExt5Fast (m : Nat) (tgtTree : BinTree Nat) (ext w : Nat) : Bool :=
  let e0 := ext % 3
  let e1 := (ext / 3) % 3
  let e2 := (ext / 9) % 3
  let e3 := (ext / 27) % 3
  let e4 := (ext / 81) % 3
  let w1 := w &&& 8191
  let w2 := w >>> 13
  if w2 == 0 then
    let i := w1 >>> 3
    let j := w1 &&& 7
    decide (i < 5) && decide (j < 5) &&
    extEdge5Fast m e0 e1 e2 e3 e4 5 i &&
    maskEdge 5 m i j &&
    extEdge5Fast m e0 e1 e2 e3 e4 j 5
  else
    decide (w1 < 6583) &&
    isPerm6Fast w2 &&
    let target := tgtTree.get w1
    let p0 := w2 &&& 7
    let p1 := (w2 >>> 3) &&& 7
    let p2 := (w2 >>> 6) &&& 7
    let p3 := (w2 >>> 9) &&& 7
    let p4 := (w2 >>> 12) &&& 7
    let p5 := (w2 >>> 15) &&& 7
    let pa (i : Nat) : Nat := match i with | 0 => p0 | 1 => p1 | 2 => p2 | 3 => p3 | 4 => p4 | _ => p5
    all6 (fun i => all6 (fun j =>
      extEdge5Fast m e0 e1 e2 e3 e4 (pa i) (pa j) == maskEdge 6 target i j))

/-- Soundness of `checkExt5Fast`: lifts `triFree5_isomorphic_to_canon` to `FinDigraph 6`. -/
theorem layer5to6_of_checkExt5Fast (tgtTree : BinTree Nat) (wit : Nat → Nat → Nat)
    (hcheck : ∀ idx < 317, ∀ ext < 243,
      checkExt5Fast (canon5Tree.get idx) tgtTree ext (wit idx ext) = true) :
    ∀ H : FinDigraph 6, H.TriFree →
      ∃ tidx < 6583, ∃ π : Equiv.Perm (Fin 6),
        H.permute π = ofMask 6 (tgtTree.get tidx) := by
  intro H hH
  obtain ⟨idx, hidx, π0, hπ0⟩ := triFree5_isomorphic_to_canon (restrictDigraph H) (restrictDigraph_triFree hH)
  let π1 : Equiv.Perm (Fin 6) := extendPerm π0
  let H1 : FinDigraph 6 := H.permute π1
  have hH1 : H1.TriFree := hH.permute π1
  have hres1 : restrictDigraph H1 = ofMask 5 (canon5Tree.get idx) := by
    rw [restrict_permute_extendPerm, hπ0]
  have hEq : H1 = ofExt 5 (canon5Tree.get idx) (extCodeOf H1) :=
    eq_ofExt_of_restrict H1 hH1 (canon5Tree.get idx) hres1
  have hext_lt : extCodeOf H1 < 243 := extCodeOf_lt H1
  have hc := hcheck idx hidx (extCodeOf H1) hext_lt
  unfold checkExt5Fast at hc
  dsimp only at hc
  cases hw2 : (wit idx (extCodeOf H1) >>> 13) with
  | zero =>
    simp only [hw2, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at hc
    rcases hc with ⟨⟨⟨⟨hi, hj⟩, h5i⟩, hij⟩, hj5⟩
    have hi' : (wit idx (extCodeOf H1) &&& 8191) >>> 3 < 5 := of_decide_eq_true hi
    have hj' : (wit idx (extCodeOf H1) &&& 8191) &&& 7 < 5 := of_decide_eq_true hj
    rw [extEdge5Fast_eq] at h5i hj5
    rw [hEq] at hH1
    let vi : Fin 6 := ⟨(wit idx (extCodeOf H1) &&& 8191) >>> 3, by omega⟩
    let vj : Fin 6 := ⟨(wit idx (extCodeOf H1) &&& 8191) &&& 7, by omega⟩
    have ha1 : (ofExt 5 (canon5Tree.get idx) (extCodeOf H1)).adj ⟨5, by omega⟩ vi = true := h5i
    have ha2 : (ofExt 5 (canon5Tree.get idx) (extCodeOf H1)).adj vi vj = true := by
      simp [ofExt, extEdge, vi, vj, hi', hj', hij]
    have ha3 : (ofExt 5 (canon5Tree.get idx) (extCodeOf H1)).adj vj ⟨5, by omega⟩ = true := hj5
    have hcontra := hH1.2.2 ⟨5, by omega⟩ vi vj ha1 ha2
    rw [ha3] at hcontra
    exact Bool.noConfusion hcontra
  | succ n =>
    simp only [hw2, Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, Bool.and_eq_true] at hc
    rcases hc with ⟨⟨htidx, hperm⟩, hedges⟩
    let π2 : Equiv.Perm (Fin 6) := perm6OfFast (n + 1) hperm
    refine ⟨wit idx (extCodeOf H1) &&& 8191, of_decide_eq_true htidx, π1 * π2, ?_⟩
    have hπ2 : (ofExt 5 (canon5Tree.get idx) (extCodeOf H1)).permute π2 =
        ofMask 6 (tgtTree.get (wit idx (extCodeOf H1) &&& 8191)) := by
      ext i j
      have h1 := forall_lt6_of_all6 (forall_lt6_of_all6 hedges i.val i.isLt) j.val j.isLt
      simp only [beq_iff_eq] at h1
      rw [extEdge5Fast_eq] at h1
      have hpi : (π2 i).val = permAt (n + 1) i.val := perm6OfFast_val (n + 1) hperm i
      have hpj : (π2 j).val = permAt (n + 1) j.val := perm6OfFast_val (n + 1) hperm j
      change extEdge 5 (canon5Tree.get idx) (extCodeOf H1) (π2 i).val (π2 j).val =
             maskEdge 6 (tgtTree.get (wit idx (extCodeOf H1) &&& 8191)) i.val j.val
      rw [hpi, hpj, permAt_eq_shift (n + 1) i.val i.isLt, permAt_eq_shift (n + 1) j.val j.isLt]
      exact h1
    calc H.permute (π1 * π2) = H1.permute π2 := (FinDigraph.permute_permute H π1 π2).symm
      _ = (ofExt 5 (canon5Tree.get idx) (extCodeOf H1)).permute π2 := congrArg (fun D => D.permute π2) hEq
      _ = ofMask 6 (tgtTree.get (wit idx (extCodeOf H1) &&& 8191)) := hπ2

end LeanCH.FlagSOS
