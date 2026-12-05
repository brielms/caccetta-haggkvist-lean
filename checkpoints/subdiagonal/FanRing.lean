import checkpoints.subdiagonal.BlockExits

/-! A complete fan between each pair of consecutive blocks produces real
return paths. At the critical order, rows on such a ring must send repeated
arcs to vertices outside the entire ring. -/

namespace LeanCH.BR.FanRing
open Finset BRq2 BRq3

private theorem walk_around {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    {B : ZMod (q + 1) → Finset ℕ} (live : ∀ i, (B i).Nonempty) (inside : ∀ i, B i ⊆ V)
    (fan : ∀ i x, x ∈ B i → ∀ y ∈ B (i + 1), D x y = true) :
    ∀ k : ℕ, ∀ i : ZMod (q+1), ∀ x ∈ B i, ∀ y ∈ B (i+(k+1 : ℕ)), Walk D V x y (k+1) := by
  intro k
  induction k with
  | zero =>
    intro i x hx y hy
    have h : y ∈ B (i+1) := by simpa using hy
    exact .step (inside _ h) (fan _ _ hx _ h) (.refl _)
  | succ k ih =>
    intro i x hx y hy
    obtain ⟨z, hz⟩ := live (i+1)
    have hy' : y ∈ B ((i+1)+(k+1 : ℕ)) := by
      convert hy using 2
      push_cast
      ring
    exact .step (inside _ hz) (fan _ _ hx _ hz) (ih _ _ hz _ hy')

private theorem walk_between {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    {B : ZMod (q + 1) → Finset ℕ} (live : ∀ i, (B i).Nonempty) (inside : ∀ i, B i ⊆ V)
    (fan : ∀ i x, x ∈ B i → ∀ y ∈ B (i + 1), D x y = true)
    {i j : ZMod (q + 1)} (different : i ≠ j) {x y} (hx : x ∈ B i) (hy : y ∈ B j) :
    Walk D V x y (j-i).val := by
  have cast : ((j-i).val : ZMod (q+1)) = j-i := ZMod.natCast_zmod_val _
  have shift : i + ((j-i).val : ZMod (q+1)) = j := by rw [cast]; abel
  generalize h : (j-i).val = k at *
  cases k with
  | zero =>
    simp only [Nat.cast_zero, add_zero] at shift
    exact (different shift).elim
  | succ k =>
    exact walk_around live inside fan k i x hx y (shift.symm ▸ hy)

theorem blocks_disjoint {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    {B : ZMod (q + 1) → Finset ℕ} (live : ∀ i, (B i).Nonempty) (inside : ∀ i, B i ⊆ V)
    (fan : ∀ i x, x ∈ B i → ∀ y ∈ B (i + 1), D x y = true) (free : QFree D V q)
    (i j : ZMod (q + 1)) (ne : i ≠ j) : Disjoint (B i) (B j) := by
  apply disjoint_left.mpr
  intro x hx hy
  have path := walk_between live inside fan ne hx hy
  have lt := ZMod.val_lt (j-i)
  have pos : (j-i).val ≠ 0 := by
    intro h
    have e : ((j-i).val : ZMod (q+1)) = j-i := ZMod.natCast_zmod_val _
    rw [h, Nat.cast_zero] at e
    exact ne (sub_eq_zero.mp e.symm).symm
  exact free x _ (by omega) (by omega) path

/-- A short path from block `i` to a different block `j` must advance only
a short cyclic distance, since the complete fans give a return path. -/
theorem forward_offset {D : CH.Digraph} {V : Finset ℕ} {q m : ℕ}
    {B : ZMod (q + 1) → Finset ℕ} (live : ∀ i, (B i).Nonempty) (inside : ∀ i, B i ⊆ V)
    (fan : ∀ i x, x ∈ B i → ∀ y ∈ B (i + 1), D x y = true) (free : QFree D V q)
    {i j : ZMod (q + 1)} {x y} (hx : x ∈ B i) (hy : y ∈ B j)
    (path : Walk D V x y m) (hm : 0 < m) :
    ∃ d : ℕ, d ≤ m ∧ i + (d : ZMod (q+1)) = j := by
  by_cases same : i = j
  · exact ⟨0, Nat.zero_le _, by simpa using same⟩
  have back := walk_between live inside fan (Ne.symm same) hy hx
  have lim : q < m + (i-j).val := by
    by_contra! small
    exact free x _ (by omega) small (path.append back)
  have bound := ZMod.val_lt (i-j)
  let d := q+1-(i-j).val
  have sum : (i-j).val + d = q+1 := by dsimp [d]; omega
  have sumZ := congrArg (fun n : ℕ => (n : ZMod (q+1))) sum
  have cast : ((i-j).val : ZMod (q+1)) = i-j := ZMod.natCast_zmod_val _
  change (((i-j).val + d : ℕ) : ZMod (q+1)) = ((q+1 : ℕ) : ZMod (q+1)) at sumZ
  rw [Nat.cast_add, cast, ZMod.natCast_self] at sumZ
  exact ⟨d, by dsimp [d]; omega, by linear_combination (norm := ring) sumZ⟩

theorem ring_edge {D : CH.Digraph} {V : Finset ℕ} {q : ℕ} {B : ZMod (q + 1) → Finset ℕ}
    (live : ∀ i, (B i).Nonempty) (inside : ∀ i, B i ⊆ V)
    (fan : ∀ i x, x ∈ B i → ∀ y ∈ B (i + 1), D x y = true) (free : QFree D V q)
    {i j : ZMod (q + 1)} {x y} (hx : x ∈ B i) (hy : y ∈ B j) (edge : D x y = true) :
    j = i ∨ j = i+1 := by
  obtain ⟨d, le, eq⟩ := forward_offset live inside fan free hx hy
    (.step (inside _ hy) edge (.refl y)) (by decide)
  interval_cases d <;> simp_all

/-- At the critical order the excess over the ring's size must be paid by
actual arcs to its complement. This applies to a partial ring, allows
arbitrary other arcs, and uses the capstone's lower-degree induction. -/
theorem outside_heads {D : CH.Digraph} {V : Finset ℕ} {q r : ℕ}
    (free : QFree D V q) (hr : 1 ≤ r) (deg : ∀ x ∈ V, r ≤ (outN D V x).card)
    (critical : V.card ≤ q * r) (lower : ∀ d, d < r → BypassRepair.NoHost q d)
    (B : ZMod (q + 1) → Finset ℕ) (live : ∀ i, (B i).Nonempty) (inside : ∀ i, B i ⊆ V)
    (fan : ∀ i x, x ∈ B i → ∀ y ∈ B (i + 1), D x y = true) :
    ∃ row : ZMod (q+1) → ℕ, (∀ i, row i ∈ B i) ∧ q*r+2 ≤
      (univ.biUnion B).card + ∑ i, (outN D (V \ univ.biUnion B) (row i)).card := by
  classical
  have separate := blocks_disjoint live inside fan free
  obtain ⟨row, mem, ext⟩ := BlockExits.critical_external_rows (I := univ) (B := B) free hr deg
    critical lower (by simp [ZMod.card]) (fun i _ => live i) (fun i _ => inside i)
    (fun i _ j _ => separate i j)
  have rows (i) := mem i (mem_univ _)
  refine ⟨row, rows, ?_⟩
  have external (i : ZMod (q+1)) : outN D (V \ B i) (row i) ⊆
      B (i+1) ∪ outN D (V \ univ.biUnion B) (row i) := by
    intro y hy
    obtain ⟨hy', edge⟩ := mem_outN.mp hy
    by_cases covered : y ∈ univ.biUnion B
    · obtain ⟨j, _, yj⟩ := mem_biUnion.mp covered
      rcases ring_edge live inside fan free (rows i) yj edge with eq | eq
      · exact ((mem_sdiff.mp hy').2 (eq ▸ yj)).elim
      · exact mem_union_left _ (eq ▸ yj)
    · exact mem_union_right _ (mem_outN.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hy').1, covered⟩, edge⟩)
  have total := sum_le_sum (s := univ) fun i _ =>
    (card_le_card (external i)).trans (card_union_le _ _)
  rw [sum_add_distrib] at total
  have shift : (∑ i : ZMod (q+1), (B (i+1)).card) = ∑ i, (B i).card :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod (q+1))) (fun i => (B i).card)
  rw [shift, ← card_biUnion (s := univ) (t := B) (fun i _ j _ => separate i j)] at total
  exact ext.trans total

/-- On the entire first subdiagonal a spanning ring of complete fans has
order above the CH threshold, including in the presence of extra arcs. -/
theorem spanning_order {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (free : QFree D V q) (degree : ∀ x ∈ V, q + 1 ≤ (outN D V x).card)
    (B : ZMod (q + 1) → Finset ℕ) (live : ∀ i, (B i).Nonempty) (inside : ∀ i, B i ⊆ V)
    (fan : ∀ i x, x ∈ B i → ∀ y ∈ B (i + 1), D x y = true) (spans : univ.biUnion B = V) :
    q*(q+1) < V.card := by
  by_contra! critical
  obtain ⟨row, _, forced⟩ := outside_heads free (by omega) degree critical
    (fun d hd E W ne cap hf deg => (LeanCH.Results.above_diagonal_all (by omega : d ≤ q) E W ne deg hf).not_ge cap)
    B live inside fan
  have empty (x : ℕ) : outN D ∅ x = ∅ := eq_empty_iff_forall_notMem.mpr fun _ h => notMem_empty _ (mem_outN.mp h).1
  rw [spans] at forced
  have diff : V \ V = ∅ := sdiff_self
  simp only [diff, empty, card_empty, sum_const_zero, add_zero] at forced
  omega

/-- info: 'LeanCH.BR.FanRing.outside_heads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outside_heads
/-- info: 'LeanCH.BR.FanRing.spanning_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spanning_order

end LeanCH.BR.FanRing
