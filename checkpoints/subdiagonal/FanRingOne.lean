import checkpoints.subdiagonal.FanRing

/-! A single vertex outside a ring of complete fans can be assigned to a
block. Three distinct blocks reach the vertex, so every one of its heads
lies in the same block. Only one other block can then have an exceptional
arc in a selection of one row per block. -/

namespace LeanCH.BR.FanRing
open Finset BRq2 BRq3

private def triple {q : ℕ} (j : ZMod (q + 1)) : Finset (ZMod (q+1)) := {j, j-1, j-2}

private theorem triple_card_le {q : ℕ} (j : ZMod (q + 1)) : (triple j).card ≤ 3 :=
  (card_insert_le ..).trans (by have := card_insert_le (j-1) ({j-2} : Finset _); simp at this; omega)

private theorem triple_injective {q : ℕ} (hq : 3 ≤ q) : Function.Injective (@triple q) := by
  have nonzero (n : ℕ) (hn : 0 < n) (small : n ≤ 3) : (n : ZMod (q+1)) ≠ 0 := by
    intro zero
    have h := ZMod.val_natCast_of_lt (n := q+1) (a := n) (by omega)
    rw [zero, ZMod.val_zero] at h
    omega
  have n1 : (1 : ZMod (q+1)) ≠ 0 := by exact_mod_cast nonzero 1 (by decide) (by decide)
  have n2 : (2 : ZMod (q+1)) ≠ 0 := by exact_mod_cast nonzero 2 (by decide) (by decide)
  have n3 : (3 : ZMod (q+1)) ≠ 0 := by exact_mod_cast nonzero 3 (by decide) (by decide)
  intro j k eq
  have head : j ∈ triple k := eq ▸ (show j ∈ triple j by simp [triple])
  have last : j+1 ∉ triple j := by
    simp only [triple, mem_insert, mem_singleton]
    rintro (h|h|h)
    · apply n1; linear_combination h
    · apply n2; linear_combination h
    · apply n3; linear_combination h
  rw [eq] at last
  simp only [triple, mem_insert, mem_singleton] at head last
  rcases head with e | e | e
  · exact e
  · exact (last (Or.inl (by rw [e]; ring))).elim
  · exact (last (Or.inr (Or.inl (by rw [e]; ring)))).elim

private theorem via_vertex {D : CH.Digraph} {V : Finset ℕ} {q : ℕ} {B : ZMod (q + 1) → Finset ℕ}
    (live : ∀ i, (B i).Nonempty) (inside : ∀ i, B i ⊆ V)
    (fan : ∀ i x, x ∈ B i → ∀ y ∈ B (i + 1), D x y = true) (free : QFree D V q)
    {i j : ZMod (q + 1)} {x y z} (hx : x ∈ B i) (hy : y ∈ B j) (hz : z ∈ V)
    (xz : D x z = true) (zy : D z y = true) : i ∈ triple j := by
  obtain ⟨d, le, eq⟩ := forward_offset live inside fan free hx hy
    (.step hz xz (.step (inside _ hy) zy (.refl y))) (by decide)
  simp only [triple, mem_insert, mem_singleton]
  interval_cases d
  · exact Or.inl (by simpa using eq)
  · exact Or.inr (Or.inl (by push_cast at eq; linear_combination eq))
  · exact Or.inr (Or.inr (by push_cast at eq; linear_combination eq))

/-- With any number of exterior vertices, some exterior vertex receives arcs
from two different blocks. All its heads back in the ring lie in at most two
blocks. The vertices at the tails of its two incoming arcs are retained. -/
theorem shared_exterior {D : CH.Digraph} {V : Finset ℕ} {q r : ℕ}
    (free : QFree D V q) (hq : 3 ≤ q) (hr : 1 ≤ r) (deg : ∀ x ∈ V, r ≤ (outN D V x).card)
    (critical : V.card ≤ q * r) (lower : ∀ d, d < r → BypassRepair.NoHost q d)
    (B : ZMod (q + 1) → Finset ℕ) (live : ∀ i, (B i).Nonempty) (inside : ∀ i, B i ⊆ V)
    (fan : ∀ i x, x ∈ B i → ∀ y ∈ B (i + 1), D x y = true) :
    ∃ z ∈ V \ univ.biUnion B, ∃ i j : ZMod (q+1), i ≠ j ∧
      ∃ x ∈ B i, ∃ y ∈ B j, D x z = true ∧ D y z = true ∧
        ∃ T : Finset (ZMod (q+1)), T.card ≤ 2 ∧ ∀ k w, w ∈ B k → D z w = true → k ∈ T := by
  classical
  obtain ⟨row, mem, count⟩ := outside_heads free hr deg critical lower B live inside fan
  let U := V \ univ.biUnion B
  let E (i : ZMod (q+1)) := outN D U (row i)
  have pair : ∃ i j, i ≠ j ∧ ∃ z, z ∈ E i ∧ z ∈ E j := by
    by_contra! none
    have separate (i j) (ne : i ≠ j) : Disjoint (E i) (E j) :=
      disjoint_left.mpr fun z hi hj => none i j ne z hi hj
    have bound : (∑ i, (E i).card) ≤ U.card := by
      rw [← card_biUnion (s := univ) (t := E) (fun i _ j _ => separate i j)]
      exact card_le_card fun w hw => by
        obtain ⟨i, _, hi⟩ := mem_biUnion.mp hw
        exact (mem_outN.mp hi).1
    have split := card_sdiff_add_card_eq_card (s := univ.biUnion B) (t := V)
      (show univ.biUnion B ⊆ V from fun w hw => by
        obtain ⟨i, _, hi⟩ := mem_biUnion.mp hw
        exact inside i hi)
    change U.card + (univ.biUnion B).card = V.card at split
    change q*r+2 ≤ (univ.biUnion B).card + ∑ i, (E i).card at count
    omega
  obtain ⟨i, j, ne, z, zi, zj⟩ := pair
  obtain ⟨hU, iz⟩ := mem_outN.mp zi
  have jz := (mem_outN.mp zj).2
  let T := triple (i+2) ∩ triple (j+2)
  have card : T.card ≤ 2 := by
    by_contra! big
    have left : T = triple (i+2) := eq_of_subset_of_card_le inter_subset_left ((triple_card_le _).trans big)
    have right : T = triple (j+2) := eq_of_subset_of_card_le inter_subset_right ((triple_card_le _).trans big)
    exact ne (add_right_cancel (triple_injective hq (left.symm.trans right)))
  refine ⟨z, hU, i, j, ne, row i, mem i, row j, mem j, iz, jz, T, card, ?_⟩
  intro k w wk zw
  have allowed (p) (pz : D (row p) z = true) : k ∈ triple (p+2) := by
    obtain ⟨d, le, eq⟩ := forward_offset live inside fan free (mem p) wk
      (.step (mem_sdiff.mp hU).1 pz (.step (inside _ wk) zw (.refl w))) (by decide)
    simp only [triple, mem_insert, mem_singleton]
    interval_cases d
    · right; right; push_cast at eq; linear_combination -eq
    · right; left; push_cast at eq; linear_combination -eq
    · left; push_cast at eq; linear_combination -eq
  exact mem_inter.mpr ⟨allowed i iz, allowed j jz⟩

/-- A ring of `q+1` complete fans missing exactly one vertex cannot occur at
critical order on a minimal child, for any `q ≥ 3` and any positive degree. -/
theorem one_outside_order {D : CH.Digraph} {V : Finset ℕ} {q r z : ℕ}
    (free : QFree D V q) (hq : 3 ≤ q) (hr : 1 ≤ r) (deg : ∀ x ∈ V, r ≤ (outN D V x).card)
    (lower : ∀ d, d < r → BypassRepair.NoHost q d)
    (B : ZMod (q + 1) → Finset ℕ) (live : ∀ i, (B i).Nonempty) (inside : ∀ i, B i ⊆ V)
    (fan : ∀ i x, x ∈ B i → ∀ y ∈ B (i + 1), D x y = true) (single : V \ univ.biUnion B = {z}) :
    q*r < V.card := by
  classical
  by_contra! critical
  have zinfo : z ∈ V ∧ z ∉ univ.biUnion B := mem_sdiff.mp (single ▸ mem_singleton_self _)
  have zb (i) : z ∉ B i := fun hz => zinfo.2 (mem_biUnion.mpr ⟨i, mem_univ _, hz⟩)
  have ring_size : (univ.biUnion B).card + 1 = V.card := by
    have h := card_sdiff_add_card_eq_card (s := univ.biUnion B) (t := V)
      (show univ.biUnion B ⊆ V from fun x hx => by
        obtain ⟨i, _, h⟩ := mem_biUnion.mp hx
        exact inside i h)
    rw [single, card_singleton] at h
    omega
  obtain ⟨row, rows, forced⟩ := outside_heads free hr deg critical lower B live inside fan
  let H := univ.filter fun i => D (row i) z = true
  have many : 3 ≤ H.card := by
    have counts (i) : (outN D {z} (row i)).card = if D (row i) z = true then 1 else 0 := by
      by_cases e : D (row i) z = true <;> simp [outN, filter_singleton, e]
    simp only [single, counts, sum_boole] at forced
    change q*r+2 ≤ (univ.biUnion B).card + H.card at forced
    omega
  have covered (y) (hy : y ∈ V) (diff : y ≠ z) : ∃ i, y ∈ B i := by
    by_contra! miss
    have h : y ∈ V \ univ.biUnion B := mem_sdiff.mpr ⟨hy, fun h => by
      obtain ⟨i, _, ib⟩ := mem_biUnion.mp h
      exact miss i ib⟩
    exact diff (mem_singleton.mp (single ▸ h))
  have target (y) (hy : y ∈ outN D V z) : ∃ i, y ∈ B i :=
    covered y (mem_outN.mp hy).1 (fun e => loopfree free (by omega) zinfo.1 (e ▸ (mem_outN.mp hy).2))
  have triple_at {y j} (yj : y ∈ B j) (zy : D z y = true) : H = triple j := by
    apply eq_of_subset_of_card_le _ ((triple_card_le _).trans many)
    intro i hi
    exact via_vertex live inside fan free (rows i) yj zinfo.1 (mem_filter.mp hi).2 zy
  obtain ⟨y, hy⟩ := card_pos.mp (lt_of_lt_of_le (by omega : 0 < r) (deg z zinfo.1))
  obtain ⟨j, yj⟩ := target y hy
  have unique_head_block {w} (hw : w ∈ outN D V z) : w ∈ B j := by
    obtain ⟨k, wk⟩ := target w hw
    have eq := triple_injective hq ((triple_at wk (mem_outN.mp hw).2).symm.trans
      (triple_at yj (mem_outN.mp hy).2))
    exact eq ▸ wk
  let C (i : ZMod (q+1)) := if i = j then insert z (B i) else B i
  have cmem {w i} : w ∈ C i ↔ w ∈ B i ∨ (i = j ∧ w = z) := by
    by_cases e : i = j <;> simp [C, e, or_comm]
  have sub (i) : C i ⊆ V := fun w hw => (cmem.mp hw).elim (fun h => inside i h) (fun e => e.2 ▸ zinfo.1)
  have disj (i k : ZMod (q+1)) (ne : i ≠ k) : Disjoint (C i) (C k) := by
    apply disjoint_left.mpr
    intro w hi hk
    rcases cmem.mp hi with ib | ⟨ij, rfl⟩ <;> rcases cmem.mp hk with kb | ⟨kj, wz⟩
    · exact disjoint_left.mp (blocks_disjoint live inside fan free i k ne) ib kb
    · exact zb i (wz ▸ ib)
    · exact zb k kb
    · exact ne (ij.trans kj.symm)
  obtain ⟨pick, chosen, price⟩ := BlockExits.critical_external_rows (I := univ) (B := C) free hr deg
    critical lower (by simp [ZMod.card]) (fun i _ => (live i).mono fun _ h => cmem.mpr (Or.inl h))
    (fun i _ => sub i) (fun i _ k _ => disj i k)
  have spill := BlockExits.spill_of_external (A := fun i => C (i+1)) price (fun i _ => sub _)
    (fun i _ k _ ne => disj _ _ (fun e => ne (add_right_cancel e)))
  let E (i : ZMod (q+1)) := (outN D (V \ C i) (pick i)) \ C (i+1)
  have only (i w) (hw : w ∈ E i) : i = j-2 ∧ w = z := by
    obtain ⟨arc, notNext⟩ := mem_sdiff.mp hw
    obtain ⟨wV, ed⟩ := mem_outN.mp arc
    obtain ⟨wv, notOwn⟩ := mem_sdiff.mp wV
    have pc := chosen i (mem_univ _)
    rcases cmem.mp pc with old | ⟨rfl, pz⟩
    · by_cases wz : w = z
      · subst w
        have pred := via_vertex live inside fan free old yj zinfo.1 ed (mem_outN.mp hy).2
        simp only [triple, mem_insert, mem_singleton] at pred
        rcases pred with eq | eq | eq
        · exact (notOwn (cmem.mpr (Or.inr ⟨eq, rfl⟩))).elim
        · exact (notNext (cmem.mpr (Or.inr ⟨by rw [eq]; ring, rfl⟩))).elim
        · exact ⟨eq, rfl⟩
      · obtain ⟨k, wk⟩ := covered w wv wz
        rcases ring_edge live inside fan free old wk ed with e | e
        · exact (notOwn (cmem.mpr (Or.inl (e ▸ wk)))).elim
        · exact (notNext (cmem.mpr (Or.inl (e ▸ wk)))).elim
    · rw [pz] at ed
      exact (notOwn (cmem.mpr (Or.inl (unique_head_block (mem_outN.mpr ⟨wv, ed⟩))))).elim
  have bound (i) : (E i).card ≤ if i = j-2 then 1 else 0 := by
    split
    · exact (card_le_card (show E i ⊆ {z} from fun w hw => mem_singleton.mpr (only i w hw).2)).trans_eq
        (card_singleton _)
    · rename_i ne
      have h : E i = ∅ := eq_empty_iff_forall_notMem.mpr fun w hw => ne (only i w hw).1
      simp [h]
  have cap : (∑ i, (E i).card) ≤ 1 := by simpa using sum_le_sum (s := univ) (fun i _ => bound i)
  change q*r+2 ≤ V.card + ∑ i, (E i).card at spill
  omega

/-- The one-vertex exclusion holds unconditionally on the entire first subdiagonal. -/
theorem first_subdiagonal_one_outside {D : CH.Digraph} {V : Finset ℕ} {q z : ℕ}
    (free : QFree D V q) (hq : 3 ≤ q) (deg : ∀ x ∈ V, q + 1 ≤ (outN D V x).card)
    (B : ZMod (q + 1) → Finset ℕ) (live : ∀ i, (B i).Nonempty) (inside : ∀ i, B i ⊆ V)
    (fan : ∀ i x, x ∈ B i → ∀ y ∈ B (i + 1), D x y = true) (single : V \ univ.biUnion B = {z}) :
    q*(q+1) < V.card :=
  one_outside_order free hq (by omega) deg
    (fun d hd E W ne cap hf dw => (LeanCH.Results.above_diagonal_all (by omega : d ≤ q) E W ne dw hf).not_ge cap)
    B live inside fan single

/-- The diagonal theorem at cutoff `q+1` forces an actual ring of singleton
blocks in every first-subdiagonal counterexample at cutoff `q`. -/
theorem first_subdiagonal_cycle {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (free : QFree D V q) (ne : V.Nonempty) (deg : ∀ x ∈ V, q + 1 ≤ (outN D V x).card)
    (critical : V.card ≤ q * (q + 1)) :
    ∃ c : ZMod (q+1) → ℕ, (∀ i, c i ∈ V) ∧ (∀ i, D (c i) (c (i+1)) = true) ∧ Function.Injective c := by
  have cycle : ¬QFree D V (q+1) := by
    intro hf
    have b := LeanCH.Results.above_diagonal_all (le_refl (q+1)) D V ne deg hf
    exact (critical.trans (Nat.mul_le_mul_right _ (Nat.le_succ q))).not_gt b
  unfold QFree at cycle
  push Not at cycle
  obtain ⟨x, m, pos, cap, w⟩ := cycle
  have eq : m = q+1 := by
    by_contra! h
    exact free x m pos (by omega) w
  subst m
  obtain ⟨f, first, last, edge⟩ := w.toFun
  let c (i : ZMod (q+1)) := f i.val
  have inV (i) : c i ∈ V := by
    have hi := ZMod.val_lt i
    change f i.val ∈ V
    cases e : i.val with
    | zero => rw [first]; exact w.unsnoc.choose_spec.2.1
    | succ k => exact (edge k (by omega)).1
  have arc (i) : D (c i) (c (i+1)) = true := by
    have bound := ZMod.val_lt i
    have h := (edge i.val bound).2
    have modval : (i+1).val = (i.val+1) % (q+1) := by
      have e : ((i.val+1 : ℕ) : ZMod (q+1)) = i+1 := by simp
      rw [← e, ZMod.val_natCast]
    change D (f i.val) (f (i+1).val) = true
    rw [modval]
    by_cases small : i.val+1 < q+1
    · rwa [Nat.mod_eq_of_lt small]
    · have top : i.val+1 = q+1 := by omega
      rw [top, Nat.mod_self, first]
      rwa [top, last] at h
  refine ⟨c, inV, arc, ?_⟩
  intro i j eq
  by_contra! diff
  have dis := blocks_disjoint (B := fun i => {c i}) (fun _ => singleton_nonempty _)
    (fun i => singleton_subset_iff.mpr (inV i))
    (fun k a ha b hb => by simpa only [mem_singleton.mp ha, mem_singleton.mp hb] using arc k)
    free i j diff
  exact disjoint_left.mp dis (mem_singleton_self _) (mem_singleton.mpr eq)

/-- A labelled two-parent obstruction at every critical order on the first
subdiagonal. The common exterior head sends arcs back to at most two vertices
of the exhibited cycle. -/
theorem first_subdiagonal_receiver {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (free : QFree D V q) (hq : 3 ≤ q) (ne : V.Nonempty) (deg : ∀ x ∈ V, q + 1 ≤ (outN D V x).card)
    (critical : V.card ≤ q * (q + 1)) :
    ∃ c : ZMod (q+1) → ℕ, Function.Injective c ∧ (∀ i, c i ∈ V) ∧ (∀ i, D (c i) (c (i+1)) = true) ∧
      ∃ z ∈ V, (∀ i, z ≠ c i) ∧ ∃ i j, i ≠ j ∧ D (c i) z = true ∧ D (c j) z = true ∧
        ∃ T : Finset (ZMod (q+1)), T.card ≤ 2 ∧ ∀ k, D z (c k) = true → k ∈ T := by
  obtain ⟨c, inside, edge, inj⟩ := first_subdiagonal_cycle free ne deg critical
  obtain ⟨z, hz, i, j, diff, x, hx, y, hy, xz, yz, T, card, ports⟩ :=
    shared_exterior free hq (by omega) deg critical
      (fun d hd E W nn cp ff dw => (LeanCH.Results.above_diagonal_all (by omega : d ≤ q) E W nn dw ff).not_ge cp)
      (fun i => {c i}) (fun _ => singleton_nonempty _) (fun i => singleton_subset_iff.mpr (inside i))
      (fun k a ha b hb => by simpa only [mem_singleton.mp ha, mem_singleton.mp hb] using edge k)
  obtain ⟨zv, out⟩ := mem_sdiff.mp hz
  exact ⟨c, inj, inside, edge, z, zv, fun k e => out (mem_biUnion.mpr ⟨k, mem_univ _, mem_singleton.mpr e⟩),
    i, j, diff, mem_singleton.mp hx ▸ xz, mem_singleton.mp hy ▸ yz, T, card,
    fun k => ports k (c k) (mem_singleton_self _)⟩

/-- info: 'LeanCH.BR.FanRing.first_subdiagonal_receiver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms first_subdiagonal_receiver
/-- info: 'LeanCH.BR.FanRing.shared_exterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shared_exterior
/-- info: 'LeanCH.BR.FanRing.first_subdiagonal_one_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms first_subdiagonal_one_outside

end LeanCH.BR.FanRing
