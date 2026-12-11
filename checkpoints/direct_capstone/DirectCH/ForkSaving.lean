import checkpoints.direct_capstone.DirectCH.CubicFork

/-! # A spare unit on the singleton chain starting at j

Take the first branching vertex z on a shortest route from j to b.
If its distance from j is n, every earlier layer has at most one
available successor, since the route to z occupies the other place.
The layer after z also has only one available place, this time because
of the route through v back to j. At b a possible extra first-layer
successor costs an entire layer among layers two and three.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.CycleExterior.Ends
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
  {q n : ℕ} {x h t j A B b p u v z : V}

omit [Fintype V] [DecidableEq V] [DecidableRel D] in
private lemma split_route {a c : V} {i k : ℕ} (le : i ≤ k) (w : hasWalk D k a c) :
    ∃ y, hasWalk D i a y ∧ hasWalk D (k - i) y c := by
  induction i generalizing a k with
  | zero => exact ⟨a, rfl, by simpa⟩
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨d, e, path⟩ := w
      obtain ⟨y, fw, bw⟩ := ih (by omega : i ≤ k) path
      exact ⟨y, ⟨_, e, fw⟩, by simpa⟩

variable (F : Ends D q x h t j A B b p u v)
include F

omit F [DecidableEq V] [DecidableRel D] in
private lemma on_route {s a : V} {i k : ℕ}
    (hs : D x s) (endpt : a ∈ cycleLayer D q x (k + 1))
    (path : hasWalk D k s a) (lo : 1 ≤ i) (hi : i ≤ k + 1) (bound : k + 1 ≤ q) :
    ∃ r ∈ cycleLayer D q x i, hasWalk D (k + 1 - i) r a := by
  obtain ⟨r, fw, bw⟩ := split_route (by omega : i - 1 ≤ k) path
  rw [show k - (i - 1) = k + 1 - i by omega] at bw
  refine ⟨r, mem_cycleLayer.mpr ⟨?_, ?_⟩, bw⟩
  · rw [show i = i - 1 + 1 by omega]
    exact ⟨_, hs, fw⟩
  rw [show q + 1 - i = (k + 1 - i) + (q + 1 - (k + 1)) by omega]
  exact hasWalk_append bw (mem_cycleLayer.mp endpt).2

private lemma via_j (_lo : 1 ≤ n) (bound : n ≤ q - 2) (path : hasWalk D n j z)
    (rest : hasWalk D (q - 2 - n) z b) : z ∈ cycleLayer D q x (n + 1) := by
  have hq := F.hq
  have xj : D x j := mem_outN.mp (by simp [F.heads])
  refine mem_cycleLayer.mpr ⟨⟨_, xj, path⟩, ?_⟩
  rw [show q + 1 - (n + 1) = (q - 2 - n) + (q + 1 - (q - 1)) by omega]
  exact hasWalk_append rest (mem_cycleLayer.mp F.pen).2

private lemma unique_slot {i : ℕ} {a c r : V} (lo : 2 ≤ i) (hi : i ≤ q)
    (ha : a ∈ cycleLayer D q x i) (hc : c ∈ cycleLayer D q x i)
    (hr : r ∈ cycleLayer D q x i) (ar : a ≠ r) (cr : c ≠ r) : a = c := by
  by_contra ac
  have sub : ({a, c, r} : Finset V) ⊆ cycleLayer D q x i :=
    insert_subset ha (insert_subset hc (singleton_subset_iff.mpr hr))
  have card := card_le_card sub
  rw [F.width i (by omega) hi] at card
  simp [ar, cr, ac] at card

private lemma at_most_one (lo : 1 ≤ n) (bound : n ≤ q - 2) (path : hasWalk D n j z)
    (rest : hasWalk D (q - 2 - n) z b) {i : ℕ} {a c : V}
    (low : 2 ≤ i) (hi : i ≤ n + 2)
    (ha : a ∈ cycleLayer D q x i) (hc : c ∈ cycleLayer D q x i)
    (za : D z a) (zc : D z c) : a = c := by
  have hq := F.hq
  by_cases early : i ≤ n + 1
  · have xj : D x j := mem_outN.mp (by simp [F.heads])
    obtain ⟨r, hr, w⟩ := on_route xj (F.via_j lo bound path rest) path (by omega) early
      (by omega)
    have no : ¬ D z r := fun e => F.free (n + 1 - i + 1) (by omega) (by omega) z ⟨_, e, w⟩
    exact F.unique_slot low (by omega) ha hc hr (fun e => no (e ▸ za)) (fun e => no (e ▸ zc))
  have xh : D x h := mem_outN.mp (by simp [F.heads])
  have route : hasWalk D (q - 1) h v := by
    rw [show q - 1 = q - 3 + 1 + 1 by omega]
    exact ⟨_, F.hA, hasWalk_append F.viaA (show hasWalk D 1 p v from ⟨_, F.pv, rfl⟩)⟩
  have endpt : v ∈ cycleLayer D q x (q - 1 + 1) := by
    rw [show q - 1 + 1 = q by omega]
    exact (last_layer_iff F.all F.free).mpr F.vx
  obtain ⟨r, hr, w⟩ := on_route xh endpt route (by omega : 1 ≤ i) (by omega) (by omega)
  have no : ¬ D z r := by
    intro e
    have back : hasWalk D (n + 1) v z := ⟨_, F.vj, path⟩
    exact F.free (q - 1 + 1 - i + (n + 1) + 1) (by omega) (by omega) z
      ⟨_, e, hasWalk_append w back⟩
  exact F.unique_slot low (by omega) ha hc hr (fun e => no (e ▸ za)) (fun e => no (e ▸ zc))

private lemma no_third (hq : 4 ≤ q) (ba : D b A) {w : V}
    (w3 : w ∈ cycleLayer D q x 3) (bw : D b w) : False := by
  have a2 : A ∈ cycleLayer D q x 2 := by simp [F.pair]
  have ne : A ≠ b := fun e => isQFree_irrefl (by omega) F.free _ (e ▸ ba)
  obtain ⟨c, ac, bc⟩ := F.sep A b ne
  obtain ⟨i, hi, lay⟩ := F.all c
  have up := layer_minimal F.free hi lay (hasWalk_append (mem_cycleLayer.mp a2).1
    (show hasWalk D 1 A c from ⟨_, ac, rfl⟩))
  have c3 : c ∈ cycleLayer D q x 3 := by
    by_cases eq : i = 3
    · rwa [← eq]
    exfalso
    by_cases two : i = 2
    · rw [two, F.pair, mem_insert, mem_singleton] at lay
      rcases lay with rfl | rfl
      · exact isQFree_irrefl (by omega) F.free _ ac
      exact F.free (q - 3 + 1 + 1) (by omega) (by omega) b ⟨_, ba, _, ac, F.viaB⟩
    by_cases one : i = 1
    · rw [one] at lay
      have mem := mem_outN.mpr ((first_layer_iff F.hq F.free F.all).mp lay)
      rw [F.heads, mem_insert, mem_insert, mem_singleton] at mem
      rcases mem with rfl | rfl | rfl
      · exact isQFree_asym (by omega) F.free F.hA ac
      · exact isQFree_asym (by omega) F.free F.tA ac
      exact F.free (q - 3 + 1 + 1 + 1) (by omega) (by omega) b ⟨_, ba, _, ac, _, F.jB, F.viaB⟩
    have fwd := (mem_cycleLayer.mp lay).1
    rw [show i = 0 by omega] at fwd
    exact F.free 3 (by omega) (by omega) x
      (hasWalk_append (mem_cycleLayer.mp a2).1 (show hasWalk D 1 A x from ⟨_, ac, (show x = c from fwd).symm⟩))
  have xj : D x j := mem_outN.mp (by simp [F.heads])
  have route : hasWalk D (q - 2) j b := by
    rw [show q - 2 = q - 3 + 1 by omega]
    exact ⟨_, F.jB, F.viaB⟩
  have endpt : b ∈ cycleLayer D q x (q - 2 + 1) := by
    rw [show q - 2 + 1 = q - 1 by omega]
    exact F.pen
  obtain ⟨r, hr, w'⟩ := on_route xj endpt route (by omega : 1 ≤ 3) (by omega) (by omega)
  have wr : w ≠ r := by
    rintro rfl
    exact F.free (q - 2 + 1 - 3 + 1) (by omega) (by omega) b ⟨_, bw, w'⟩
  have cr : c ≠ r := by
    rintro rfl
    exact F.free (q - 2 + 1 - 3 + 1 + 1) (by omega) (by omega) b ⟨_, ba, _, ac, w'⟩
  exact bc ((F.unique_slot (by omega) (by omega) w3 c3 hr wr cr) ▸ bw)

private lemma only_first (bound : n ≤ q - 2) (path : hasWalk D n j z)
    {a : V} (lay : a ∈ cycleLayer D q x 1) (za : D z a) : a = h ∧ n = q - 2 := by
  have hq := F.hq
  have mem := mem_outN.mpr ((first_layer_iff F.hq F.free F.all).mp lay)
  rw [F.heads, mem_insert, mem_insert, mem_singleton] at mem
  rcases mem with rfl | rfl | rfl
  · refine ⟨rfl, ?_⟩
    by_contra bad
    exact F.free (n + 1 + 1 + 1) (by omega) (by omega) z ⟨_, za, _, F.ht, _, F.tj, path⟩
  · exact (F.free (n + 1 + 1) (by omega) (by omega) z ⟨_, za, _, F.tj, path⟩).elim
  exact (F.free (n + 1) (by omega) (by omega) z ⟨_, za, path⟩).elim

/-- The first branch after a chain of n singleton rows from j can
contribute at most n − 1 units of excess. -/
theorem branch_bound (hq : 4 ≤ q) (lo : 1 ≤ n) (bound : n ≤ q - 2) (path : hasWalk D n j z)
    (rest : hasWalk D (q - 2 - n) z b) : (outN D z).card ≤ n + 1 := by
  choose l high lay using F.all
  have adj (a) (ha : a ∈ outN D z) : 1 ≤ l a ∧ l a ≤ n + 2 := by
    have fw := (mem_cycleLayer.mp (F.via_j lo bound path rest)).1
    have za := mem_outN.mp ha
    have low := layer_minimal F.free (high a) (lay a)
      (hasWalk_append fw (show hasWalk D 1 z a from ⟨_, za, rfl⟩))
    refine ⟨?_, by omega⟩
    by_contra! zero
    have back := (mem_cycleLayer.mp (lay a)).1
    rw [show l a = 0 by omega] at back
    exact F.free (n + 1 + 1) (by omega) (by omega) z
      ⟨_, za, (show x = a from back) ▸ fw⟩
  have inj : Set.InjOn l ↑(outN D z) := by
    intro a ha c hc eq
    have h := adj a ha
    have hc' := lay c
    rw [← eq] at hc'
    by_cases one : l a = 1
    · have ha' := lay a
      rw [one] at ha' hc'
      exact (F.only_first bound path ha' (mem_outN.mp ha)).1.trans
        (F.only_first bound path hc' (mem_outN.mp hc)).1.symm
    exact F.at_most_one lo bound path rest (by omega) h.2 (lay a) hc'
      (mem_outN.mp ha) (mem_outN.mp hc)
  have proper : (outN D z).image l ⊂ Icc 1 (n + 2) := by
    refine ⟨image_subset_iff.mpr (fun a ha => mem_Icc.mpr (adj a ha)), ?_⟩
    intro sub
    have hit (i) (hi : 1 ≤ i) (top : i ≤ n + 2) :
        ∃ w ∈ cycleLayer D q x i, D z w := by
      obtain ⟨w, hw, rfl⟩ := mem_image.mp (sub (mem_Icc.mpr ⟨hi, top⟩))
      exact ⟨w, lay w, mem_outN.mp hw⟩
    obtain ⟨a, ha, za⟩ := hit 1 le_rfl (by omega)
    have last := (F.only_first bound path ha za).2
    rw [last, Nat.sub_self] at rest
    have same : z = b := rest
    subst z
    obtain ⟨c, hc, bc⟩ := hit 2 (by omega) (by omega)
    obtain ⟨w, hw, bw⟩ := hit 3 (by omega) (by omega)
    rw [F.pair, mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact F.no_third hq bc hw bw
    exact F.free (q - 3 + 1) (by omega) (by omega) b ⟨_, bc, F.viaB⟩
  have lt := card_lt_card proper
  rw [card_image_of_injOn inj, Nat.card_Icc] at lt
  omega

omit F [Fintype V] [DecidableEq V] [DecidableRel D] in
private lemma stop_branch (L : Finset V) {a c : V} {k : ℕ}
    (path : hasWalk D k a c) (stop : c ∉ L) :
    ∃ z n, n ≤ k ∧ z ∉ L ∧ hasWalk (fun a b => b ∈ L ∧ D b a) n z a ∧
      hasWalk D n a z ∧ hasWalk D (k - n) z c := by
  induction k generalizing a with
  | zero =>
    exact ⟨c, 0, le_rfl, stop, (show a = c from path).symm, path, rfl⟩
  | succ k ih =>
    by_cases ha : a ∈ L
    · obtain ⟨y, e, w⟩ := path
      obtain ⟨z, n, hn, hz, back, fw, rest⟩ := ih w
      exact ⟨z, n + 1, by omega, hz, hasWalk_append back
        (show hasWalk (fun a b => b ∈ L ∧ D b a) 1 y a from ⟨_, ⟨ha, e⟩, rfl⟩),
        ⟨_, e, fw⟩, by simpa using rest⟩
    exact ⟨a, 0, by omega, ha, rfl, rfl, path⟩

/-- The chain from the third head begins outside the singleton image
and ends at a branch with one unit to spare. -/
theorem saving (hq : 4 ≤ q) (L : Finset V) (mem : ∀ i, i ∈ L ↔ (outN D i).card ≤ 1)
    (f : V → V) (col : ∀ i ∈ L, ∀ a, D a (f i) → a = i) :
    ∃ z n, j ∉ L.image f ∧ z ∉ L ∧ hasWalk (fun a b => b ∈ L ∧ D b a) n z j ∧
      (outN D z).card ≤ n + 1 := by
  have start : j ∉ L.image f := by
    rintro mem
    obtain ⟨a, ha, he⟩ := mem_image.mp mem
    have xj : D x j := mem_outN.mp (by simp [F.heads])
    have xt : D x t := mem_outN.mp (by simp [F.heads])
    have eq := (col a ha x (by rw [he]; exact xj)).trans
      (col a ha t (by rw [he]; exact F.tj)).symm
    exact isQFree_irrefl (by omega) F.free _ (eq ▸ xt)
  have stop : b ∉ L := by
    intro hb
    have eq := card_le_one.mp ((mem b).mp hb) _ (mem_outN.mpr F.bh) _ (mem_outN.mpr F.bu)
    have xh : D x h := mem_outN.mp (by simp [F.heads])
    exact isQFree_asym (by omega) F.free xh (eq.symm ▸ F.ux)
  have path : hasWalk D (q - 2) j b := by
    rw [show q - 2 = q - 3 + 1 by omega]
    exact ⟨_, F.jB, F.viaB⟩
  obtain ⟨z, n, le, hz, chain, fw, rest⟩ := stop_branch L path stop
  have pos : 1 ≤ n := by
    by_contra! hn
    rw [show n = 0 by omega] at fw
    have hj := (mem j).mpr (by rw [F.jrow, card_singleton])
    exact hz ((show j = z from fw) ▸ hj)
  exact ⟨z, n, start, hz, chain, F.branch_bound hq pos le fw rest⟩

end
end LeanCH.DirectCapstone.CycleExterior.Ends
