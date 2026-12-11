import checkpoints.direct_capstone.DirectCH.CubicFork

/-! # Maximality and the penultimate predecessor -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone
open Finset
noncomputable section
namespace CycleExterior

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
  {q : ℕ} {x h t j A B b p u v : V}

namespace Cubic

variable (F : Cubic D q x)
include F

omit [DecidableEq V] in
private lemma hits {a : V} (ha : D x a) : ∃ z ∈ cycleLayer D q x 2, D a z :=
  next_layer x (Nat.lt_of_lt_of_le (by decide : 1 < 3) F.hq)
    ((first_layer_iff F.hq F.free F.all).mpr ha)

omit [DecidableEq V] in
private lemma locate (source : ∀ z, D x z → ¬ D z h)
    (bh : D b h) (ne : b ≠ x) :
    ∃ i, 2 ≤ i ∧ i ≤ q ∧ b ∈ cycleLayer D q x i := by
  obtain ⟨i, hi, lay⟩ := F.all b
  refine ⟨i, ?_, hi, lay⟩
  have nz : i ≠ 0 := by
    rintro rfl
    exact ne (show x = b from (mem_cycleLayer.mp lay).1).symm
  have no : i ≠ 1 := by
    rintro rfl
    exact source b ((first_layer_iff F.hq F.free F.all).mp lay) bh
  omega

/-- With source h, the other two rows must hit both second-layer
vertices between them. Otherwise their internal sink is dominated. -/
private lemma cover_two (source : ∀ z, D x z → ¬ D z h)
    (heads : outN D x = {h, t, j}) (tj : t ≠ j)
    (pair : cycleLayer D q x 2 = {A, B}) : D t B ∨ D j B := by
  have hq := F.hq
  by_contra! miss
  have inside {a c : V} (ha : D x a) (hc : D x c) (ne : a ≠ c)
      (m : ¬ D a B) (n : ¬ D c B) : D a t ∨ D a j := by
    obtain ⟨w, hw, cw⟩ := F.hits hc
    rw [pair, mem_insert, mem_singleton] at hw
    have ca : D c A := (hw.resolve_right (fun e => n (e ▸ cw))) ▸ cw
    obtain ⟨z, az, cz⟩ := F.sep a c ne
    rcases first_targets hq F.free F.all ha az with xz | z2
    · have hz := mem_outN.mpr xz
      rw [heads, mem_insert, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact (source _ ha az).elim
      · exact Or.inl az
      · exact Or.inr az
    rw [pair, mem_insert, mem_singleton] at z2
    rcases z2 with rfl | rfl
    · exact (cz ca).elim
    · exact (m az).elim
  have xt : D x t := mem_outN.mp (by simp [heads])
  have xj : D x j := mem_outN.mp (by simp [heads])
  have e := (inside xt xj tj miss.1 miss.2).resolve_left (isQFree_irrefl (by omega) F.free t)
  exact isQFree_asym (by omega) F.free e
    ((inside xj xt tj.symm miss.2 miss.1).resolve_right (isQFree_irrefl (by omega) F.free j))

private lemma no_spread (source : ∀ z, D x z → ¬ D z h)
    (heads : outN D x = {h, t, j}) (ht : D h t) (hj : D h j) (tj : t ≠ j) : False := by
  have hq := F.hq
  have xh : D x h := mem_outN.mp (by simp [heads])
  have xt : D x t := mem_outN.mp (by simp [heads])
  have xj : D x j := mem_outN.mp (by simp [heads])
  have ht' : h ≠ t := by rintro rfl; exact isQFree_irrefl (by omega) F.free _ ht
  have hj' : h ≠ j := by rintro rfl; exact isQFree_irrefl (by omega) F.free _ hj
  obtain ⟨b, bh, nt⟩ := F.rev h t ht'
  obtain ⟨i, lo, hi, lay⟩ := F.locate source bh (fun e => nt (e.symm ▸ xt))
  obtain ⟨B, hb, wb⟩ := via_two lo hi lay
  obtain ⟨A, ha, hA⟩ := F.hits xh
  have ne : A ≠ B := by
    rintro rfl
    exact F.free (i - 2 + 1 + 1) (by omega) (by omega) b ⟨_, bh, _, hA, wb⟩
  have pair : cycleLayer D q x 2 = {A, B} := Eq.symm (eq_of_subset_of_card_le
    (insert_subset ha (singleton_subset_iff.mpr hb)) (by simp [F.width 2 (by omega) (by omega), ne]))
  have choose : D t B ∧ D j A ∨ D j B ∧ D t A := by
    have a := F.cover_two source heads tj (A := B) (B := A) (by rw [pair, pair_comm])
    have b := F.cover_two source heads tj pair
    have hit {z} (e : D x z) : D z A ∨ D z B := by
      obtain ⟨w, hw, zw⟩ := F.hits e
      rw [pair, mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Or.inl zw
      exact Or.inr zw
    exact by have := hit xt; have := hit xj; tauto
  have ax : hasWalk D (q - 1) A x := by
    rw [show q - 1 = q + 1 - 2 by omega]
    exact (mem_cycleLayer.mp ha).2
  have close {r l} (hr : D h r) (xr : D x r) (xl : D x l) (rb : D r B) (la : D l A)
      (lh : l ≠ h) (lr : l ≠ r) : False := by
    have eq : i = q := by
      by_contra bad
      exact F.free (i - 2 + 1 + 1 + 1) (by omega) (by omega) b ⟨_, bh, _, hr, _, rb, wb⟩
    subst i
    have w : hasWalk D (q - 1) r b := by
      rw [show q - 1 = q - 2 + 1 by omega]
      exact ⟨_, rb, wb⟩
    obtain ⟨C, E, hC, hE, hn⟩ := rings_of_switch hq F.free
      ((last_layer_iff F.all F.free).mp lay) bh xh xr xl hr hA la lh lr ax w
    exact F.meet C E hC hE hn
  rcases choose with ⟨tb, ja⟩ | ⟨jb, ta⟩
  · exact close ht xt xj tb ja hj'.symm tj.symm
  exact close hj xj xt jb ta ht'.symm tj

/-- The missing arc from the source has a short return. It must enter
the source from the penultimate layer, through the other second-layer vertex. -/
private lemma penultimate (source : ∀ z, D x z → ¬ D z h)
    (heads : outN D x = {h, t, j}) (ht : D h t) (miss : ¬ D h j) :
    ∃ A B b, Fork D q x h t j A B b := by
  have hq := F.hq
  have xh : D x h := mem_outN.mp (by simp [heads])
  have xt : D x t := mem_outN.mp (by simp [heads])
  have xj : D x j := mem_outN.mp (by simp [heads])
  have ht' : h ≠ t := by rintro rfl; exact isQFree_irrefl (by omega) F.free _ ht
  have tj' : t ≠ j := by rintro rfl; exact miss ht
  have hj' : h ≠ j := by
    rintro rfl
    have le := F.deg
    rw [heads] at le
    simp [ht', ht'.symm] at le
  obtain ⟨n, hn, w⟩ := (F.sat j h).resolve_left miss
  cases n with
  | zero => exact (hj' (show j = h from w).symm).elim
  | succ n =>
    obtain ⟨b, jb, bh⟩ := before_last w
    have bx : b ≠ x := by
      rintro rfl
      exact F.free (n + 1) (by omega) (by omega) b ⟨_, xj, jb⟩
    obtain ⟨i, lo, hi, lay⟩ := F.locate source bh bx
    have up := layer_minimal F.free hi lay (show hasWalk D (n + 1) x b from ⟨_, xj, jb⟩)
    obtain ⟨B, hb, wb⟩ := via_two lo hi lay
    obtain ⟨A, ha, hA⟩ := F.hits xh
    have ne : A ≠ B := by
      rintro rfl
      exact F.free (i - 2 + 1 + 1) (by omega) (by omega) b ⟨_, bh, _, hA, wb⟩
    have pair : cycleLayer D q x 2 = {A, B} := Eq.symm (eq_of_subset_of_card_le
      (insert_subset ha (singleton_subset_iff.mpr hb))
      (by simp [F.width 2 (by omega) (by omega), ne]))
    have nt : ¬ D t B := fun e =>
      F.free (i - 2 + 1 + 1 + 1) (by omega) (by omega) b ⟨_, bh, _, ht, _, e, wb⟩
    have tA : D t A := by
      obtain ⟨z, hz, e⟩ := F.hits xt
      rw [pair, mem_insert, mem_singleton] at hz
      exact (hz.resolve_right (fun e' => nt (e' ▸ e))) ▸ e
    have jB := (F.cover_two source heads tj' pair).resolve_left nt
    have tj : D t j := by
      obtain ⟨z, e, no⟩ := F.sep t h ht'.symm
      rcases first_targets hq F.free F.all xt e with xz | z2
      · have hz := mem_outN.mpr xz
        rw [heads, mem_insert, mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact (source _ xt e).elim
        · exact (no ht).elim
        exact e
      rw [pair, mem_insert, mem_singleton] at z2
      rcases z2 with rfl | rfl
      · exact (no hA).elim
      exact (nt e).elim
    have last : i = q - 1 := by
      by_contra bad
      exact F.free (i - 2 + 1 + 1 + 1 + 1) (by omega) (by omega) b
        ⟨_, bh, _, ht, _, tj, _, jB, wb⟩
    rw [last] at lay
    rw [show i - 2 = q - 3 by omega] at wb
    refine ⟨A, B, b, F, heads, ht, tj, hA, tA, jB, miss, nt, pair, ne, lay, bh, wb, ?_⟩
    intro v vx
    have vt : ¬ D v t := by
      intro vt
      obtain ⟨z, hz, zv⟩ := via_two (by omega : 2 ≤ q) le_rfl ((last_layer_iff F.all F.free).mpr vx)
      rw [pair, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact F.free (q - 2 + 1 + 1) (by omega) (by omega) v ⟨_, vt, _, tA, zv⟩
      have ax : hasWalk D (q - 1) A x := by
        rw [show q - 1 = q + 1 - 2 by omega]
        exact (mem_cycleLayer.mp ha).2
      have jv : hasWalk D (q - 1) j v := by
        rw [show q - 1 = q - 2 + 1 by omega]
        exact ⟨_, jB, zv⟩
      obtain ⟨C, E, hC, hE, hn⟩ :=
        rings_of_switch hq F.free vx vt xt xj xh tj tA hA ht' hj' ax jv
      exact F.meet C E hC hE hn
    exact ⟨fun vh => vt (forced_reverse hq F.free F.sat vx vh hA pair xt nt), vt⟩

/-- A source of the first layer cannot point to both other vertices.
The short return for the missing arc determines the whole path. -/
theorem fork : ∃ h t j A B b, Fork D q x h t j A B b := by
  have hq := F.hq
  have deg := F.deg
  have two := F.width 2 (by omega) (by omega)
  obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < (outN D x).card)
  obtain ⟨z, _, yz⟩ := F.hits (mem_outN.mp hy)
  obtain ⟨h, hh, _, no⟩ := reachable_sink (isQFree_revAdj F.free) z (outN D x)
    (by omega) ⟨y, hy, yz⟩
  have source (u : V) (hu : D x u) : ¬ D u h := no u (mem_outN.mpr hu)
  obtain ⟨t, ht, e⟩ := source_internal hq F.free F.sep (outN D x) (cycleLayer D q x 2)
    (by omega) (by omega) two (fun _ hm => F.hits (mem_outN.mp hm))
    (fun _ hm _ he => (first_targets hq F.free F.all (mem_outN.mp hm) he).imp_left mem_outN.mpr) hh no
  have ne : h ≠ t := by rintro rfl; exact isQFree_irrefl (by omega) F.free _ e
  obtain ⟨j, hj, hj'⟩ := exists_mem_notMem_of_card_lt_card
    (show ({h, t} : Finset V).card < (outN D x).card by simp [deg, ne])
  simp only [mem_insert, mem_singleton, not_or] at hj'
  have heads : outN D x = {h, t, j} := Eq.symm (eq_of_subset_of_card_le
    (insert_subset hh (insert_subset ht (singleton_subset_iff.mpr hj)))
    (by simp [deg, ne, Ne.symm hj'.1, Ne.symm hj'.2]))
  have miss : ¬ D h j := fun edge => F.no_spread source heads e edge (Ne.symm hj'.2)
  exact ⟨h, t, j, F.penultimate source heads e miss⟩

end Cubic

namespace Fork

variable (F : Fork D q x h t j A B b)
include F

private lemma horizontal : ∃ u v, D u x ∧ D v x ∧ D u v := by
  have hq := F.hq
  by_contra! no
  obtain ⟨u, hu, bu⟩ := next_layer x (by omega : q - 1 < q) F.pen
  rw [show q - 1 + 1 = q by omega] at hu
  have ux := (last_layer_iff F.all F.free).mp hu
  obtain ⟨w, wu, one, single⟩ := singleton_predecessors F.free F.rev F.all F.last
    (F.width _ (by omega) (by omega)) no u ux
  have same := card_le_one.mp one.le _ (mem_inN.mpr bu) _ (mem_inN.mpr wu)
  subst w
  have eq := card_le_one.mp single.le _ (mem_outN.mpr F.bh) _ (mem_outN.mpr bu)
  have xh : D x h := mem_outN.mp (by simp [F.heads])
  exact isQFree_asym (by omega) F.free xh (eq.symm ▸ ux)

private lemma right_end (ux : D u x) (vx : D v x) (uv : D u v) :
    D v j ∧ outN D v = {x, j} ∧ ¬ D b v := by
  have hq := F.hq
  have only (z) (e : D v z) (ne : z ≠ x) : z = j := by
    have hz := mem_outN.mpr (horizontal_successors F.free F.all F.last ux vx uv z e ne)
    rw [F.heads, mem_insert, mem_insert, mem_singleton] at hz
    exact (hz.resolve_left (fun eq => (F.top v vx).1 (eq ▸ e))).resolve_left
      (fun eq => (F.top v vx).2 (eq ▸ e))
  obtain ⟨z, vz, no⟩ := F.sep v u (fun e => isQFree_irrefl (by omega) F.free u (e ▸ uv))
  have vj : D v j := (only _ vz (fun e => no (e.symm ▸ ux))) ▸ vz
  refine ⟨vj, Subset.antisymm ?_ (insert_subset (mem_outN.mpr vx)
    (singleton_subset_iff.mpr (mem_outN.mpr vj))), ?_⟩
  · intro w hw
    by_cases eq : w = x
    · exact mem_insert.mpr (Or.inl eq)
    exact mem_insert.mpr (Or.inr (mem_singleton.mpr (only _ (mem_outN.mp hw) eq)))
  intro bv
  exact F.free (q - 3 + 1 + 1 + 1) (by omega) (by omega) b ⟨_, bv, _, vj, _, F.jB, F.viaB⟩

/-- The two penultimate vertices and their successors determine both
ends of each shortest route from the second layer. -/
theorem ends : ∃ p u v, Ends D q x h t j A B b p u v := by
  have hq := F.hq
  obtain ⟨u, v, ux, vx, uv⟩ := F.horizontal
  obtain ⟨vj, vrow, nb⟩ := F.right_end ux vx uv
  have ne : u ≠ v := by rintro rfl; exact isQFree_irrefl (by omega) F.free _ uv
  have pred : inN D x = {u, v} := Eq.symm (eq_of_subset_of_card_le
    (insert_subset (mem_inN.mpr ux) (singleton_subset_iff.mpr (mem_inN.mpr vx)))
    (by simp [ne, F.last]))
  have bu : D b u := by
    obtain ⟨z, hz, bz⟩ := next_layer x (by omega : q - 1 < q) F.pen
    rw [show q - 1 + 1 = q by omega] at hz
    have mem := mem_inN.mpr ((last_layer_iff F.all F.free).mp hz)
    rw [pred, mem_insert, mem_singleton] at mem
    exact (mem.resolve_right (fun eq => nb (eq ▸ bz))) ▸ bz
  have final := (last_layer_iff F.all F.free).mpr vx
  have walk := (mem_cycleLayer.mp final).1
  rw [show q = q - 1 + 1 by omega] at walk
  obtain ⟨p, wp, pv⟩ := before_last walk
  have pb : p ≠ b := fun e => nb (e ▸ pv)
  have pl : p ∈ cycleLayer D q x (q - 1) := by
    refine mem_cycleLayer.mpr ⟨wp, ?_⟩
    rw [show q + 1 - (q - 1) = 2 by omega]
    exact ⟨_, pv, _, vx, rfl⟩
  have prev : cycleLayer D q x (q - 1) = {p, b} := Eq.symm (eq_of_subset_of_card_le
    (insert_subset pl (singleton_subset_iff.mpr F.pen))
    (by simp [pb, F.width (q - 1) (by omega) (by omega)]))
  have pu : D p u := by
    have uh : u ≠ h := by
      rintro rfl
      have xu : D x u := mem_outN.mp (by simp [F.heads])
      exact isQFree_asym (by omega) F.free xu ux
    obtain ⟨z, zu, nh⟩ := F.rev u h uh
    obtain ⟨i, hi, lay⟩ := F.all z
    have lower := layer_minimal F.free le_rfl ((last_layer_iff F.all F.free).mpr ux)
      (hasWalk_append (mem_cycleLayer.mp lay).1 (show hasWalk D 1 z u from ⟨_, zu, rfl⟩))
    have notlast : i ≠ q := by
      rintro rfl
      have mem := mem_inN.mpr ((last_layer_iff F.all F.free).mp lay)
      rw [pred, mem_insert, mem_singleton] at mem
      rcases mem with rfl | rfl
      · exact isQFree_irrefl (by omega) F.free _ zu
      exact isQFree_asym (by omega) F.free uv zu
    rw [show i = q - 1 by omega, prev, mem_insert, mem_singleton] at lay
    exact (lay.resolve_right (fun eq => nh (eq.symm ▸ F.bh))) ▸ zu
  have ap : hasWalk D (q - 3) A p := by
    obtain ⟨z, hz, w⟩ := via_two (by omega) (by omega) pl
    rw [F.pair, mem_insert, mem_singleton] at hz
    rw [show q - 1 - 2 = q - 3 by omega] at w
    rcases hz with rfl | rfl
    · exact w
    exact (F.free (q - 3 + 1 + 1 + 1) (by omega) (by omega) p ⟨_, pv, _, vj, _, F.jB, w⟩).elim
  refine ⟨p, u, v, F, pb, uv, ux, vx, bu, pu, pv, vj, nb, prev, pred, ap, ?_, vrow⟩
  apply Subset.antisymm _ (singleton_subset_iff.mpr (mem_outN.mpr F.jB))
  intro z hz
  have jz := mem_outN.mp hz
  have xj : D x j := mem_outN.mp (by simp [F.heads])
  rcases first_targets hq F.free F.all xj jz with xz | z2
  · have mem := mem_outN.mpr xz
    rw [F.heads, mem_insert, mem_insert, mem_singleton] at mem
    rcases mem with rfl | rfl | rfl
    · exact (F.free 3 (by omega) (by omega) _ ⟨_, jz, _, F.ht, _, F.tj, rfl⟩).elim
    · exact (isQFree_asym (by omega) F.free F.tj jz).elim
    exact (isQFree_irrefl (by omega) F.free _ jz).elim
  rw [F.pair, mem_insert, mem_singleton] at z2
  rcases z2 with rfl | rfl
  · exact (F.free (q - 3 + 1 + 1 + 1) (by omega) (by omega) p ⟨_, pv, _, vj, _, jz, ap⟩).elim
  exact mem_singleton.mpr rfl

end Fork

end CycleExterior
end
end LeanCH.DirectCapstone
