import checkpoints.direct_capstone.DirectCH.CubicFork

/-! # A penultimate fork determines its cubic root

For a common last head j, a competing cubic root and its first two
successors would all have short routes to j. They must avoid the rail
starting at B. Before the penultimate layer this forces two distinct
vertices into the single remaining position. At the penultimate layer
the competing root would have three vertices in its third layer.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone.CycleExterior.Ends
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
  {q : ℕ} {x h t j A B b p u v : V} {y h' t' A' B' b' p' u' v' : V}

omit [Fintype V] [DecidableEq V] [DecidableRel D] in
private lemma split_at {s z : V} {n i : ℕ} (hi : i ≤ n) (w : hasWalk D n s z) :
    ∃ a, hasWalk D i s a ∧ hasWalk D (n - i) a z := by
  induction i generalizing s n with
  | zero => exact ⟨s, rfl, by simpa⟩
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨r, e, w'⟩ := w
      obtain ⟨a, fw, bw⟩ := ih (by omega : i ≤ n) w'
      exact ⟨a, ⟨r, e, fw⟩, by simpa⟩

private lemma at_B (F : Ends D q x h t j A B b p u v)
    {i : ℕ} (lo : 2 ≤ i) (hi : i ≤ q - 1) :
    ∃ z ∈ cycleLayer D q x i, hasWalk D (i - 2) B z := by
  have hq := F.hq
  obtain ⟨z, w, r⟩ := split_at (by omega : i - 2 ≤ q - 3) F.viaB
  have hb : B ∈ cycleLayer D q x 2 := by simp [F.pair]
  have bzero := (mem_cycleLayer.mp F.pen).2
  refine ⟨z, mem_cycleLayer.mpr ⟨?_, ?_⟩, w⟩
  · rw [show i = 2 + (i - 2) by omega]
    exact hasWalk_append (mem_cycleLayer.mp hb).1 w
  · rw [show q + 1 - i = (q - 3 - (i - 2)) + (q + 1 - (q - 1)) by omega]
    exact hasWalk_append r bzero

private lemma away_B (F : Ends D q x h t j A B b p u v)
    {i : ℕ} (lo : 2 ≤ i) (hi : i ≤ q - 1) {s z : V}
    (hs : s ∈ cycleLayer D q x i) (hz : z ∈ cycleLayer D q x i)
    {a c : ℕ} (h1 : a + i - 1 ≤ q) (h2 : c + i - 1 ≤ q)
    (sw : hasWalk D a s j) (zw : hasWalk D c z j) : s = z := by
  obtain ⟨r, hr, w⟩ := F.at_B lo hi
  have ne {y : V} {k : ℕ} (le : k + i - 1 ≤ q) (wy : hasWalk D k y j) : y ≠ r := by
    rintro rfl
    exact F.free (i - 2 + k + 1) (by omega) (by omega) j
      ⟨B, F.jB, hasWalk_append w wy⟩
  have sr := ne h1 sw
  have zr := ne h2 zw
  by_contra sn
  have sub : ({s, z, r} : Finset V) ⊆ cycleLayer D q x i := by simp [insert_subset_iff, hs, hz, hr]
  have card := card_le_card sub
  rw [F.width i (by omega) (by omega)] at card
  simp [sr, zr, sn] at card

private lemma root_not_head (F : Ends D q x h t j A B b p u v)
    (G : Ends D q y h' t' j A' B' b' p' u' v') : ¬D x y := by
  have hq := F.hq
  have yj : D y j := mem_outN.mp (by simp [G.heads])
  intro xy
  have mem := mem_outN.mpr xy
  rw [F.heads, mem_insert, mem_insert, mem_singleton] at mem
  rcases mem with rfl | rfl | rfl
  · exact F.miss yj
  · have sub : outN D y ⊆ {j, A} := by
      intro z hz
      have e := mem_outN.mp hz
      rcases first_targets hq F.free F.all xy e with e1 | e2
      · have m := mem_outN.mpr e1
        rw [F.heads, mem_insert, mem_insert, mem_singleton] at m
        rcases m with rfl | rfl | rfl
        · exact (isQFree_asym (by omega) F.free F.ht e).elim
        · exact (isQFree_irrefl (by omega) F.free _ e).elim
        · simp
      rw [F.pair, mem_insert, mem_singleton] at e2
      rcases e2 with rfl | rfl
      · simp
      exact (F.missB e).elim
    have le := card_le_card sub
    rw [G.deg] at le
    exact (by omega : ¬3 ≤ 2) (le.trans (by simpa using card_insert_le j ({A} : Finset V)))
  exact isQFree_irrefl (by omega) F.free _ yj

private lemma root_not_top (F : Ends D q x h t j A B b p u v)
    (G : Ends D q y h' t' j A' B' b' p' u' v') : ¬D y x := by
  have hq := F.hq
  have yj : D y j := mem_outN.mp (by simp [G.heads])
  intro yx
  have mem := mem_inN.mpr yx
  rw [F.pred, mem_insert, mem_singleton] at mem
  rcases mem with rfl | rfl
  · have ret := hasWalk_append F.viaB (show hasWalk D 1 b y from ⟨_, F.bu, rfl⟩)
    exact F.free (q - 3 + 1 + 1 + 1) (by omega) (by omega) j
      ⟨_, F.jB, hasWalk_append ret (show hasWalk D 1 y j from ⟨_, yj, rfl⟩)⟩
  have card := G.deg
  rw [F.vrow] at card
  have : ({x, j} : Finset V).card ≤ 2 := by simpa using card_insert_le x ({j} : Finset V)
  omega


/-- A second head with a short return to j must be one layer later. -/
private lemma advance (F : Ends D q x h t j A B b p u v)
    {i n : ℕ} {z : V} (lo : 2 ≤ i) (hi : i ≤ q - 2)
    (hy : y ∈ cycleLayer D q x i) (yj : D y j)
    (yz : D y z) (nl : 1 ≤ n) (nu : n ≤ 2) (zj : hasWalk D n z j) :
    z ∈ cycleLayer D q x (i + 1) := by
  have hq := F.hq
  have yj' : hasWalk D 1 y j := ⟨_, yj, rfl⟩
  obtain ⟨k, hk, hz⟩ := F.all z
  obtain ⟨fw, bw⟩ := mem_cycleLayer.mp hy
  have up := layer_minimal F.free hk hz (hasWalk_append fw (show hasWalk D 1 y z from ⟨_, yz, rfl⟩))
  by_cases late : i < k
  · rwa [show i + 1 = k by omega]
  exfalso
  by_cases zero : k = 0
  · subst k
    have e : x = z := (mem_cycleLayer.mp hz).1
    subst z
    exact F.free (i + 1) (by omega) (by omega) y ⟨_, yz, fw⟩
  by_cases one : k = 1
  · subst k
    have adj := (first_layer_iff hq F.free F.all).mp hz
    have mem := mem_outN.mpr adj
    rw [F.heads, mem_insert, mem_insert, mem_singleton] at mem
    have zA : D z A := by
      rcases mem with rfl | rfl | rfl
      · exact F.hA
      · exact F.tA
      exact (F.free _ nl (by omega) _ zj).elim
    obtain ⟨a, ha, r⟩ := via_two lo (by omega) hy
    rw [F.pair, mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact F.free (i - 2 + 1 + 1) (by omega) (by omega) y ⟨_, yz, _, zA, r⟩
    exact F.free (i - 2 + 1 + 1) (by omega) (by omega) j ⟨_, F.jB, hasWalk_append r yj'⟩
  obtain ⟨a, s, r⟩ := split_at (by omega : k ≤ i) fw
  have ha : a ∈ cycleLayer D q x k := by
    refine mem_cycleLayer.mpr ⟨s, ?_⟩
    rw [show q + 1 - k = i - k + (q + 1 - i) by omega]
    exact hasWalk_append r bw
  have e := F.away_B (by omega) (by omega) ha hz (by omega) (by omega)
    (hasWalk_append r yj') zj
  subst a
  exact F.free (i - k + 1) (by omega) (by omega) y ⟨_, yz, r⟩


/-- At the only possible penultimate root p, its three outgoing edges
and its second layer are forced. Then h, t and a B-successor all lie
in the third layer around p. -/
private lemma not_p (hq : 4 ≤ q) (F : Ends D q x h t j A B b p u v)
    (G : Ends D q p h' t' j A' B' b' p' u' v') : False := by
  have pj : D p j := mem_outN.mp (by simp [G.heads])
  have xj : D x j := mem_outN.mp (by simp [F.heads])
  have xh : D x h := mem_outN.mp (by simp [F.heads])
  have xt : D x t := mem_outN.mp (by simp [F.heads])
  have ne {a b : V} (e : D a b) : a ≠ b := by
    rintro rfl
    exact isQFree_irrefl (by omega) F.free _ e
  have uj : u ≠ j := fun e => isQFree_asym (by omega) F.free F.ux (e.symm ▸ xj)
  have cnt : outN D p = {u, v, j} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff, mem_outN, F.pu, F.pv, pj]
    simp [G.deg, ne F.uv, ne F.vj, uj]
  have b2 : B ∈ cycleLayer D q x 2 := by simp [F.pair]
  have xB : x ≠ B := fun e =>
    isQFree_asym (by omega) F.free xj (e.symm ▸ F.jB)
  have B'B : B' = B := by
    have m := mem_outN.mpr G.jB
    simpa [F.jrow] using m
  subst B'
  have px : hasWalk D 2 p x := ⟨_, F.pu, _, F.ux, rfl⟩
  have x2 : x ∈ cycleLayer D q p 2 := by
    obtain ⟨i, hi, hx⟩ := G.all x
    have up := layer_minimal G.free hi hx px
    by_cases h0 : i = 0
    · subst i
      have e : p = x := (mem_cycleLayer.mp hx).1
      exact (F.free 2 (by omega) (by omega) p (e.symm ▸ px)).elim
    by_cases h1 : i = 1
    · subst i
      exact (F.root_not_top G ((first_layer_iff G.hq G.free G.all).mp hx)).elim
    rwa [show 2 = i by omega]
  have pair : cycleLayer D q p 2 = {x, B} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset_iff.mpr ⟨x2, singleton_subset_iff.mpr (by simp [G.pair])⟩
    simp [G.width 2 (by omega) (by omega), xB]
  have three {w : V} {d : ℕ} (hd : d = 1 ∨ d = 3) (hw : w ∈ cycleLayer D q x d)
      (wj : w ≠ j) (pw : hasWalk D 3 p w) : w ∈ cycleLayer D q p 3 := by
    obtain ⟨k, hk, hw'⟩ := G.all w
    have up := layer_minimal G.free hk hw' pw
    have dq : d ≤ q := by omega
    by_cases h0 : k = 0
    · subst k
      have e : p = w := (mem_cycleLayer.mp hw').1
      subst w
      exact (F.free _ (by omega) (by omega) p pw).elim
    by_cases h1 : k = 1
    · subst k
      have m := mem_outN.mpr ((first_layer_iff G.hq G.free G.all).mp hw')
      rw [cnt, mem_insert, mem_insert, mem_singleton] at m
      have wx : D w x := by
        rcases m with rfl | rfl | e
        · exact F.ux
        · exact F.vx
        exact (wj e).elim
      have := layer_unique F.free dq le_rfl hw ((last_layer_iff F.all F.free).mpr wx)
      omega
    by_cases h2 : k = 2
    · subst k
      rw [pair, mem_insert, mem_singleton] at hw'
      rcases hw' with rfl | rfl
      · have := layer_minimal F.free dq hw (show hasWalk D 0 _ _ from rfl)
        omega
      have := layer_unique F.free dq (by omega) hw b2
      omega
    rwa [show 3 = k by omega]
  obtain ⟨z, z3, Bz⟩ := next_layer x (by omega) b2
  have low {w : V} (e : D x w) : w ∈ cycleLayer D q x 1 :=
    (first_layer_iff F.hq F.free F.all).mpr e
  have nz {w : V} (e : D x w) : w ≠ z := by
    rintro rfl
    have := layer_unique F.free (by omega) (by omega) (low e) z3
    omega
  have hj : h ≠ j := fun e => isQFree_asym (by omega) F.free F.ht (e.symm ▸ F.tj)
  have sub : ({h, t, z} : Finset V) ⊆ cycleLayer D q p 3 := by
    rw [insert_subset_iff, insert_subset_iff, singleton_subset_iff]
    exact ⟨three (.inl rfl) (low xh) hj ⟨_, F.pu, _, F.ux, _, xh, rfl⟩,
      three (.inl rfl) (low xt) (ne F.tj) ⟨_, F.pu, _, F.ux, _, xt, rfl⟩,
      three (.inr rfl) z3 (nz xj).symm ⟨_, pj, _, F.jB, _, Bz, rfl⟩⟩
  have := card_le_card sub
  simp [G.width 3 (by omega) (by omega), ne F.ht, nz xh, nz xt] at this


/-- The singleton head of a penultimate fork identifies its root. -/
theorem unique (hq : 4 ≤ q) (F : Ends D q x h t j A B b p u v)
    (G : Ends D q y h' t' j A' B' b' p' u' v') : x = y := by
  obtain ⟨i, hi, hy⟩ := F.all y
  by_cases h0 : i = 0
  · subst i
    exact (mem_cycleLayer.mp hy).1
  by_cases h1 : i = 1
  · subst i
    exact (F.root_not_head G ((first_layer_iff F.hq F.free F.all).mp hy)).elim
  by_cases top : i = q
  · subst i
    exact (F.root_not_top G ((last_layer_iff F.all F.free).mp hy)).elim
  have yj : D y j := mem_outN.mp (by simp [G.heads])
  by_cases pen : i = q - 1
  · subst i
    rw [F.prev, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact (not_p hq F G).elim
    exact (F.free (q - 3 + 1 + 1) (by omega) (by omega) j
      ⟨_, F.jB, hasWalk_append F.viaB (show hasWalk D 1 _ _ from ⟨_, yj, rfl⟩)⟩).elim
  have yh : D y h' := mem_outN.mp (by simp [G.heads])
  have yt : D y t' := mem_outN.mp (by simp [G.heads])
  have hj : hasWalk D 2 h' j := ⟨_, G.ht, _, G.tj, rfl⟩
  have tj : hasWalk D 1 t' j := ⟨_, G.tj, rfl⟩
  have hh := F.advance (by omega) (by omega) hy yj yh (by omega) (by omega) hj
  have ht := F.advance (by omega) (by omega) hy yj yt (by omega) (by omega) tj
  have e := F.away_B (by omega) (by omega) hh ht (by omega) (by omega) hj tj
  subst h'
  exact (isQFree_irrefl (by omega) F.free _ G.ht).elim

end

end LeanCH.DirectCapstone.CycleExterior.Ends
