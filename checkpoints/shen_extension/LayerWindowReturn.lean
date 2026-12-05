import LeanCH.BR.BRNearBoundaryRows

namespace LeanCH.BR.LayerWindowReturn
open Finset BRq2 BRq3

/-- At the width-(q+1) exception each top row hits the whole next shell.
Deleting a labelled vertex gives a distinct single-head row for that label. -/
theorem full_join {D : CH.Digraph} {V Z F : Finset ℕ} {q r : ℕ}
    (free : QFree D Z q) (z3 : 3 ≤ Z.card) (width : Z.card ≤ q + 1)
    (degree : ∀ v ∈ Z, r ≤ (outN D V v).card)
    (keep : ∀ v ∈ Z, outN D V v ⊆ Z ∪ F) (short : F.card < r) :
    r = F.card+1 ∧ ∀ v ∈ Z, (outN D Z v).card = 1 ∧ F ⊆ outN D V v := by
  classical
  let G := Z.filter (fun v => (outN D Z v).card = 1 ∧ F ⊆ outN D V v)
  have witness (z) (zz : z ∈ Z) : ∃ v ∈ G, z ∈ outN D Z v := by
    have erase := card_erase_add_one zz
    obtain ⟨v,hv,sink⟩ := exists_sink (free.mono_set (erase_subset z Z))
      (card_pos.mp (show 0 < (Z.erase z).card by omega)) (by omega)
    have vz := (mem_erase.mp hv).2
    have small : outN D Z v ⊆ {z} := by
      intro x hx
      by_contra n
      exact sink x (mem_erase.mpr ⟨fun e => n (mem_singleton.mpr e),(mem_outN.mp hx).1⟩) (mem_outN.mp hx).2
    have split : outN D V v ⊆ insert z F := by
      intro x hx
      rcases mem_union.mp (keep v vz hx) with xz | xf
      · exact mem_insert.mpr (Or.inl (mem_singleton.mp (small (mem_outN.mpr ⟨xz,(mem_outN.mp hx).2⟩))))
      · exact mem_insert_of_mem xf
    have eq : outN D V v = insert z F := eq_of_subset_of_card_le split
      ((card_insert_le ..).trans ((Nat.succ_le_of_lt short).trans (degree v vz)))
    have zv : z ∈ outN D Z v := mem_outN.mpr ⟨zz,(mem_outN.mp (eq.symm ▸ mem_insert_self z F)).2⟩
    have inside : outN D Z v = {z} := Subset.antisymm small (singleton_subset_iff.mpr zv)
    have fed : F ⊆ outN D V v := eq.symm ▸ subset_insert z F
    exact ⟨v,mem_filter.mpr ⟨vz,by simp [inside],fed⟩,zv⟩
  have cover : Z ⊆ G.biUnion (outN D Z) := by
    intro z zz
    obtain ⟨v,hv,zv⟩ := witness z zz
    exact mem_biUnion.mpr ⟨v,hv,zv⟩
  have count := (card_le_card cover).trans (card_biUnion_le ..)
  have sum : (∑ v ∈ G, (outN D Z v).card) = G.card := by
    simpa using (sum_congr (s₁:=G) rfl (fun v hv => (mem_filter.mp hv).2.1) :
      (∑ v ∈ G, (outN D Z v).card) = ∑ _v ∈ G, 1)
  rw [sum] at count
  have allG : G = Z := eq_of_subset_of_card_le (filter_subset ..) count
  have allRows (v) (vz : v ∈ Z) := (mem_filter.mp (allG.symm ▸ vz : v ∈ G)).2
  obtain ⟨v,vz⟩ := card_pos.mp (by omega : 0 < Z.card)
  have bound : outN D V v ⊆ outN D Z v ∪ F := fun x hx =>
    (mem_union.mp (keep v vz hx)).elim (fun xz => mem_union_left _ (mem_outN.mpr ⟨xz,(mem_outN.mp hx).2⟩))
      (fun xf => mem_union_right _ xf)
  have card := (degree v vz).trans ((card_le_card bound).trans (card_union_le ..))
  have one := (allRows v vz).1
  exact ⟨by omega,allRows⟩

/-- A row confined to its own layer and the next reaches the next layer in
at most two arcs if its own layer has width at most r+1. -/
private theorem two_steps {D : CH.Digraph} {V W Z : Finset ℕ} {q r w : ℕ}
    (free : QFree D V q) (hq : 2 ≤ q) (pos : 0 < r) (ws : W ⊆ V) (width : W.card ≤ r + 1)
    (degree : ∀ v ∈ W, r ≤ (outN D V v).card) (keep : ∀ v ∈ W, outN D V v ⊆ W ∪ Z)
    (ww : w ∈ W) : (∃ z ∈ Z, D w z = true) ∨
      ∃ a ∈ W, D w a = true ∧ ∃ z ∈ Z, D a z = true := by
  classical
  by_cases direct : ∃ z ∈ Z, D w z = true
  · exact Or.inl direct
  obtain ⟨a,ha⟩ := card_pos.mp (pos.trans_le (degree w ww))
  have wa := (mem_outN.mp ha).2
  have aw := (mem_union.mp (keep w ww ha)).resolve_right (fun az => direct ⟨a,az,wa⟩)
  refine Or.inr ⟨a,aw,wa,?_⟩
  by_contra no
  have diff : a ≠ w := fun e => loopfree free (by omega) (ws ww) (e ▸ wa)
  have anti (edge : D a w = true) : False := free w 2 (by decide) hq
    (.step (ws aw) wa (.step (ws ww) edge (.refl w)))
  have small : outN D V a ⊆ (W.erase w).erase a := by
    intro x hx
    have ax := (mem_outN.mp hx).2
    have xx := (mem_union.mp (keep a aw hx)).resolve_right (fun xz => no ⟨x,xz,ax⟩)
    exact mem_erase.mpr ⟨fun e => loopfree free (by omega) (ws aw) (e ▸ ax),
      mem_erase.mpr ⟨fun e => anti (e ▸ ax),xx⟩⟩
  have first := card_erase_add_one ww
  have second := card_erase_add_one (mem_erase.mpr ⟨diff,aw⟩ : a ∈ W.erase w)
  have count := (degree a aw).trans (card_le_card small)
  omega

/-- The one-unit deficit in F is followed by a full layer N. The complete
join excludes all back arcs from F into P, W or Z, using paths of length at
most four into the same labelled vertex of F. -/
theorem recovery {D : CH.Digraph} {V P W Z F N : Finset ℕ} {q r : ℕ}
    (free : QFree D V q) (r5 : 5 ≤ r) (rq : r ≤ q)
    (ps : P ⊆ V) (ws : W ⊆ V) (zs : Z ⊆ V) (fs : F ⊆ V)
    (pw : P.card ≤ r) (ww : W.card ≤ r + 1) (z3 : 3 ≤ Z.card) (zw : Z.card ≤ q + 1)
    (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (pk : ∀ v ∈ P, outN D V v ⊆ P ∪ W) (wk : ∀ v ∈ W, outN D V v ⊆ W ∪ Z)
    (zk : ∀ v ∈ Z, outN D V v ⊆ Z ∪ F)
    (fk : ∀ v ∈ F, outN D V v ⊆ ((P ∪ W) ∪ Z) ∪ (F ∪ N)) (short : F.card < r) :
    r = F.card+1 ∧ r ≤ N.card := by
  classical
  obtain ⟨one,join⟩ := full_join (free.mono_set zs) z3 zw (fun v vz => degree v (zs vz)) zk short
  have live : F.Nonempty := card_pos.mp (by omega)
  obtain ⟨f,hf,sink⟩ := exists_sink (free.mono_set fs) live (by omega)
  let R := fun k => ball (fun a b => D b a) V f k
  have zn (z) (hz : z ∈ Z) : z ∈ R 1 := ball_step (self_mem_ball (k:=0) (fs hf))
    (zs hz) (mem_outN.mp ((join z hz).2 hf)).2
  have wn (w) (hw : w ∈ W) : w ∈ R 3 := by
    rcases two_steps free (by omega) (by omega : 0 < r) ws ww (fun v h => degree v (ws h)) wk hw
      with ⟨z,hz,wz⟩ | ⟨a,aw,wa,z,hz,az⟩
    · exact ball_mono_radius (by decide : 2 ≤ 3) (ball_step (zn z hz) (ws hw) wz)
    · exact ball_step (ball_step (zn z hz) (ws aw) az) (ws hw) wa
  have pn (p) (hp : p ∈ P) : p ∈ R 4 := by
    by_contra far
    have small : outN D V p ⊆ P.erase p := by
      intro x hx
      have px := (mem_outN.mp hx).2
      have old := (mem_union.mp (pk p hp hx)).resolve_right (fun xw => far (ball_step (wn x xw) (ps hp) px))
      exact mem_erase.mpr ⟨fun e => loopfree free (by omega) (ps hp) (e ▸ px),old⟩
    have size := (degree p (ps hp)).trans (card_le_card small)
    have erase := card_erase_add_one hp
    omega
  have clean : outN D V f ⊆ N := by
    intro b hb
    have edge := (mem_outN.mp hb).2
    rcases mem_union.mp (fk f hf hb) with old | later
    · have near : b ∈ R 4 := by
        rcases mem_union.mp old with early | bz
        · rcases mem_union.mp early with bp | bw
          · exact pn b bp
          · exact ball_mono_radius (by decide : 3 ≤ 4) (wn b bw)
        · exact ball_mono_radius (by decide : 1 ≤ 4) (zn b bz)
      obtain ⟨_,m,room,path⟩ := mem_ball.mp near
      exact (free.reverse f (m+1) (by omega) (by omega) (path.snoc (fs hf) edge)).elim
    · exact (mem_union.mp later).resolve_left (fun bf => sink b bf edge)
  exact ⟨one,(degree f (fs hf)).trans (card_le_card clean)⟩

end LeanCH.BR.LayerWindowReturn

#print axioms LeanCH.BR.LayerWindowReturn.full_join
#print axioms LeanCH.BR.LayerWindowReturn.recovery
