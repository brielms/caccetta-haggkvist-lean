import checkpoints.laws_external_20261130.results.ext_lawS_f2_diag_return
import checkpoints.laws_external_20261130.results.ext_tight_dip_and_window

namespace LeanCH.BR.ExtFlatTopTail
open Finset BRq2 BRq3 ExtTightDipAndWindow ShapeClimbRoot

/-- Keep just the marked top vertex. Every vertex of the middle set still has
a head, since deleting the other top vertices removes fewer than r heads. -/
theorem marked_window {D : CH.Digraph} {V A B T : Finset ℕ} {q r z : ℕ}
    (free : QFree D V q) (r3 : 3 ≤ r) (rq : r ≤ q)
    (av : A ⊆ V) (bv : B ⊆ V) (tv : T ⊆ V)
    (ab : Disjoint A B) (atop : Disjoint A T)
    (ac : A.card = r) (bc : B.card + 1 ≤ q) (tc : T.card ≤ r)
    (quota : ∀ v ∈ A ∪ B, r ≤ (outN D V v).card)
    (ha : ∀ v ∈ A, outN D V v ⊆ A ∪ B)
    (hb : ∀ v ∈ B, outN D V v ⊆ (A ∪ B) ∪ T)
    (zt : z ∈ T) : ∀ x ∈ A ∪ B, D z x ≠ true := by
  classical
  intro x xm zx
  let U := A ∪ insert z B
  have inner : A ∪ B ⊆ U := union_subset subset_union_left
    ((subset_insert _ _).trans subset_union_right)
  have zU : z ∈ U := mem_union_right _ (mem_insert_self _ _)
  have UV : U ⊆ V := union_subset av (insert_subset (tv zt) bv)
  have high : ∀ a ∈ A, r ≤ (outN D U a).card := by
    intro a am
    exact (quota _ (mem_union_left _ am)).trans (card_le_card fun w hw =>
      mem_outN.mpr ⟨inner (ha a am hw),(mem_outN.mp hw).2⟩)
  have low : ∀ b ∈ insert z B, (outN D U b).Nonempty := by
    intro b bm
    rcases mem_insert.mp bm with rfl | bB
    · exact ⟨x,mem_outN.mpr ⟨inner xm,zx⟩⟩
    by_contra none
    have sub : outN D V b ⊆ T.erase z := by
      intro w hw
      have outside : w ∉ U := fun iw => none ⟨w,mem_outN.mpr ⟨iw,(mem_outN.mp hw).2⟩⟩
      exact mem_erase.mpr ⟨fun eq => outside (eq ▸ zU),
        (mem_union.mp (hb b bB hw)).resolve_left (fun h => outside (inner h))⟩
    have small := (quota _ (mem_union_right _ bB)).trans (card_le_card sub)
    rw [card_erase_of_mem zt] at small
    have := card_pos.mpr ⟨z,zt⟩
    omega
  apply ExtLawSF2Diag.local_cv (B := insert z B) ?_ (free.mono_set UV) r3 rq ac
    ((card_insert_le _ _).trans bc) high low
  exact disjoint_left.mpr fun y ya yi => (mem_insert.mp yi).elim
    (fun e => disjoint_left.mp atop ya (e ▸ zt)) (fun yb => disjoint_left.mp ab ya yb)

theorem bfs_parent {D : CH.Digraph} {V : Finset ℕ} {u i z : ℕ}
    (hu : u ∈ V) (hi : 1 ≤ i) (hz : z ∈ bfs D V u (i + 1)) :
    ∃ p ∈ bfs D V u i, D p z = true := by
  obtain ⟨p,walk,zv,pz⟩ := (bfs_depth (i+1) z hz).unsnoc
  have pv : p ∈ V := walk.end_mem_or.elim (fun e => e ▸ hu) id
  refine ⟨p,?_,pz⟩
  rw [bfs_pos (by omega)]
  rw [bfs_pos (by omega)] at hz
  apply mem_layer.mpr
  refine ⟨mem_ball.mpr ⟨pv,i,le_rfl,walk⟩,?_⟩
  intro short
  obtain ⟨_,j,hj,w⟩ := mem_ball.mp short
  exact (mem_layer.mp hz).2 (mem_ball.mpr ⟨zv,j+1,by omega,w.snoc zv pz⟩)

/-- Raw BFS instance. Layers through a are flat, the next layer may have any
width below q, and the marked top has width at most r. -/
theorem flat_top_after_wide {D : CH.Digraph} {V : Finset ℕ} {u q r a : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (r3 : 3 ≤ r) (a1 : 1 ≤ a)
    (budget : a + 3 ≤ q) (slack : r + 2 ≤ q) (deep : a = 1 ∨ r + 3 ≤ q)
    (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (flat : ∀ i, 1 ≤ i → i ≤ a → (bfs D V u i).card = r)
    (wide : (bfs D V u (a + 1)).card + 1 ≤ q)
    (top : (bfs D V u (a + 2)).card ≤ r) :
    ∀ z ∈ bfs D V u (a+2), ∀ j, j < a+2 → ∀ x ∈ bfs D V u j, D z x ≠ true := by
  classical
  let L := bfs D V u
  have sub : ∀ i, L i ⊆ V := bfs_sub hu
  have depth : ∀ i, i ≤ a+1 → ∀ x ∈ L i, Walk D V u x i :=
    fun i _ => bfs_depth i
  have quota : ∀ i, 1 ≤ i → i < a+1 → ∀ v ∈ L i, r ≤ (outN D V v).card :=
    fun i _ _ v vi => deg v (sub i vi)
  have step : ∀ i, 1 ≤ i → i < a+1 → ∀ v ∈ L i, ∀ x ∈ outN D V v,
      ∃ j, j ≤ i+1 ∧ x ∈ L j :=
    fun i hi hi' => bfs_step free hu i hi (by omega)
  have sizes : ∀ i, 1 ≤ i → i < a+1 → (L i).card = r :=
    fun i hi hi' => flat i hi (by omega)
  have keep := ExtLawSF2Diag.noBack_lt L free sub (by omega) (by omega : a+1<q)
    depth sizes quota step
  have parent : ∀ z ∈ L (a+1), ∃ p ∈ L ((a+1)-1), D p z = true := by
    simpa using (fun z (hz : z ∈ L (a+1)) => bfs_parent hu a1 hz)
  have noLow := ExtLawSF2Diag.top_back_low L free sub slack (by omega : a+1<q)
    depth sizes quota step parent
  have middle : ∀ b ∈ L (a+1), outN D V b ⊆ (L a ∪ L (a+1)) ∪ L (a+2) := by
    intro b bm x hx
    obtain ⟨j,hj,xj⟩ := bfs_step free hu (a+1) (by omega) (by omega) b bm x hx
    have lower : a ≤ j := by
      by_contra! h
      exact noLow b bm j (by omega) x xj (mem_outN.mp hx).2
    rcases (by omega : j=a ∨ j=a+1 ∨ j=a+2) with rfl | rfl | rfl
    · exact mem_union_left _ (mem_union_left _ xj)
    · exact mem_union_left _ (mem_union_right _ xj)
    · exact mem_union_right _ xj
  intro z hz j hj x hx arc
  by_cases early : j<a
  · by_cases zero : j=0
    · subst j
      have xu : x=u := by simpa [bfs_zero] using hx
      subst x
      exact free u (a+2+1) (by omega) (by omega) ((bfs_depth _ z hz).snoc hu arc)
    obtain ⟨b,bm,bz⟩ := bfs_parent hu (by omega : 1 ≤ a+1) hz
    obtain ⟨p,pm,pb⟩ := bfs_parent hu a1 bm
    obtain ⟨m,hm,w⟩ := ExtLawSF2Diag.reach_max L free sub (by omega) early
      (fun i hi hi' => flat i (by omega) hi')
      (fun i _ _ v vi => deg v (sub i vi))
      (fun i hi hi' => keep i (by omega) (by omega)) hx pm
    have enough : max (a-j+1) r + 3 ≤ q := by
      rcases deep with h | h
      · omega
      · exact Nat.add_le_of_le_sub (by omega) (max_le (by omega) (by omega))
    exact free x (m+1+1+1) (by omega) (by omega)
      (((w.snoc (sub _ bm) pb).snoc (sub _ hz) bz).snoc (sub _ hx) arc)
  have near := marked_window free r3 (by omega) (sub a) (sub (a+1)) (sub (a+2))
    (bfs_disj a (a+1) (by omega)) (bfs_disj a (a+2) (by omega))
    (flat a a1 le_rfl) wide top
    (fun v hv => deg v ((union_subset (sub _) (sub _)) hv))
    (keep a a1 (by omega)) middle hz
  apply near x _ arc
  rcases (by omega : j=a ∨ j=a+1) with rfl | rfl
  · exact mem_union_left _ hx
  · exact mem_union_right _ hx

#print axioms marked_window
#print axioms flat_top_after_wide
end LeanCH.BR.ExtFlatTopTail
