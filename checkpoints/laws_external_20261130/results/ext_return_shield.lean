import checkpoints.laws_external_20261130.results.ext_padded_suffix
import checkpoints.laws_external_20261130.results.ext_floor_depth

namespace LeanCH.BR.ExtReturnShield
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtMarkedPuncture ExtTailVector ClaudeLawS6

/-- In an early prefix on at most 2r vertices, every starting vertex hits
the next shell in at most two steps. A sink among r first heads has r fresh
second heads, all different from the starting vertex. -/
theorem escape_two {D : CH.Digraph} {V A W : Finset ℕ} {q r y : ℕ}
    (free : QFree D V q) (r1 : 1 ≤ r) (q2 : 2 ≤ q) (rq : r ≤ q) (av : A ⊆ V)
    (deg : ∀ v ∈ V, r ≤ (outN D V v).card) (small : A.card ≤ 2 * r)
    (stay : ∀ x ∈ A, outN D V x ⊆ A ∪ W) (ya : y ∈ A) :
    ∃ w ∈ W, ∃ n ≤ 2, Walk D V y w n := by
  classical
  by_contra! miss
  have keep {x n} (xa : x ∈ A) (walk : Walk D V y x n) (n1 : n ≤ 1) :
      outN D V x ⊆ A := by
    intro z hz
    exact (mem_union.mp (stay x xa hz)).resolve_right (fun zw =>
      miss z zw (n+1) (by omega) (walk.snoc (mem_outN.mp hz).1 (mem_outN.mp hz).2))
  obtain ⟨S,so,sc⟩ := exists_subset_card_eq (deg y (av ya))
  have sa := so.trans (keep ya (.refl _) (by decide))
  obtain ⟨z,zs,sink⟩ := exists_sink (free.mono_set (sa.trans av))
    (card_pos.mp (by omega : 0<S.card)) (by omega : S.card ≤ q)
  have yz := so zs
  have w : Walk D V y z 1 := .step (mem_outN.mp yz).1 (mem_outN.mp yz).2 (.refl _)
  let T := outN D V z
  have ta : T ⊆ A := keep (sa zs) w (by decide)
  have dis : Disjoint S T := disjoint_left.mpr (fun _ xs xt => sink _ xs (mem_outN.mp xt).2)
  have fresh : y ∉ S ∪ T := by
    intro bad
    rcases mem_union.mp bad with ys | yt
    · exact free y 1 (by decide) (by omega) (.step (av ya) (mem_outN.mp (so ys)).2 (.refl _))
    · exact free y 2 (by decide) q2 (w.snoc (av ya) (mem_outN.mp yt).2)
  have card := card_le_card (insert_subset ya (union_subset sa ta))
  rw [card_insert_of_notMem fresh,card_union_of_disjoint dis,sc] at card
  have dt : r ≤ T.card := deg z (av (sa zs))
  omega

/-- The degree-four completion test forces a proper tail closure from
the prefix order and the width of the shell under test. -/
theorem proper_at_four {D : CH.Digraph} {V : Finset ℕ} {u q r a : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r5 : 5 ≤ r) (rq : r ≤ q) (aq : a + 3 ≤ q) (wide : r ≤ (bfs D V u (a + 2)).card)
    (bill : (puncture D V u (a + 1)).card + ((bfs D V u (a + 2)).card + 4 - r) * 4 ≤ q * 4) :
    (Tl D V (bfs D V u) (a+2)).card < (bfs D V u (a+2)).card := by
  classical
  let L := bfs D V u
  let B := L (a+1)
  let W := L (a+2)
  let h := W.card+4-r
  let T := Tl D V L (a+2)
  change r ≤ W.card at wide
  change (puncture D V u (a+1)).card+h*4 ≤ q*4 at bill
  have order := ExtFloorDepth.next_card (D := D) (V := V) (u := u) (k := a)
  have pair : (h,4) ∈ (((Icc 1 W.card) ×ˢ (certifiedDegrees q r)).filter fun p =>
      1 ≤ r+p.1-W.card ∧ (puncture D V u a).card+B.card*(1+(p.2-(r+p.1-W.card)))+p.1*p.2 ≤ q*p.2) := by
    change (puncture D V u (a+1)).card=(puncture D V u a).card+B.card at order
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by dsimp [h]; omega,by dsimp [h]; omega⟩,?_⟩,?_⟩
    · change 4 ∈ certifiedDegrees q r
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,by omega⟩,Or.inr (by omega)⟩
    · simp only
      rw [show r+h-W.card=4 by dsimp [h]; omega]
      refine ⟨by decide,?_⟩
      simp only [Nat.sub_self,Nat.add_zero,Nat.mul_one]
      omega
  have cap := certified_closure_cap (k := a) free hu aq rq deg
  change T.card ≤ closureCap q r (puncture D V u a).card B.card W.card (certifiedDegrees q r) at cap
  have bound : T.card ≤ h-1 := cap.trans (Finset.min'_le _ _ (mem_insert_of_mem
    (mem_image.mpr ⟨(h,4),pair,rfl⟩)))
  change T.card < W.card
  dsimp [h] at bound
  omega

/-- A shell of size q+1 over a short prefix has a proper tail closure.
If the successor is strictly narrow, its complement has order >q, so the
closure is actually empty and the wide shell points to the entire successor. -/
theorem short_prefix_fan {D : CH.Digraph} {V : Finset ℕ} {u q r a : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r10 : 10 ≤ r) (rq : r ≤ q) (aq : a + 3 ≤ q)
    (early : (puncture D V u (a + 1)).card ≤ 2 * r)
    (wide : (bfs D V u (a + 2)).card = q + 1)
    (narrow : (bfs D V u (a + 3)).card + 1 ≤ r) :
    ∀ w ∈ bfs D V u (a+2), ∀ z ∈ bfs D V u (a+3), D w z=true := by
  classical
  let L := bfs D V u
  let W := L (a+2)
  let N := L (a+3)
  let T := Tl D V L (a+2)
  have proper : T.card < W.card := proper_at_four free hu deg (by omega) rq aq (by omega) (by omega)
  have lb := ExtLayerTailBounds.core_order_at_shortage free hu deg
    (ExtRowInduction.base_one (q := q)) narrow proper
  change q*1+T.card<W.card at lb
  change W.card=q+1 at wide
  have empty : T=∅ := card_eq_zero.mp (by omega)
  have heads : ∀ w ∈ W, outN D V w ⊆ W ∪ N := by
    intro w hw
    by_contra bad
    have m : w ∈ T := mem_Tl.mpr ⟨hw,w,hw,0,.refl _,bad⟩
    rw [empty] at m
    exact notMem_empty _ m
  have sub : W ∪ N ⊆ V := union_subset (bfs_sub hu _) (bfs_sub hu _)
  obtain ⟨fan,_⟩ := ExtLawSF2Diag.nw_local (bfs_disj (a+2) (a+3) (by omega))
    (free.mono_set sub) (by omega) wide narrow (by
      intro w hw
      apply (deg w (bfs_sub hu _ hw)).trans (card_le_card ?_)
      intro x hx
      exact mem_outN.mpr ⟨heads w hw hx,(mem_outN.mp hx).2⟩)
  exact fun w hw z hz => (mem_outN.mp (fan w hw hz)).2

private theorem fan_depth {D : CH.Digraph} {V : Finset ℕ} {u a : ℕ} (hu : u ∈ V)
    (fan : ∀ w ∈ bfs D V u (a + 2), ∀ z ∈ bfs D V u (a + 3), D w z = true) :
    ∀ i, 1 ≤ i → ∀ w ∈ bfs D V u (a+2), ∀ z ∈ bfs D V u (a+2+i), Walk D V w z i := by
  intro i i1; induction i with
  | zero => omega
  | succ i ih =>
    intro w hw z hz
    by_cases one : i=0
    · subst i
      exact .step (bfs_sub hu _ hz) (fan w hw z hz) (.refl _)
    obtain ⟨y,yl,yz⟩ := ExtFlatTopTail.bfs_parent hu (by omega : 1 ≤ a+2+i) hz
    exact (ih (by omega) w hw y yl).snoc (bfs_sub hu _ hz) yz

/-- Every head after the complete wide-to-narrow pair stays above the wide layer. -/
theorem suffix_heads {D : CH.Digraph} {V : Finset ℕ} {u q r a k : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r10 : 10 ≤ r) (rq : r ≤ q) (range : a + 2 + k+1 ≤ q)
    (early : (puncture D V u (a + 1)).card ≤ 2 * r)
    (wide : (bfs D V u (a + 2)).card = q + 1) (narrow : (bfs D V u (a + 3)).card + 1 ≤ r) :
    ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ bfs D V u (a+2+i), ∀ x ∈ outN D V v,
      ∃ j, 1 ≤ j ∧ j ≤ i+1 ∧ x ∈ bfs D V u (a+2+j) := by
  classical
  let L := bfs D V u
  let A := puncture D V u (a+1)
  let W := L (a+2)
  have av : A ⊆ V := by
    intro x hx
    obtain ⟨i,_,xi⟩ := mem_biUnion.mp hx
    exact bfs_sub hu i xi
  have fan := short_prefix_fan free hu deg r10 rq (by omega) early wide narrow
  have down := fan_depth hu fan
  have out : ∀ v ∈ A, outN D V v ⊆ A ∪ W := by
    intro v va x hx
    exact puncture_succ ▸ puncture_step (k := a+1) free hu (by omega) va hx
  intro i i1 ik v vp x hx
  obtain ⟨j,jmax,xj⟩ := bfs_step free hu (a+2+i) (by omega) (by omega) v vp x hx
  have old : a+2<j := by
    by_contra! low
    by_cases zero : j=0
    · subst j; rw [bfs_zero,mem_singleton] at xj; subst x
      exact free u _ (by omega) (by omega) ((bfs_depth _ v vp).snoc hu (mem_outN.mp hx).2)
    by_cases eq : j=a+2
    · subst j
      exact free x (i+1) (by omega) (by omega)
        ((down i i1 x xj v vp).snoc (mem_outN.mp hx).1 (mem_outN.mp hx).2)
    have xa : x ∈ A := mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨by omega,by omega⟩,xj⟩
    obtain ⟨w,hw,n,nb,walk⟩ := escape_two free (by omega : 1 ≤ r) (by omega) rq av deg early out xa
    exact free x (n+i+1) (by omega) (by omega)
      ((walk.append (down i i1 w hw v vp)).snoc (mem_outN.mp hx).1 (mem_outN.mp hx).2)
  refine ⟨j-(a+2),by omega,by omega,?_⟩
  rw [show a+2+(j-(a+2))=j by omega]; exact xj

/-- Apply the padded first-layer law after a new BFS root, given access from
that root and the exclusion of heads below the restart. -/
theorem restart_floor {D : CH.Digraph} {V : Finset ℕ} {u q r a k g : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r3 : 3 ≤ r) (rq : r ≤ q) (k2 : 2 ≤ k) (kr : k + 1 ≤ r) (gw : g ∈ bfs D V u (a + 2))
    (ne : (bfs D V u (a + 3)).Nonempty) (narrow : (bfs D V u (a + 3)).card + 1 ≤ r)
    (seed : ∀ z ∈ bfs D V u (a + 3), D g z = true)
    (depth : ∀ i, 1 ≤ i → ∀ z ∈ bfs D V u (a + 2 + i), Walk D V g z i)
    (heads : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ bfs D V u (a + 2 + i), ∀ x ∈ outN D V v,
      ∃ j, 1 ≤ j ∧ j ≤ i + 1 ∧ x ∈ bfs D V u (a + 2 + j))
    (flat : ∀ i, 2 ≤ i → i < k → (bfs D V u (a + 2 + i)).card = r)
    (top : (bfs D V u (a + 2 + k)).card ≤ r) : r ≤ (bfs D V u (a+2+k+1)).card := by
  classical
  let L := bfs D V u
  let P := fun i => if i=0 then {g} else L (a+2+i)
  have shifted {i} (ip : 1 ≤ i) : P i=L (a+2+i) := by simp [P,show i ≠ 0 by omega]
  have psub : ∀ i, P i ⊆ V := by
    intro i; by_cases eq : i=0
    · subst i; simpa [P] using bfs_sub hu (a+2) gw
    · rw [shifted (by omega : 1 ≤ i)]; exact bfs_sub hu _
  obtain ⟨z,zt,clean⟩ := ExtPaddedSuffix.narrow_first_clean (P := P) (g := g)
    free psub (by omega) rq k2 kr (by rwa [shifted (by decide : 1 ≤ 1)])
    (by rw [shifted (by decide : 1 ≤ 1)]; exact Nat.le_of_succ_le narrow)
    (by rw [shifted (by decide : 1 ≤ 1)]; exact seed)
    (by intro i ik z zi; by_cases zero : i=0
        · subst i; have eq : z=g := by simpa [P] using zi
          exact eq ▸ .refl _
        · rw [shifted (by omega)] at zi; exact depth i (by omega) z zi)
    (fun i i2 ik => by rw [shifted (by omega)]; exact flat i i2 ik)
    (by rw [shifted (by omega)]; exact top)
    (by rw [shifted (by omega),shifted (by omega)]; exact bfs_disj _ _ (by omega))
    (fun _ _ _ v hv => deg v (psub _ hv))
    (by
      intro i i1 ik v vp x hx
      rw [shifted i1] at vp
      obtain ⟨j,j1,jm,xj⟩ := heads i i1 ik v vp x hx
      exact ⟨j,jm,by rwa [shifted j1]⟩)
    (by
      intro z zp
      rw [shifted (by omega)] at zp
      have eq : a+2+k=(a+2+(k-1))+1 := by omega
      rw [eq] at zp
      rw [shifted (by omega : 1 ≤ k-1)]
      exact ExtFlatTopTail.bfs_parent hu (by omega) zp)
  rw [shifted (by omega : 1 ≤ k+1)] at clean
  exact (deg z (psub _ zt)).trans (card_le_card clean)

/-- An actual BFS excursion followed by flats. Restart below the complete
wide-to-narrow pair. All old vertices before that pair are forbidden heads
by two-step access to the wide shell and the exact BFS predecessor walks. -/
theorem returned_suffix_floor {D : CH.Digraph} {V : Finset ℕ} {u q r a k : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r10 : 10 ≤ r) (rq : r ≤ q) (k2 : 2 ≤ k) (kr : k + 1 ≤ r)
    (range : a + 2 + k+1 ≤ q)
    (early : (puncture D V u (a + 1)).card ≤ 2 * r)
    (wide : (bfs D V u (a + 2)).card = q + 1)
    (ne : (bfs D V u (a + 3)).Nonempty) (narrow : (bfs D V u (a + 3)).card + 1 ≤ r)
    (flat : ∀ i, 2 ≤ i → i < k → (bfs D V u (a + 2 + i)).card = r)
    (top : (bfs D V u (a + 2 + k)).card ≤ r) : r ≤ (bfs D V u (a+2+k+1)).card := by
  classical
  let L := bfs D V u
  let W := L (a+2)
  have pos : W.Nonempty := card_pos.mp (by change 0<(bfs D V u (a+2)).card; omega)
  obtain ⟨g,gw⟩ := pos
  have fan := short_prefix_fan free hu deg r10 rq (by omega) early wide narrow
  have down := fan_depth hu fan
  exact restart_floor free hu deg (by omega) rq k2 kr gw ne narrow (fan g gw)
    (fun i hi => down i hi g gw) (suffix_heads free hu deg r10 rq range early wide narrow) flat top

#print axioms short_prefix_fan
#print axioms returned_suffix_floor
end LeanCH.BR.ExtReturnShield
