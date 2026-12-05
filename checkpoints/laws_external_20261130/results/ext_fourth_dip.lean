import checkpoints.laws_external_20261130.results.ext_three_shell_fan
import LeanCH.BR.BRDeficiencyCompletion

/-! A single terminal back head allows a marked degree-three completion. -/
namespace LeanCH.BR.ExtFourthDip
open Finset BRq2 BRq3
open ExtTightDipAndWindow (bfs bfs_sub bfs_step bfs_depth)

private theorem high_capacity {F : CH.Digraph} {W J : Finset ℕ} {q r b : ℕ}
    (hq : 1 ≤ q) (free : QFree F W q) (reg : ∀ v ∈ W, 3 ≤ (outN F W v).card)
    (sub : J ⊆ W) (high : ∀ v ∈ J, r ≤ (outN F W v).card)
    (size : W.card ≤ 3 * (q - 1) + 1 + (b + 5)) :
    J.card*(r-3) ≤ W.card*(b+2) := by
  classical
  have incoming : ∀ z ∈ W, (BR45.inN F W z).card ≤ b+5 := by
    intro z hz
    have sub' : BR45.inN F W z ⊆ W \ ball F W z (q-1) := by
      intro x hx
      obtain ⟨xw,xz⟩ := BR45.mem_inN.mp hx
      exact mem_sdiff.mpr ⟨xw,fun xb => no_back_arc free hz xb (by omega) xz⟩
    have h := card_le_card sub'
    rw [card_sdiff_of_subset ball_subset] at h
    have := BR45.ball_of_min (BRq3.ball_all q hq) free reg z hz
    omega
  let surplus := fun v => (outN F W v).card-3
  have hlo : J.card*(r-3) ≤ ∑ v ∈ W, surplus v := by
    calc
      J.card*(r-3) = ∑ _v ∈ J, (r-3) := (sum_const_nat (fun _ _ => rfl)).symm
      _ ≤ ∑ v ∈ J, surplus v := sum_le_sum (fun v hv => Nat.sub_le_sub_right (high v hv) 3)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (by intros; omega)
  have heq : (∑ v ∈ W, surplus v) + W.card*3 = ∑ v ∈ W, (outN F W v).card := by
    have hc : (∑ _v ∈ W, 3) = W.card*3 := sum_const_nat (fun _ _ => rfl)
    rw [← hc, ← sum_add_distrib]
    exact sum_congr rfl (fun v hv => Nat.sub_add_cancel (reg v hv))
  have hcap : (∑ v ∈ W, (outN F W v).card) ≤ W.card*(b+5) := by
    calc
      _ = ∑ v ∈ W, (BR45.inN F W v).card := Compose.ThinRigid.sum_out_eq_sum_in F W
      _ ≤ ∑ _v ∈ W, (b+5) := sum_le_sum incoming
      _ = _ := sum_const_nat (fun _ _ => rfl)
  have h := show W.card*(b+5) = W.card*(b+2)+W.card*3 by ring
  omega

/-- A single row of positive internal degree costs at most two additional vertices. -/
theorem one_shortage_budget {D : CH.Digraph} {W H : Finset ℕ} {q r b z : ℕ}
    (hr : 3 ≤ r) (rq : r ≤ q) (free : QFree D W q) (zw : z ∈ W)
    (zpos : 1 ≤ (outN D W z).card) (other : ∀ v ∈ W, v ≠ z → 3 ≤ (outN D W v).card)
    (hs : H ⊆ W) (high : ∀ v ∈ H, r ≤ (outN D W v).card)
    (hsize : 2 * r ≤ H.card) (wsize : W.card + (3 - (outN D W z).card) ≤ 3 * r + b+3)
    (threshold : (3 * r + b+3) * (b + 2) < (2 * r) * (r - 3)) : False := by
  classical
  have hmin : ∀ v ∈ W, 1 ≤ (outN D W v).card := by
    intro v hv
    by_cases e : v=z
    · exact e ▸ zpos
    · have := other v hv e
      omega
  obtain ⟨F,U,freeU,reg,card,_,_,_,marked⟩ :=
    BRsGen.exists_deficiency_completion_marked (d := 3) free hmin
  obtain ⟨J,jsub,jlarge,jhigh,_⟩ := marked H r hs high
  have hz : ∑ v ∈ W.erase z, (3 - (outN D W v).card) = 0 := by
    apply sum_eq_zero
    intro v hv
    have h := mem_erase.mp hv
    exact Nat.sub_eq_zero_of_le (other v h.2 h.1)
  have hcost := add_sum_erase W (fun v => 3-(outN D W v).card) zw
  have usize : U.card ≤ 3*r+b+3 := by omega
  have cap := high_capacity (b := b) (by omega) freeU reg jsub jhigh (by omega)
  have lhs := Nat.mul_le_mul_right (r-3) (hsize.trans jlarge)
  have rhs := Nat.mul_le_mul_right (b+2) usize
  omega

theorem one_shortage_impossible {D : CH.Digraph} {W H : Finset ℕ} {q r b z : ℕ}
    (hr : 3 ≤ r) (rq : r ≤ q) (free : QFree D W q) (zw : z ∈ W)
    (zpos : 1 ≤ (outN D W z).card) (other : ∀ v ∈ W, v ≠ z → 3 ≤ (outN D W v).card)
    (hs : H ⊆ W) (high : ∀ v ∈ H, r ≤ (outN D W v).card)
    (hsize : 2 * r ≤ H.card) (wsize : W.card ≤ 3 * r + b+1)
    (threshold : (3 * r + b+3) * (b + 2) < (2 * r) * (r - 3)) : False :=
  one_shortage_budget hr rq free zw zpos other hs high hsize (by omega) threshold

/-- Fourth shell with a two-unit deficit: a back head is impossible. -/
theorem fourth_dip_leak {D : CH.Digraph} {V : Finset ℕ} {q r b a t u : ℕ}
    (hr : 5 ≤ r) (rq : r ≤ q) (free : QFree D V q) (hu : u ∈ V)
    (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (lower : 2 * r ≤ (bfs D V u 1).card + (bfs D V u 2).card)
    (upper : (bfs D V u 1).card + (bfs D V u 2).card + (bfs D V u 3).card ≤ 3 * r + b)
    (dip : (bfs D V u 4).card + 2 ≤ r) (ne : (bfs D V u 4).Nonempty)
    (tpos : 1 ≤ t) (fit : b + 1 + (3 - t) ≤ a + 3)
    (threshold : (3 * r + a+3) * (a + 2) < (2 * r) * (r - 3)) :
    ∃ z ∈ bfs D V u 4, (outN D V z \ bfs D V u 5).card < t ∧ r < (bfs D V u 5).card + t := by
  classical
  let L := bfs D V u
  let H := L 1 ∪ L 2
  let U := H ∪ L 3
  let N := L 4
  have incl : U ⊆ V := union_subset (union_subset (bfs_sub hu 1) (bfs_sub hu 2)) (bfs_sub hu 3)
  have h12 : H.card = (L 1).card + (L 2).card :=
    card_union_of_disjoint (ExtTightDipAndWindow.bfs_disj 1 2 (by decide))
  have h123 : U.card = H.card + (L 3).card :=
    card_union_of_disjoint (disjoint_union_left.mpr
      ⟨ExtTightDipAndWindow.bfs_disj 1 3 (by decide),ExtTightDipAndWindow.bfs_disj 2 3 (by decide)⟩)
  have sep : Disjoint U N := disjoint_union_left.mpr ⟨disjoint_union_left.mpr
    ⟨ExtTightDipAndWindow.bfs_disj 1 4 (by decide),ExtTightDipAndWindow.bfs_disj 2 4 (by decide)⟩,
    ExtTightDipAndWindow.bfs_disj 3 4 (by decide)⟩
  have place {i v x : ℕ} (i1 : 1 ≤ i) (i4 : i ≤ 4) (vi : v ∈ L i) (hx : x ∈ outN D V v) :
      ∃ j, 1 ≤ j ∧ j ≤ i+1 ∧ x ∈ L j := by
    obtain ⟨j,hj,xj⟩ := bfs_step free hu i i1 (by omega) v vi x hx
    refine ⟨j,?_,hj,xj⟩
    by_contra! h
    have e : j=0 := by omega
    subst j
    have eq := BRq3.walk_zero (bfs_depth 0 x xj)
    have w := bfs_depth i v vi
    rw [eq] at w
    exact free x (i+1) (by omega) (by omega) (w.snoc (mem_outN.mp hx).1 (mem_outN.mp hx).2)
  have inU {j x : ℕ} (h1 : 1 ≤ j) (h3 : j ≤ 3) (xj : x ∈ L j) : x ∈ U := by
    have e : j=1 ∨ j=2 ∨ j=3 := by omega
    rcases e with rfl | rfl | rfl
    · exact mem_union_left _ (mem_union_left _ xj)
    · exact mem_union_left _ (mem_union_right _ xj)
    · exact mem_union_right _ xj
  have hIndex {x : ℕ} (h : x ∈ H) : ∃ i, 1 ≤ i ∧ i ≤ 2 ∧ x ∈ L i := by
    rcases mem_union.mp h with a | b'
    · exact ⟨1,by decide,by decide,a⟩
    · exact ⟨2,by decide,by decide,b'⟩
  change 2*r ≤ (L 1).card + (L 2).card at lower
  change (L 1).card + (L 2).card + (L 3).card ≤ 3*r+b at upper
  change N.card+2 ≤ r at dip
  have few (z) (zn : z ∈ N) : (outN D U z).card < t := by
    by_contra! many
    let W := insert z U
    have us : U ⊆ W := subset_insert _ _
    have zu : z ∉ U := fun h => disjoint_left.mp sep h zn
    have wv : W ⊆ V := insert_subset (bfs_sub hu 4 zn) incl
    have wc : W.card = U.card+1 := card_insert_of_notMem zu
    have high : ∀ h ∈ H, r ≤ (outN D W h).card := by
      intro h hh
      have hU : h ∈ U := mem_union_left _ hh
      refine (deg h (incl hU)).trans (card_le_card ?_)
      intro x hx
      obtain ⟨i,hi,hi2,ith⟩ := hIndex hh
      obtain ⟨j,h1,hj,xj⟩ := place hi (by omega) ith hx
      exact mem_outN.mpr ⟨us (inU h1 (by omega) xj),(mem_outN.mp hx).2⟩
    have other : ∀ v ∈ W, v ≠ z → 3 ≤ (outN D W v).card := by
      intro v vw vn
      have vu : v ∈ U := (mem_insert.mp vw).resolve_left vn
      have idx : ∃ i, 1 ≤ i ∧ i ≤ 3 ∧ v ∈ L i := by
        rcases mem_union.mp vu with h | h
        · obtain ⟨i,hi,hi2,iv⟩ := hIndex h
          exact ⟨i,hi,by omega,iv⟩
        · exact ⟨3,by decide,le_rfl,h⟩
      obtain ⟨i,ii,i3,iv⟩ := idx
      have keep : outN D V v \ N.erase z ⊆ outN D W v := by
        intro x hx
        obtain ⟨xa,xmiss⟩ := mem_sdiff.mp hx
        obtain ⟨j,j1,ji,xj⟩ := place ii (by omega) iv xa
        refine mem_outN.mpr ⟨?_,(mem_outN.mp xa).2⟩
        by_cases ej : j=4
        · subst j
          by_cases xz : x=z
          · exact mem_insert.mpr (Or.inl xz)
          · exact (xmiss (mem_erase.mpr ⟨xz,xj⟩)).elim
        · exact us (inU j1 (by omega) xj)
      have h := card_le_card keep
      have hc := card_le_card_sdiff_add_card (s := outN D V v) (t := N.erase z)
      have he := card_erase_of_mem zn
      have hd := deg v (incl vu)
      omega
    have cardmon := card_le_card (BR45.outN_mono (D := D) us z)
    have zpos : 1 ≤ (outN D W z).card := by omega
    exact one_shortage_budget (b := a) (by omega) rq (free.mono_set wv) (mem_insert_self _ _) zpos other
      (subset_trans subset_union_left us) high (by omega) (by omega) threshold
  obtain ⟨z,zn,sink⟩ := BRq3.exists_sink (free.mono_set (bfs_sub hu 4)) ne (by change N.card ≤ q; omega)
  have leak : outN D V z \ L 5 ⊆ outN D U z := by
    intro x hx
    obtain ⟨xa,x5⟩ := mem_sdiff.mp hx
    obtain ⟨j,j1,j5,xj⟩ := place (by decide : 1 ≤ 4) le_rfl zn xa
    by_cases jtop : j=5
    · exact (x5 (jtop ▸ xj)).elim
    by_cases j4 : j=4
    · exact (sink x (j4 ▸ xj) (mem_outN.mp xa).2).elim
    exact mem_outN.mpr ⟨inU j1 (by omega) xj,(mem_outN.mp xa).2⟩
  have hl := (card_le_card leak).trans_lt (few z zn)
  have hd := deg z (bfs_sub hu 4 zn)
  have hc := card_le_card_sdiff_add_card (s := outN D V z) (t := L 5)
  exact ⟨z,zn,hl,show r < (L 5).card+t by omega⟩

theorem fourth_dip_clean {D : CH.Digraph} {V : Finset ℕ} {q r b u : ℕ}
    (hr : 5 ≤ r) (rq : r ≤ q) (free : QFree D V q) (hu : u ∈ V)
    (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (lower : 2 * r ≤ (bfs D V u 1).card + (bfs D V u 2).card)
    (upper : (bfs D V u 1).card + (bfs D V u 2).card + (bfs D V u 3).card ≤ 3 * r + b)
    (dip : (bfs D V u 4).card + 2 ≤ r) (ne : (bfs D V u 4).Nonempty)
    (threshold : (3 * r + b+3) * (b + 2) < (2 * r) * (r - 3)) :
    ∃ z ∈ bfs D V u 4, outN D V z ⊆ bfs D V u 5 ∧ r ≤ (bfs D V u 5).card := by
  obtain ⟨z,zn,h,hsize⟩ := fourth_dip_leak (a := b) (t := 1) hr rq free hu deg lower upper dip ne
    (by decide) (by omega) threshold
  have he : outN D V z \ bfs D V u 5 = ∅ := card_eq_zero.mp (by omega)
  exact ⟨z,zn,Finset.sdiff_eq_empty_iff_subset.mp he,by omega⟩

theorem two_excess_threshold {r : ℕ} (hr : 11 ≤ r) :
    (3*r+2+3)*(2+2) < (2*r)*(r-3) := by
  have h := Nat.mul_le_mul_right r hr
  have e : r-3+3=r := by omega
  nlinarith [congrArg (fun a : ℕ => r*a) e]

theorem three_excess_threshold {r : ℕ} (hr : 12 ≤ r) :
    (3*r+3+3)*(3+2) < (2*r)*(r-3) := by
  have h := Nat.mul_le_mul_right r hr
  have e : r-3+3=r := by omega
  nlinarith [congrArg (fun a : ℕ => r*a) e]

theorem two_excess_one_leak {r : ℕ} (hr : 9 ≤ r) :
    (3*r+1+3)*(1+2) < (2*r)*(r-3) := by
  have h := Nat.mul_le_mul_right r hr
  have e : r-3+3=r := by omega
  nlinarith [congrArg (fun a : ℕ => r*a) e]

#print axioms fourth_dip_leak
#print axioms two_excess_one_leak
#print axioms one_shortage_impossible
#print axioms fourth_dip_clean
#print axioms two_excess_threshold
#print axioms three_excess_threshold
end LeanCH.BR.ExtFourthDip
