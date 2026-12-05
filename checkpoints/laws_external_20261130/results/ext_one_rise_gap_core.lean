import checkpoints.laws_external_20261130.results.ext_one_rise_gap_return
import checkpoints.laws_external_20261130.results.ext_one_rise_gap

namespace LeanCH.BR.ExtOneRiseCore
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ExtReturnShield ClaudeLawS6 ExtTailVector
open ShapeClimbDead ShapeClimbX

/-- The degree-four completion leaves at least r−3 vertices in the closed core. -/
theorem core_four {D : CH.Digraph} {V : Finset ℕ} {u q r a : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r5 : 5 ≤ r) (rq : r ≤ q) (aq : a + 3 ≤ q) (wide : r ≤ (bfs D V u (a + 2)).card)
    (bill : (puncture D V u (a + 1)).card + ((bfs D V u (a + 2)).card + 4 - r) * 4 ≤ q * 4) :
    r-3 ≤ (Yc D V (bfs D V u) (a+2)).card := by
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
  have parts : (Yc D V L (a+2)).card+T.card=W.card := card_sdiff_add_card_eq_card Tl_sub
  change r-3 ≤ (Yc D V L (a+2)).card
  dsimp [h] at bound
  omega

/-- Degree-two completion counts the vertices of internal outdegree exactly one. -/
theorem degree_one_count {D : CH.Digraph} {C : Finset ℕ} {q : ℕ}
    (free : QFree D C q) (q2 : 2 ≤ q) (ne : C.Nonempty)
    (pos : ∀ v ∈ C, 1 ≤ (outN D C v).card) :
    2*q+1 ≤ C.card+(C.filter (fun v => (outN D C v).card=1)).card := by
  classical
  have ch := ExtCapstoneDegree.capstone_degree (d := 2) (q := q) (by decide) q2 (by omega)
  have lb := BRsGen.deficiency_bound_of_size (d := 2) (n := 2*q+1)
    (fun F A hf hm hn => by have := ch F A hn hm hf; omega) free pos ne
  rw [Finset.card_filter]
  have eq : (∑ v ∈ C, (if (outN D C v).card=1 then 1 else 0)) =
      ∑ v ∈ C, (2-(outN D C v).card) := by
    apply sum_congr rfl
    intro v hv
    have := pos v hv
    split <;> omega
  rwa [eq]

private theorem ancestor {D : CH.Digraph} {V : Finset ℕ} {u m j : ℕ} (hu : u ∈ V)
    (m1 : 1 ≤ m) (mj : m ≤ j) : ∀ v ∈ bfs D V u j, ∃ z ∈ bfs D V u m, Walk D V z v (j-m) := by
  induction j, mj using Nat.le_induction with
  | base => exact fun v hv => ⟨v,hv,by simpa using (Walk.refl (D := D) (W := V) v)⟩
  | succ i hi ih =>
    intro v hv
    obtain ⟨t,tm,edge⟩ := ExtFlatTopTail.bfs_parent hu (by omega) hv
    obtain ⟨z,zm,road⟩ := ih t tm
    exact ⟨z,zm,by simpa only [show i+1-m=i-m+1 by omega] using road.snoc (bfs_sub hu _ hv) edge⟩

/-- Either a closed acyclic slice or many degree-one donors in a closed
core protect vertices of the wide layer across an arbitrary later profile. -/
theorem core_discount {D : CH.Digraph} {V : Finset ℕ} {u q r a k p d h e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r5 : 5 ≤ r) (rq : r ≤ q) (ak : a + 3 ≤ k) (kq : k + 2 ≤ q)
    (wide : r ≤ (bfs D V u (a + 2)).card) (next : (bfs D V u (a + 3)).card ≤ r)
    (firstBill : (puncture D V u (a + 1)).card + ((bfs D V u (a + 2)).card + 4 - r) * 4 ≤ q * 4)
    (pd : p + d ≤ r) (range : p + (k - (a + 2)) + 1 ≤ q) (d1 : 1 ≤ d) (h1 : 1 ≤ h)
    (law : (p ≤ r - 3 ∧ QFree D (Yc D V (bfs D V u) (a + 2)) (bfs D V u (a + 2)).card) ∨
      ((bfs D V u (a + 3)).card + 1 ≤ r ∧ p + (bfs D V u (a + 2)).card ≤ 2 * q+1))
    (ns : (bfs D V u (k + 1)).card ≤ q) (hs : h ≤ (bfs D V u (k + 1)).card)
    (fit : (bfs D V u (k + 1)).card + d ≤ r + h) (ch : ExtRowInduction.CHdegAt q d)
    (bill : (puncture D V u k).card - p + h+h*(d - (e + 1)) ≤ q * d) :
    r ≤ (bfs D V u (k+2)).card+e := by
  classical
  let W := bfs D V u (a+2)
  let N := bfs D V u (a+3)
  let C := Yc D V (bfs D V u) (a+2)
  have cw : C ⊆ W := sdiff_subset
  have cv := cw.trans (bfs_sub hu _)
  have nc : N.card ≤ r := next
  have cap : r-3 ≤ C.card := core_four free hu deg r5 rq (by omega) wide firstBill
  have size := card_le_card cw
  have shield : ∃ H ⊆ C, H.card=p ∧ ∀ j, k ≤ j → j ≤ k+1 → ∀ v ∈ bfs D V u j, ∀ x ∈ H, D v x ≠ true := by
    rcases law with ⟨small,ac⟩ | ⟨low,space⟩
    · obtain ⟨H,hc,hp,blind⟩ := ExtFirstShellDiscount.protected_in_core free hu deg cw ac
        (by omega) size (small.trans cap) (fun _ vm => Yc_closed vm) next
      exact ⟨H,hc,hp,fun j jk js v hv => blind j (by omega) (by omega) v hv⟩
    let J := C.filter (fun v => (outN D C v).card=1)
    have inside (v : ℕ) (vc : v ∈ C) : outN D V v ⊆ outN D C v ∪ N := by
      intro x hx
      rcases mem_union.mp (Yc_closed vc hx) with xc | xn
      · exact mem_union_left _ (mem_outN.mpr ⟨xc,(mem_outN.mp hx).2⟩)
      · exact mem_union_right _ xn
    change N.card+1 ≤ r at low
    change p+W.card ≤ 2*q+1 at space
    have degree (v : ℕ) (vc : v ∈ C) : r ≤ (outN D C v).card+N.card :=
      (deg v (cv vc)).trans ((card_le_card (inside v vc)).trans (card_union_le _ _))
    have count := degree_one_count (free.mono_set cv) (by omega)
      (card_pos.mp (by omega)) (fun v vc => by have := degree v vc; omega)
    change 2*q+1 ≤ C.card+J.card at count
    obtain ⟨H,hj,hp⟩ := exists_subset_card_eq (by omega : p ≤ J.card)
    have hc : H ⊆ C := hj.trans (filter_subset _ _)
    refine ⟨H,hc,hp,?_⟩
    intro j jk js v vm x xm vx
    obtain ⟨z,zn,road⟩ := ancestor hu (by omega : 1 ≤ a+3) (by omega : a+3 ≤ j) v vm
    have fan : D x z=true := by
      by_contra miss
      have cut : outN D V x ⊆ outN D C x ∪ N.erase z := by
        intro y hy
        rcases mem_union.mp (inside x (hc xm) hy) with yc | yn
        · exact mem_union_left _ yc
        · exact mem_union_right _ (mem_erase.mpr ⟨fun eq => miss (eq ▸ (mem_outN.mp hy).2),yn⟩)
      have bound := (deg x (cv (hc xm))).trans ((card_le_card cut).trans (card_union_le _ _))
      rw [(mem_filter.mp (hj xm)).2,card_erase_of_mem zn] at bound
      change r ≤ 1+(N.card-1) at bound
      have := card_pos.mpr (show N.Nonempty from ⟨z,zn⟩)
      omega
    have xv : Walk D V x v ((j-(a+3))+1) := .step (bfs_sub hu _ zn) fan road
    exact free x _ (by omega) (by omega) (xv.snoc (cv (hc xm)) vx)
  obtain ⟨H,hc,hp,blind⟩ := shield
  exact ExtFirstShellDiscount.shielded_floor free hu deg kq (by omega) d1 h1
    (fun x hx => mem_biUnion.mpr ⟨a+2,mem_Icc.mpr ⟨by omega,by omega⟩,cw (hc hx)⟩)
    hp blind ns hs fit ch bill

#print axioms degree_one_count
#print axioms core_discount
end LeanCH.BR.ExtOneRiseCore
