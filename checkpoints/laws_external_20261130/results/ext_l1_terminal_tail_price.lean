import checkpoints.laws_external_20261130.results.ext_l1_cycle_frame
import checkpoints.laws_external_20261130.results.ext_wide_segment
import checkpoints.laws_external_20261130.results.ext_capstone_degree

namespace LeanCH.BR.ExtL1TerminalTailPrice
open Finset BRq2 BRq3 ClaudeLawS6 ExtL1Cycle

/-- For a small top shell, enough tail rows supply a terminal segment
of exact size e+d. Each of its rows has an internal witness, and all
earlier rows lose at most r-d heads. -/
theorem tail_slice_order {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r B P e d : ℕ}
    (H : Window D V L q r B P) (height : B < P) (d1 : 1 ≤ d)
    (top : (L P).card = r + e) (small : (L P).card ≤ q)
    (tails : e + d ≤ (Tl D V L P).card) (ch : ExtRowInduction.CHdegAt q d) :
    q*d+1 ≤ (∑ i ∈ Ico B P,(L i).card)+(e+d)*d := by
  classical
  let T := Tl D V L P
  let U := (Ico B P).biUnion L
  have tn : T ⊆ L P := Tl_sub
  have tv := tn.trans (H.sub P)
  change e+d ≤ T.card at tails
  have tq : T.card ≤ q := (card_le_card tn).trans small
  obtain ⟨S,st,size,_,loss⟩ := ExtWideSegment.cheap_segment (by omega : 1 ≤ q)
    (H.free.mono_set tv) (by omega) (e+d) tails
  have keep (x : ℕ) (xs : x ∈ S) (y : ℕ) (yt : y ∈ T) (edge : D x y=true) : y ∈ S := by
    by_contra miss
    have yz : y ∈ outN D (T \ S) x := mem_outN.mpr ⟨mem_sdiff.mpr ⟨yt,miss⟩,edge⟩
    have one := Finset.single_le_sum (f := fun z => (outN D (T \ S) z).card)
      (fun _ _ => Nat.zero_le _) xs
    have more := card_pos.mpr ⟨y,yz⟩
    omega
  have sn := st.trans tn
  have uv : U ⊆ V := by
    intro x xu
    obtain ⟨i,_,xi⟩ := mem_biUnion.mp xu
    exact H.sub i xi
  have dis : Disjoint U S := by
    apply disjoint_left.mpr
    intro x xu xs
    obtain ⟨i,im,xi⟩ := mem_biUnion.mp xu
    exact disjoint_left.mp (H.disj i P (mem_Ico.mp im).2.ne) xi (sn xs)
  let Z := U ∪ S
  have zv : Z ⊆ V := union_subset uv (st.trans tv)
  have old (x : ℕ) (xu : x ∈ U) : d ≤ (outN D Z x).card := by
    obtain ⟨i,im,xi⟩ := mem_biUnion.mp xu
    obtain ⟨bi,ip⟩ := mem_Ico.mp im
    have split : outN D V x ⊆ outN D Z x ∪ (L P \ S) := by
      intro y yo
      obtain ⟨j,bj,ji,yj⟩ := H.step i bi ip.le x xi y yo
      by_cases jp : j=P
      · subst j
        by_cases ys : y ∈ S
        · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_right _ ys,(mem_outN.mp yo).2⟩)
        exact mem_union_right _ (mem_sdiff.mpr ⟨yj,ys⟩)
      have yu : y ∈ U := mem_biUnion.mpr ⟨j,mem_Ico.mpr ⟨bj,by omega⟩,yj⟩
      exact mem_union_left _ (mem_outN.mpr ⟨mem_union_left _ yu,(mem_outN.mp yo).2⟩)
    have pay := (H.quota i bi ip.le x xi).trans ((card_le_card split).trans (card_union_le _ _))
    have cut := card_sdiff_add_card_eq_card sn
    omega
  have fresh (x : ℕ) (xs : x ∈ S) : 1 ≤ (outN D Z x).card := by
    rcases ClaudeLawS6.GP.Tl_step (st xs) with ⟨y,yt,edge⟩ | ⟨xm,bad⟩
    · exact card_pos.mpr ⟨y,mem_outN.mpr ⟨mem_union_right U (keep x xs y yt edge),edge⟩⟩
    obtain ⟨y,yo,j,bj,jp,yj⟩ := H.tail_back height.le le_rfl xm bad
    have yu : y ∈ U := mem_biUnion.mpr ⟨j,mem_Ico.mpr ⟨bj,jp⟩,yj⟩
    exact card_pos.mpr ⟨y,mem_outN.mpr ⟨mem_union_left S yu,(mem_outN.mp yo).2⟩⟩
  have pos (x : ℕ) (xz : x ∈ Z) : 1 ≤ (outN D Z x).card :=
    (mem_union.mp xz).elim (fun xu => d1.trans (old x xu)) (fresh x)
  have ne := (card_pos.mp (by omega : 0<S.card)).mono (show S ⊆ Z from subset_union_right)
  have lower := BRsGen.deficiency_bound_of_size (d := d) (n := q*d+1)
    (fun F A hf hm hn => ch F A hn hm hf) (H.free.mono_set zv) pos ne
  have zero : ∑ x ∈ U, (d-(outN D Z x).card)=0 :=
    sum_eq_zero (fun x xu => Nat.sub_eq_zero_of_le (old x xu))
  have sum : ∑ x ∈ S, (d-(outN D Z x).card) ≤ (e+d)*(d-1) := by
    calc
      _ ≤ ∑ _x ∈ S, (d-1) := sum_le_sum (fun x xs => Nat.sub_le_sub_left (fresh x xs) _)
      _ = _ := by rw [sum_const_nat (fun _ _ => rfl),size]
  change q*d+1 ≤ (U ∪ S).card+∑ x ∈ U ∪ S, (d-(outN D Z x).card) at lower
  rw [card_union_of_disjoint dis,sum_union dis,zero,zero_add,size] at lower
  have order : U.card=∑ i ∈ Ico B P,(L i).card := card_biUnion (fun a _ b _ ab => H.disj a b ab)
  have balance : (e+d)+(e+d)*(d-1)=(e+d)*d := by
    rw [Nat.add_comm, ←Nat.mul_succ, show (d-1).succ=d by omega]
  omega

/-- A free-height bound requiring just the order of the earlier layers.
It applies even if those layers have different surpluses. -/
theorem tail_cap {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r B P h a e : ℕ}
    (H : Window D V L q r B P) (height : P = B + h) (h1 : 1 ≤ h)
    (scale : 2 * h ≤ r) (rich : h ≤ a + 1) (price : r + a + e+1 ≤ q)
    (top : (L P).card = r + e) (earlier : (∑ i ∈ Ico B P, (L i).card) ≤ h * r + a) :
    (Tl D V L P).card ≤ e+h := by
  by_contra! big
  have order := tail_slice_order (d := h+1) H (by omega) (by omega) top (by omega)
    (by omega) (ExtCapstoneDegree.capstone_degree (by omega) (by omega) (by omega))
  have outer : (r+a+e+1)*(h+1) ≤ q*(h+1) := Nat.mul_le_mul_right _ price
  have credit : (h-1)*h ≤ a*h := Nat.mul_le_mul_right _ (by omega)
  have pred : (h-1)*h+h=h*h := by
    rw [←Nat.succ_mul, show (h-1).succ=h by omega]
  nlinarith

/-- One extra prior positive unit pays for one further tail row. -/
theorem tail_cap_of_extra {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r B P h a e : ℕ}
    (H : Window D V L q r B P) (height : P = B + h) (h2 : 2 ≤ h) (hq : 2 * h - 5 ≤ q)
    (rich : h ≤ a) (price : r + a + e+1 ≤ q)
    (top : (L P).card = r + e) (earlier : (∑ i ∈ Ico B P, (L i).card) ≤ h * r + a) :
    (Tl D V L P).card+1 ≤ e+h := by
  by_contra! big
  have order := tail_slice_order (d := h) H (by omega) (by omega) top (by omega)
    (by omega) (ExtCapstoneDegree.capstone_degree (by omega) (by omega) hq)
  have outer : (r+a+e+1)*h ≤ q*h := Nat.mul_le_mul_right _ price
  have credit : h*h+a ≤ a*h+h := by
    obtain ⟨z,eq⟩ := Nat.exists_eq_add_of_le rich
    rw [eq]
    nlinarith [Nat.mul_le_mul_right z (by omega : 1 ≤ h)]
  nlinarith

#print axioms tail_slice_order
#print axioms tail_cap
#print axioms tail_cap_of_extra
end LeanCH.BR.ExtL1TerminalTailPrice
