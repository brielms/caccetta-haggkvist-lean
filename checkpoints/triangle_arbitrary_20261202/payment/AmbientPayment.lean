import checkpoints.triangle_arbitrary_20261202.payment.FloorDescent
import checkpoints.triangle_arbitrary_20261202.payment.MarkedPayment

namespace CH.TrianglePayment.Alternating
open Finset CH.CompromiseSeven CH.CompromiseWeighted CH.CompromiseGeneric CH.CompromiseGeneric.MaxRoot
open CH.CompromiseGeneric.WeightedSeymour CH.CompromiseGame CH.CompromiseGeneric.RowReplacement
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

/-- The positive marks of balanced full rows contain an actual arc as
soon as a positive row has an outgoing edge. The host may be reducible. -/
theorem positive_arc (p : V → ℝ) (nn : ∀u,0 ≤ p u)
    (bal : ∀x,incomingMass (outN A) p x = incomingMass (second A) p x)
    (full : ∀u,0<p u → second A u = neutral A u) {v h : V} (pv : 0<p v) (vh : A v h) :
    ∃u b,0<p u ∧ 0<p b ∧ A u b := by
  obtain ⟨u,pu,reach⟩ := transfer_support (outN A) (second A) p nn (fun x => (bal x).le) pv
    ((mem_outN ..).mpr vh)
  have vu : v≠u := by rintro rfl; exact ((mem_second ..).mp reach).2.1 vh
  by_cases uv : A u v
  · exact ⟨u,v,pu,pv,uv⟩
  by_cases back : A v u
  · exact ⟨v,u,pv,pu,back⟩
  have neutralV : v∈second A u := (full u pu).symm ▸ (neutral_iff ..).mpr ⟨vu,back,uv⟩
  obtain ⟨a,pa,av⟩ := transfer_support (second A) (outN A) p nn (fun x => (bal x).ge) pu neutralV
  exact ⟨a,v,pa,pv,(mem_outN ..).mp av⟩

/-- Drop the floor with one switched arc, or find a nonempty set of full
floor vertices and one probability distribution on them for which a
strict two-step surplus of exactly t+1 lies outside the set. Paths are
in the entire ambient graph. Every retained row balances exactly. -/
theorem lower_floor_or_original_support [Nonempty V] {d t : ℕ} (g : Regular A d) (dp : 0<d)
    (order : Fintype.card V+t = 3*d) (floor : ∀u,d ≤ (inN A u).card+t+1) :
    (∃u b x,A u b ∧ Regular (replace A u b x) d ∧ (inN (replace A u b x) b).card+t+1<d) ∨
    ∃p∈simplex,(∀x,incomingMass (outN A) p x = incomingMass (neutral A) p x) ∧
      (∀u,0<p u → (inN A u).card+t+1 = d ∧ second A u = neutral A u) ∧
      ∃K : Finset V,K.Nonempty ∧ (∀u,u∈K ↔ 0<p u ∧ ∃y,0<p y ∧ A u y) ∧
      ∃q : K → ℝ,q∈simplex ∧
        let first (x : V) := ∑u : K,if A x u then q u else 0
        let next (x : V) := ∑u : K,if u.val∈second A x then q u else 0
        let entered (x : V) := ∑u : K,if A u x then q u else 0
        (∀u : K,0<q u → ∀y,0<p y → y∉K → A u y) ∧
        (∀u : K,∀x,u.val∈second A x ↔ x∈neutral A u.val) ∧
        (∀y,0<p y → y∉K → ∀x,A y x → p x=0 ∧ first x=0 ∧ entered x+next x=1) ∧
        (∀y,0<p y → y∉K → (univ.filter (fun z => 0<p z ∧ z∉K)).card ≤
          ((outN A y).filter (fun x => 0<next x)).card) ∧
        (∀x,0<p x → next x = first x) ∧
          (∑x∈univ\K,next x) = (∑x∈univ\K,first x)+((t:ℝ)+1) ∧
          (∑x∈univ.filter (fun y => p y=0),next x) =
            (∑x∈univ.filter (fun y => p y=0),first x)+((t:ℝ)+1) ∧
          ∃x,p x=0 ∧ first x<next x := by
  classical
  have parts (u : V) : 1+d+(neutral A u).card+(inN A u).card+t = 3*d := by
    obtain ⟨e,f⟩ := partition_sizes (fun x h => g.digon x x h h) g.digon u
    rw [g.degree] at e; omega
  have small (u : V) : (neutral A u).card ≤ (outN A u).card := by
    rw [g.degree]; have := parts u; have := floor u; omega
  have sub := second_subset_neutral g.triangle
  obtain ⟨p,hp,bal,good⟩ := equality_distribution A g.digon (fun u => (card_le_card (sub u)).trans (small u))
  have full (u : V) (pu : 0<p u) : second A u = neutral A u :=
    eq_of_subset_of_card_le (sub u) ((good u pu).symm ▸ small u)
  have tight (u : V) (pu : 0<p u) : (inN A u).card+t+1 = d := by
    have e := good u pu; rw [full u pu,g.degree] at e; have := parts u; omega
  obtain ⟨v,_,pv⟩ := (sum_pos_iff_of_nonneg (s:=(univ:Finset V)) (fun x _ => hp.1 x)).mp
    (show 0<∑x,p x by rw [hp.2]; norm_num)
  obtain ⟨h,vh⟩ := card_pos.mp (show 0<(outN A v).card by rw [g.degree]; exact dp)
  obtain ⟨a,b,pa,pb,ab⟩ := positive_arc p hp.1 bal full pv ((mem_outN ..).mp vh)
  rcases lower_floor_or_reverse_full g ((inN A b).card) with descend|back
  · obtain ⟨u,b',x,_,ub,reg,smaller⟩ := descend
    exact Or.inl ⟨u,b',x,ub,reg,by have := tight b pb; omega⟩
  right
  let K := univ.filter fun u => 0<p u ∧ ∃y,0<p y ∧ A u y
  have mk u : u∈K ↔ 0<p u ∧ ∃y,0<p y ∧ A u y := by simp [K]
  have kn : K.Nonempty := ⟨a,(mk a).mpr ⟨pa,b,pb,ab⟩⟩
  let : Nonempty K := ⟨⟨kn.choose,kn.choose_spec⟩⟩
  let E (x y : K) := A x y
  have nrow (x : K) : neutral E x = univ.filter (fun y : K => x.val∈neutral A y.val) := by
    ext y; simp only [mem_filter,mem_univ,true_and,neutral_iff,E,ne_eq,Subtype.ext_iff]; grind
  have eqP x : incomingMass (outN A) p x = incomingMass (neutral A) p x := by
    rw [bal,incomingMass,incomingMass,sum_filter,sum_filter]
    apply sum_congr rfl
    intro u _
    by_cases pu : 0<p u
    · simp [full u pu]
    · have zero := le_antisymm (le_of_not_gt pu) (hp.1 u); simp [zero]
  have keep (x : K) : (∑u∈K,if A u x then p u else 0) = ∑u,if A u x then p u else 0 := by
      apply sum_subset (subset_univ _)
      intro u _ miss
      by_cases ux : A u x
      · have pn : ¬0<p u := fun pu => miss ((mk u).mpr ⟨pu,x,((mk x).mp x.2).1,ux⟩)
        simp [le_antisymm (le_of_not_gt pn) (hp.1 u)]
      · simp [ux]
  have parentEq (x : K) : inWeight E (fun y : K => p y) x = ∑u,if x.val∈neutral A u then p u else 0 := by
    have eq := eqP x.val
    simp only [incomingMass,sum_filter,mem_outN] at eq
    simp only [mass,sum_filter,inWeight,inN,E]
    rw [sum_coe_sort K (fun y => if A y x then p y else 0),keep,eq]
  have neutralEq (x : K) : mass (fun y : K => p y) (neutral E x) = ∑u∈K,if x.val∈neutral A u then p u else 0 := by
    simp only [mass,nrow,sum_filter]
    exact sum_coe_sort K (fun y => if x.val∈neutral A y then p y else 0)
  let H (x y : K) := E y x
  have neuH (x : K) : neutral H x = neutral E x := by ext y; simp only [neutral_iff,H]; tauto
  have paid (x : K) : mass (fun y : K => p y) (neutral H x) ≤ outWeight H (fun y : K => p y) x := by
    rw [neuH]
    change mass _ (neutral E x) ≤ inWeight E _ x
    rw [neutralEq,parentEq]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun u _ _ => by split_ifs; exact hp.1 u; rfl)
  obtain ⟨q,hq,qbal,_,touch⟩ := turn (A:=H) (fun _ _ => g.digon _ _) (fun _ _ _ h j => g.triangle _ _ _ j h)
    (fun u : K => p u) (fun u => ((mk u).mp u.2).1) paid
  have contact (u : K) (qu : 0<q u) (y : V) (py : 0<p y) (omitted : y∉K) : A u y := by
    by_contra miss
    have noHead (z : V) (pz : 0<p z) : ¬A y z := fun yz => omitted ((mk y).mpr ⟨py,z,pz,yz⟩)
    have neutralY : u.val∈neutral A y := (neutral_iff ..).mpr
      ⟨fun e => omitted (e ▸ u.2),miss,noHead u ((mk u).mp u.2).1⟩
    have eq := (touch u qu).2
    rw [neuH] at eq
    change inWeight E (fun j : K => p j) u = mass (fun j : K => p j) (neutral E u) at eq
    rw [parentEq,neutralEq] at eq
    have bound := sum_le_sum_of_subset_of_nonneg (s:=insert y K) (t:=univ)
      (f:=fun z => if u.val∈neutral A z then p z else 0) (subset_univ _) (fun z _ _ => by split_ifs; exact hp.1 z; rfl)
    rw [sum_insert omitted,ite_eq_left neutralY] at bound
    linarith
  have flip (u : K) (x : V) : u.val∈second A x ↔ x∈neutral A u.val := by
    obtain ⟨_,b',pos,ub⟩ := (mk u).mp u.2
    have sameDeg : (inN A b').card = (inN A b).card := by have := tight b' pos; have := tight b pb; omega
    have n : u.val∈neutral A x ↔ x∈neutral A u.val := by simp only [neutral_iff]; grind
    exact ⟨fun h => n.mp (sub x h),fun h => back _ _ sameDeg ub _ (n.mpr h)⟩
  let first (x : V) := ∑u : K,if A x u then q u else 0
  let next (x : V) := ∑u : K,if u.val∈second A x then q u else 0
  have eq (x : V) (hx : x∈K) : next x = first x := by
    have h := (qbal ⟨x,hx⟩).symm
    rw [neuH] at h
    change mass q (neutral E ⟨x,hx⟩) = outWeight E q ⟨x,hx⟩ at h
    simpa only [mass,nrow,sum_filter,outWeight,outN,E,next,first,flip] using h
  have row (u : K) : (∑x,if u.val∈second A x then q u else 0) =
      (∑x,if A x u then q u else 0)+((t:ℝ)+1)*q u := by
    have cx := tight u ((mk u).mp u.2).1
    have px := parts u
    have card : ((neutral A u.val).card:ℝ) = (inN A u.val).card+((t:ℝ)+1) :=
      by exact_mod_cast (show (neutral A u.val).card = (inN A u.val).card+(t+1) by omega)
    have num : (univ.filter fun x => x∈neutral A u.val) = neutral A u.val := by ext; simp
    have inc : (univ.filter fun x => A x u) = inN A u.val := rfl
    simp only [flip,←sum_filter,num,inc,sum_const,nsmul_eq_mul,card,add_mul]
  have total : (∑x,next x) = (∑x,first x)+((t:ℝ)+1) := by
    have e := sum_congr (s₁:=(univ:Finset K)) rfl (fun u _ => row u)
    rw [sum_comm (f:=fun u x => if u.val∈second A x then q u else 0)] at e
    simpa only [sum_add_distrib,sum_comm (f:=fun u x => if A x u.val then q u else 0),
      ←mul_sum,hq.2,mul_one,next,first] using e
  have inside := sum_congr (s₁:=K) rfl eq
  have exterior : (∑x∈univ\K,next x) = (∑x∈univ\K,first x)+((t:ℝ)+1) := by
    linarith [sum_sdiff (f:=next) (subset_univ K),sum_sdiff (f:=first) (subset_univ K)]
  let entered (x : V) := ∑u : K,if A u x then q u else 0
  have headPay y (py : 0<p y) (omitY : y∉K) x (yx : A y x) :
      p x=0 ∧ first x=0 ∧ entered x+next x=1 := by
    have px : p x=0 := le_antisymm (le_of_not_gt (fun h => omitY ((mk y).mpr ⟨py,x,h,yx⟩))) (hp.1 x)
    have noArc (u : K) (qu : 0<q u) : ¬A x u := g.triangle _ _ _ (contact u qu y py omitY) yx
    refine ⟨px,sum_eq_zero (fun u _ => ?_),?_⟩
    · by_cases qu : 0<q u
      · exact ite_eq_right (noArc u qu)
      · simp [le_antisymm (le_of_not_gt qu) (hq.1 u)]
    · change (∑u : K,if A u x then q u else 0)+(∑u : K,if u.val∈second A x then q u else 0)=1
      rw [←sum_add_distrib,←hq.2]
      apply sum_congr rfl
      intro u _
      by_cases qu : 0<q u
      · have ne : x≠u.val := by rintro rfl; exact ((mk u).mp u.2).1.ne' px
        by_cases edge : A u x <;> simp [flip,neutral_iff,ne,noArc u qu,edge]
      · simp [le_antisymm (le_of_not_gt qu) (hq.1 u)]
  have many y (py : 0<p y) (omitY : y∉K) : (univ.filter (fun z => 0<p z ∧ z∉K)).card ≤
      ((outN A y).filter (fun x => 0<next x)).card := by
    obtain ⟨u,_,qu⟩ := (sum_pos_iff_of_nonneg (s:=(univ:Finset K)) (fun z _ => hq.1 z)).mp
      (show 0<∑z,q z by rw [hq.2]; norm_num)
    have low : univ.filter (fun z => 0<p z ∧ z∉K) ⊆ outN A u.val \ outN A y := by
      intro z hz
      obtain ⟨pz,oz⟩ := (mem_filter.mp hz).2
      exact mem_sdiff.mpr ⟨(mem_outN ..).mpr (contact u qu z pz oz),
        fun hit => omitY ((mk y).mpr ⟨py,z,pz,(mem_outN ..).mp hit⟩)⟩
    have high : outN A y \ outN A u.val ⊆ (outN A y).filter (fun x => 0<next x) := by
      intro x hx
      obtain ⟨yx,ux⟩ := mem_sdiff.mp hx
      have noXU := g.triangle _ _ _ (contact u qu y py omitY) ((mem_outN ..).mp yx)
      have ne : x≠u.val := by rintro rfl; exact g.digon _ _ (contact u qu y py omitY) ((mem_outN ..).mp yx)
      have hit := (flip u x).mpr ((neutral_iff ..).mpr ⟨ne,noXU,fun h => ux ((mem_outN ..).mpr h)⟩)
      refine mem_filter.mpr ⟨yx,?_⟩
      apply (sum_pos_iff_of_nonneg (s:=(univ:Finset K)) (f:=fun z => if z.val∈second A x then q z else 0)
        (fun z _ => by split_ifs; exact hq.1 z; rfl)).mpr
      exact ⟨u,mem_univ _,by simpa [hit] using qu⟩
    have one := card_sdiff_add_card_inter (outN A y) (outN A u.val)
    have two := card_sdiff_add_card_inter (outN A u.val) (outN A y)
    rw [inter_comm] at two
    rw [g.degree] at one two
    have lower := card_le_card low
    have upper := card_le_card high
    omega
  have old (x : V) (px : 0<p x) : next x = first x := by
    by_cases hx : x∈K
    · exact eq x hx
    apply sum_congr rfl
    intro u _
    have noHead : ¬A x u := fun xu => hx ((mk x).mpr ⟨px,u,((mk u).mp u.2).1,xu⟩)
    by_cases qu : 0<q u
    · have noNeu : x∉neutral A u.val := fun n => ((neutral_iff ..).mp n).2.2 (contact u qu x px hx)
      simp [flip,noNeu,noHead]
    · have zero := le_antisymm (le_of_not_gt qu) (hq.1 u); simp [zero]
  let S := univ.filter (fun x => 0<p x)
  have memS x : x∈S ↔ 0<p x := by simp [S]
  have outS : univ\S = univ.filter (fun x => p x=0) := by
    ext x; simp only [mem_sdiff,mem_univ,true_and,memS,mem_filter,not_lt]
    exact ⟨fun h => h.antisymm (hp.1 x),fun h => h.le⟩
  have onS := sum_congr (s₁:=S) rfl (fun x hx => old x ((memS x).mp hx))
  have outside : (∑x∈univ\S,next x) = (∑x∈univ\S,first x)+((t:ℝ)+1) := by
    linarith [sum_sdiff (f:=next) (subset_univ S),sum_sdiff (f:=first) (subset_univ S)]
  rw [outS] at outside
  refine ⟨p,hp,eqP,fun u pu => ⟨tight u pu,full u pu⟩,K,kn,mk,q,hq,contact,flip,headPay,many,old,exterior,outside,?_⟩
  by_contra! no
  have bound := sum_le_sum (s:=univ.filter (fun x => p x=0)) (fun u hu => no u (mem_filter.mp hu).2)
  linarith [Nat.cast_nonneg (α:=ℝ) t]

/-- The exterior witness is outside the retained set of tight marks. -/
theorem lower_floor_or_ambient_payment [Nonempty V] {d t : ℕ} (g : Regular A d) (dp : 0<d)
    (order : Fintype.card V+t = 3*d) (floor : ∀u,d ≤ (inN A u).card+t+1) :
    (∃u b x,A u b ∧ Regular (replace A u b x) d ∧ (inN (replace A u b x) b).card+t+1<d) ∨
    ∃K : Finset V,K.Nonempty ∧ (∀u∈K,(inN A u).card+t+1 = d ∧ second A u = neutral A u) ∧
      ∃q : K → ℝ,q∈simplex ∧
        let first (x : V) := ∑u : K,if A x u then q u else 0
        let next (x : V) := ∑u : K,if u.val∈second A x then q u else 0
        (∀x∈K,next x = first x) ∧
          (∑x∈univ\K,next x) = (∑x∈univ\K,first x)+((t:ℝ)+1) ∧
          ∃x∉K,first x<next x := by
  rcases lower_floor_or_original_support g dp order floor with descend|⟨p,_,_,rows,K,kn,km,q,qp,_,_,_,_,old,total,_,x,zero,strict⟩
  · exact Or.inl descend
  · exact Or.inr ⟨K,kn,fun u hu => rows _ ((km _).mp hu).1,q,qp,fun u hu => old _ ((km _).mp hu).1,total,
      x,fun hx => ((km x).mp hx).1.ne' zero,strict⟩

end CH.TrianglePayment.Alternating

/--
info: 'CH.TrianglePayment.Alternating.lower_floor_or_ambient_payment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CH.TrianglePayment.Alternating.lower_floor_or_ambient_payment
