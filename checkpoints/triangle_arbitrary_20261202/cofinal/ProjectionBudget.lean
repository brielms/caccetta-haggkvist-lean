import checkpoints.triangle_arbitrary_20261202.cofinal.ForcedPattern

namespace LeanCH.BR.VoltageCompression
open Finset BRq2 BRq3 ExtRowInduction LeanCH.Kernel.GradedLinear

/-- Every base arc can be lifted starting at any point above its tail.
There is no condition on the fibre sizes, no group action and no uniqueness. -/
def LocallyOnto (F D : CH.Digraph) (U V : Finset ℕ) (p : ℕ → ℕ) : Prop :=
  ∀x∈U,∀b∈V,D (p x) b=true → ∃y∈U,p y=b ∧ F x y=true

theorem LocallyOnto.walk {F D U V p} (localMap : LocallyOnto F D U V p)
    {a b l : ℕ} (path : Walk D V a b l) {x : ℕ} (hx : x∈U) (eq : p x=a) :
    ∃y∈U,p y=b ∧ Walk F U x y l := by
  induction path generalizing x with
  | refl => exact ⟨x,hx,eq,.refl x⟩
  | step hb edge _ ih =>
    obtain ⟨z,hz,pz,ed⟩ := localMap x hx _ hb (by simpa only [eq] using edge)
    obtain ⟨y,hy,py,rest⟩ := ih hz pz
    exact ⟨y,hy,py,.step hz ed rest⟩

/-- The power graph on the preimage of a terminal set must itself obey the
available ordinary cutoff theorem. -/
theorem preimage_order {F D E : CH.Digraph} {U V S : Finset ℕ} {p : ℕ → ℕ} {Q k h : ℕ}
    (kp : 0<k) (safe : QFree F U Q) (localMap : LocallyOnto F D U V p)
    (live : (U.filter (fun x => p x∈S)).Nonempty)
    (floor : ∀a∈S,h≤(outN E S a).card)
    (paths : ∀a∈S,∀b∈outN E S a,∃l,0<l ∧ l≤k ∧ Walk D V a b l)
    (cert : CHdegAt (Q/k) h) : (Q/k)*h<(U.filter (fun x => p x∈S)).card := by
  classical
  let P := powDigraph F U k
  let T := U.filter fun x => p x∈S
  apply cert P T live _ ((powDigraph_qfree kp safe).mono_set (filter_subset _ _))
  intro x hx
  obtain ⟨hu,hs⟩ := mem_filter.mp hx
  have sub : outN E S (p x) ⊆ (outN P T x).image p := by
    intro b hb
    obtain ⟨l,lp,lk,path⟩ := paths _ hs b hb
    obtain ⟨y,hy,py,fp⟩ := localMap.walk path hu rfl
    have lift : P x y=true := decide_eq_true (show ∃l,1≤l ∧ l≤k ∧ Walk F U x y l from ⟨l,lp,lk,fp⟩)
    exact mem_image.mpr ⟨y,mem_outN.mpr ⟨mem_filter.mpr ⟨hy,py ▸ (mem_outN.mp hb).1⟩,lift⟩,py⟩
  exact (floor _ hs).trans ((card_le_card sub).trans card_image_le)

theorem four_preimage {F D : CH.Digraph} {U V S : Finset ℕ} {p : ℕ → ℕ} {M : ℕ}
    (two : 2≤M) (safe : QFree F U (3*M)) (localMap : LocallyOnto F D U V p)
    (live : (U.filter (fun x => p x∈S)).Nonempty) (four : S.card=4)
    (reach : ∀a∈S,∀b∈S,a≠b → Walk D V a b 2) :
    3*((3*M)/2)+1≤(U.filter (fun x => p x∈S)).card := by
  let E : CH.Digraph := fun a b => decide (a≠b)
  have floor (a : ℕ) (ha : a∈S) : 3≤(outN E S a).card := by
    have equal : outN E S a=S.erase a := by ext b; simp [outN,E,ne_comm,and_comm]
    rw [equal,card_erase_of_mem ha,four]
  have cnt := preimage_order (k:=2) (by decide) safe localMap live floor
    (fun a ha b hb => ⟨2,by decide,le_rfl,reach a ha b (mem_outN.mp hb).1 (of_decide_eq_true (mem_outN.mp hb).2)⟩)
    (ExtCapstoneDegree.capstone_degree (by decide) (by omega) (by omega))
  omega

/-- Disjoint sets of four two-step terminals each cost a separate block of
at least three times floor(3M/2) plus one source labels. -/
theorem packed_four {F D : CH.Digraph} {U V I : Finset ℕ} {S : ℕ → Finset ℕ}
    {p : ℕ → ℕ} {M : ℕ} (two : 2≤M) (safe : QFree F U (3*M)) (localMap : LocallyOnto F D U V p)
    (live : ∀i∈I,(U.filter (fun x => p x∈S i)).Nonempty)
    (dis : ∀i∈I,∀j∈I,i≠j → Disjoint (S i) (S j))
    (four : ∀i∈I,(S i).card=4)
    (reach : ∀i∈I,∀a∈S i,∀b∈S i,a≠b → Walk D V a b 2) :
    I.card*(3*((3*M)/2)+1)≤U.card := by
  let T (i : ℕ) := U.filter fun x => p x∈S i
  have disjoint : (I : Set ℕ).PairwiseDisjoint T := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro x xi xj
    exact disjoint_left.mp (dis i hi j hj ne) (mem_filter.mp xi).2 (mem_filter.mp xj).2
  have sub : I.biUnion T ⊆ U := by
    intro x hx
    obtain ⟨i,_,mem⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp mem).1
  have sum := sum_le_sum (s:=I) (f:=fun _ => 3*((3*M)/2)+1) (g:=fun i => (T i).card)
    (fun i hi => four_preimage two safe localMap (live i hi) (four i hi) (reach i hi))
  rw [←card_biUnion disjoint,sum_const,smul_eq_mul] at sum
  exact sum.trans (card_le_card sub)

private def quartet (i : ℕ) := (range 4).image (fun j => 4*i+j)

/-- Even sheets of variable size cannot provide the desired cover. Every
locally onto map onto n repeated octagons pays for both terminal sets in
each fibre, without needing any arcs between distinct octagons. -/
theorem repeated_projection_budget {F D : CH.Digraph} {U : Finset ℕ} {p : ℕ → ℕ} {M n : ℕ}
    (two : 2≤M) (safe : QFree F U (3*M)) (occurs : Repeated octagon D n 8)
    (onto : ∀a<n*8,∃x∈U,p x=a) (localMap : LocallyOnto F D U (range (n*8)) p) :
    (2*n)*(3*((3*M)/2)+1)≤U.card := by
  have div (i j : ℕ) (hj : j<4) : (4*i+j)/4=i := by omega
  have reach : ∀ k : Fin 2, ∀ a b : Fin 4, a≠b → ∃ c : Fin 8,
      octagon (4*k.val+a) c=true ∧ octagon c (4*k.val+b)=true := by decide
  have budget := packed_four (I:=range (2*n)) (S:=quartet) two safe localMap
  rw [card_range] at budget
  apply budget
  · intro i hi
    have lt := mem_range.mp hi
    obtain ⟨x,hx,px⟩ := onto (4*i) (by omega)
    exact ⟨x,mem_filter.mpr ⟨hx,px ▸ mem_image.mpr ⟨0,by decide,by omega⟩⟩⟩
  · intro i _ j _ ne
    apply disjoint_left.mpr
    intro x xi xj
    obtain ⟨a,ha,ea⟩ := mem_image.mp xi
    obtain ⟨b,hb,eb⟩ := mem_image.mp xj
    exact ne ((div _ _ (mem_range.mp ha)).symm.trans
      ((congrArg (fun y => y/4) (ea.trans eb.symm)).trans (div _ _ (mem_range.mp hb))))
  · intro i _
    rw [quartet,card_image_of_injective _ (fun _ _ e => Nat.add_left_cancel e),card_range]
  · intro i hi a ha b hb ne
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
    have iv := mem_range.mp hi
    have vv := mem_range.mp hv
    have ww := mem_range.mp hw
    let k : Fin 2 := ⟨i%2,Nat.mod_lt _ (by decide)⟩
    obtain ⟨c,ac,cb⟩ := reach k ⟨v,vv⟩ ⟨w,ww⟩
      (fun e => ne (congrArg (fun z => 4*i+z) (congrArg Fin.val e)))
    have e1 : 4*i+v=(i/2)*8+(4*k.val+v) := by dsimp [k]; omega
    have e2 : 4*i+w=(i/2)*8+(4*k.val+w) := by dsimp [k]; omega
    have lo : i/2<n := by omega
    have vk : 4*k.val+v<8 := by have hh := k.isLt; omega
    have wk : 4*k.val+w<8 := by have hh := k.isLt; omega
    have ch := c.isLt
    refine .step (b:=(i/2)*8+c) (mem_range.mpr (by omega)) ?_
      (.step (mem_range.mpr (by omega)) ?_ (.refl _))
    · rw [e1,occurs _ lo _ vk _ ch]
      exact ac
    · rw [e2,occurs _ lo _ ch _ wk]
      exact cb

/-- At the order 24d and degree floor 8d+2 forced by a degree-d failure,
the cost exceeds the entire allowed CH order when the degree is preserved. -/
theorem exceeds_strip_order {F D : CH.Digraph} {U : Finset ℕ} {p : ℕ → ℕ} {M d : ℕ}
    (five : 5≤d) (two : 2≤M) (safe : QFree F U (3*M)) (occurs : Repeated octagon D (3*d) 8)
    (onto : ∀a<(3*d)*8,∃x∈U,p x=a) (localMap : LocallyOnto F D U (range ((3*d)*8)) p) :
    (3*M)*(8*d+2)<U.card := by
  have bound := repeated_projection_budget two safe occurs onto localMap
  have lift : 9*M-1≤2*(3*((3*M)/2)+1) := by omega
  have scaled := Nat.mul_le_mul_left (3*d) lift
  have e : 9*M-1+1=9*M := by omega
  have gain : (d-2)*(M-1)≥3 := by
    have dp : 3≤d-2 := by omega
    have op : 1≤M-1 := by omega
    simpa using Nat.mul_le_mul dp op
  have dd : d-2+2=d := by omega
  have mm : M-1+1=M := by omega
  nlinarith only [bound,scaled,congrArg (fun x => 3*d*x) e,gain,mm,
    congrArg (fun x => x*(M-1)) dd,congrArg (fun x => d*x) mm]

end LeanCH.BR.VoltageCompression

/-- info: 'LeanCH.BR.VoltageCompression.exceeds_strip_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.VoltageCompression.exceeds_strip_order
