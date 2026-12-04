import checkpoints.triangle_arbitrary_20261202.deletion.BlockerExchange

namespace LeanCH.BR.TriangleDeletion.BlockerExchange
open Finset BRq2 BRq3 BR45

/-- Three vertices that can leave a side in sequence. Each started at or
below quota and has strictly fewer than e remaining heads when it leaves. -/
def LowTriple (D : CH.Digraph) (U : Finset ℕ) (e : ℕ) :=
  ∃ a ∈ U, ∃ p ∈ U.erase a, ∃ x ∈ (U.erase a).erase p,
    (outN D U a).card < e ∧
    (outN D U p).card ≤ e ∧ (outN D (U.erase a) p).card < e ∧
    (outN D U x).card ≤ e ∧ (outN D ((U.erase a).erase p) x).card < e

private theorem erase_row (D : CH.Digraph) (S : Finset ℕ) (v y : ℕ) :
    outN D (S.erase y) v = (outN D S v).erase y := by
  ext x
  simp [mem_outN,and_assoc]

theorem delete_count {D : CH.Digraph} {S : Finset ℕ} {y : ℕ} (hy : y∈S) (v : ℕ) :
    (outN D (S.erase y) v).card + (if D v y=true then 1 else 0) = (outN D S v).card := by
  rw [erase_row]
  by_cases h : D v y=true
  · have pos := card_pos.mpr (show (outN D S v).Nonempty from ⟨y,mem_outN.mpr ⟨hy,h⟩⟩)
    simp only [card_erase_of_mem (mem_outN.mpr ⟨hy,h⟩),h,ite_true]
    omega
  · simp [h,erase_eq_of_notMem (show y ∉ outN D S v from fun m => h (mem_outN.mp m).2)]

/-- If two deletions leave just one vertex too many, testing every possible
third deletion exposes a common parent of both marks for every surviving label. -/
theorem common_parents_or_transfer {D : CH.Digraph} {W U : Finset ℕ} {r t a p : ℕ}
    (uw : U ⊆ W) (size : U.card=3*(t+1)) (pos : 0<t) (proper : t<r)
    (au : a∈U) (pu : p∈U.erase a) (weak : (outN D U a).card<t+1)
    (tight : (outN D U p).card=t+1) (parent : D p a=true) :
    let R := (U.erase a).erase p
    LowTriple D U (t+1) ∨ DensePart D W 3 r ∨
      (R.card=3*t+1 ∧ (∀ x ∈ R, t≤(outN D R x).card) ∧
       (∀ x ∈ R, (outN D R x).card=t → D x p=true) ∧
       ∀ y ∈ R, ∃ x ∈ R, (outN D U x).card=t+2 ∧
         D x a=true ∧ D x p=true ∧ D x y=true) := by
  classical
  intro R
  by_cases early : LowTriple D U (t+1)
  · exact Or.inl early
  right
  by_cases dense : DensePart D W 3 r
  · exact Or.inl dense
  right
  have rs : R.card=3*t+1 := by
    dsimp [R]
    rw [card_erase_of_mem pu,card_erase_of_mem au,size]
    omega
  have rw' : R ⊆ W := (erase_subset ..).trans ((erase_subset ..).trans uw)
  have pp := delete_count (D:=D) au p
  simp only [parent,ite_true] at pp
  have low (x) (xr : x∈R) (old : (outN D U x).card≤t+1) : t+1 ≤ (outN D R x).card := by
    by_contra! h
    exact early ⟨a,au,p,pu,x,xr,weak,tight.le,by omega,old,h⟩
  have counts (x : ℕ) :
      (outN D R x).card + (if D x p=true then 1 else 0) +
        (if D x a=true then 1 else 0) = (outN D U x).card := by
    rw [show R=(U.erase a).erase p from rfl,delete_count pu,delete_count au]
  have floor (x) (xr : x∈R) : t ≤ (outN D R x).card := by
    by_cases old : (outN D U x).card≤t+1
    · exact (low x xr old).trans' (by omega)
    have h := counts x
    split_ifs at h <;> omega
  have pay (x) (xr : x∈R) (eq : (outN D R x).card=t) : D x p=true := by
    have big : ¬(outN D U x).card≤t+1 := fun h => by have v := low x xr h; omega
    have h := counts x
    split_ifs at h <;> omega
  refine ⟨rs,floor,pay,?_⟩
  intro y yr
  have ys := card_erase_of_mem yr
  have work : (R.erase y).card=3*t := by omega
  obtain ⟨x,xr,short⟩ : ∃ x ∈ R.erase y, (outN D (R.erase y) x).card < t := by
    by_contra! all
    have w := card_le_card rw'
    exact dense ⟨R.erase y,(erase_subset ..).trans rw',card_pos.mp (by omega),by omega,
      t,pos,proper,work.le,all⟩
  have xm := mem_of_mem_erase xr
  have xy := delete_count (D:=D) yr x
  have f := floor x xm
  have ed : D x y=true := by split_ifs at xy <;> omega
  simp only [ed,ite_true] at xy
  have big : ¬(outN D U x).card≤t+1 := fun h => by have v := low x xm h; omega
  have h := counts x
  refine ⟨x,xm,?_,?_,?_,ed⟩ <;> split_ifs at h <;> omega


/-- Two distinct tight parents can follow a deficient vertex out in order. -/
theorem two_parents_move {D : CH.Digraph} {U : Finset ℕ} {a p x e : ℕ}
    (free : QFree D U 3) (au : a∈U) (pu : p∈U) (xu : x∈U) (ne : p≠x)
    (weak : (outN D U a).card<e) (pt : (outN D U p).card=e)
    (xt : (outN D U x).card=e) (pa : D p a=true) (xa : D x a=true) : LowTriple D U e := by
  have pe : p∈U.erase a := mem_erase.mpr ⟨fun eq => loopfree free (by decide) au (eq ▸ pa),pu⟩
  have xe : x∈U.erase a := mem_erase.mpr ⟨fun eq => loopfree free (by decide) au (eq ▸ xa),xu⟩
  have pr := delete_count (D:=D) au p
  have xr := delete_count (D:=D) au x
  have rest := delete_count (D:=D) pe x
  simp only [pa,xa,ite_true] at pr xr
  exact ⟨a,au,p,pe,x,mem_erase.mpr ⟨ne.symm,xe⟩,weak,pt.le,by omega,xt.le,by omega⟩

/-- Transfer the three labels certified above to the opposite side. Each
already meets the increased target there, even if other rows still need repair. -/
theorem LowTriple.funded {D : CH.Digraph} {W U : Finset ℕ} {d e : ℕ}
    (path : LowTriple D U e) (sub : U ⊆ W)
    (rows : ∀ x ∈ W, d+e ≤ (outN D W x).card) :
    ∃ C ⊆ U, C.card=3 ∧ ∀ x ∈ C,
      (outN D U x).card≤e ∧ d+1 ≤ (outN D ((W \ U) ∪ C) x).card := by
  classical
  obtain ⟨a,au,p,pu,x,xu,wa,pt,wp,xt,wx⟩ := path
  let R := (U.erase a).erase p
  let C := ({x,p,a} : Finset ℕ)
  have pa := (mem_erase.mp pu).1
  obtain ⟨xp,xa'⟩ := mem_erase.mp xu
  obtain ⟨xa,xin⟩ := mem_erase.mp xa'
  have cu : C ⊆ U := by simp [C,insert_subset_iff,xin,mem_of_mem_erase pu,au]
  have three : C.card=3 := by simp [C,xp,xa,pa]
  have rest : U \ C ⊆ R := by
    intro y hy
    obtain ⟨yu,off⟩ := mem_sdiff.mp hy
    exact mem_erase.mpr ⟨fun eq => off (by simp [C,eq]),mem_erase.mpr
      ⟨fun eq => off (by simp [C,eq]),yu⟩⟩
  have mono {A B : Finset ℕ} (inc : A⊆B) (y : ℕ) :
      (outN D A y).card ≤ (outN D B y).card :=
    card_le_card fun _ hy => mem_outN.mpr ⟨inc (mem_outN.mp hy).1,(mem_outN.mp hy).2⟩
  have both : (U \ C) ∪ ((W \ U) ∪ C) = W := by
    ext y
    simp only [mem_union,mem_sdiff]
    exact ⟨fun h => h.elim (fun m => sub m.1) (fun m => m.elim And.left (fun c => sub (cu c))),
      fun yw => by by_cases c : y∈C <;> by_cases u : y∈U <;> simp_all⟩
  have di : Disjoint (U \ C) ((W \ U) ∪ C) := disjoint_left.mpr (fun _ m h =>
    (mem_union.mp h).elim (fun w => (mem_sdiff.mp w).2 (mem_sdiff.mp m).1) (mem_sdiff.mp m).2)
  refine ⟨C,cu,three,?_⟩
  intro y yc
  have split := card_outN_union (D:=D) di y
  rw [both] at split
  have high := rows y (sub (cu yc))
  have fund (small : (outN D (U \ C) y).card < e) : d+1≤(outN D ((W \ U) ∪ C) y).card := by omega
  simp only [C,mem_insert,mem_singleton] at yc
  rcases yc with rfl | rfl | rfl
  · exact ⟨xt,fund (lt_of_le_of_lt (mono rest _) wx)⟩
  · exact ⟨pt,fund (lt_of_le_of_lt (mono (rest.trans (erase_subset ..)) _) wp)⟩
  · exact ⟨wa.le,fund (lt_of_le_of_lt (mono sdiff_subset _) wa)⟩

/-- Both sides of an unsuccessful transfer have a specified failing row.
The receiving witness is old. The donor witness loses enough heads among
these very labels to overwhelm its one degree of relief. -/
theorem transfer_losses {D : CH.Digraph} {T U C W : Finset ℕ} {d t q : ℕ}
    (tw : T⊆W) (uw : U⊆W) (di : Disjoint T U) (cu : C⊆U)
    (qp : 0<q) (tp : 0<t) (sizeT : T.card=q*d) (sizeU : U.card=q*(t+1))
    (batch : C.card=q) (fund : ∀ x∈C, d+1 ≤ (outN D (T∪C) x).card) :
    DensePart D W q (d+t+1) ∨
      (∃ y ∈ T, (outN D T y).card + (outN D C y).card < d+1) ∧
      ∃ x ∈ U \ C, (outN D U x).card < t + (outN D C x).card := by
  classical
  let V := T∪C
  let R := U \ C
  have tc := di.mono_right cu
  have vs : V.card=q*(d+1) := by rw [show V=T∪C from rfl,card_union_of_disjoint tc,sizeT,batch,Nat.mul_add,mul_one]
  have cs := card_sdiff_add_card_eq_card cu
  rw [sizeU,Nat.mul_add,mul_one,batch] at cs
  have rs : R.card=q*t := by change (U \ C).card = _; omega
  have vr : Disjoint V R := disjoint_left.mpr fun _ h m => (mem_union.mp h).elim
    (fun ht => disjoint_left.mp di ht (mem_sdiff.mp m).1) (mem_sdiff.mp m).2
  have vw : V⊆W := union_subset tw (cu.trans uw)
  have rw' : R⊆W := sdiff_subset.trans uw
  have total := card_le_card (union_subset vw rw')
  rw [card_union_of_disjoint vr] at total
  have vp : 0<q*(d+1) := Nat.mul_pos qp (by omega)
  have rp := Nat.mul_pos qp tp
  by_cases dense : DensePart D W q (d+t+1)
  · exact Or.inl dense
  right
  constructor
  · by_contra! all
    apply dense
    refine ⟨V,vw,card_pos.mp (by omega),by omega,d+1,by omega,by omega,vs.le,?_⟩
    intro y hy
    rcases mem_union.mp hy with ht | hc
    · simpa only [V,card_outN_union (D:=D) tc] using all y ht
    · exact fund y hc
  · by_contra! all
    apply dense
    refine ⟨R,rw',card_pos.mp (by omega),by omega,t,tp,by omega,rs.le,?_⟩
    intro x hx
    have eq := card_outN_union (D:=D) (show Disjoint C R from disjoint_sdiff) x
    rw [show C∪R=U from union_sdiff_of_subset cu] at eq
    have h := all x hx
    omega

end LeanCH.BR.TriangleDeletion.BlockerExchange

/-- info: 'LeanCH.BR.TriangleDeletion.BlockerExchange.LowTriple.funded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.BlockerExchange.LowTriple.funded

/-- info: 'LeanCH.BR.TriangleDeletion.BlockerExchange.transfer_losses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.BlockerExchange.transfer_losses
