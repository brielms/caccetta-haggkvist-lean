import checkpoints.compromise_generic_20261201.cg_PairedAxis

namespace CH.CompromiseGeneric.Paired
open Finset CH.CompromiseSeven MaxRoot
open Tagged (Context Frame Triple ind)
open CH.CompromiseEleven.Flags (mode)
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A] {s : Frame} {y a : V}

theorem restore_roots (ya : y≠a) (f : V → ℤ) :
    (∑ x∈domain y a,f x)+f a+f y=∑ x,f x := by
  rw [domain,sum_erase_add _ _ (mem_erase.mpr ⟨ya.symm,mem_univ _⟩),sum_erase_add _ _ (mem_univ _)]

theorem mode_total (H : LocalMax A s y) (u : V) (j : Nat) (kind : j=1 ∨ j=2) :
    (∑ x,ind (mode A u x==j))=((if j=1 then outN A u else inN A u).card:ℤ) := by
  rcases kind with rfl|rfl
  · simpa using Tagged.sum_indicator univ (outN A u) (fun x => mode A u x==1) (fun x _ => by simp [H.one,mem_outN])
  · simpa using Tagged.sum_indicator univ (inN A u) (fun x => mode A u x==2) (fun x _ => by simp [H.two,mem_inN])

theorem size_payment (H : LocalMax A s y) (narrow : s.z<s.d) (edge : A y a) (full : Good A s a) (w : Row) :
    sizeBias s (outN A y∩outN A a).card w+(∑ x∈domain y a,sizeRate w (cell A y a x))=0 := by
  let col := cell A y a
  let B := domain y a
  let k := (outN A y∩outN A a).card
  have count (i : Nat) (hi : i<6) : (∑ x∈B,ind (col x==i))=(sizes s k i:ℤ) := by
    simp only [ind,beq_iff_eq,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast cell_size H narrow edge full hi
  have exp (x : V) : sizeRate w (col x)=ind (col x==0)*w.s0+ind (col x==1)*w.s1+ind (col x==2)*w.s2+
      ind (col x==3)*w.s3+ind (col x==4)*w.s4 := by
    have lim : col x<6 := cell_lt x
    generalize col x=j at lim ⊢
    interval_cases j <;> simp [sizeRate,ind]
  change sizeBias s k w+(∑ x∈B,sizeRate w (col x))=0
  simp only [exp,sum_add_distrib,←sum_mul,count 0 (by decide),count 1 (by decide),
    count 2 (by decide),count 3 (by decide),count 4 (by decide),sizeBias]
  ring

theorem degree_sums (H : LocalMax A s y) (narrow : s.z<s.d) (edge : A y a) (full : Good A s a)
    {u : V} (hu : u∈domain y a) :
    let cu := cell A y a u
    ind (side false cu==3)+ind (side true cu==3)+(∑ x∈domain y a,ind (mode A u x==1))=(s.d:ℤ) ∧
    ind (side false cu==0)+ind (side true cu==0)+(∑ x∈domain y a,ind (mode A u x==2))≤(s.h:ℤ) := by
  obtain ⟨p,q⟩ := axes H narrow edge full hu
  have ya : y≠a := by rintro rfl; exact H.loop _ edge
  have sum (j : Nat) (kind : j=1 ∨ j=2) := (restore_roots ya (fun x => ind (mode A u x==j))).trans (mode_total H u j kind)
  have one := sum 1 (Or.inl rfl)
  have two := sum 2 (Or.inr rfl)
  simp only [ite_true,ite_false,show ¬(2:Nat)=1 by decide,H.reg.degree] at one two
  have edge1 (v : V) : ind (mode A u v==1)=ind (code A v u==3) := by
    rw [mode_root H]; by_cases p : code A v u=3 <;> by_cases q : code A v u=0 <;> simp_all [ind]
  have edge2 (v : V) : ind (mode A u v==2)=ind (code A v u==0) := by
    rw [mode_root H]; by_cases p : code A v u=3 <;> by_cases q : code A v u=0 <;> simp_all [ind]
  dsimp only
  rw [p,q,←edge1,←edge1,←edge2,←edge2]
  have bound := H.cap u
  omega

theorem rates_le (H : LocalMax A s y) (narrow : s.z<s.d) (edge : A y a) (full : Good A s a)
    {u b c : V} (hu : u∈domain y a) (hb : b∈domain y a) (hc : c∈domain y a) (w : Row) :
    let col := cell A y a
    let t := Tagged.triple col (mode A) u b c
    bias s (outN A y∩outN A a).card t w+(∑ x∈domain y a,rate t w (col x) (mode A u x))≤0 := by
  let B := domain y a
  let col := cell A y a
  let t := Tagged.triple col (mode A) u b c
  have weighted (j : Bool) (i : Nat) (kind : i=0 ∨ i=2) :
      offset s j i t.u*multiplier w t j i+(∑ x∈B,cost i (side j (col x)) (mode A u x))*multiplier w t j i≤0 := by
    by_cases active : on j i t=true
    · rw [←add_mul]
      apply mul_nonpos_of_nonpos_of_nonneg (axis_price H narrow edge full hu hb hc j i kind active)
      rw [multiplier,ite_eq_left active]
      exact_mod_cast Nat.zero_le _
    · simp [multiplier,active]
  have totals := degree_sums H narrow edge full hu
  have out := congrArg (fun n : ℤ => n*w.outgoing) totals.1
  have inc := mul_le_mul_of_nonneg_right totals.2 (show 0≤(w.incoming:ℤ) by positivity)
  have pay := size_payment H narrow edge full w
  have b0 := weighted false 0 (Or.inl rfl)
  have b1 := weighted false 2 (Or.inr rfl)
  have b2 := weighted true 0 (Or.inl rfl)
  have b3 := weighted true 2 (Or.inr rfl)
  change bias s _ t w+(∑ x∈B,rate t w (col x) (mode A u x))≤0
  simp only [rate,bias,sum_add_distrib,←sum_mul]
  dsimp only [B,col,t,Tagged.triple] at *
  linarith only [pay,out,inc,b0,b1,b2,b3]

end CH.CompromiseGeneric.Paired

/-- info: 'CH.CompromiseGeneric.Paired.rates_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.Paired.rates_le
