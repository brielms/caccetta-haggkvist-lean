import checkpoints.compromise_generic_20261201.cg_TagFrame

namespace CH.CompromiseGeneric.Tagged
open Finset CH.CompromiseSeven MaxRoot
open CH.CompromiseEleven.Flags (mode)
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A] {s : Frame} {y : V}

omit [Fintype V] in
theorem sum_indicator (S K : Finset V) (p : V → Bool) (agree : ∀ x∈S, p x=true ↔ x∈K) :
    ∑ x∈S,ind (p x)=((K∩S).card:ℤ) := by
  have eq : S.filter (fun x => p x=true)=K∩S := by
    ext x; simp only [mem_filter,mem_inter]; exact ⟨fun h => ⟨(agree x h.1).mp h.2,h.1⟩,fun h => ⟨h.2,(agree x h.2).mpr h.1⟩⟩
  simp only [ind,←sum_filter,sum_const,eq,nsmul_eq_mul,mul_one]

def sizeWeight (j : ℕ) (w : Weights) := if j==0 then w.sizeA else if j==1 then w.sizeZ else w.sizeP

def headWeight (j : ℕ) (w : Weights) (ba bz : ℤ) :=
  w.outEq+(if j==0 then 2*ba else 0)+(if j==1 then 2*bz else 0)

def parentWeight (j : ℕ) (iw ba bz : ℤ) :=
  iw+(if j != 2 then 3*ba else 0)+(if j != 0 then 3*bz else 0)

theorem Context.class_rate (H : Context A s y) (u b c : V) (w : Weights) (S : Finset V) (j : ℕ)
    (uniform : ∀ x∈S, group (tagCol A s y x)=j) :
    let col := tagCol A s y
    let t := triple col (mode A) u b c
    let ba := budget s t w 0
    let bz := budget s t w 1
    (∑ x∈S,rate s t w (extension col (mode A) u b c x))=
      (S.card:ℤ)*sizeWeight j w+((outN A u∩S).card:ℤ)*headWeight j w ba bz+
      ((inN A u∩S).card:ℤ)*parentWeight j (inWeight t w) ba bz := by
  dsimp only
  let t := triple (tagCol A s y) (mode A) u b c
  let ba := budget s t w 0
  let bz := budget s t w 1
  have eq (x : V) (hx : x∈S) :
      rate s t w (extension (tagCol A s y) (mode A) u b c x)=sizeWeight j w+
      ind (mode A u x==1)*headWeight j w ba bz+ind (mode A u x==2)*parentWeight j (inWeight t w) ba bz := by
    simp only [rate,extension,uniform x hx,sizeWeight,headWeight,parentWeight]
    by_cases j0 : j=0 <;> by_cases j1 : j=1 <;> by_cases j2 : j=2 <;>
      by_cases o : mode A u x=1 <;> by_cases i : mode A u x=2 <;>
      simp_all [ba,bz,ind] <;> ring
  rw [sum_congr rfl eq,sum_add_distrib,sum_add_distrib,←sum_mul,←sum_mul,sum_const,nsmul_eq_mul]
  have out (x : V) (_ : x∈S) : (mode A u x==1)=true ↔ x∈outN A u := by simp [H.one,mem_outN]
  have inc (x : V) (_ : x∈S) : (mode A u x==2)=true ↔ x∈inN A u := by simp [H.two,mem_inN]
  rw [sum_indicator S _ _ out,sum_indicator S _ _ inc]

theorem Context.partition (H : Context A s y) (f : V → ℤ) :
    (∑ x∈univ.erase y,f x)=(∑ x∈outN A y,f x)+(∑ x∈neutral A y,f x)+(∑ x∈inN A y,f x) := by
  have sub : inN A y ⊆ univ.erase y := by
    intro x hx; exact mem_erase.mpr ⟨by rintro rfl; exact H.loop _ ((mem_inN ..).mp hx),mem_univ _⟩
  have e := sum_sdiff (f:=f) sub
  have a := sum_sdiff (f:=f) (rows_available H.reg.digon y)
  change (∑ x∈available A y,f x)+(∑ x∈inN A y,f x)=_ at e
  change (∑ x∈neutral A y,f x)+(∑ x∈outN A y,f x)=_ at a
  omega

theorem Context.rates_le (H : Context A s y) {u b c : V} (uy : u≠y) (by_ : b≠y) (cy : c≠y) (w : Weights) :
    let col := tagCol A s y
    let t := triple col (mode A) u b c
    bias s t w+(∑ x∈univ.erase y,rate s t w (extension col (mode A) u b c x))≤0 := by
  let col := tagCol A s y
  let t := triple col (mode A) u b c
  let k := StarSampling.actual A y u
  let ba := budget s t w 0
  let bz := budget s t w 1
  let iw := inWeight t w
  let f := fun x => rate s t w (extension col (mode A) u b c x)
  change bias s t w+(∑ x∈univ.erase y,f x)≤0
  have rA := H.class_rate u b c w (outN A y) 0 (fun x hx => (tag_row x).mpr ((mem_outN ..).mp hx))
  have rP := H.class_rate u b c w (inN A y) 2 (fun x hx => (H.tag_par x).mpr ((mem_inN ..).mp hx))
  have rZ := H.class_rate u b c w (neutral A y) 1 (fun x hx => (tag_neut x ((RowReplacement.neutral_iff ..).mp hx).1).mpr hx)
  change (∑ x∈outN A y,f x)=((outN A y).card:ℤ)*w.sizeA+(k.outA:ℤ)*headWeight 0 w ba bz+(k.inA:ℤ)*parentWeight 0 iw ba bz at rA
  change (∑ x∈neutral A y,f x)=((neutral A y).card:ℤ)*w.sizeZ+(k.outZ:ℤ)*headWeight 1 w ba bz+(k.inZ:ℤ)*parentWeight 1 iw ba bz at rZ
  change (∑ x∈inN A y,f x)=((inN A y).card:ℤ)*w.sizeP+(k.outP:ℤ)*headWeight 2 w ba bz+(k.inP:ℤ)*parentWeight 2 iw ba bz at rP
  rw [H.partition,rA,rZ,rP,H.reg.degree,H.neut,H.full]
  have out := StarSampling.root_parts H.loop H.reg.digon y (outN A u)
  have inc := StarSampling.root_parts H.loop H.reg.digon y (inN A u)
  have po : y∈outN A u ↔ group t.u=2 := (mem_outN ..).trans (H.tag_par u).symm
  have ai : y∈inN A u ↔ group t.u=0 := (mem_inN ..).trans (tag_row u).symm
  rw [if_congr po rfl rfl,H.reg.degree] at out
  rw [if_congr ai rfl rfl] at inc
  change k.outA+k.outZ+k.outP+(if group t.u=2 then 1 else 0)=s.d at out
  change k.inA+k.inZ+k.inP+(if group t.u=0 then 1 else 0)=(inN A u).card at inc
  have oe : (k.outA:ℤ)+k.outZ+k.outP+ind (group t.u==2)=s.d := by
    unfold ind; by_cases p : group t.u=2 <;> simp [p] at out ⊢ <;> omega
  have ie : (k.inA:ℤ)+k.inZ+k.inP+ind (group t.u==0)=(inN A u).card := by
    unfold ind; by_cases p : group t.u=0 <;> simp [p] at inc ⊢ <;> omega
  have im : ((k.inA:ℤ)+k.inZ+k.inP+ind (group t.u==0)-((if rich t.u then s.h else s.h-1:ℕ):ℤ))*iw≤0 := by
    rw [ie]
    have ri : rich t.u=decide ((inN A u).card=s.h) := tag_rich u
    by_cases eq : (inN A u).card=s.h
    · simp [ri,eq]
    · have ub := H.cap u
      have count : ((inN A u).card:ℤ)≤((s.h-1:ℕ):ℤ) := by omega
      simp only [ri,eq,decide_false,Bool.false_eq_true,ite_false,iw,inWeight] 
      apply mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr count) (by positivity)
  have ab := H.budget_counts uy by_ cy
  have bounds := ab.1
  have zbound := ab.2
  change active s t 0=true → 3*(k.inA+k.inZ)+2*k.outA+(if group t.u=2 then 1 else 4)≤3*s.z at bounds
  change active s t 1=true → 3*(k.inZ+k.inP)+2*k.outZ+(if group t.u=0 then 1 else 4)+3*s.d≤3*(s.z+s.h) at zbound
  have am : (3*((k.inA:ℤ)+k.inZ)+2*k.outA+(if group t.u==2 then 1 else 4)-3*s.z)*ba≤0 := by
    by_cases h : active s t 0=true
    · apply mul_nonpos_of_nonpos_of_nonneg _ (by simp [ba,budget,h])
      have p:=bounds h; by_cases j : group t.u=2 <;> simp [j] at p ⊢ <;> omega
    · simp [ba,budget,h]
  have zm : (3*((k.inZ:ℤ)+k.inP)+2*k.outZ+(if group t.u==0 then 1 else 4)-3*((s.z:ℤ)+s.h-s.d))*bz≤0 := by
    by_cases h : active s t 1=true
    · apply mul_nonpos_of_nonpos_of_nonneg _ (by simp [bz,budget,h])
      have p:=zbound h; by_cases j : group t.u=0 <;> simp [j] at p ⊢ <;> omega
    · simp [bz,budget,h]
  have om := congrArg (fun n : ℤ => n*w.outEq) oe
  change ((k.outA:ℤ)+k.outZ+k.outP+ind (group t.u==2))*w.outEq=(s.d:ℤ)*w.outEq at om
  simp only [bias,headWeight,parentWeight]
  dsimp only [ba,bz,iw] at *
  simp (config := { decide := true }) only [ite_true,ite_false,add_zero] 
  linarith only [im,am,zm,om]

end CH.CompromiseGeneric.Tagged