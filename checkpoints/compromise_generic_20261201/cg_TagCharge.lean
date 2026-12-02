import checkpoints.compromise_generic_20261201.cg_TagRates

namespace CH.CompromiseGeneric.Tagged
open Finset CH.CompromiseSeven
open CH.CompromiseEleven.Flags (mode)

/-- The two sampled labels represent a uniformly chosen ordered pair without
replacement. A linear condition on full vertex and pair counts lifts to every
four-set with the same sign. -/
theorem pair_charge_nonpos {V : Type*} [DecidableEq V] (B : Finset V) (K : ℤ)
    (p : V → ℤ) (e : V → V → ℤ) (bound : K+∑ u∈B,(p u-∑ v∈B.erase u,e u v)≤0) :
    (∑ T∈B.powersetCard 4,ordered T (fun v u _ _ => K-
      (B.card:ℤ)*((B.card-1:ℕ):ℤ)*e u v+(B.card:ℤ)*p u))≤0 := by
  rw [pair_total,sum_pairs_swap]
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  let N : ℤ := B.card
  let M : ℤ := (B.card-1:ℕ)
  have each (u : V) (hu : u∈B) :
      (∑ v∈B.erase u,(K-N*M*e u v+N*p u))=M*(K+N*(p u-∑ v∈B.erase u,e u v)) := by
    simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_erase_of_mem hu,nsmul_eq_mul,←mul_sum]
    dsimp only [M]; ring
  rw [sum_congr rfl each,←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum,←mul_add]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos (by positivity) bound)

variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A] {s : Frame} {y : V}

/-- At the first indegree above the regular degree, the tagged charge counts
the exact natural-number deficits of the root's outgoing neighbours. -/
theorem Context.charge_nonpos (H : Context A s y) (first : s.h=s.d+1)
    (paid : ∑ u∈outN A y,(s.d-(inN A u).card)≤s.d-2) :
    (∑ T∈(univ.erase y).powersetCard 4,ordered T
      (fun v u _ _ => charge s (tagCol A s y) (mode A) v u))≤0 := by
  let B : Finset V := univ.erase y
  let c := tagCol A s y
  let p := fun u => ind (group (c u)==0 && rich (c u))
  let e := fun u v => ind (group (c u)==0 && mode A u v==2)
  let debt := fun u => ((s.d-(inN A u).card:ℕ):ℤ)
  let K := (s.d:ℤ)*s.d-s.d-((s.d-2:ℕ):ℤ)
  have pop : B.card=s.pop := H.size
  change (∑ T∈B.powersetCard 4,ordered T (fun v u _ _ =>
    K-(s.pop:ℤ)*((s.pop-1:ℕ):ℤ)*e u v+(s.pop:ℤ)*p u))≤0
  rw [←pop]
  apply pair_charge_nonpos
  have each (u : V) (_ : u∈B) :
      p u-∑ v∈B.erase u,e u v=(if A y u then debt u+1-s.d else 0) := by
    have row := tag_row (A:=A) (s:=s) (y:=y) u
    by_cases ar : A y u
    · have r : group (c u)=0 := row.mpr ar
      have py : y∈inN A u := (mem_inN ..).mpr ar
      have pc := card_pos.mpr ⟨y,py⟩
      have ne : (B.erase u).filter (fun v => A v u)=(inN A u).erase y := by
        ext v
        simp only [B,mem_filter,mem_erase,mem_univ,and_true,mem_inN]
        grind [H.loop]
      have count : (∑ v∈B.erase u,e u v)=(((inN A u).card-1:ℕ):ℤ) := by
        simp only [e,r,BEq.rfl,Bool.true_and,ind,beq_iff_eq,H.two,←sum_filter,sum_const,
          nsmul_eq_mul,mul_one,ne,card_erase_of_mem py]
      rw [count,ite_eq_left ar]
      have cap := H.cap u
      by_cases hi : (inN A u).card=s.h
      · simp [p,r,c,tag_rich,hi,first,ind,debt]
      · simp only [p,r,BEq.rfl,Bool.true_and,c,tag_rich,hi,decide_false,ind,Bool.false_eq_true,ite_false,debt]
        omega
    · have r : group (c u)≠0 := fun h => ar (row.mp h)
      simp [p,e,r,ind,ar]
  rw [sum_congr rfl each,←sum_filter]
  have rows : B.filter (fun u => A y u)=outN A y := by
    ext u
    simp only [B,mem_filter,mem_erase,mem_univ,and_true,mem_outN]
    exact ⟨And.right,fun h => ⟨by rintro rfl; exact H.loop _ h,h⟩⟩
  rw [rows,sum_sub_distrib,sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,H.reg.degree]
  have pay : (∑ u∈outN A y,debt u)≤((s.d-2:ℕ):ℤ) := by dsimp [debt]; exact_mod_cast paid
  dsimp only [K]; linarith only [pay]

end CH.CompromiseGeneric.Tagged

/-- info: 'CH.CompromiseGeneric.Tagged.Context.charge_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.Tagged.Context.charge_nonpos