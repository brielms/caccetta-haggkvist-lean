import checkpoints.compromise_generic_20261201.cg_WeightedSeymour

namespace CH.CompromiseGeneric.WeightedSeymour
open Finset CH.CompromiseSeven

/-- A positive first mass at a good row forces a distinct row satisfying the
product inequality. The set systems and the original integral measure are arbitrary. -/
theorem partner {V : Type*} [Fintype V] (F G : V → Finset V)
    (witness : ∀ ν : V → ℕ, (∃ x, 0<ν x) →
      ∃ v, 0<ν v ∧ (∑ x∈F v, ν x)≤∑ x∈G v, ν x)
    (μ : V → ℕ) (a : V) (sep : Disjoint (F a) (G a)) (live : ∃ x, 0<μ x)
    (positive : 0<∑ x∈F a, μ x) (good : (∑ x∈F a, μ x)≤∑ x∈G a, μ x) :
    ∃ v, 0<μ v ∧ v≠a ∧
      (∑ x∈F a, μ x)*(∑ x∈F v, μ x) ≤ (∑ x∈G a, μ x)*(∑ x∈G v, μ x) := by
  classical
  let f := fun u => ∑ x∈F u, μ x
  let g := fun u => ∑ x∈G u, μ x
  let K := (∑ x, μ x)+1
  let L := K*f a
  let H := K*g a+1
  have kp : 0<K := Nat.zero_lt_succ _
  have lp : 0<L := Nat.mul_pos kp positive
  have lh : L≤H := (Nat.mul_le_mul_left K good).trans (Nat.le_succ _)
  let ν := fun x => (if x∈F a then H else L)*μ x
  have lower (x : V) : L*μ x≤ν x := by dsimp [ν]; split <;> gcongr
  have upper (x : V) : ν x≤H*μ x := by dsimp [ν]; split <;> gcongr
  obtain ⟨x,hx⟩ := live
  obtain ⟨v,pos,cheap⟩ := witness ν ⟨x,(Nat.mul_pos lp hx).trans_le (lower x)⟩
  have weight (S : Finset V) : L*(∑ u∈S, μ u)≤∑ u∈S, ν u := by
    rw [mul_sum]; exact sum_le_sum (fun u _ => lower u)
  have cost (S : Finset V) : (∑ u∈S, ν u)≤H*∑ u∈S, μ u := by
    rw [mul_sum]; exact sum_le_sum (fun u _ => upper u)
  have different : v≠a := by
    rintro rfl
    have first : (∑ u∈F v, ν u)=H*f v := by
      rw [show H*f v=∑ u∈F v,H*μ u by simp [f,mul_sum]]
      exact sum_congr rfl (fun u hu => by simp [ν,hu])
    have second : (∑ u∈G v, ν u)=L*g v := by
      rw [show L*g v=∑ u∈G v,L*μ u by simp [g,mul_sum]]
      exact sum_congr rfl (fun u hu => by simp [ν,show u∉F v from fun h => disjoint_left.mp sep h hu])
    rw [first,second] at cheap
    change 0<f v at positive
    dsimp only [H,L] at cheap
    nlinarith only [cheap,positive]
  have original : 0<μ v := by by_contra! hz; have z := Nat.eq_zero_of_le_zero hz; simp [ν,z] at pos
  refine ⟨v,original,different,?_⟩
  change f a*f v≤g a*g v
  by_contra! bad
  have upperG : g v<K := Nat.lt_succ_of_le (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _))
  have margin := Nat.mul_le_mul_left K (show g a*g v+1≤f a*f v by omega)
  have combined := (weight (F v)).trans (cheap.trans (cost (G v)))
  change (K*f a)*f v ≤ (K*g a+1)*g v at combined
  nlinarith only [margin,combined,upperG]

/-- On every oriented graph of positive minimum outdegree d, two distinct
vertices have strict second-neighbourhood sizes with product at least d². -/
theorem second_product {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : V → V → Prop) [DecidableRel A] (di : ∀ u v, A u v → ¬A v u) {d : ℕ}
    (pos : 0<d) (degree : ∀ v, d≤(outN A v).card) :
    ∃ a v : V, a≠v ∧ d*d≤(second A a).card*(second A v).card := by
  classical
  have law (ν : V → ℕ) (live : ∃ x,0<ν x) :
      ∃ v, 0<ν v ∧ (∑ x∈outN A v,ν x)≤∑ x∈second A v,ν x := by
    obtain ⟨v,hv,h⟩ := exists_goodVertex A (fun u e => di u u e e) (fun {u v} => di u v) ν live
    refine ⟨v,hv,?_⟩
    convert h using 2 <;> ext u <;> simp
  let μ := fun _ : V => 1
  have live : ∃ x,0<μ x := ⟨Classical.arbitrary V,by decide⟩
  obtain ⟨a,_,good⟩ := law μ live
  have dis : Disjoint (outN A a) (second A a) := disjoint_left.mpr
    (fun _ ho hs => ((mem_second ..).mp hs).2.1 ((mem_outN ..).mp ho))
  obtain ⟨v,_,different,product⟩ := partner _ _ law μ a dis live
    (by simpa [μ] using pos.trans_le (degree a)) good
  simp only [μ,sum_const,smul_eq_mul,mul_one] at product
  exact ⟨a,v,different.symm,(Nat.mul_le_mul (degree a) (degree v)).trans product⟩

end CH.CompromiseGeneric.WeightedSeymour

/-- info: 'CH.CompromiseGeneric.WeightedSeymour.second_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.WeightedSeymour.second_product
