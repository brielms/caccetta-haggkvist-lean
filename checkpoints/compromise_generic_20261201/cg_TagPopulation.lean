import checkpoints.compromise_generic_20261201.cg_TagChecks
import checkpoints.compromise_generic_20261201.cg_MomentPopulation
import checkpoints.compromise_generic_20261201.cg_StarSampling

namespace CH.CompromiseGeneric.Tagged
open Finset
variable {V : Type*} [DecidableEq V]

def ordered (T : Finset V) (f : V → V → V → V → ℤ) : ℤ :=
  ∑ v∈T, ∑ u∈T.erase v, ∑ b∈(T.erase v).erase u, ∑ c∈((T.erase v).erase u).erase b, f v u b c

set_option maxHeartbeats 1500000 in
theorem ordered_four (f : V → V → V → V → ℤ) (a b c d : V)
    (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) (cd : c≠d) :
    ordered {a,b,c,d} f=sum4 f a b c d := by
  simp [ordered,sum4,erase_insert_of_ne,ab,ac,ad,bc,bd,cd,add_assoc]

/-- The affine effect on a fourth label may depend on all three anchored labels. -/
theorem triple_nonpos (B : Finset V) (base : V → V → V → ℤ) (eff : V → V → V → V → ℤ)
    (valid : ∀ u∈B, ∀ b∈B, ∀ c∈B, b≠u → c≠u → c≠b → base u b c+∑ x∈B, eff u b c x≤0) :
    (∑ T∈B.powersetCard 4, ordered T (fun v u b c => base u b c+eff u b c u+eff u b c b+eff u b c c+
      ((B.card-3:ℕ):ℤ)*eff u b c v))≤0 := by
  apply FlagExtension.rooted_extension_nonpos B 3 (fun S u v =>
    ∑ b∈S.erase u, ∑ c∈(S.erase u).erase b, (base u b c+eff u b c u+eff u b c b+eff u b c c+
      ((B.card-3:ℕ):ℤ)*eff u b c v))
  intro S hs u hu
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hs
  rw [sum_comm]
  apply sum_nonpos
  intro b hb
  rw [sum_comm]
  apply sum_nonpos
  intro c hc
  obtain ⟨bu,bs⟩ := mem_erase.mp hb
  obtain ⟨cb,ce⟩ := mem_erase.mp hc
  obtain ⟨cu,cs⟩ := mem_erase.mp ce
  have seteq : ({u,b,c}:Finset V)=S := eq_of_subset_of_card_le
    (by simp [insert_subset_iff,hu,bs,cs]) (by simp [sz,bu.symm,cu.symm,cb.symm])
  have visible : eff u b c u+eff u b c b+eff u b c c=∑ x∈S,eff u b c x := by
    rw [←seteq]; simp [bu.symm,cu.symm,cb.symm,add_assoc]
  have m : B.card-3=(B\S).card := by rw [card_sdiff_of_subset sub,sz]
  have local_ := valid u (sub hu) b (sub bs) c (sub cs) bu cu cb
  simp_rw [show base u b c+eff u b c u+eff u b c b+eff u b c c=base u b c+∑ x∈S,eff u b c x by rw [←visible]; ring,
    add_assoc,m]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,FlagExtension.extension_sum B S sub,←mul_add]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) local_

theorem square_nonneg (B : Finset V) (fs : ℕ → PairMoment.Factors) (idx : ℕ → ℕ → ℕ)
    (col : V → ℕ) (mode : V → V → ℕ) :
    0≤∑ T∈B.powersetCard 4, ordered T (square (B.card-3)
      (fun p x y => PairMoment.dot (fs p) (idx p x) (idx p y)) col mode) := by
  apply PairMoment.lift_two
  intro P hp u _ v _
  have h := mem_powersetCard.mp hp
  have m : (B\P).card-1=B.card-3 := by rw [card_sdiff_of_subset h.1,h.2]; omega
  unfold square
  rw [←m]
  exact PairMoment.dot_nonneg _ _ _

/-- Count a function of two distinguished labels in all four-sets. -/
theorem pair_total (B : Finset V) (f : V → V → ℤ) :
    (∑ T∈B.powersetCard 4, ordered T (fun v u _ _ => f v u))=
      2*((B.card-2).choose 2:ℕ)*(∑ v∈B, ∑ u∈B.erase v,f v u) := by
  have reduce (T : Finset V) (ht : T∈B.powersetCard 4) :
      ordered T (fun v u _ _ => f v u)=2*(∑ v∈T, ∑ u∈T.erase v, f v u) := by
    rw [mul_sum]
    refine sum_congr rfl (fun v hv => ?_)
    rw [mul_sum]
    refine sum_congr rfl (fun u hu => ?_)
    have two : ((T.erase v).erase u).card=2 := by
      rw [card_erase_of_mem hu,card_erase_of_mem hv,(mem_powersetCard.mp ht).2]
    have each (b : V) (hb : b∈(T.erase v).erase u) : (∑ _c∈((T.erase v).erase u).erase b, f v u)=f v u := by
      rw [sum_const,card_erase_of_mem hb,two]; simp
    rw [sum_congr rfl each,sum_const,two]; simp [two_mul]
  rw [sum_congr rfl reduce,←mul_sum,StarSampling.anchor_sum B 3 (fun v S => ∑ u∈S,f v u)]
  have inner (v : V) (hv : v∈B) :
      (∑ S∈(B.erase v).powersetCard 3, ∑ u∈S,f v u)=((B.card-2).choose 2:ℕ)*∑ u∈B.erase v,f v u := by
    rw [StarSampling.anchor_sum (B.erase v) 2 (fun u _ => f v u),mul_sum]
    apply sum_congr rfl
    intro u hu
    rw [sum_const,card_powersetCard,card_erase_of_mem hu,card_erase_of_mem hv]
    simp [Nat.sub_sub]
  rw [sum_congr rfl inner,←mul_sum,mul_assoc]

theorem sum_pairs_swap (B : Finset V) (f : V → V → ℤ) :
    (∑ v∈B, ∑ u∈B.erase v,f v u)=∑ u∈B,∑ v∈B.erase u,f v u := by
  have erase (g : V → V → ℤ) (v : V) (hv : v∈B) : (∑ u∈B.erase v,g v u)=(∑ u∈B,g v u)-g v v :=
    eq_sub_iff_add_eq.mpr (sum_erase_add B _ hv)
  rw [sum_congr rfl (erase f),sum_congr (s₁:=B) (f:=fun u => ∑ v∈B.erase u,f v u) rfl (erase (fun u v => f v u))]
  simp only [sum_sub_distrib]
  rw [sum_comm (s:=B) (t:=B) (f:=f)]

end CH.CompromiseGeneric.Tagged
