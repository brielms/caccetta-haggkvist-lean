import checkpoints.shen_extension.LayerThirdPayment

namespace LeanCH.BR.LayerPrefixDegreeSum
open Finset BRq2 BRq3 BR45

/-- A radius bound prices all the high rows in a quota-d induced host. -/
theorem budget {D : CH.Digraph} {H B : Finset ℕ} {q r d c : ℕ}
    (free : QFree D H q) (q1 : 1 ≤ q) (ballLaw : Ball q d) (dr : d ≤ r) (dc : d ≤ c)
    (degree : ∀ v ∈ H, d ≤ (outN D H v).card)
    (sub : B ⊆ H) (high : ∀ v ∈ B, r ≤ (outN D H v).card)
    (cap : H.card ≤ d * (q - 1) + 1 + c) : (r-d)*B.card ≤ (c-d)*H.card := by
  classical
  have incoming (v) (vh : v ∈ H) : (inN D H v).card ≤ c := by
    have grow := ball_of_min ballLaw free degree v vh
    have inclusion : inN D H v ⊆ H \ ball D H v (q-1) := fun x hit =>
      mem_sdiff.mpr ⟨(mem_inN.mp hit).1,fun near => no_back_arc free vh near (by omega) (mem_inN.mp hit).2⟩
    have count := card_le_card inclusion
    rw [card_sdiff_of_subset ball_subset] at count
    have room := card_le_card (ball_subset (D:=D) (W:=H) (u:=v) (k:=q-1))
    omega
  have first := sum_le_sum high
  have rest := sum_le_sum (fun v vh => degree v (mem_sdiff.mp vh).1) (s:=H \ B)
  have upper := sum_le_sum incoming
  have split := sum_sdiff sub (f:=fun v => (outN D H v).card)
  have balance : (∑ v ∈ H, (outN D H v).card) = ∑ v ∈ H, (inN D H v).card := Compose.ThinRigid.sum_out_eq_sum_in D H
  rw [sum_const_nat (fun _ _ => rfl)] at first rest upper
  have count := card_sdiff_add_card_eq_card sub
  have combined : r*B.card+d*(H \ B).card ≤ c*H.card := by
    rw [Nat.mul_comm r B.card,Nat.mul_comm d _,Nat.mul_comm c H.card]; omega
  have rr : r*B.card=(r-d)*B.card+d*B.card := by rw [←Nat.add_mul,Nat.sub_add_cancel dr]
  have cc : c*H.card=(c-d)*H.card+d*H.card := by rw [←Nat.add_mul,Nat.sub_add_cancel dc]
  have dd := congrArg (fun x => d*x) count
  simp only [Nat.mul_add] at dd
  rw [rr,cc] at combined
  omega

/-- When the entire positive prefix is kept, every row before the top
retains every head. Their degree surplus can force payment beyond qd vertices. -/
theorem full {D : CH.Digraph} {V B Z F : Finset ℕ} {q r d c : ℕ}
    (free : QFree D V q) (q1 : 1 ≤ q) (ballLaw : Ball q d) (dc : d ≤ c)
    (bv : B ⊆ V) (zv : Z ⊆ V) (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (early : ∀ x ∈ B, outN D V x ⊆ B ∪ Z) (top : ∀ x ∈ Z, outN D V x ⊆ (B ∪ Z) ∪ F)
    (cap : B.card + Z.card ≤ d * (q - 1) + 1 + c)
    (surplus : (c - d) * (B.card + Z.card) < (r - d) * B.card) : r < F.card+d := by
  classical
  by_contra! unpaid
  let H := B ∪ Z
  have high (v) (vb : v ∈ B) : r ≤ (outN D H v).card := (degree v (bv vb)).trans
    (card_le_card (fun _ yh => mem_outN.mpr ⟨early v vb yh,(mem_outN.mp yh).2⟩))
  have low (v) (vh : v ∈ H) : d ≤ (outN D H v).card := by
    rcases mem_union.mp vh with vb | vz
    · exact (show d ≤ r by omega).trans (high v vb)
    have incl : outN D V v ⊆ outN D H v ∪ F := fun _ yh =>
      (mem_union.mp (top v vz yh)).elim (fun yold => mem_union_left _ (mem_outN.mpr ⟨yold,(mem_outN.mp yh).2⟩))
        (mem_union_right _)
    have count := (degree v (zv vz)).trans ((card_le_card incl).trans (card_union_le ..))
    omega
  have size : H.card ≤ B.card+Z.card := card_union_le ..
  have bound := budget (free.mono_set (union_subset bv zv)) q1 ballLaw (by omega) dc low subset_union_left high (size.trans cap)
  exact surplus.not_ge (bound.trans (Nat.mul_le_mul_left _ size))

/-- The trimmed-top host keeps all heads of rows whose heads stayed in
the earlier prefix. This applies at every depth and every top width. -/
theorem trimmed {D : CH.Digraph} {V A B Z F : Finset ℕ} {q r d c : ℕ}
    (free : QFree D V q) (q1 : 1 ≤ q) (ballLaw : Ball q d) (dc : d ≤ c)
    (ab : A ⊆ B) (bv : B ⊆ V) (zv : Z ⊆ V) (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (deep : ∀ x ∈ A, outN D V x ⊆ B)
    (early : ∀ x ∈ B, outN D V x ⊆ B ∪ Z) (top : ∀ x ∈ Z, outN D V x ⊆ (B ∪ Z) ∪ F) :
    let n := B.card + (Z.card-(r-d))
    n ≤ d*(q-1)+1+c → (c-d)*n < (r-d)*A.card → r < F.card+d+(Z.card-q) := by
  intro n cap surplus
  by_contra! unpaid
  obtain ⟨C,cz,size,low⟩ := LayerClosedTop.cut (d:=d) (F:=F) free bv zv (by omega) degree early top
  have high (v) (va : v ∈ A) : r ≤ (outN D (B ∪ C) v).card := (degree v (bv (ab va))).trans
    (card_le_card (fun _ yh => mem_outN.mpr ⟨mem_union_left _ (deep v va yh),(mem_outN.mp yh).2⟩))
  have count : (B ∪ C).card ≤ n := (card_union_le ..).trans (by dsimp [n]; omega)
  have bound := budget (free.mono_set (union_subset bv (cz.trans zv))) q1 ballLaw (by omega) dc low
    (ab.trans subset_union_left) high (count.trans cap)
  exact surplus.not_ge (bound.trans (Nat.mul_le_mul_left _ count))

end LeanCH.BR.LayerPrefixDegreeSum

#print axioms LeanCH.BR.LayerPrefixDegreeSum.budget
#print axioms LeanCH.BR.LayerPrefixDegreeSum.full
#print axioms LeanCH.BR.LayerPrefixDegreeSum.trimmed
