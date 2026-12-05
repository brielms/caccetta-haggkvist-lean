import checkpoints.shen_extension.LayerTwoEnded
import LeanCH.BR.BRHighTwoCore

namespace LeanCH.BR.LayerThirdPayment
open Finset BRq2 BRq3 BR45 LayerWindowPayment

/-- The ball bound at degree two limits the total number of heads.
Designated high rows retain their full quota. -/
theorem degree_sum {D : CH.Digraph} {H P : Finset ℕ} {q r c : ℕ}
    (free : QFree D H q) (q1 : 1 ≤ q) (degree : ∀ v ∈ H, 2 ≤ (outN D H v).card)
    (sub : P ⊆ H) (high : ∀ v ∈ P, r ≤ (outN D H v).card)
    (cap : H.card + 1 ≤ 2 * q + c) :
    r*P.card + 2*(H \ P).card ≤ c*H.card := by
  classical
  have incoming (v) (vh : v ∈ H) : (inN D H v).card ≤ c := by
    have ballSize := ball_growth q q1 D H free degree v vh (q-1) (by omega)
    have inclusion : inN D H v ⊆ H \ ball D H v (q-1) := fun x xh =>
      mem_sdiff.mpr ⟨(mem_inN.mp xh).1,fun near => no_back_arc free vh near (by omega) (mem_inN.mp xh).2⟩
    have bound := card_le_card inclusion
    rw [card_sdiff_of_subset ball_subset] at bound
    have ballFits := card_le_card (ball_subset (D:=D) (W:=H) (u:=v) (k:=q-1))
    omega
  have first := sum_le_sum high
  have rest := sum_le_sum (fun v vh => degree v (mem_sdiff.mp vh).1) (s:=H \ P)
  have upper := sum_le_sum incoming
  have split := sum_sdiff sub (f:=fun v => (outN D H v).card)
  have balance : (∑ v ∈ H, (outN D H v).card) = ∑ v ∈ H, (inN D H v).card :=
    Compose.ThinRigid.sum_out_eq_sum_in D H
  rw [sum_const_nat (fun _ _ => rfl)] at first rest upper
  rw [Nat.mul_comm r P.card, Nat.mul_comm 2 _, Nat.mul_comm c H.card]
  omega

/-- The cut also preserves every outgoing head of the first layer. The
combination of this surplus and minimum degree two narrows the order test. -/
theorem test {D : CH.Digraph} {V P W Z F : Finset ℕ} {q r c t : ℕ}
    (free : QFree D V q) (topFree : QFree D Z t) (q1 : 1 ≤ q) (c2 : 2 ≤ c)
    (ps : P ⊆ V) (ws : W ⊆ V) (zs : Z ⊆ V)
    (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (pk : ∀ v ∈ P, outN D V v ⊆ P ∪ W) (wk : ∀ v ∈ W, outN D V v ⊆ P ∪ (W ∪ Z))
    (zk : ∀ v ∈ Z, outN D V v ⊆ (P ∪ W) ∪ (Z ∪ F)) :
    let n := P.card+W.card+(Z.card-(r-2))
    n+1 ≤ 2*q+c → (c-2)*n < (r-2)*P.card → r ≤ F.card+1+(Z.card-t) := by
  classical
  intro n cap surplus
  by_contra! unpaid
  obtain ⟨C,cz,size,rows⟩ := LayerClosedTop.cut_at (B:=P ∪ W) (F:=F) (d:=2)
    topFree (union_subset ps ws) zs (by omega) degree (by
      intro x xm
      rcases mem_union.mp xm with xp | xw
      · exact (pk x xp).trans subset_union_left
      · simpa only [union_assoc] using wk x xw) (by
      intro x xz
      simpa only [union_assoc] using zk x xz)
  let H := (P ∪ W) ∪ C
  have ph : P ⊆ H := subset_union_left.trans subset_union_left
  have hv : H ⊆ V := union_subset (union_subset ps ws) (cz.trans zs)
  have bound : H.card ≤ n := (card_union_le ..).trans (by dsimp [n]; have := card_union_le P W; omega)
  have high (x) (xp : x ∈ P) : r ≤ (outN D H x).card := (degree x (ps xp)).trans
    (card_le_card (fun _ h => mem_outN.mpr ⟨mem_union_left _ (pk x xp h),(mem_outN.mp h).2⟩))
  have total := degree_sum (free.mono_set hv) q1 rows ph high (by omega : H.card+1 ≤ 2*q+c)
  have keep := card_sdiff_add_card_eq_card ph
  have cEq : c=(c-2)+2 := by omega
  have rEq : r=(r-2)+2 := by omega
  have cost := Nat.mul_le_mul_left (c-2) bound
  have cr : c*H.card = (c-2)*H.card+2*H.card := by rw [←Nat.add_mul, ←cEq]
  have rr : r*P.card = (r-2)*P.card+2*P.card := by rw [←Nat.add_mul, ←rEq]
  rw [cr,rr] at total
  omega

/-- At one or more units of slack, a unit-wide second layer pays with
an arbitrarily wide third layer. -/
theorem unit {q r : ℕ} (X : ShenMinimumOrder.Source q r) (reg : OutEq r X.D X.V)
    (core : Core q X.V.card) (large : 5 ≤ r) (u : ℕ) (root : u ∈ X.V) (slack : r + 1 ≤ q) :
    let L := fun i => DotTwoPassShellTransport.layer X.D X.V i u
    (L 2).card = r+1 → r ≤ (L 4).card+1+((L 3).card-q) := by
  classical
  intro L wide
  have sub (i : ℕ) : L i ⊆ X.V := fun _ hx => ball_subset (ShapeClimbRoot.mem_layer.mp hx).1
  obtain ⟨pk,wk,zk⟩ := LayerTwoSourcePayment.source_layers X root (by omega)
  have pw : (L 1).card = r := ShapeClimbRoot.layer_one_card X.free (by omega) root (reg u root)
  by_cases tall : q < (L 3).card
  · let e := (L 3).card-q
    have pos : 1 ≤ e := by dsimp [e]; omega
    have width : (L 3).card = q+e := by dsimp [e]; omega
    have mult := Nat.mul_le_mul_left (q-1) pos
    have eqm : q*e = (q-1)*e+e := by rw [←Nat.succ_mul,show (q-1).succ = q by omega]
    have paid := LayerNativePrefix.payment (k:=3) (e:=1+e) core X.free root (by omega) X.degree
      (by decide) (by omega) (by
        change (∑ i ∈ range 3, (L (i+1)).card) ≤ q*(1+e+1)
        simp only [sum_range_succ, sum_range_zero, zero_add]
        change (L 1).card+(L 2).card+(L 3).card ≤ q*(1+e+1)
        rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]
        omega)
    change r ≤ (L 4).card + (1+e) at paid
    dsimp [e] at paid
    omega
  let n := (L 1).card+(L 2).card+((L 3).card-(r-2))
  have estimate : n ≤ r+q+3 := by dsimp [n]; omega
  by_cases small : n ≤ 2*q+1
  · apply test (c:=2) X.free (X.free.mono_set (sub 3)) (by omega) (by decide) (sub 1) (sub 2) (sub 3) X.degree pk wk zk
    · change n+1 ≤ _; omega
    · have rp : 0 < r-2 := by omega
      simpa [pw] using (Nat.mul_pos rp (by omega : 0<r))
  · have eq : q=r+1 := by omega
    apply test (c:=3) X.free (X.free.mono_set (sub 3)) (by omega) (by decide) (sub 1) (sub 2) (sub 3) X.degree pk wk zk
    · change n+1 ≤ _; omega
    · change (3-2)*n < (r-2)*(L 1).card
      have h := Nat.mul_le_mul_right r (show 3 ≤ r-2 by omega)
      simp only [pw, Nat.reduceSub, Nat.one_mul]
      omega

/-- Every wide second layer on the public minimum-order source now
satisfies the depth-three payment law for every top width when r<q. -/
theorem wide {q r : ℕ} (X : ShenMinimumOrder.Source q r) (reg : OutEq r X.D X.V)
    (core : Core q X.V.card) (large : 5 ≤ r) (u : ℕ) (root : u ∈ X.V) (slack : r + 1 ≤ q) :
    let L := fun i => DotTwoPassShellTransport.layer X.D X.V i u
    r < (L 2).card → r ≤ (L 4).card+((L 2).card-r)+((L 3).card-q) := by
  intro L broad
  by_cases small : (L 2).card = r+1
  · have bound := unit X reg core large u root slack small
    change r ≤ (L 4).card+1+((L 3).card-q) at bound
    omega
  · exact LayerClosedTop.second_excess X reg core (by omega) u root slack (show r+2 ≤ (L 2).card by omega)

end LeanCH.BR.LayerThirdPayment

#print axioms LeanCH.BR.LayerThirdPayment.degree_sum
#print axioms LeanCH.BR.LayerThirdPayment.test
#print axioms LeanCH.BR.LayerThirdPayment.unit
#print axioms LeanCH.BR.LayerThirdPayment.wide
