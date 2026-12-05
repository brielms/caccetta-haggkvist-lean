import checkpoints.shen_extension.LayerDiagonalPayment
import checkpoints.shen_extension.OneSpareShellEscape

namespace LeanCH.BR.LayerFourthFloor
open Finset BRq2 BRq3 BR45 BRsGen

theorem second {q r : ℕ} (X : ShenMinimumOrder.Source q r) (reg : OutEq r X.D X.V)
    (core : LayerWindowPayment.Core q X.V.card) (large : 8 ≤ r) (u : ℕ) (root : u ∈ X.V) (rq : r ≤ q) :
    let L := fun i => DotTwoPassShellTransport.layer X.D X.V i u
    r ≤ (L 3).card+((L 2).card-q) := by
  rcases rq.eq_or_lt with eq | strict
  · subst q; exact LayerDiagonalPayment.second X reg core large u root
  · exact LayerInitialPayment.second X reg core (by omega) u root (by omega)

theorem third {q r : ℕ} (X : ShenMinimumOrder.Source q r) (reg : OutEq r X.D X.V)
    (core : LayerWindowPayment.Core q X.V.card) (large : 8 ≤ r) (u : ℕ) (root : u ∈ X.V) (rq : r ≤ q) :
    let L := fun i => DotTwoPassShellTransport.layer X.D X.V i u
    r ≤ (L 4).card+((L 2).card-r)+((L 3).card-q) := by
  rcases rq.eq_or_lt with eq | strict
  · subst q; exact LayerDiagonalPayment.third X reg core large u root
  · exact LayerInitialPayment.third X reg core large u root (by omega)

/-- Complete radius-four floor. The signed credit of a narrow third
shell enters explicitly. The existing two-deficient-shell lemma covers
the narrow second-shell support at the final boundary. -/
theorem fourth {q r : ℕ} (X : ShenMinimumOrder.Source q r) (reg : OutEq r X.D X.V)
    (core : LayerWindowPayment.Core q X.V.card) (large : 8 ≤ r) (u : ℕ) (root : u ∈ X.V)
    (rq : r ≤ q) : 4*r+1 ≤ (ball X.D X.V u 4).card := by
  classical
  let L := fun i => DotTwoPassShellTransport.layer X.D X.V i u
  have first : (L 1).card = r := ShapeClimbRoot.layer_one_card X.free (by omega) root (reg u root)
  have sub (i : ℕ) : L i ⊆ X.V := fun _ h => ball_subset (ShapeClimbRoot.mem_layer.mp h).1
  obtain ⟨pk,wk,zk⟩ := LayerTwoSourcePayment.source_layers X root (by omega)
  have mid : r ≤ (L 2).card := by
    obtain ⟨p,pm,sink⟩ := exists_sink (X.free.mono_set (sub 1)) (card_pos.mp (show 0 < (L 1).card by omega)) (by omega)
    apply (X.degree p (sub 1 pm)).trans (card_le_card ?_)
    exact fun y yh => (mem_union.mp (pk p pm yh)).resolve_left (fun yp => sink y yp (mem_outN.mp yh).2)
  have p2 := second X reg core large u root rq
  change r ≤ (L 3).card+((L 2).card-q) at p2
  have p3 := third X reg core large u root rq
  change r ≤ (L 4).card+((L 2).card-r)+((L 3).card-q) at p3
  rw [ShapeClimbRoot.card_ball_sum root 4]
  simp only [sum_range_succ,sum_range_zero,zero_add]
  change 4*r+1 ≤ 1+((L 1).card+(L 2).card+(L 3).card+(L 4).card)
  by_cases full : r ≤ (L 3).card
  · omega
  let e := (L 2).card+(L 3).card-2*r
  have ledger : (L 2).card+(L 3).card=2*r+e := by dsimp [e]; omega
  by_cases many : 3 ≤ e
  · have mult := Nat.mul_le_mul_left (q-1) many
    have spread : q*e=(q-1)*e+e := by rw [←Nat.succ_mul,show (q-1).succ=q by omega]
    have paid := LayerNativePrefix.payment (k:=3) (e:=e) core X.free root (by omega) X.degree (by decide) (by omega) (by
      change (∑ i ∈ range 3, (L (i+1)).card) ≤ q*(e+1)
      simp only [sum_range_succ,sum_range_zero,zero_add]
      change (L 1).card+(L 2).card+(L 3).card ≤ q*(e+1)
      rw [Nat.mul_succ]; omega)
    change r ≤ (L 4).card+e at paid
    omega
  by_cases pair : e=2
  · let B := L 1 ∪ L 2
    have bsize : B.card = r+(L 2).card := by
      rw [show B=L 1 ∪ L 2 from rfl,card_union_of_disjoint (ShapeClimbRoot.layer_disjoint (by decide : 1 < 2)),first]
    have mult := Nat.mul_le_mul_right B.card (show 3 ≤ r-3 by omega)
    have paid := LayerPrefixDegreeSum.full (B:=B) (Z:=L 3) (F:=L 4) (d:=3) (c:=4) X.free
      (by omega) (ball_all q (by omega)) (by decide) (union_subset (sub 1) (sub 2)) (sub 3) X.degree (by
        intro x xm
        rcases mem_union.mp xm with xp | xw
        · exact (pk x xp).trans subset_union_left
        · simpa only [B,union_assoc] using wk x xw) (by
        intro x xz
        simpa only [B,union_assoc] using zk x xz) (by omega) (by simp only [Nat.reduceSub,Nat.one_mul]; omega)
    omega
  by_cases cap : (L 2).card ≤ q+1
  · have price := SparseCycleReturns.two_deficient X.free root X.degree (reg u root) (by omega) rq cap
      (show (L 3).card < r by omega)
    change r ≤ (L 4).card at price
    omega
  let a := r-(L 3).card
  have za : (L 3).card+a=r := by dsimp [a]; omega
  by_cases three : 3 ≤ a
  · have mult := Nat.mul_le_mul_left (q-1) three
    have spread : q*a=(q-1)*a+a := by rw [←Nat.succ_mul,show (q-1).succ=q by omega]
    have paid := LayerNativePrefix.payment (k:=2) (e:=a-1) core X.free root (by omega) X.degree (by decide) (by omega) (by
      change (∑ i ∈ range 2, (L (i+1)).card) ≤ q*(a-1+1)
      simp only [sum_range_succ,sum_range_zero,zero_add]
      change (L 1).card+(L 2).card ≤ q*(a-1+1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ a)]; omega)
    change r ≤ (L 3).card+(a-1) at paid
    omega
  have high := Nat.mul_le_mul_right r (show 6 ≤ r-2 by omega)
  by_cases two : a=2
  · have paid := LayerPrefixDegreeSum.full (B:=L 1) (Z:=L 2) (F:=L 3) (d:=2) (c:=4) X.free
      (by omega) (fun D V f reg v vm => ball_growth q (by omega) D V f (fun x xm => (reg x xm).ge) v vm (q-1) (by omega))
      (by decide) (sub 1) (sub 2) X.degree pk (fun x xm => by simpa only [union_assoc] using wk x xm)
      (by omega) (by simp only [Nat.reduceSub,first]; omega)
    omega
  have one : a=1 := by omega
  have paid := LayerThirdPayment.test (c:=4) X.free (X.free.mono_set (sub 3))
    (by omega) (by decide) (sub 1) (sub 2) (sub 3) X.degree pk wk zk (by omega) (by
      simp only [Nat.reduceSub,first]; omega)
  change r ≤ (L 4).card+1+((L 3).card-q) at paid
  omega

/-- A complementary forward ball is deficient on the very same finite
source. The vertex is selected by the source's attained minimum. -/
theorem witness_of_floor {q r k : ℕ} (X : ShenMinimumOrder.Source q r) (time : k ≤ q)
    (floor : ∀ v ∈ X.V, k * r + 1 ≤ (ball X.D X.V v k).card) :
    ∃ v ∈ X.V, (ball X.D X.V v (q-k)).card=X.floor (q-k) ∧
      k*r+(ball X.D X.V v (q-k)).card ≤ X.V.card := by
  have bound := card_ge_of_two_balls X.free (by omega : k+(q-k) ≤ q) floor
    (fun _ vm => X.floor_le (q-k) vm) X.nonempty
  obtain ⟨v,vm,eq⟩ := X.attains (q-k)
  exact ⟨v,vm,eq,by omega⟩

theorem witness {q r : ℕ} (X : ShenMinimumOrder.Source q r) (reg : OutEq r X.D X.V)
    (core : LayerWindowPayment.Core q X.V.card) (large : 8 ≤ r) (rq : r ≤ q) :
    ∃ v ∈ X.V, (ball X.D X.V v (q-4)).card=X.floor (q-4) ∧
      4*r+(ball X.D X.V v (q-4)).card ≤ X.V.card := by
  exact witness_of_floor X (by omega) (fun v vm => fourth X reg core large v vm rq)

end LeanCH.BR.LayerFourthFloor

#print axioms LeanCH.BR.LayerFourthFloor.second
#print axioms LeanCH.BR.LayerFourthFloor.third
#print axioms LeanCH.BR.LayerFourthFloor.fourth
#print axioms LeanCH.BR.LayerFourthFloor.witness
