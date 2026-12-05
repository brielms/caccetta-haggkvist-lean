import checkpoints.shen_extension.LayerFourthFloor
import checkpoints.shen_extension.LayerUnitWidePayment
import checkpoints.shen_extension.R10FifthPatterns
import checkpoints.shen_extension.BoundaryOneOmission

set_option maxHeartbeats 1500000

namespace LeanCH.BR.LayerFifthFloor
open Finset BRq2 BRq3 BR45 BRsGen

/-- Four remaining arrangements of the first four shells. The wide
shell may occupy either position, or its excess may be split over two.
Each exclusion uses rows on the same native BFS. -/
theorem patterns {q r : ℕ} (X : ShenMinimumOrder.Source q r) (reg : OutEq r X.D X.V)
    (large : 8 ≤ r) (slack : r + 2 ≤ q) (u : ℕ) (root : u ∈ X.V) :
    let L := fun i => DotTwoPassShellTransport.layer X.D X.V i u
    ((L 2).card=r ∧ (L 3).card=r+1 ∧ (L 4).card=r ∨
     (L 2).card=r+1 ∧ (L 3).card=r ∧ (L 4).card=r ∨
     (L 2).card=r+1 ∧ (L 3).card=r+1 ∧ (L 4).card < r ∨
     (L 2).card=r+2 ∧ (L 3).card=r ∧ (L 4).card < r) → r ≤ (L 5).card+1 := by
  intro L shapes
  have pw : (L 1).card=r := ShapeClimbRoot.layer_one_card X.free (by omega) root (reg u root)
  have sub (i : ℕ) : L i ⊆ X.V := fun _ h => ball_subset (ShapeClimbRoot.mem_layer.mp h).1
  obtain ⟨pk,wk,zk⟩ := LayerTwoSourcePayment.source_layers X root (by omega)
  rcases shapes with ⟨w,z,f⟩ | ⟨w,z,f⟩ | ⟨w,z,f⟩ | ⟨w,z,f⟩
  · exact LayerUnitWidePayment.on_source X (by omega) u root slack 4 (by decide) (by omega)
      (fun i i1 hi => by
        rcases (show i=1 ∨ i=2 by omega) with rfl | rfl
        · exact pw
        · exact w) z f.le
  · by_contra! dip
    apply WideTwoFlat.wide_two_flat_false (g:=1) (fun i => L (i+1)) X.free (by omega) slack (by omega) (by decide)
      (fun i => sub (i+1)) (fun i hi => by simpa [show i=0 by omega] using pw)
      (fun i hi => (by omega : False).elim) w z f (show (L 5).card+1 ≤ r by omega)
      (fun i _ v vm => X.degree v (sub (i+1) vm)) ?_ (fun _ xm => ShapeClimbRoot.parent_mem root (by decide : 1 ≤ 1) xm)
    intro i hi v vm x xh
    obtain ⟨j,j1,jt,xj⟩ := ShapeClimbRoot.head_mem X.free root (by omega : 1 ≤ i+1) (by omega) vm xh
    exact ⟨j-1,by omega,by simpa only [Nat.sub_add_cancel j1] using xj⟩
  · exact (UnitWideWide.uww_layers_false X.free (sub 1) (sub 2) (sub 3) pw w z (by omega : (L 4).card+1 ≤ r)
      (by omega) slack (fun v vm => X.degree v (sub 1 vm)) (fun v vm => X.degree v (sub 2 vm))
      (fun v vm => X.degree v (sub 3 vm)) pk (fun x xm => by simpa only [union_assoc] using wk x xm)
      (fun x xm => by simpa only [union_assoc] using zk x xm)
      (fun x xm => ShapeClimbRoot.parent_mem root (by decide : 1 ≤ 2) xm)).elim
  · exact (DoubleWideFlat.dwf_false X.free (sub 1) (sub 2) (sub 3)
      (ShapeClimbRoot.layer_disjoint (by decide : 1 < 3)) (ShapeClimbRoot.layer_disjoint (by decide : 2 < 3))
      pw w z (by omega : (L 4).card+1 ≤ r) (by omega) slack (fun v vm => X.degree v (sub 1 vm))
      (fun v vm => X.degree v (sub 2 vm)) (fun v vm => X.degree v (sub 3 vm)) pk
      (fun x xm => by simpa only [union_assoc] using wk x xm)
      (fun x xm => by simpa only [union_assoc] using zk x xm)).elim

/-- Presburger arithmetic after the smaller-host and layer exclusions.
The variables x,a,b are the signed excesses at three consecutive depths. -/
theorem width_cases {q r W Z F G x a b : ℕ}
    (slack : r + 2 ≤ q) (ex : W = r + x) (ea : W + Z = 2*r+a) (eb : W + Z + F=3*r+b)
    (bad : W + Z + F+G < 4 * r) (small : b ≤ 2) (ab : a ≤ b + 2) (xb : x ≤ a + 2)
    (p2 : r ≤ Z + (W - q)) (p3 : r ≤ F + (W - r) + (Z - q))
    (closed : r < G + 3 + (F - q)) (lowerZ : r < Z + 2) (lowerF : r ≤ F + 1 + (Z - q))
    (flat : ¬(W=r ∧ Z=r)) (one : W = r + 1 → Z ≤ r → r ≤ F)
    (two : W ≤ q + 1 → Z < r → r ≤ F) :
    (W=r ∧ Z=r+1 ∧ F=r ∨ W=r+1 ∧ Z=r ∧ F=r ∨
      W=r+1 ∧ Z=r+1 ∧ F < r ∨ W=r+2 ∧ Z=r ∧ F < r) ∧ G+1 < r := by
  have fcap : F ≤ q := by omega
  have b1 : b ≤ 1 := by omega
  have rule1 : W ≠ r+1 ∨ r<Z ∨ r ≤ F := by by_contra! h; exact h.2.2.not_ge (one h.1 h.2.1)
  have rule2 : q+1<W ∨ r ≤ Z ∨ r ≤ F := by by_contra! h; exact h.2.2.not_ge (two h.1 h.2.1)
  clear one two small closed
  interval_cases b <;> interval_cases a <;> interval_cases x <;> omega

/-- Full radius-five floor on all rows at least two above the degree.
A failed floor bounds the excesses x,a,b through the second, third and
fourth shells. Trimmed quotas three and two reduce the residue to the
four graph patterns above. -/
theorem fifth {q r : ℕ} (X : ShenMinimumOrder.Source q r) (reg : OutEq r X.D X.V)
    (core : LayerWindowPayment.Core q X.V.card) (large : 8 ≤ r) (u : ℕ) (root : u ∈ X.V)
    (slack : r + 2 ≤ q) : 5*r+1 ≤ (ball X.D X.V u 5).card := by
  classical
  let L := fun i => DotTwoPassShellTransport.layer X.D X.V i u
  let P := (L 1).card
  let W := (L 2).card
  let Z := (L 3).card
  let F := (L 4).card
  let G := (L 5).card
  have first : P=r := ShapeClimbRoot.layer_one_card X.free (by omega) root (reg u root)
  have sub (i : ℕ) : L i ⊆ X.V := fun _ h => ball_subset (ShapeClimbRoot.mem_layer.mp h).1
  obtain ⟨pk,wk,zk⟩ := LayerTwoSourcePayment.source_layers X root (by omega)
  have mid : r ≤ W := by
    obtain ⟨p,pm,sink⟩ := exists_sink (X.free.mono_set (sub 1)) (card_pos.mp (show 0 < P by omega)) (show P ≤ q by omega)
    exact (X.degree p (sub 1 pm)).trans (card_le_card (fun y yh =>
      (mem_union.mp (pk p pm yh)).resolve_left (fun yp => sink y yp (mem_outN.mp yh).2)))
  have p2 := LayerInitialPayment.second X reg core (by omega) u root (by omega)
  have p3 := LayerInitialPayment.third X reg core large u root (by omega)
  change r ≤ Z+(W-q) at p2
  change r ≤ F+(W-r)+(Z-q) at p3
  have b4 := LayerFourthFloor.fourth X reg core large u root (by omega)
  rw [ShapeClimbRoot.card_ball_sum root 4] at b4
  simp only [sum_range_succ,sum_range_zero,zero_add] at b4
  change 4*r+1 ≤ 1+(P+W+Z+F) at b4
  rw [ShapeClimbRoot.card_ball_sum root 5]
  simp only [sum_range_succ,sum_range_zero,zero_add]
  change 5*r+1 ≤ 1+(P+W+Z+F+G)
  by_contra! bad
  let x := W-r
  let a := W+Z-2*r
  let b := W+Z+F-3*r
  have ex : W=r+x := by dsimp [x]; omega
  have ea : W+Z=2*r+a := by dsimp [a]; omega
  have eb : W+Z+F=3*r+b := by dsimp [b]; omega
  have spread (d : ℕ) : q*d = (q-1)*d+d := by rw [←Nat.succ_mul,show (q-1).succ=q by omega]
  have prefix2 (d : ℕ) (vol : P+W ≤ q*(d+1)) : r ≤ Z+d := LayerNativePrefix.payment (k:=2)
    core X.free root (by omega) X.degree (by decide) (by omega) (by simpa only [sum_range_succ,sum_range_zero,zero_add] using vol)
  have prefix3 (d : ℕ) (vol : P+W+Z ≤ q*(d+1)) : r ≤ F+d := LayerNativePrefix.payment (k:=3)
    core X.free root (by omega) X.degree (by decide) (by omega) (by simpa only [sum_range_succ,sum_range_zero,zero_add] using vol)
  have prefix4 (d : ℕ) (vol : P+W+Z+F ≤ q*(d+1)) : r ≤ G+d := LayerNativePrefix.payment (k:=4)
    core X.free root (by omega) X.degree (by decide) (by omega) (by simpa only [sum_range_succ,sum_range_zero,zero_add] using vol)
  have b2 : b ≤ 2 := by
    by_contra! many
    have mult := Nat.mul_le_mul_left (q-1) many
    have eq := spread b
    have cost := prefix4 b (by rw [Nat.mul_succ]; omega)
    omega
  have aBound : a ≤ b+2 := by
    by_contra! big
    let d := a-b
    have high : 3 ≤ d := by dsimp [d]; omega
    have eq := spread d
    have mult := Nat.mul_le_mul_left (q-1) high
    have bal : a=b+d := by dsimp [d]; omega
    have paid := prefix3 (d-1) (by rw [Nat.sub_add_cancel (by omega : 1 ≤ d)]; omega)
    omega
  have xBound : x ≤ a+2 := by
    by_contra! big
    let d := x-a
    have high : 3 ≤ d := by dsimp [d]; omega
    have eq := spread d
    have mult := Nat.mul_le_mul_left (q-1) high
    have bal : x=a+d := by dsimp [d]; omega
    have paid := prefix2 (d-1) (by rw [Nat.sub_add_cancel (by omega : 1 ≤ d)]; omega)
    omega
  have closed := LayerClosedTop.on_ball (k:=3) (d:=3) core X.free root (by omega) X.degree
    (by decide) (by omega) (by
      simp only [sum_range_succ,sum_range_zero,zero_add]
      change P+W+Z+(F-(r-3)) ≤ q*3
      omega)
  change r < G+3+(F-q) at closed
  have high := Nat.mul_le_mul_right r (show 3 ≤ r-2 by omega)
  have lowerZ := LayerPrefixDegreeSum.full (B:=L 1) (Z:=L 2) (F:=L 3) (d:=2) (c:=3)
    X.free (by omega)
    (fun D V f reg v vm => ball_growth q (by omega) D V f (fun v vm => (reg v vm).ge) v vm (q-1) (by omega))
    (by decide) (sub 1) (sub 2) X.degree pk (fun v vm => by simpa only [union_assoc] using wk v vm) (by
      change P+W ≤ 2*(q-1)+1+3; omega) (by
      change (3-2)*(P+W) < (r-2)*P
      rw [first]; omega)
  change r < Z+2 at lowerZ
  have lowerF := LayerThirdPayment.test (c:=3) X.free (X.free.mono_set (sub 3)) (by omega) (by decide)
    (sub 1) (sub 2) (sub 3) X.degree pk wk zk (by
      change P+W+(Z-(r-2))+1 ≤ 2*q+3; omega) (by
      change (3-2)*(P+W+(Z-(r-2))) < (r-2)*P
      rw [first]; omega)
  change r ≤ F+1+(Z-q) at lowerF
  have one (eq : W=r+1) (narrow : Z ≤ r) : r ≤ F :=
    OneOmissionSinkBank.fourth_at_boundary X.free root X.degree (by omega) (by omega) (reg u root) eq narrow
  have two (cap : W ≤ q+1) (narrow : Z < r) : r ≤ F :=
    SparseCycleReturns.two_deficient X.free root X.degree (reg u root) (by omega) (by omega) cap narrow
  by_cases flat : W=r ∧ Z=r
  · have paid := LayerInitialPayment.narrow_flat X (by omega) u root (by omega) 4 (by decide) (by omega)
      (fun i i1 i4 => by
        rcases (show i=1 ∨ i=2 ∨ i=3 by omega) with rfl | rfl | rfl
        · exact first
        · exact flat.1
        · exact flat.2) (show F ≤ q by omega)
    change r ≤ G at paid
    omega
  obtain ⟨shapes,low⟩ := width_cases slack ex ea eb (by omega) b2 aBound xBound
    p2 p3 closed lowerZ lowerF flat one two
  exact low.not_ge (patterns X reg large slack u root shapes)

theorem witness {q r : ℕ} (X : ShenMinimumOrder.Source q r) (reg : OutEq r X.D X.V)
    (core : LayerWindowPayment.Core q X.V.card) (large : 8 ≤ r) (slack : r + 2 ≤ q) :
    ∃ v ∈ X.V, (ball X.D X.V v (q-5)).card=X.floor (q-5) ∧
      5*r+(ball X.D X.V v (q-5)).card ≤ X.V.card :=
  LayerFourthFloor.witness_of_floor X (by omega) (fun v vm => fifth X reg core large v vm slack)

end LeanCH.BR.LayerFifthFloor

#print axioms LeanCH.BR.LayerFifthFloor.patterns
#print axioms LeanCH.BR.LayerFifthFloor.fifth
#print axioms LeanCH.BR.LayerFifthFloor.witness
