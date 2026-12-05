import checkpoints.shen_extension.LayerThirdCircle
import checkpoints.shen_extension.R10FlatClean

namespace LeanCH.BR.LayerInitialPayment
open Finset BRq2 BRq3 LayerWindowPayment

/-- Transport the worker's two flat-prefix laws to the labelled native
BFS, with every degree, predecessor and disjointness premise supplied. -/
theorem narrow_flat {q r : ℕ} (X : ShenMinimumOrder.Source q r) (large : 3 ≤ r)
    (u : ℕ) (root : u ∈ X.V) (slack : r + 1 ≤ q) (k : ℕ) (lo : 2 ≤ k) (hi : k < q) :
    let L := fun i => DotTwoPassShellTransport.layer X.D X.V i u
    (∀ i, 1 ≤ i → i < k → (L i).card = r) → (L k).card ≤ q → r ≤ (L (k+1)).card := by
  intro L flat top
  have sub (i : ℕ) : L i ⊆ X.V := fun _ hx => ball_subset (ShapeClimbRoot.mem_layer.mp hx).1
  have dep (i : ℕ) (_ : i ≤ k) (x) (xi : x ∈ L i) : Walk X.D X.V u x i := by
    obtain ⟨xb,no⟩ := ShapeClimbRoot.mem_layer.mp xi
    obtain ⟨xv,j,ji,path⟩ := mem_ball.mp xb
    by_cases same : j = i
    · simpa only [same] using path
    · exact (no (mem_ball.mpr ⟨xv,j,by omega,path⟩)).elim
  have heads (i : ℕ) (i1 : 1 ≤ i) (ik : i ≤ k) (v) (vi : v ∈ L i) (x) (xh : x ∈ outN X.D X.V v) :
      ∃ j, j ≤ i+1 ∧ x ∈ L j := by
    obtain ⟨j,_,bound,xj⟩ := ShapeClimbRoot.head_mem X.free root i1 (by omega) vi xh
    exact ⟨j,bound,xj⟩
  have pred (z) (zm : z ∈ L k) : ∃ p ∈ L (k-1), X.D p z = true := by
    exact ShapeClimbRoot.parent_mem root (by omega : 1 ≤ k-1) (by simpa only [Nat.sub_add_cancel (by omega : 1 ≤ k)] using zm)
  have dis : Disjoint (L (k-1)) (L k) := ShapeClimbRoot.layer_disjoint (by omega)
  have quota (i : ℕ) (_ : 1 ≤ i) (_ : i < k) (x) (xm : x ∈ L i) := X.degree x (sub i xm)
  have clean : ∃ z ∈ L k, outN X.D X.V z ⊆ L (k+1) := by
    by_cases bigger : r+2 ≤ q
    · exact ClaudeTsmall.clean_vertex L X.free sub large bigger lo hi dep flat top dis quota heads pred
    · have eq : q=r+1 := by omega
      exact ClaudeTsmall.cv_slack1 L (eq ▸ X.free) sub large lo (by omega) dep flat (by omega) dis quota heads pred
  obtain ⟨z,zm,keep⟩ := clean
  exact (X.degree z (sub k zm)).trans (card_le_card keep)

/-- Depth two with every possible second-layer width. -/
theorem second {q r : ℕ} (X : ShenMinimumOrder.Source q r) (reg : OutEq r X.D X.V)
    (core : Core q X.V.card) (large : 3 ≤ r) (u : ℕ) (root : u ∈ X.V) (slack : r + 1 ≤ q) :
    let L := fun i => DotTwoPassShellTransport.layer X.D X.V i u
    r ≤ (L 3).card+((L 2).card-q) := by
  intro L
  have pw : (L 1).card = r := ShapeClimbRoot.layer_one_card X.free (by omega) root (reg u root)
  by_cases narrow : (L 2).card ≤ q
  · have paid := narrow_flat X large u root slack 2 (by decide) (by omega) (fun i i1 i2 => by
      have eq : i=1 := by omega
      exact eq ▸ pw) narrow
    change r ≤ (L 3).card at paid
    omega
  let m := (L 2).card-q
  have pos : 1 ≤ m := by dsimp [m]; omega
  have w : (L 2).card=q+m := by dsimp [m]; omega
  have mult := Nat.mul_le_mul_left (q-1) pos
  have qm : q*m=(q-1)*m+m := by rw [←Nat.succ_mul,show (q-1).succ=q by omega]
  exact LayerNativePrefix.payment (k:=2) (e:=m) core X.free root (by omega) X.degree (by decide) (by omega) (by
    change (∑ i ∈ range 2, (L (i+1)).card) ≤ q*(m+1)
    simp only [sum_range_succ, sum_range_zero, zero_add]
    change (L 1).card+(L 2).card ≤ q*(m+1)
    rw [Nat.mul_succ]; omega)

/-- Depth three with every possible second and third layer, including a
top of width q+1. This is Law U at depth three on the public degree range. -/
theorem third {q r : ℕ} (X : ShenMinimumOrder.Source q r) (reg : OutEq r X.D X.V)
    (core : Core q X.V.card) (large : 8 ≤ r) (u : ℕ) (root : u ∈ X.V) (slack : r + 1 ≤ q) :
    let L := fun i => DotTwoPassShellTransport.layer X.D X.V i u
    r ≤ (L 4).card+((L 2).card-r)+((L 3).card-q) := by
  classical
  intro L
  have pw : (L 1).card = r := ShapeClimbRoot.layer_one_card X.free (by omega) root (reg u root)
  have sub (i : ℕ) : L i ⊆ X.V := fun _ hx => ball_subset (ShapeClimbRoot.mem_layer.mp hx).1
  obtain ⟨pk,_,_⟩ := LayerTwoSourcePayment.source_layers X root (by omega)
  by_cases broad : r < (L 2).card
  · exact LayerThirdPayment.wide X reg core (by omega) u root slack broad
  have flat : (L 2).card = r := by
    obtain ⟨p,pp,sink⟩ := exists_sink (X.free.mono_set (sub 1)) (card_pos.mp (show 0 < (L 1).card by omega)) (by omega)
    have row : outN X.D X.V p ⊆ L 2 := fun y yh =>
      (mem_union.mp (pk p pp yh)).resolve_left (fun yp => sink y yp (mem_outN.mp yh).2)
    have lower := (X.degree p (sub 1 pp)).trans (card_le_card row)
    omega
  by_cases narrow : (L 3).card ≤ q
  · have paid := narrow_flat X (by omega) u root slack 3 (by decide) (by omega) (fun i lo hi => by
      rcases (show i=1 ∨ i=2 by omega) with rfl | rfl
      · exact pw
      · exact flat) narrow
    change r ≤ (L 4).card at paid
    omega
  by_cases boundary : (L 3).card=q+1
  · have paid := LayerThirdCircle.one_over X reg large u root slack flat boundary
    change r ≤ (L 4).card+1 at paid
    omega
  let m := (L 3).card-q
  have two : 2 ≤ m := by dsimp [m]; omega
  have w : (L 3).card=q+m := by dsimp [m]; omega
  have mult := Nat.mul_le_mul_left (q-1) two
  have qm : q*m=(q-1)*m+m := by rw [←Nat.succ_mul,show (q-1).succ=q by omega]
  have paid := LayerNativePrefix.payment (k:=3) (e:=m) core X.free root (by omega) X.degree (by decide) (by omega) (by
    change (∑ i ∈ range 3, (L (i+1)).card) ≤ q*(m+1)
    simp only [sum_range_succ, sum_range_zero, zero_add]
    change (L 1).card+(L 2).card+(L 3).card ≤ q*(m+1)
    rw [Nat.mul_succ]; omega)
  change r ≤ (L 4).card+m at paid
  dsimp [m] at paid
  omega

end LeanCH.BR.LayerInitialPayment

#print axioms LeanCH.BR.LayerInitialPayment.narrow_flat
#print axioms LeanCH.BR.LayerInitialPayment.second
#print axioms LeanCH.BR.LayerInitialPayment.third
