import checkpoints.triangle_arbitrary_20261202.deletion.BlockedLayers
import checkpoints.triangle_arbitrary_20261202.cofinal.LexPower
import Mathlib.Logic.Equiv.Fin.Rotate

namespace LeanCH.BR.TriangleDeletion.FourCopies
open Finset BRq2 BRq3

def ring4 : CH.Digraph := fun u v => decide (v=(u+1)%4)

private theorem ring_free : QFree ring4 (range 4) 3 := by
  apply qfree_of_rank_phase_on (fun _ => 0) id
  intro a ha b hb edge
  have e : b=(a+1)%4 := of_decide_eq_true edge
  exact ⟨le_rfl,fun _ => by simp [Nat.ModEq,e]⟩

private theorem ring_loop : CH.Loopless ring4 4 := by
  intro x hx
  simp only [ring4,decide_eq_false_iff_not]
  omega

private theorem ring_degree : CH.MinOutdegreeAtLeast ring4 4 1 := by
  intro x _
  refine ⟨[(x+1)%4],rfl,by simp,?_⟩
  intro v hv
  have e : v=(x+1)%4 := by simpa using hv
  exact ⟨e ▸ Nat.mod_lt _ (by decide),by simp [ring4,e]⟩

/-- Four cyclically joined copies of any host with internal parents admit
no proper deletion of three or more labels at a row cost of one. -/
theorem no_triple {H : CH.Digraph} {n : ℕ} (two : 2 ≤ n)
    (parents : ∀ v<n, ∃ u<n, u≠v ∧ H u v=true)
    {S : Finset ℕ} (sub : S ⊆ range (4*n)) (proper : (range (4*n) \ S).Nonempty)
    (cap : Removable (LexPower.product ring4 H n) (range (4*n)) S) : S.card ≤ 2 := by
  let colour (x : ℕ) : Fin 4 := ⟨(x/n)%4,Nat.mod_lt _ (by decide)⟩
  let D := LexPower.product ring4 H n
  have np : 0<n := by omega
  have rank {x : ℕ} (hx : x ∈ range (4*n)) : (colour x).val=x/n :=
    Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul np).mpr (mem_range.mp hx))
  have point (i : Fin 4) (j : ℕ) (hj : j<n) :
      i.val*n+j ∈ range (4*n) ∧ colour (i.val*n+j)=i := by
    have data := LexPower.cell np i.val j hj
    have mem := mem_range.mpr ((Nat.div_lt_iff_lt_mul np).mp (show (i.val*n+j)/n<4 by rw [data.1]; exact i.isLt))
    exact ⟨mem,Fin.ext ((rank mem).trans data.1)⟩
  have thick (i : Fin 4) : 2 ≤ ((range (4*n)).filter (fun x => colour x=i)).card := by
    let u := i.val*n+0
    let v := i.val*n+1
    have uM : u ∈ (range (4*n)).filter (fun x => colour x=i) := mem_filter.mpr (point i 0 (by omega))
    have vM : v ∈ (range (4*n)).filter (fun x => colour x=i) := mem_filter.mpr (point i 1 (by omega))
    by_contra! small
    have eq := card_le_one.mp (Nat.le_of_lt_succ small) u uM v vM
    dsimp [u,v] at eq
    omega
  have cross (x : ℕ) (hx : x∈range (4*n)) (y : ℕ) (hy : y∈range (4*n))
      (cy : colour y = finRotate 4 (colour x)) : D x y=true := by
    have move : ∀ i : Fin 4, finRotate 4 i ≠ i := by decide
    have ne : x/n ≠ y/n := by
      intro eq
      exact move _ (cy.symm.trans (Fin.ext ((rank hy).trans (eq.symm.trans (rank hx).symm))))
    have f := congrArg Fin.val cy
    rw [finRotate_apply,Fin.val_add,rank hy,rank hx] at f
    simpa [D,LexPower.product,ne,ring4] using f
  have inside (y : ℕ) (ys : y∈S) : ∃ x∈range (4*n), colour x=colour y ∧ x≠y ∧ D x y=true := by
    have yw := sub ys
    obtain ⟨j,hj,ne,edge⟩ := parents (y%n) (Nat.mod_lt _ np)
    let x := (colour y).val*n+j
    obtain ⟨xw,cx⟩ := point (colour y) j hj
    have data := LexPower.cell np (colour y).val j hj
    have same : x/n=y/n := data.1.trans (rank yw)
    exact ⟨x,xw,cx,fun e => ne (data.2.symm.trans (congrArg (fun v => v%n) e)),
      by simpa only [D,LexPower.product,ite_eq_left same,data.2,x] using edge⟩
  have orbit (i j : Fin 4) : ∃ k : ℕ, ((finRotate 4)^[k]) i=j := by
    have finite : ∀ a b : Fin 4, ∃ t : Fin 4, ((finRotate 4)^[t.val]) a=b := by decide
    obtain ⟨t,h⟩ := finite i j
    exact ⟨t.val,h⟩
  have h := (blocked_layers colour (finRotate 4) orbit (by decide) sub proper thick cross inside cap).2
  simp only [Fintype.card_fin] at h
  omega

/-- The lift preserves the sign of n−3r. In particular a hypothetical
counterexample with internal parents lifts to a counterexample in the same
density range for which every three-set is blocked, even at a minimum. -/
theorem lift {H : CH.Digraph} {n r : ℕ} (two : 2≤n)
    (safe : QFree H (range n) 3) (degree : CH.MinOutdegreeAtLeast H n r)
    (parents : ∀ v<n, ∃ u<n, u≠v ∧ H u v=true) :
    let D := LexPower.product ring4 H n
    QFree D (range (4*n)) 3 ∧ CH.MinOutdegreeAtLeast D (4*n) (n+r) ∧
      (4*n ≤ 3*(n+r) ↔ n ≤ 3*r) ∧
      ∀ S ⊆ range (4*n), (range (4*n) \ S).Nonempty → Removable D (range (4*n)) S → S.card ≤ 2 := by
  have pos : 0<n := by omega
  exact ⟨LexPower.product_free pos ring_free safe,
    by simpa using LexPower.product_degree pos ring_loop ring_degree degree,
    by omega,fun _ sub proper cap => no_triple two parents sub proper cap⟩

/-- Give each original vertex an internal directed four-cycle first. This
removes the parent assumption from the obstruction and keeps the density
inequality equivalent for integer orders, including exact equality in the
original host. -/
theorem lift_any {G : CH.Digraph} {n r : ℕ} (pos : 0<n) (lo : CH.Loopless G n)
    (safe : QFree G (range n) 3) (degree : CH.MinOutdegreeAtLeast G n r) :
    ∃ D : CH.Digraph, QFree D (range (16*n)) 3 ∧
      CH.MinOutdegreeAtLeast D (16*n) (4*n+4*r+1) ∧
      (16*n ≤ 3*(4*n+4*r+1) ↔ n ≤ 3*r) ∧
      ∀ S ⊆ range (16*n), (range (16*n) \ S).Nonempty →
        Removable D (range (16*n)) S → S.card ≤ 2 := by
  let H := LexPower.product G ring4 4
  have inner : QFree H (range (n*4)) 3 := LexPower.product_free (by decide) safe ring_free
  have rows : CH.MinOutdegreeAtLeast H (n*4) (r*4+1) :=
    LexPower.product_degree (by decide) lo degree ring_degree
  have parents (v : ℕ) (hv : v<n*4) : ∃ u<n*4, u≠v ∧ H u v=true := by
    let j := (v%4+3)%4
    let u := v/4*4+j
    have hj : j<4 := Nat.mod_lt _ (by decide)
    have cell := LexPower.cell (by decide : 0<4) (v/4) j hj
    have uc : u/4=v/4 := cell.1
    have rem : u%4=j := cell.2
    refine ⟨u,(Nat.div_lt_iff_lt_mul (by decide : 0<4)).mp
      (uc ▸ (Nat.div_lt_iff_lt_mul (by decide : 0<4)).mpr hv),?_,?_⟩
    · intro eq
      have same := congrArg (fun k => k%4) eq
      change u%4=v%4 at same
      rw [rem] at same
      dsimp only [j] at same
      omega
    · change (if u/4=v/4 then ring4 (u%4) (v%4) else _) = true
      rw [ite_eq_left uc, rem]
      simp only [ring4,decide_eq_true_eq]
      dsimp only [j]
      omega
  obtain ⟨clean,deg,_,blocked⟩ := lift (by omega : 2≤n*4) inner rows parents
  have size : 4*(n*4)=16*n := by omega
  have floor : n*4+(r*4+1)=4*n+4*r+1 := by omega
  rw [size] at clean deg blocked
  rw [floor] at deg
  exact ⟨_,clean,deg,by omega,blocked⟩

/-- A concrete witness one vertex above the boundary. Each vertex is a
minimum of indegree five, and no proper deletion of size three succeeds. -/
theorem sharp_example :
    let D := LexPower.product ring4 ring4 4
    QFree D (range 16) 3 ∧ (∀ v : Fin 16,
      (outN D (range 16) v).card=5 ∧ (BR45.inN D (range 16) v).card=5) ∧
      ∀ S ⊆ range 16, (range 16 \ S).Nonempty → Removable D (range 16) S → S.card ≤ 2 := by
  refine ⟨LexPower.product_free (by decide) ring_free ring_free,by decide,?_⟩
  intro S sub proper cap
  apply no_triple (n:=4) (by decide) _ sub proper cap
  intro v hv
  refine ⟨(v+3)%4,Nat.mod_lt _ (by decide),by omega,?_⟩
  simp only [ring4,decide_eq_true_eq]
  omega

end LeanCH.BR.TriangleDeletion.FourCopies

/-- info: 'LeanCH.BR.TriangleDeletion.FourCopies.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.FourCopies.lift
/-- info: 'LeanCH.BR.TriangleDeletion.FourCopies.lift_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.FourCopies.lift_any

/-- info: 'LeanCH.BR.TriangleDeletion.FourCopies.sharp_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.FourCopies.sharp_example
