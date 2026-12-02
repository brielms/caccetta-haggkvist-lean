import checkpoints.triangle_arbitrary_20261202.deletion.MinimumAnchor
import checkpoints.shen_extension.BypassRepair

namespace LeanCH.BR.TriangleDeletion
open Finset BRq2 BRq3 BypassRepair FundedCascade DeleteRepair

/-- For a specified surviving target, failure of a one-row bypass forces a
tight return and identifies a second deleted label hit by the return's last
tail. This version does not assume any other erased head of the bypassed
vertex is also hit by the blocker. -/
theorem shortcut_or_return {D : CH.Digraph} {W S : Finset ℕ} {r q x p z : ℕ}
    (safe : QFree D W q) (hq : 2≤q) (rp : 0<r) (ps : p∈W) (xs : x∈W\S) (zs : z∈W\S)
    (xp : D x p=true) (pz : D p z=true) (xz : D x z≠true)
    (degrees : ∀ v∈W, r≤(outN D W v).card)
    (others : ∀ y∈W\S, y≠x → (outN D S y).card≤1)
    (loss : (outN D S x).card≤2) :
    let U := W\S
    (∃ E : CH.Digraph, QFree E U q ∧ ∀ v∈U, r-1≤(outN E U v).card) ∨
    ∃ y∈U, D y x=true ∧ D y p≠true ∧ (outN D U y).card=r-1 ∧
      (∃ h∈S, h≠p ∧ D y h=true) ∧ Walk D U z y (q-2) := by
  classical
  let U := W\S
  have uv : U⊆W := sdiff_subset
  have rows (v : ℕ) (vu : v∈U) (ne : v≠x) : r-1≤(outN D U v).card := by
    have total := (degrees v (uv vu)).trans (row_loss_bound (S:=S) v)
    change r≤(outN D U v).card+_ at total
    have lim := others v vu ne
    omega
  have one : r-1≤(outN D U x).card+1 := by
    have total := (degrees x (uv xs)).trans (row_loss_bound (S:=S) x)
    change r≤(outN D U x).card+_ at total
    omega
  by_cases on : z∈active D (via D U x p) {x} (spare D U (r-1)) (q-1)
  · obtain ⟨y,yu,yx,back,yp,low,walk⟩ := unpaid_return safe hq uv xs zs ps xp pz xz on
    have hi := degrees y (uv yu)
    exact Or.inr ⟨y,yu,back,yp,low.antisymm (rows y yu yx),lost_other_label low (by omega) yp,walk.mono via_subset⟩
  · exact Or.inl (shortcut_host safe hq uv zs ps pz xz rows one on)

/-- Use a lone blocker x and one deleted head p to lower the degree by one.
Either the surviving carrier supports the repaired graph, p has a deleted
head missed by x, or every fresh shortcut through p has a tight return.
At q=3 the return is z→y→x and y hits a different deleted vertex. -/
theorem blocker_repair {D : CH.Digraph} {W S : Finset ℕ} {r q x p : ℕ}
    (safe : QFree D W q) (hq : 2≤q) (rp : 0<r) (sub : S⊆W) (ps : p∈S)
    (xs : x∈W\S) (xp : D x p=true)
    (degrees : ∀ v∈W, r≤(outN D W v).card)
    (compare : (outN D W x).card ≤ (outN D W p).card)
    (others : ∀ y∈W\S, y≠x → (outN D S y).card≤1)
    (loss : (outN D S x).card≤2) :
    let U := W\S
    (∃ E : CH.Digraph, QFree E U q ∧ ∀ v∈U, r-1≤(outN E U v).card) ∨
    (∃ h∈S, D p h=true ∧ D x h≠true) ∨
    ((∃ z∈U, D p z=true ∧ D x z≠true) ∧
      ∀ z∈U, D p z=true → D x z≠true →
        ∃ y∈U, D y x=true ∧ D y p≠true ∧ (outN D U y).card=r-1 ∧
          (∃ h∈S, h≠p ∧ D y h=true) ∧ Walk D U z y (q-2)) := by
  classical
  let U := W\S
  have pv := sub ps
  by_cases success : ∃ E : CH.Digraph, QFree E U q ∧ ∀ v∈U, r-1≤(outN E U v).card
  · exact Or.inl success
  right
  by_cases missed : ∃ h∈S, D p h=true ∧ D x h≠true
  · exact Or.inl missed
  right
  have erased (h : ℕ) (hs : h∈S) (ph : D p h=true) : D x h=true := by
    by_contra no
    exact missed ⟨h,hs,ph,no⟩
  refine ⟨candidate_exists safe (by omega) pv xp compare erased,?_⟩
  intro z zu pz xz
  exact (shortcut_or_return safe hq rp pv xs zu xp pz xz degrees others loss).resolve_left success

/-- Let P be all surviving parents of two anchors that share no parent.
Suppose c in P has just one parent u in P. If c hits a surviving target z
that u misses, and z has no outgoing arc into P, a shortcut repairs the
deletion of both anchors and c. The indegrees of both anchors are free. -/
theorem protected_shortcut {D : CH.Digraph} {W : Finset ℕ} {a b c u z r : ℕ}
    (safe : QFree D W 3) (rp : 0<r) (ba : b≠a)
    (apart : Disjoint (BR45.inN D W b) (BR45.inN D W a))
    (degrees : ∀ v∈W, r≤(outN D W v).card)
    (link : let P := (BR45.inN D W b ∪ BR45.inN D W a) \ {b,a}
      c∈P ∧ u∈P ∧ BR45.inN D P c={u})
    (zw : z∈W\{b,a}) (cz : D c z=true) (uz : D u z≠true)
    (protected_ : ∀ y ∈ (BR45.inN D W b ∪ BR45.inN D W a) \ {b,a}, D z y≠true) :
    ∃ E : CH.Digraph, QFree E (W\{b,a,c}) 3 ∧ ∀ v∈W\{b,a,c}, r-1≤(outN E (W\{b,a,c}) v).card := by
  let P := (BR45.inN D W b ∪ BR45.inN D W a) \ {b,a}
  obtain ⟨pc,pu,one⟩ := link
  have members {v : ℕ} (pv : v∈P) : v∈W\{b,a} :=
    mem_sdiff.mpr ⟨(mem_union.mp (mem_sdiff.mp pv).1).elim
      (fun h => (BR45.mem_inN.mp h).1) (fun h => (BR45.mem_inN.mp h).1),(mem_sdiff.mp pv).2⟩
  have loop (x : ℕ) (xw : x∈W) : D x x=false := Bool.eq_false_iff.mpr (fun h =>
    safe x 1 (by decide) (by decide) (.step xw h (.refl x)))
  have cw := (mem_sdiff.mp (members pc)).1
  have uw := (mem_sdiff.mp (members pu)).1
  have uc : D u c=true := (BR45.mem_inN.mp (show u∈BR45.inN D P c by rw [one]; simp)).2
  have co := (mem_sdiff.mp pc).2
  have uo := (mem_sdiff.mp pu).2
  have zo := (mem_sdiff.mp zw).2
  simp only [mem_insert,mem_singleton,not_or] at co uo zo
  have ne : u≠c := fun e => by rw [e,loop _ cw] at uc; contradiction
  have zc : z≠c := fun e => by rw [e,loop _ cw] at cz; contradiction
  have us : u∈W\{b,a,c} := mem_sdiff.mpr ⟨uw,by simp [uo.1,uo.2,ne]⟩
  have zs : z∈W\{b,a,c} := mem_sdiff.mpr ⟨(mem_sdiff.mp zw).1,by simp [zo.1,zo.2,zc]⟩
  have blockers := third_obstruction loop ba (Ne.symm co.1) (Ne.symm co.2) apart
  rw [one] at blockers
  have other (y : ℕ) (ys : y∈W\{b,a,c}) (yu : y≠u) : (outN D {b,a,c} y).card≤1 := by
    by_contra! high
    have hit : y∈(W\{b,a,c}).filter (fun v => 2≤(outN D {b,a,c} v).card) := mem_filter.mpr ⟨ys,high⟩
    rw [blockers] at hit
    exact yu (mem_singleton.mp hit)
  have both : ¬(D u b=true ∧ D u a=true) := fun h => disjoint_left.mp apart
    (BR45.mem_inN.mpr ⟨uw,h.1⟩) (BR45.mem_inN.mpr ⟨uw,h.2⟩)
  have loss : (outN D {b,a,c} u).card≤2 := by
    cases ub : D u b <;> cases ua : D u a <;>
      simp [outN,card_filter,-sum_boole,ba,Ne.symm co.1,Ne.symm co.2,ub,ua,uc] at both ⊢
  rcases shortcut_or_return safe (by decide) rp cw us zs uc cz uz degrees other loss with done|bad
  · exact done
  obtain ⟨y,ys,_,_,_,⟨h,hs,hc,yh⟩,walk⟩ := bad
  obtain ⟨yw,out⟩ := mem_sdiff.mp ys
  simp only [mem_insert,mem_singleton,not_or] at out
  have py : y∈BR45.inN D W b ∪ BR45.inN D W a := by
    simp only [mem_insert,mem_singleton] at hs
    rcases hs with rfl|rfl|rfl
    · exact mem_union_left _ (BR45.mem_inN.mpr ⟨yw,yh⟩)
    · exact mem_union_right _ (BR45.mem_inN.mpr ⟨yw,yh⟩)
    · exact False.elim (hc rfl)
  exact False.elim (protected_ y (mem_sdiff.mpr ⟨py,by simp [out.1,out.2.1]⟩) (walk_one walk).2)

end LeanCH.BR.TriangleDeletion

/-- info: 'LeanCH.BR.TriangleDeletion.blocker_repair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.blocker_repair
/-- info: 'LeanCH.BR.TriangleDeletion.protected_shortcut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.protected_shortcut
