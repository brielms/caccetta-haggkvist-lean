import checkpoints.direct_capstone.DirectCH.GapScore

/-! # Equivalence of adaptive single-head tests and one fixed repair -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift.Shortfall
open Finset
open scoped Classical
noncomputable section

open PathPrune Duplex DiagonalRepair SquareRate

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w v a x y : V → ℝ} {h f : V → V → ℝ} {c d : ℝ} {r : ℕ}


variable {p : V → V → ℝ}

/-- Place all the mass on one head. Each predecessor sends it to
one of that head's targets in its row. -/
private def atom (w : V → ℝ) (j k : V) := if j = k then ∑ l, w l else 0

private def send (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (j : V) (f : V → V)
    (i k : V) := if D i j ∧ f i = k then (∑ l, w l) / w k else 0

private def legal (D : V → V → Prop) [DecidableRel D] (j : V) (f : V → V) :=
  ∀ i, j ∈ outN D i → f i ∈ rowSet (gaps D) i ∧ D j (f i)

private lemma send_sum (pw : ∀ k, 0 < w k) (j i : V) (f : V → V)
    (U : Finset V) (y : V → ℝ) :
    (∑ k ∈ U, w k * (send D w j f i k * y k)) =
      if D i j ∧ f i ∈ U then (∑ l, w l) * y (f i) else 0 := by
  by_cases e : D i j
  · simp only [send,e,true_and,ite_mul,zero_mul,mul_ite,mul_zero]
    rw [sum_ite_eq]
    simp only [← mul_assoc,mul_div_cancel₀ _ (pw _).ne']
  simp [send,e]

private lemma send_route (pw : ∀ k, 0 < w k) {j : V} {f : V → V}
    (F : legal D j f) : Route D w (atom w j) (send D w j f) := by
  have nn := sum_nonneg (s := univ) (fun k _ => (pw k).le)
  have row (i) (U : Finset V) : (∑ k ∈ U, w k * send D w j f i k) =
      if D i j ∧ f i ∈ U then ∑ l, w l else 0 := by
    simpa only [mul_one] using send_sum (D := D) pw j i f U (fun _ => 1)
  refine ⟨fun k => by unfold atom; split <;> [exact nn;exact le_rfl],
    fun i k _ => by unfold send; split <;> [exact div_nonneg nn (pw k).le;exact le_rfl],?_,?_⟩
  · intro i
    rw [row]
    by_cases ij : j ∈ outN D i
    · simp [atom,ij,mem_outN.mp ij,(F i ij).1]
    simp [atom,ij,mt mem_outN.mpr ij]
  intro i T sub
  rw [row]
  unfold atom
  rw [sum_ite_eq]
  by_cases jt : j ∈ T
  · have e := F i (sub jt)
    have fk : f i ∈ reached D i T := reach_mem.mpr ⟨row_mem.mp e.1,j,jt,e.2⟩
    simp [jt,fk,mem_outN.mp (sub jt)]
  rw [ite_eq_right jt]
  split <;> [exact nn;exact le_rfl]

private lemma best_send (L : Law D w w h) (t : V × V → ℝ) :
    ∃ f : V → V → V, (∀ j, legal D j (f j)) ∧ below D t (fun i j => t (i,f j i)) := by
  have best (j i) : ∃ k, j ∈ outN D i →
      (k ∈ rowSet (gaps D) i ∧ D j k) ∧
      ∀ l ∈ rowSet (gaps D) i, D j l → t (i,k) ≤ t (i,l) := by
    by_cases ij : j ∈ outN D i
    · obtain ⟨k,hk,mn⟩ := exists_min_image _ (fun k => t (i,k)) (live_gap L i j ij)
      exact ⟨k,fun _ => ⟨mem_filter.mp hk,fun l g e => mn l (mem_filter.mpr ⟨g,e⟩)⟩⟩
    exact ⟨j,fun h => (ij h).elim⟩
  choose f hf using best
  exact ⟨f,fun j i ij => (hf j i ij).1,fun i j ij => (hf j i ij).2⟩

private lemma atom_score (pw : ∀ k, 0 < w k) (t : V × V → ℝ) (j : V)
    (f : V → V → V) (F : legal D j (f j)) :
    gain D w (atom w j) - charge D w (send D w j (f j)) t =
      base D w t + (∑ k, w k) * value D w (fun i j => t (i,f j i)) j := by
  let z i j := t (i,f j i)
  have eq (i) :
      (∑ k ∈ rowSet (gaps D) i, w k * (send D w j (f j) i k * t (i,k))) =
        ∑ k ∈ outN D i, atom w j k * z i k := by
    rw [send_sum pw j i (f j) _ (fun k => t (i,k))]
    by_cases ij : j ∈ outN D i
    · simp [z,atom,ite_mul,ij,mem_outN.mp ij,(F i ij).1]
    simp [atom,ite_mul,ij,mt mem_outN.mpr ij]
  have sum := value_sum D w (atom w j) z
  have pay := charge_add_base D w (send D w j (f j)) t
  unfold pairing at pay
  simp_rw [eq] at pay
  rw [← pay] at sum
  have one : (∑ k, atom w j k * value D w z k) =
      (∑ k, w k) * value D w z j := by simp [atom,ite_mul]
  rw [one] at sum
  change _ = base D w t + (∑ k, w k) * value D w z j
  linarith only [sum]

/-- The adaptive player sees all the charges before choosing a head.
The fixed player must meet the entire positive-part bill at once. -/
theorem responds_iff [Nonempty V] (L : Law D w w h) :
    Responds D w h ↔ ∃ a p, Route D w a p ∧
      (∑ j, a j) = (∑ j, w j) ∧ gain D w w + penalty D w h p ≤ gain D w a := by
  refine ⟨fun win => ?_,by rintro ⟨a,p,P,mass,ok⟩; exact responds_of_route L P mass ok⟩
  let M := {b : V × (V → V) // legal D b.1 b.2}
  obtain ⟨g,G,_⟩ := best_send L 0
  let j := Classical.arbitrary V
  let _ : Nonempty M := ⟨⟨(j,g j),G j⟩⟩
  let m (r : M) := atom w r.val.1
  let R (r : M) := send D w r.val.1 r.val.2
  have response (t) (Y : interval D h t) :
      ∃ r : M, charge D w (R r) t ≤ gain D w (m r) - gain D w w := by
    obtain ⟨f,F,cmp⟩ := best_send L t
    obtain ⟨k,hk⟩ := win t Y _ cmp
    rw [← atom_score L.pw t k f (F k)] at hk
    refine ⟨⟨(k,f k),F k⟩,?_⟩
    change charge D w (send D w k (f k)) t ≤ gain D w (atom w k) - gain D w w
    linarith only [hk]
  obtain ⟨_,_,_,P,tot,pay⟩ := repair_of_responses L
    (m := m) (R := R) (fun r => send_route L.pw r.property)
    (fun r => by simp [m,atom]) response
  exact ⟨_,_,P,tot,pay⟩

theorem repairs_iff_responds [Nonempty V] :
    Repairs D w ↔ ∃ h, Law D w w h ∧ Responds D w h := by
  unfold Repairs
  exact exists_congr fun h => and_congr_right fun L => (responds_iff L).symm

end
end LeanCH.DirectCapstone.SquareLift.Shortfall
