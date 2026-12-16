import checkpoints.direct_capstone.DirectCH.LoadTargets

/-! # Recursive source and target groups, including sink deletion -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.LoadCollision
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} {S : Finset V} {x : V}

omit [DecidableEq V] in
private theorem score_nn (wp : ∀ i, 0 < w i) (D : V → V → Prop) [DecidableRel D]
    (S : Finset V) (i : V) : 0 ≤ score D w S i :=
  add_nonneg (wp i).le (mul_nonneg (by norm_num)
    (sum_nonneg fun j _ => by split <;> simp [(wp j).le]))

theorem sink_step (wp : ∀ i, 0 < w i) (out : x ∉ S)
    (stop : ∀ j ∈ insert x S, ¬D x j) (child : Average D w S) :
    Average D w (insert x S) ∧ Square D w (insert x S) := by
  have atx : score D w (insert x S) x = w x := by
    have h : (∑ j ∈ insert x S, if D x j then w j else 0) = 0 :=
      sum_eq_zero fun j hj => ite_eq_right (stop j hj)
    simp [score,h]
  have change (j) : score D w (insert x S) j =
      score D w S j + 3 * (if D j x then w x else 0) := by
    simp only [score,sum_insert out]
    ring
  constructor
  · intro m rows
    let u i := m i - if D i x then w x else 3 * w x
    have old : Local D w S u := by
      intro i hi j hj arc
      have si : i ∈ insert x S := mem_insert_of_mem hi
      have le := rows i si j (mem_insert_of_mem hj) arc
      rw [change] at le
      unfold u
      by_cases link : D i x
      · have a := rows i si x (mem_insert_self ..) (.inr link)
        rw [atx] at a
        rw [ite_eq_left link]
        linarith only [a,score_nn wp D S j]
      rw [ite_eq_right link]
      split at le <;> linarith only [le,wp x]
    have hx := rows x (mem_insert_self ..) x (mem_insert_self ..) (.inl rfl)
    have sum : dot w S (score D w (insert x S)) + dot w S m ≤
        dot w S (score D w S) + dot w S u + (∑ j ∈ S, w j) * (4 * w x) := by
      unfold dot
      rw [← sum_add_distrib, ← sum_add_distrib, sum_mul, ← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      rw [change]
      unfold u
      split <;> linarith only [mul_pos (wp j) (wp x)]
    have base := child u old
    rw [atx] at hx
    unfold dot at sum base ⊢
    rw [sum_insert out,sum_insert out,sum_insert out,atx]
    linarith only [sum, base, mul_le_mul_of_nonneg_left hx (wp x).le]
  intro t nt lo
  have h := lo x (mem_insert_self ..)
  rw [atx] at h
  have le : w x ≤ gap D w (insert x S) x :=
    le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (sum_nonneg fun j _ => by split <;> simp [(wp j).le]))
  apply (pow_le_pow_left₀ nt h 2).trans
  rw [sq]
  exact (mul_le_mul_of_nonneg_left le (wp x).le).trans
    (single_le_sum (f := fun i => w i * gap D w (insert x S) i)
      (fun i _ => mul_nonneg (wp i).le (gap_pos wp D _ _)) (mem_insert_self ..))

/-- A finite certificate using only the graph. The child proofs contain
no weights and the choices in a target class need not coincide. -/
inductive Built (D : V → V → Prop) : Finset V → Prop
  | empty : Built D ∅
  | sink {S : Finset V} {x : V} (out : x ∉ S) (stop : ∀ j ∈ insert x S, ¬D x j)
      (child : Built D S) : Built D (insert x S)
  | join {S : Finset V} {I : Type} [Fintype I] [DecidableEq I]
      {c p : V → I} {e T : V → Finset V} (ne : S.Nonempty)
      (l : Layout D S c p e T)
      (left : ∀ a, Built D (group S p a)) (right : ∀ i ∈ S, Built D (T i)) : Built D S

theorem Built.bounds (b : Built D S) (hf : IsQFree D 3) (wp : ∀ i, 0 < w i) :
    Average D w S ∧ (S.Nonempty → Square D w S) := by
  induction b with
  | empty => simp [Average,dot]
  | sink out stop _ ih =>
    have h := sink_step wp out stop ih.1
    exact ⟨h.1,fun _ => h.2⟩
  | join ne l _ _ left right =>
    have h := l.combine hf wp ne (fun a => (left a).1)
      (fun i hi => ⟨(right i hi).1,(right i hi).2 (l.pick i hi)⟩)
    exact ⟨h.1,fun _ => h.2⟩

end
end LeanCH.DirectCapstone.LoadCollision
