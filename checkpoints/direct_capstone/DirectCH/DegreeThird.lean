import checkpoints.direct_capstone.DirectCH.VertexExchange
import checkpoints.direct_capstone.DirectCH.ShortArcThree

/-! # An exact one-order recursion for the weighted degree bound -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.VertexExchange
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {z : V → ℝ} {X : Finset V} {b h C : ℝ} {n : ℕ}

/-- The least row load h can cost no less than C h in vertex mass. -/
def Sharp (n : ℕ) (C : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
    ∀ (D : V → V → Prop) [DecidableRel D], IsQFree D 3 →
    ∀ (z : V → ℝ), (∀ i, 0 ≤ z i) → ∀ h : ℝ, (∀ i, h ≤ load D z i) → C * h ≤ ∑ i, z i

/-- A row is protected when it belongs to X or is reached from X in one step. -/
def near (D : V → V → Prop) (X : Finset V) (i : V) : Prop :=
  i ∈ X ∨ ∃ j ∈ X, D j i

/-- Two lower bounds on the same graph. -/
structure Levels (D : V → V → Prop) [DecidableRel D] (X : Finset V)
    (z : V → ℝ) (b h : ℝ) : Prop where
  nonempty : X.Nonempty
  nn : ∀ i, 0 ≤ z i
  le : b ≤ h
  low : ∀ i, b ≤ load D z i
  high : ∀ i, near D X i → h ≤ load D z i

def TwoLevels (n : ℕ) (C : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
    ∀ (D : V → V → Prop) [DecidableRel D], IsQFree D 3 →
    ∀ X z b h, Levels D X z b h →
      b + (3 * C - 1) * h ≤ 3 * (∑ i, z i) ∨
      2 * b + (9 * C - 5) * h ≤ 9 * ((∑ i, z i) - ∑ i ∈ X, z i)

private def addHead (D : V → V → Prop) (X : Finset V) : Option V → Option V → Prop
  | none, none => False
  | none, some i => i ∈ X
  | some i, none => ¬ near D X i
  | some i, some j => D i j

omit [Fintype V] [DecidableEq V] [DecidableRel D] in
private lemma head_free (hf : IsQFree D 3) (X : Finset V) : IsQFree (addHead D X) 3 := by
  have avoid {i j} (a : i ∈ X) (e : D i j) : near D X j := Or.inr ⟨i,a,e⟩
  have direct {i} (h : i ∈ X) : near D X i := Or.inl h
  intro m lo hi i walk
  rcases (show m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl | rfl | rfl
  · obtain ⟨j,e,b⟩ := walk
    subst j
    cases i
    · exact e
    exact isQFree_irrefl (by decide) hf _ e
  · obtain ⟨j,e,l,f,b⟩ := walk
    subst l
    cases i <;> cases j <;> simp only [addHead] at e f
    · exact f (direct e)
    · exact e (direct f)
    exact isQFree_asym (by decide) hf e f
  obtain ⟨j,e,k,f,l,g,b⟩ := walk
  subst l
  cases i <;> cases j <;> cases k <;> simp only [addHead] at e f g
  · exact g (avoid e f)
  · exact e (avoid f g)
  · exact f (avoid g e)
  exact isQFree_no_tri le_rfl hf e f g

/-- Boost one target by exactly the missing third. Nothing is spent
if the new row already has enough reachable mass. -/
theorem Levels.extension (L : Levels D X z b h) (hf : IsQFree D 3) :
    ∃ (E : Option V → Option V → Prop) (_ : DecidableRel E) (w : Option V → ℝ),
      IsQFree E 3 ∧ (∀ i, 0 ≤ w i) ∧ (∀ i, h ≤ load E w i) ∧
      (∑ i, w i) = (∑ i, z i) + (h - b)/3 +
        max 0 ((2 * h + b)/9 - ∑ i ∈ X, z i) := by
  classical
  obtain ⟨x,hx⟩ := L.nonempty
  let t := (h - b) / 3
  let a := max 0 ((2 * h + b)/9 - ∑ i ∈ X, z i)
  let f (i : V) := z i + if i = x then a else 0
  let w : Option V → ℝ := fun o => o.elim t f
  have ft (i) : z i ≤ f i := by
    unfold f
    exact le_add_of_nonneg_right (by split <;> first | exact le_max_left _ _ | exact le_rfl)
  have sumf (S : Finset V) (mem : x ∈ S) : (∑ i ∈ S, f i) = (∑ i ∈ S, z i) + a := by
    simp [f,sum_add_distrib,mem]
  have row (i) : load D z i ≤ load D f i :=
    add_le_add (ft i) (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ft j) (by norm_num))
  refine ⟨addHead D X,inferInstance,w,head_free hf X,?_,?_,?_⟩
  · rintro (_|i)
    · exact div_nonneg (sub_nonneg.mpr L.le) (by norm_num)
    exact (L.nn i).trans (ft i)
  · rintro (_|i)
    · rw [load,outN,sum_filter,Fintype.sum_option]
      have pa : (2 * h + b)/9 - ∑ j ∈ X, z j ≤ a := le_max_right _ _
      have point (i : V) : (if addHead D X none (some i) then w (some i) else 0) =
          if i ∈ X then f i else 0 := by
        by_cases g : i ∈ X
        · rw [ite_eq_left (show addHead D X none (some i) from g),ite_eq_left g]; rfl
        rw [ite_eq_right (show ¬addHead D X none (some i) from g),ite_eq_right g]
      rw [ite_eq_right (show ¬addHead D X none none from id),zero_add,
        sum_congr rfl (fun i _ => point i),sum_ite_mem,univ_inter,sumf X hx]
      change h ≤ t + 3 * ((∑ i ∈ X, z i) + a)
      unfold t
      linarith only [pa]
    have e : load (addHead D X) w (some i) = load D f i +
        3 * (if near D X i then 0 else t) := by
      rw [load,outN,sum_filter,Fintype.sum_option,load,outN,sum_filter]
      have point (j : V) : (if addHead D X (some i) (some j) then w (some j) else 0) =
          if D i j then f j else 0 := by
        by_cases g : D i j
        · rw [ite_eq_left (show addHead D X (some i) (some j) from g),ite_eq_left g]; rfl
        rw [ite_eq_right (show ¬addHead D X (some i) (some j) from g),ite_eq_right g]
      rw [sum_congr rfl (fun j _ => point j)]
      by_cases g : near D X i
      · rw [ite_eq_right (show ¬addHead D X (some i) none from not_not.mpr g),ite_eq_left g,
          zero_add,mul_zero,add_zero]
        rfl
      rw [ite_eq_left (show addHead D X (some i) none from g),ite_eq_right g,add_comm (w none),
        mul_add,← add_assoc]
      rfl
    rw [e]
    split
    · next hi => simpa using (L.high i hi).trans (row i)
    unfold t
    linarith only [L.low i,row i]
  rw [Fintype.sum_option]
  change t + ∑ i, f i = (∑ i, z i) + t + a
  rw [sumf univ (mem_univ x)]
  ring

/-- The two linear alternatives correspond to whether the extra
target mass was necessary. -/
theorem Sharp.twoLevels (p : Sharp (n + 1) C) : TwoLevels n C := by
  intro U _ _ card G _ free S w lo hi L
  obtain ⟨E,_,x,hf,nn,bound,price⟩ := L.extension free
  have total := p (Option U) (by rw [Fintype.card_option,card]) E hf x nn hi bound
  rw [price] at total
  rcases max_choice (0 : ℝ) ((2 * hi + lo)/9 - ∑ i ∈ S, w i) with e|e
  · left
    rw [e] at total
    linarith only [total]
  right
  rw [e] at total
  linarith only [total]

/-- Delete any vertex. No former parent of k belongs to the chosen
closed neighborhood, since that would give a short directed cycle. -/
theorem delete_one (hf : IsQFree D 3) (nn : ∀ i, 0 ≤ z i)
    (lo : ∀ i, h ≤ load D z i) (rich : (∑ i, z i) < h) (k : V) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (G : U → U → Prop)
      (_ : DecidableRel G) (X : Finset U) (w : U → ℝ),
      Fintype.card U + 1 = Fintype.card V ∧ IsQFree G 3 ∧
      Levels G X w (h - 3 * z k) h ∧
      (∑ i, w i) + z k = ∑ i, z i ∧ h ≤ z k + 3 * ∑ i ∈ X, w i := by
  classical
  let S := univ.erase k
  let G (i j : S) := D i j
  let _ : DecidableRel G := fun i j => inferInstanceAs (Decidable (D i j))
  let w (i : S) := z i
  let X := univ.filter fun i : S => D k i
  have split (f : V → ℝ) : (∑ i : S, f i) + f k = ∑ i, f i := by
    rw [sum_coe_sort]
    exact sum_erase_add _ _ (mem_univ k)
  have outs (i : V) : (∑ j : S, if D i j then z j else 0) +
      (if D i k then z k else 0) = ∑ j ∈ outN D i, z j := by
    rw [outN,sum_filter]
    exact split (fun j => if D i j then z j else 0)
  have paid : h ≤ z k + 3 * ∑ i ∈ X, w i := by
    have hk := lo k
    rw [load,← outs,ite_eq_right (isQFree_irrefl (by decide) hf k),add_zero] at hk
    simpa only [X,w,sum_filter] using hk
  have live : X.Nonempty := by
    by_contra no
    rw [not_nonempty_iff_eq_empty.mp no,sum_empty,mul_zero,add_zero] at paid
    exact rich.not_ge (paid.trans (single_le_sum (fun i _ => nn i) (mem_univ _)))
  have part (i : S) :
      h ≤ load G w i + 3 * (if D i k then z k else 0) := by
    have e := lo i
    rw [load,← outs,mul_add,← add_assoc] at e
    rw [load,outN,sum_filter]
    exact e
  refine ⟨S,inferInstance,inferInstance,G,inferInstance,X,w,?_,
    isQFree_subtype hf (· ∈ S),⟨live,fun i => nn i,by linarith only [nn k],?_,?_⟩,split z,paid⟩
  · rw [Fintype.card_coe]
    simpa only [card_univ] using card_erase_add_one (s := univ) (mem_univ k)
  · intro i
    have p := part i
    split at p <;> linarith only [p,nn k]
  intro i hi
  have miss : ¬D i k := by
    rcases hi with e | ⟨j,hj,ji⟩
    · exact isQFree_asym (by decide) hf (mem_filter.mp e).2
    exact isQFree_no_tri le_rfl hf (mem_filter.mp hj).2 ji
  simpa [miss] using part i

omit [DecidableEq V] in
private lemma rich_of_fail (nn : ∀ i, 0 ≤ z i) (hn : 0 ≤ C) (hc : C ≤ 1)
    (fail : (∑ i, z i) < C * h) : (∑ i, z i) < h := by
  have pos : 0 < h := pos_of_mul_pos_right
    ((sum_nonneg fun i _ => nn i).trans_lt fail) hn
  exact fail.trans_le (mul_le_of_le_one_left pos.le hc)

/-- Exact one-step recurrence, including thresholds below one. -/
theorem sharp_succ_iff (n : ℕ) (hn : 0 ≤ C) (hc : C ≤ 1) :
    Sharp (n + 1) C ↔ TwoLevels n C := by
  refine ⟨Sharp.twoLevels,?_⟩
  intro p U _ _ card G _ free w nn h lo
  by_contra! fail
  obtain ⟨k⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card U by omega)
  obtain ⟨A,_,_,E,_,S,y,sub,hf,lev,total,paid⟩ :=
    delete_one free nn lo (rich_of_fail nn hn hc fail) k
  rcases p A (by omega) E hf S y _ _ lev with a | a <;>
    linarith only [fail,total,paid,a]

/-- At the threshold one, the heavy case alone suffices. -/
def Third (n : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
    ∀ (D : V → V → Prop) [DecidableRel D], IsQFree D 3 →
    ∀ X z b h, Levels D X z b h → (∑ i, z i) < 3 * (∑ i ∈ X, z i) →
      b + 2 * h ≤ 3 * ∑ i, z i

theorem sharp_succ_iff_third (n : ℕ) : Sharp (n + 1) 1 ↔ Third n := by
  constructor
  · intro p U _ _ card G _ free S w low hi L heavy
    rcases p.twoLevels U card G free S w low hi L with a | a <;> linarith only [heavy,a]
  intro p U _ _ card G _ free w nn h lo
  rw [one_mul]
  by_contra! fail
  obtain ⟨k⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card U by omega)
  obtain ⟨A,_,_,E,_,S,y,sub,hf,lev,total,paid⟩ := delete_one free nn lo fail k
  have a := p A (by omega) E hf S y _ _ lev (by linarith only [fail,total,paid])
  linarith only [fail,total,a]

omit [DecidableEq V] in
/-- Order minimality now applies to every set with two or more vertices
missing. The second alternative also handles sets below one third. -/
theorem two_deletions (F : UnitLoads.ShiftFirst D 3)
    {m : ℕ} (lt : m + 1 < Fintype.card V) : TwoLevels m 1 := by
  apply Sharp.twoLevels
  intro U _ _ card G _ free w nn h lo
  rw [one_mul]
  by_contra! fail
  let _ : Nonempty U := Fintype.card_pos_iff.mp (by omega)
  have small := F.least (Fintype.card U) (by omega)
  let x (i : U) := w i + (h - ∑ j, w j) / (2 * Fintype.card U)
  have p : 0 < (Fintype.card U : ℝ) := by exact_mod_cast Fintype.card_pos
  have eps := div_pos (sub_pos.mpr fail) (mul_pos (show (0 : ℝ) < 2 by norm_num) p)
  apply small
  apply UnitLoads.shiftFailure free x (fun i => add_pos_of_nonneg_of_pos (nn i) eps)
  intro i
  have sumx : (∑ j, x j) < h := by
    simp only [x,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
    field_simp
    nlinarith only [p,fail]
  have inc : load G w i ≤ load G x i := by
    have le (j) : w j ≤ x j := le_add_of_nonneg_right eps.le
    exact add_le_add (le i) (mul_le_mul_of_nonneg_left
      (sum_le_sum fun j _ => le j) (by norm_num))
  simpa only [load,Nat.cast_ofNat] using sumx.trans_le ((lo i).trans inc)

end
end LeanCH.DirectCapstone.VertexExchange
