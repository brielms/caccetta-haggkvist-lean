import checkpoints.direct_capstone.DirectCH.ArcSlack
import checkpoints.direct_capstone.DirectCH.MixDual

/-! # A sparse alternative for arbitrary lengths of nonstationary walks -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace WalkTable
open Table
variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
  {k : ℕ}

abbrev Atom (D : V → V → Prop) (k : ℕ) :=
  {a : Fin (k + 1) → V // ∀ t : Fin k, D (a t.succ) (a t.castSucc)}

def path (a : Atom D k) (t : ℕ) := a.val (if h : t < k + 1 then ⟨t,h⟩ else 0)

omit [Fintype V] [DecidableEq V] [DecidableRel D] in
lemma valid (a : Atom D k) (t) (ht : t < k) : D (path a (t + 1)) (path a t) := by
  simp only [path,dite_eq_left (show t + 1 < k + 1 by omega),dite_eq_left (show t < k + 1 by omega)]
  exact a.property ⟨t,ht⟩

def rows (D : V → V → Prop) [DecidableRel D] (k : ℕ) (a : Atom D k) (x : V) : ℝ :=
  walkCost D k (path a) x

theorem lift (c : ℕ → V) (hc : ∀ t < k, D (c (t + 1)) (c t)) :
    ∃ a : Atom D k, ∀ x, rows D k a x = (walkCost D k c x : ℝ) := by
  let a : Atom D k := ⟨fun i => c i.val, fun t => hc t.val t.isLt⟩
  refine ⟨a,fun x => congrArg Int.cast ?_⟩
  unfold walkCost
  refine sum_congr rfl fun t ht => ?_
  have lt := mem_range.mp ht
  simp only [a,path,dite_eq_left (show t + 1 < k + 1 by omega),dite_eq_left (show t < k + 1 by omega)]

theorem pay_open (hk : 0 < k) (pay : SparsePay (rows D k)) : OpenDual D k := by
  obtain ⟨p,nn,pos,paid,_⟩ := pay
  exact (open_iff_mix hk).mpr ⟨Atom D k,inferInstance,⟨p,path,nn,fun i _ => valid i⟩,pos,paid⟩

theorem exclude (hk : 0 < k) {S r w} (b : Basis (augment (rows D k)) S r w) :
    ¬ OpenDual D k := by
  intro feasible
  obtain ⟨I,_,B,mass,pay⟩ := (open_iff_mix hk).mp feasible
  let C (i : I) (x : V) : ℝ := walkCost D k (B.c i) x
  have hi : 0 < ∑ i, B.q i * eval C w i := by
    refine mass.trans_le (sum_le_sum fun i _ => ?_)
    by_cases z : B.q i = 0
    · simp [z]
    obtain ⟨a,ha⟩ := lift _ (B.valid i ((B.nn i).lt_of_ne (Ne.symm z)))
    have h : 1 ≤ eval (rows D k) w a := b.high (.inl a)
    apply le_mul_of_one_le_right (B.nn i)
    simpa only [eval,ha,C] using h
  have floor (x) : 1 ≤ w x := by
    simpa [eval,augment,ite_mul] using b.high (.inr x)
  rw [exchange] at hi
  exact hi.not_ge (sum_nonpos fun x _ =>
    mul_nonpos_of_nonpos_of_nonneg (pay x) (zero_le_one.trans (floor x)))

/-- For any length either walks and strict columns together number at most
n + 1 in a solution, or at most n independent rows certify impossibility. -/
theorem alternative [Nonempty V] (hk : 0 < k) :
    (OpenDual D k ∧ SparsePay (rows D k)) ∨
      (¬OpenDual D k ∧ ∃ S r w, Basis (augment (rows D k)) S r w) := by
  obtain ⟨_,fr⟩ := unit_frame (rows D k)
  rcases Table.alternative fr with n | ⟨S,r,w,b,_⟩
  · exact .inl ⟨pay_open hk (unpack n),unpack n⟩
  exact .inr ⟨exclude hk b,S,r,w,b⟩

theorem sparse_iff [Nonempty V] (hk : 0 < k) :
    OpenDual D k ↔ SparsePay (rows D k) := by
  refine ⟨fun h => ?_,pay_open hk⟩
  rcases alternative (D := D) hk with ⟨_,pay⟩ | ⟨no,_⟩
  · exact pay
  exact absurd h no

end WalkTable

end
end LeanCH.DirectCapstone.SquareLift
