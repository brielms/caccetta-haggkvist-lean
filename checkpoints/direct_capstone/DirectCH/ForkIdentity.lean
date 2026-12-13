import checkpoints.direct_capstone.DirectCH.LayerThree
import checkpoints.direct_capstone.DirectCH.ArcBalls

/-! # Independent triples and pairs of nonadjacent parents -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Forks
open Finset SeymourCuts
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]

def pool (D : V → V → Prop) [DecidableRel D] (x y : V) :=
  holes D x ∩ holes D y

def core (D : V → V → Prop) [DecidableRel D] (x y : V) :=
  outN D x ∩ outN D y

def triples (D : V → V → Prop) [DecidableRel D] :=
  ∑ x, ∑ y ∈ holes D x, (pool D x y).card

def forks (D : V → V → Prop) [DecidableRel D] :=
  ∑ x, ∑ y ∈ holes D x, (core D x y).card

def volume (f : V → V → V → ℕ) := ∑ x, ∑ y, ∑ z, f x y z

omit [DecidableEq V] in
lemma rot (f : V → V → V → ℕ) : volume (fun x y z => f y z x) = volume f := by
  unfold volume
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

def tri (D : V → V → Prop) [DecidableRel D] (x y z : V) : ℕ :=
  if y ∈ holes D x ∧ z ∈ pool D x y then 1 else 0

def fork (D : V → V → Prop) [DecidableRel D] (x y z : V) : ℕ :=
  if y ∈ holes D x ∧ z ∈ core D x y then 1 else 0

lemma tri_count (D : V → V → Prop) [DecidableRel D] : volume (tri D) = triples D := by
  unfold volume triples
  refine sum_congr rfl fun i _ => ?_
  rw [← univ_inter (holes D i), ← filter_mem_eq_inter, sum_filter]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : j ∈ holes D i <;> simp [tri, h]

lemma fork_count (D : V → V → Prop) [DecidableRel D] : volume (fork D) = forks D := by
  unfold volume forks
  refine sum_congr rfl fun i _ => ?_
  rw [← univ_inter (holes D i), ← filter_mem_eq_inter, sum_filter]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : j ∈ holes D i <;> simp [fork, h]

def distinct (x y z : V) : ℕ := if y ≠ x ∧ z ≠ x ∧ z ≠ y then 1 else 0

def wedge (D : V → V → Prop) [DecidableRel D] (x y z : V) : ℕ :=
  (if D x y ∧ D x z ∧ z ≠ y then 1 else 0) +
  (if D x y ∧ D z x then 1 else 0) +
  (if D x z ∧ D y x then 1 else 0)

def side (D : V → V → Prop) [DecidableRel D] (x y z : V) : ℕ :=
  if (D x y ∨ D y x) ∧ z ≠ x ∧ z ≠ y then 1 else 0

private def right (a b c _d e f : Bool) : ℕ :=
  (if !a && !b && f && c then 1 else 0) +
  (if a && f then 1 else 0) + (if a && e then 1 else 0) + (if f && b then 1 else 0)

private lemma patterns : ∀ a b c d e f : Bool, ¬ (a ∧ b) → ¬ (c ∧ d) → ¬ (e ∧ f) →
    ¬ (a ∧ c ∧ e) → ¬ (f ∧ d ∧ b) →
    (if !a && !b && !c && !d && !e && !f then 1 else 0) +
      (if a || b then 1 else 0) + (if c || d then 1 else 0) + (if e || f then 1 else 0) =
    1 + right a b c d e f + right c d e f a b + right e f a b c d := by
  intro a b c d e f
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

private lemma point (hf : IsQFree D 3) (x y z : V) :
    tri D x y z + side D x y z + side D y z x + side D z x y =
      distinct x y z + (fork D x y z + wedge D x y z) +
      (fork D y z x + wedge D y z x) + (fork D z x y + wedge D z x y) := by
  have na (a b : V) : ¬ (D a b ∧ D b a) :=
    fun h => isQFree_asym (by decide) hf h.1 h.2
  have nt (a b c : V) : ¬ (D a b ∧ D b c ∧ D c a) :=
    fun h => isQFree_no_tri le_rfl hf h.1 h.2.1 h.2.2
  have no := isQFree_irrefl (by decide : 1 ≤ 3) hf
  by_cases a : x = y
  · subst y
    simp [tri, side, fork, wedge, distinct, holes, core, pool, no, na, mem_outN, and_comm]
  by_cases b : y = z
  · subst z
    simp [tri, side, fork, wedge, distinct, holes, core, pool, no, na, mem_outN, and_comm]
  by_cases c : z = x
  · subst z
    simp [tri, side, fork, wedge, distinct, holes, core, pool, no, na, mem_outN, and_comm]
  have h := patterns (decide (D x y)) (decide (D y x)) (decide (D y z)) (decide (D z y))
    (decide (D z x)) (decide (D x z)) (by simpa using na x y) (by simpa using na y z)
    (by simpa using na z x) (by simpa using nt x y z) (by simpa using nt x z y)
  simpa only [right, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, tri, side, fork, wedge, distinct, holes, core, pool, mem_filter,
    mem_inter, mem_univ, mem_outN, a, b, c, Ne.symm a, Ne.symm b, Ne.symm c, ne_eq, not_false_eq_true,
    true_and, ↓reduceIte, and_assoc, and_left_comm, and_comm, add_assoc] using h

omit [DecidableEq V] in
lemma three (f : V → V → V → ℕ) :
    volume (fun x y z => f x y z + f y z x + f z x y) = 3 * volume f := by
  have r : volume (fun x y z => f z x y) = volume f :=
    (rot (fun i j k => f j k i)).trans (rot f)
  have t := rot f
  simp only [volume, sum_add_distrib] at r t ⊢
  omega

theorem identity (hf : IsQFree D 3) :
    triples D + 3 * volume (side D) =
      volume (distinct (V := V)) + 3 * (forks D + volume (wedge D)) := by
  have eq := congrArg volume (show
      (fun x y z => tri D x y z + (side D x y z + side D y z x + side D z x y)) =
      fun x y z => distinct x y z + ((fork D x y z + fork D y z x + fork D z x y) +
        (wedge D x y z + wedge D y z x + wedge D z x y)) by
    funext x y z
    have := point hf x y z
    omega)
  rw [← tri_count, ← fork_count]
  have a := three (side D)
  have b := three (fork D)
  have c := three (wedge D)
  simp only [volume, sum_add_distrib] at a b c eq ⊢
  omega

end
end LeanCH.DirectCapstone.Forks
