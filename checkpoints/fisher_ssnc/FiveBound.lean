import checkpoints.fisher_ssnc.FiveCuts
import checkpoints.fisher_ssnc.FiveSym

namespace LeanCH.Fisher.Five
open LeanCH.DistFlagN4 Finset
set_option autoImplicit false

structure Factor where
  weight : ℕ
  values : BinTree ℤ

def cross (ls : List Factor) (a b : ℕ) : ℤ :=
  (ls.map fun f => (f.weight : ℤ) * f.values.get a * f.values.get b).sum

/-- A rooted conditional square remains nonnegative after summing independent extensions. -/
theorem cross_sum {I : Type*} [Fintype I] (ls : List Factor) (f : I → ℕ) :
    0 ≤ ∑ a, ∑ b, cross ls (f a) (f b) := by
  induction ls with
  | nil => simp [cross]
  | cons c cs ih =>
    simp only [cross,List.map_cons,List.sum_cons,sum_add_distrib] at ih ⊢
    apply add_nonneg _ ih
    simp_rw [← mul_sum]
    rw [← sum_mul,← mul_sum,mul_assoc]
    exact mul_nonneg (by positivity) (mul_self_nonneg _)

structure Gram where
  size : ℕ
  index : BinTree ℕ
  values : BinTree (BinTree ℤ)
  factors : List Factor

def Gram.eval (g : Gram) (a b : ℕ) : ℤ := (g.values.get (g.index.get a)).get (g.index.get b)
def Gram.ok (g : Gram) :=
  g.index.all (fun i => i < g.size) &&
  (List.range g.size).all fun i => (List.range g.size).all fun j =>
    (g.values.get i).get j == cross g.factors i j

theorem tree_at {α : Type*} (P : α → Bool) (t : BinTree α) (h : t.all P = true) (i : ℕ) : P (t.get i) = true := by
  induction t generalizing i with
  | leaf v => exact h
  | node l r hl hr =>
    simp only [BinTree.all,Bool.and_eq_true] at h
    unfold BinTree.get
    split <;> first | exact hl h.1 _ | exact hr h.2 _

theorem gram_sum {I : Type*} [Fintype I] (g : Gram) (h : g.ok = true) (f : I → ℕ) :
    0 ≤ ∑ a, ∑ b, g.eval (f a) (f b) := by
  simp only [Gram.ok,Bool.and_eq_true] at h
  have mem (x : I) : g.index.get (f x) ∈ List.range g.size :=
    List.mem_range.mpr (of_decide_eq_true (tree_at _ _ h.1 _))
  have val (a b : I) : g.eval (f a) (f b) = cross g.factors (g.index.get (f a)) (g.index.get (f b)) :=
    beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp h.2 _ (mem a)) _ (mem b))
  simp_rw [val]
  exact cross_sum _ _

structure Certificate where
  actions : BinTree (List Action)
  triple : BinTree Gram
  single : Gram

def triCode (a b c : R) := a.digit + 4*(b.digit + 4*c.digit)
def Certificate.raw (C : Certificate) (p d : ℕ) (f : Flag) : ℤ :=
  atoms p d (C.actions.get f.q.code) f.s +
  (C.triple.get (triCode f.q.ab f.q.ac f.q.bc)).eval
    (triCode f.q.ad f.q.bd f.q.cd) (triCode f.s.a f.s.b f.s.c) +
  C.single.eval (triCode f.q.ab f.q.ac f.q.bc) (triCode f.q.ad f.s.a f.s.d)

private theorem sum5 {α : Type*} [Fintype α] (f : α → α → α → α → α → ℤ) :
    (∑ t : Fin 5 → α, f (t 0) (t 1) (t 2) (t 3) (t 4)) = ∑ a, ∑ b, ∑ c, ∑ e, ∑ v, f a b c e v := by
  let E : (α × α × α × α × α) ≃ (Fin 5 → α) :=
    {toFun := fun ⟨a,b,c,d,e⟩ => ![a,b,c,d,e],
     invFun := fun t => (t 0,t 1,t 2,t 3,t 4),
     left_inv := fun _ => rfl,
     right_inv := fun t => by funext i; fin_cases i <;> rfl}
  rw [← Fintype.sum_equiv E (fun t => f t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)
    (fun t => f (t 0) (t 1) (t 2) (t 3) (t 4)) (fun _ => rfl)]
  simp only [Fintype.sum_prod_type]

theorem triangle_of_certificate {p d : ℕ} (C : Certificate)
    (gt : C.triple.all Gram.ok = true) (gs : C.single.ok = true)
    (cuts : ∀ q ∈ allQ, (C.actions.get q.code).all (Action.ok q) = true)
    (negative : ∀ q ∈ allQ, ∀ s ∈ allE q, localTest orders (C.raw p d) ⟨q, s⟩ = true) :
    ∀ n r (G : CH.Digraph), 0 < n → CH.Loopless G n → CH.MinOutdegreeAtLeast G n r →
      p*n ≤ d*r → CH.HasDirectedCycleAtMost G n 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro r G hn hl hd hr
    by_contra hf
    obtain ⟨ho,ht⟩ := noShort_laws hl hf
    have sm : Smaller n p d := fun m hm hp H r => ih m hm r H hp
    have neg := total_negative hn ho ht (C.raw p d) negative
    apply (not_lt_of_ge _ neg)
    unfold flag Certificate.raw
    simp only [sum_add_distrib]
    apply add_nonneg
    · apply add_nonneg
      · rw [sum5 (fun a b c e v => atoms p d (C.actions.get (graphQ G a b c e).code) (graphE G a b c e v))]
        exact sum_nonneg fun a _ => sum_nonneg fun b _ => sum_nonneg fun c _ => sum_nonneg fun e _ =>
          atoms_sum hl hd hr hf sm a b c e _ (cuts _ (mem_allQ (graphQ_valid ho ht a b c e)))
      · let B (a b c : Fin n) := C.triple.get (triCode (rel G a b) (rel G a c) (rel G b c))
        let F (a b c z : Fin n) := triCode (rel G a z) (rel G b z) (rel G c z)
        change 0 ≤ ∑ t : Fin 5 → Fin n, (B (t 0) (t 1) (t 2)).eval
          (F (t 0) (t 1) (t 2) (t 3)) (F (t 0) (t 1) (t 2) (t 4))
        rw [sum5 (fun a b c e v => (B a b c).eval (F a b c e) (F a b c v))]
        exact sum_nonneg fun a _ => sum_nonneg fun b _ => sum_nonneg fun c _ =>
          gram_sum (B a b c) (tree_at _ _ gt _) (F a b c)
    · let F (a b c : Fin n) := triCode (rel G a b) (rel G a c) (rel G b c)
      change 0 ≤ ∑ t : Fin 5 → Fin n, C.single.eval (F (t 0) (t 1) (t 2)) (F (t 0) (t 3) (t 4))
      rw [sum5 (fun a b c e v => C.single.eval (F a b c) (F a e v))]
      apply sum_nonneg
      intro a _
      have h := gram_sum C.single gs (fun t : Fin n × Fin n => F a t.1 t.2)
      simpa only [Fintype.sum_prod_type] using h

/-- info: 'LeanCH.Fisher.Five.triangle_of_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms triangle_of_certificate

end LeanCH.Fisher.Five
