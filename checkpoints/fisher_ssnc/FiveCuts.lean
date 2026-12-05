import checkpoints.fisher_ssnc.FiveTypes

namespace LeanCH.Fisher.Five
open R LeanCH.DistFlagUniv LeanCH.DistFlagN4 Finset
set_option autoImplicit false

def E.atRoot (s : E) (i : Fin 4) : R := ![s.a,s.b,s.c,s.d] i
def Q.seeds (q : Q) : List E :=
  [⟨same,q.ab.rev,q.ac.rev,q.ad.rev⟩,⟨q.ab,same,q.bc.rev,q.bd.rev⟩,
   ⟨q.ac,q.bc,same,q.cd.rev⟩,⟨q.ad,q.bd,q.cd,same⟩]
def E.step (s z : E) := tri s.a z.a out && tri s.b z.b out && tri s.c z.c out && tri s.d z.d out

inductive Action
  | degree (root : Fin 4) (weight : ℕ)
  | cut (source target weight : ℕ)
  deriving Inhabited

def Action.ok (q : Q) : Action → Bool
  | .degree .. => true
  | .cut s t _ =>
    q.seeds.any (fun v => s.testBit v.code) &&
    (allE q).all fun v => !s.testBit v.code ||
      (allE q).all fun z => !v.step z || t.testBit z.code

def Action.atom (p d : ℕ) (v : E) : Action → ℤ
  | .degree i m => (m : ℤ) * ((if v.atRoot i == out then (d : ℤ) else 0) - p)
  | .cut s t m => (m : ℤ) * subCutAtom p d (s.testBit v.code) (t.testBit v.code)

abbrev Smaller (n p d : ℕ) := ∀ m, m < n → 0 < m → ∀ (H : CH.Digraph) (r : ℕ),
  CH.Loopless H m → CH.MinOutdegreeAtLeast H m r → p*m ≤ d*r → CH.HasDirectedCycleAtMost H m 3

theorem action_sum {n r p d : ℕ} {G : CH.Digraph} (hl : CH.Loopless G n)
    (hd : CH.MinOutdegreeAtLeast G n r) (hr : p * n ≤ d * r) (hf : ¬CH.HasDirectedCycleAtMost G n 3)
    (ih : Smaller n p d) (a b c e : Fin n) (act : Action) (ok : act.ok (graphQ G a b c e) = true) :
    0 ≤ ∑ v : Fin n, act.atom p d (graphE G a b c e v) := by
  obtain ⟨ho,ht⟩ := noShort_laws hl hf
  let f := graphE G a b c e
  cases act with
  | degree i m =>
    have ed (v : Fin n) :
        ((f v).atRoot i == out) = G (![a,b,c,e] i) v := by
      apply Bool.eq_iff_iff.mpr
      fin_cases i <;> simpa [f,graphE,E.atRoot] using rel_edge ho _ v
    simp only [Action.atom, ← mul_sum]
    apply mul_nonneg (by positivity)
    change 0 ≤ ∑ v : Fin n, ((if (f v).atRoot i == out then (d : ℤ) else 0) - ↑p)
    simp_rw [ed]
    rw [sum_sub_distrib]
    simp only [sum_ite, sum_const_zero, add_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h := outDeg_ge_of_minOutdegree hd (![a,b,c,e] i)
    change r ≤ (univ.filter fun v : Fin n => G (![a,b,c,e] i) v = true).card at h
    have hh := hr.trans (Nat.mul_le_mul_left d h)
    exact sub_nonneg.mpr (by exact_mod_cast (show n*p ≤ _ from by simpa [Nat.mul_comm] using hh))
  | cut s t m =>
    simp only [Action.ok,Bool.and_eq_true] at ok
    obtain ⟨seed,step⟩ := ok
    simp only [Action.atom, ← mul_sum]
    apply mul_nonneg (by positivity)
    apply finite_subset_cut_nonneg hl hd hr hf ih
    · have hseeds : (graphQ G a b c e).seeds = [f a,f b,f c,f e] := by
        simp [Q.seeds,f,graphQ,graphE,rel_rev ho]
      rw [hseeds] at seed
      simp only [List.any_cons,List.any_nil,Bool.or_false,Bool.or_eq_true] at seed
      rcases seed with h|h|h|h
      · exact ⟨a,h⟩
      · exact ⟨b,h⟩
      · exact ⟨c,h⟩
      · exact ⟨e,h⟩
    · intro y hy z hEdge
      have hy' := List.all_eq_true.mp step (f y) (mem_allE (graphE_valid ho ht a b c e y))
      change s.testBit (f y).code = true at hy
      change (!s.testBit (f y).code || _) = true at hy'
      simp only [hy, Bool.not_true, Bool.false_or] at hy'
      have hz' := List.all_eq_true.mp hy' (f z) (mem_allE (graphE_valid ho ht a b c e z))
      have edge := (rel_edge ho y z).mpr hEdge
      have st : (f y).step (f z) = true := by
        simp only [f,graphE,E.step,← edge,graph_tri ho ht,Bool.and_self]
      change (!(f y).step (f z) || t.testBit (f z).code) = true at hz'
      simpa only [st,Bool.not_true,Bool.false_or] using hz'

def atoms (p d : ℕ) (ls : List Action) (v : E) : ℤ := (ls.map (Action.atom p d v)).sum

theorem atoms_sum {n r p d : ℕ} {G : CH.Digraph} (hl : CH.Loopless G n)
    (hd : CH.MinOutdegreeAtLeast G n r) (hr : p * n ≤ d * r) (hf : ¬CH.HasDirectedCycleAtMost G n 3)
    (ih : Smaller n p d) (a b c e : Fin n) (ls : List Action)
    (ok : ls.all (Action.ok (graphQ G a b c e)) = true) :
    0 ≤ ∑ v : Fin n, atoms p d ls (graphE G a b c e v) := by
  induction ls with
  | nil => simp [atoms]
  | cons x xs ind =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨h,t⟩ := ok
    simp only [atoms,List.map_cons,List.sum_cons,sum_add_distrib]
    exact add_nonneg (action_sum hl hd hr hf ih a b c e x h) (ind t)

end LeanCH.Fisher.Five
