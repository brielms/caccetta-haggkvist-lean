import checkpoints.fisher_ssnc.FiveCheck

namespace LeanCH.Fisher.Five
open R LeanCH.DistFlagN4
set_option autoImplicit false

def picked (i : ℕ) : Order := fastOrders[i % 120]'(by change i % 120 < 120; omega)
theorem picked_mem (i : ℕ) : picked i ∈ fastOrders := List.getElem_mem _

def rootOrder (o : Order) := decide (o.a.val < 4 ∧ o.b.val < 4 ∧ o.c.val < 4 ∧ o.d.val < 4)

theorem root_get (q : Q) (s t : E) (i j : Fin 5) (a : i.val < 4) (b : j.val < 4) :
    (Flag.mk q s).get i j = (Flag.mk q t).get i j := by
  fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim ((by decide : ¬4<4) a) | exact False.elim ((by decide : ¬4<4) b)

theorem root_turn (q : Q) (s t : E) (o : Order) (h : rootOrder o = true) :
    ((Flag.mk q s).turn o).q = ((Flag.mk q t).turn o).q := by
  obtain ⟨a,b,c,d⟩ := of_decide_eq_true h
  simp only [Flag.turn,root_get q s t _ _ a b,root_get q s t _ _ a c,root_get q s t _ _ b c,
    root_get q s t _ _ a d,root_get q s t _ _ b d,root_get q s t _ _ c d]

theorem code_lt (s : E) : s.code < 256 := by
  have bd (a : R) : a.digit < 4 := by cases a <;> decide
  have := bd s.a; have := bd s.b; have := bd s.c; have := bd s.d
  unfold E.code; omega

structure Catalog where
  roots : BinTree ℕ
  moves : BinTree (BinTree ℕ)
  reps : BinTree (List Flag)

def symNeg (raw : Flag → ℤ) (f : Flag) := decide ((fastOrders.map fun o => raw (f.turn o)).sum < 0)

def covered (c : Catalog) (q : Q) :=
  let o := picked (c.roots.get q.code)
  (rootOrder o && decide (((Flag.mk q default).turn o).q.code < q.code)) ||
  (allE q).all fun s =>
    let f := Flag.mk q s
    decide ((f.turn (picked ((c.moves.get q.code).get s.code))).key < f.key) ||
    (c.reps.get q.code).contains f

theorem local_of_cover {raw : Flag → ℤ} (c : Catalog) (hrep : c.reps.all (fun l => l.all (symNeg raw)) = true)
    (q : Q) (hc : covered c q = true) (s : E) (hs : s ∈ allE q) :
    localTest orders raw ⟨q,s⟩ = true := by
  rw [orders_eq]
  let f := Flag.mk q s
  have decrease (k : ℕ) (hk : (f.turn (picked k)).key < f.key) : localTest fastOrders raw f = true := by
    unfold localTest
    cases ha : fastOrders.all _ with
    | false => rfl
    | true =>
      have h := of_decide_eq_true (List.all_eq_true.mp ha _ (picked_mem k))
      exact (not_lt_of_ge h hk).elim
  simp only [covered,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
  rcases hc with ⟨hm,lower⟩ | hc
  · let o := picked (c.roots.get q.code)
    have he := root_turn q s default o hm
    have low : (f.turn o).q.code < q.code := (congrArg Q.code he).trans_lt lower
    have h1 := code_lt (f.turn o).s
    have h2 := code_lt s
    apply decrease (c.roots.get q.code)
    change 256*(f.turn o).q.code + (f.turn o).s.code < 256*q.code + s.code
    omega
  · have z := List.all_eq_true.mp hc s hs
    simp only [Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem] at z
    rcases z with z|z
    · exact decrease _ z
    · have hn := List.all_eq_true.mp (tree_at _ _ hrep q.code) _ z
      change decide ((fastOrders.map fun o => raw ((Flag.mk q s).turn o)).sum < 0) = true at hn
      simp [localTest, hn]

theorem triangle_of_catalog {p d : ℕ} (C : Certificate) (cc : Catalog)
    (gt : C.triple.all Gram.ok = true) (gs : C.single.ok = true)
    (reps : cc.reps.all (fun l => l.all (symNeg (C.raw p d))) = true)
    (scans : ∀ a b c, scan (fun q => (C.actions.get q.code).all (Action.ok q) && covered cc q) a b c = true) :
    ∀ n r (G : CH.Digraph), 0<n → CH.Loopless G n → CH.MinOutdegreeAtLeast G n r →
      p*n ≤ d*r → CH.HasDirectedCycleAtMost G n 3 := by
  have hv : allQ.all Q.valid = true := by decide +kernel
  have h (q : Q) (hq : q ∈ allQ) :
      (C.actions.get q.code).all (Action.ok q) = true ∧ covered cc q = true := by
    obtain ⟨a,b,c,e,f,g⟩ := q
    have v := List.all_eq_true.mp hv _ hq
    have z := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (scans a b c) e (in_palette _)) f (in_palette _)) g (in_palette _)
    change (!Q.valid _ || (_ && _)) = true at z
    simpa only [v,Bool.not_true,Bool.false_or,Bool.and_eq_true] using z
  exact triangle_of_certificate C gt gs (fun q hq => (h q hq).1)
    (fun q hq s hs => local_of_cover cc reps q (h q hq).2 s hs)

end LeanCH.Fisher.Five
