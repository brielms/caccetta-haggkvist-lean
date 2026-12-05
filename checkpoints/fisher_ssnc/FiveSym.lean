import checkpoints.fisher_ssnc.FiveTypes

namespace LeanCH.Fisher.Five
open R Finset
set_option autoImplicit false

structure Flag where
  q : Q
  s : E
  deriving Inhabited, DecidableEq

def flag {n : ℕ} (G : CH.Digraph) (t : Fin 5 → Fin n) : Flag :=
  ⟨graphQ G (t 0) (t 1) (t 2) (t 3),graphE G (t 0) (t 1) (t 2) (t 3) (t 4)⟩

def Flag.get (u : Flag) (i j : Fin 5) : R :=
  match i.val,j.val with
  | 0,1 => u.q.ab | 0,2 => u.q.ac | 0,3 => u.q.ad | 0,4 => u.s.a
  | 1,2 => u.q.bc | 1,3 => u.q.bd | 1,4 => u.s.b | 2,3 => u.q.cd
  | 2,4 => u.s.c | 3,4 => u.s.d
  | 1,0 => u.q.ab.rev | 2,0 => u.q.ac.rev | 3,0 => u.q.ad.rev | 4,0 => u.s.a.rev
  | 2,1 => u.q.bc.rev | 3,1 => u.q.bd.rev | 4,1 => u.s.b.rev | 3,2 => u.q.cd.rev
  | 4,2 => u.s.c.rev | 4,3 => u.s.d.rev | _,_ => same

theorem get_flag {n : ℕ} {G : CH.Digraph} (ho : Oriented (n := n) G)
    (t : Fin 5 → Fin n) (i j : Fin 5) : (flag G t).get i j = rel G (t i) (t j) := by
  fin_cases i <;> fin_cases j <;> simp [flag,Flag.get,graphQ,graphE,rel_rev ho]

structure Order where
  a : Fin 5
  b : Fin 5
  c : Fin 5
  d : Fin 5
  e : Fin 5
  deriving DecidableEq

def order (f : Equiv.Perm (Fin 5)) : Order := ⟨f 0,f 1,f 2,f 3,f 4⟩
def plist := permsOfList (List.finRange 5)
def orders := plist.map order

def Flag.turn (u : Flag) (o : Order) : Flag :=
  ⟨⟨u.get o.a o.b,u.get o.a o.c,u.get o.b o.c,u.get o.a o.d,u.get o.b o.d,u.get o.c o.d⟩,
   ⟨u.get o.a o.e,u.get o.b o.e,u.get o.c o.e,u.get o.d o.e⟩⟩

theorem turn_flag {n : ℕ} {G : CH.Digraph} (ho : Oriented (n := n) G)
    (t : Fin 5 → Fin n) (f : Equiv.Perm (Fin 5)) :
    (flag G t).turn (order f) = flag G (t ∘ f) := by
  simp only [Flag.turn,order,get_flag ho]; rfl

theorem plist_sum (a : Equiv.Perm (Fin 5) → ℤ) : (plist.map a).sum = ∑ σ, a σ := by
  classical
  have h : plist.Nodup := nodup_permsOfList (List.nodup_finRange _)
  have he : plist.toFinset = univ := by
    ext f; simp [plist,mem_permsOfList_iff]
  rw [← he, List.sum_toFinset _ h]

def Flag.key (f : Flag) := 256 * f.q.code + f.s.code

def localTest (l : List Order) (raw : Flag → ℤ) (u : Flag) :=
  !(l.all fun o => u.key ≤ (u.turn o).key) || decide ((l.map fun o => raw (u.turn o)).sum < 0)

theorem total_negative {n : ℕ} {G : CH.Digraph} (hn : 0 < n)
    (ho : Oriented (n := n) G) (ht : NoTriangle (n := n) G) (raw : Flag → ℤ)
    (h : ∀ q ∈ allQ, ∀ s ∈ allE q, localTest orders raw ⟨q, s⟩ = true) :
    (∑ t : Fin 5 → Fin n, raw (flag G t)) < 0 := by
  classical
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let cost (t : Fin 5 → Fin n) (f : Equiv.Perm (Fin 5)) := raw (flag G (t ∘ f))
  have neg (t : Fin 5 → Fin n) : (∑ f, cost t f) < 0 := by
    obtain ⟨f,_,hmin⟩ := (univ : Finset (Equiv.Perm (Fin 5))).exists_min_image
      (fun f => (flag G (t ∘ f)).key) univ_nonempty
    let t' := t ∘ f
    have a := h _ (mem_allQ (graphQ_valid ho ht (t' 0) (t' 1) (t' 2) (t' 3)))
      _ (mem_allE (graphE_valid ho ht (t' 0) (t' 1) (t' 2) (t' 3) (t' 4)))
    change localTest orders raw (flag G t') = true at a
    have hm : (orders.all fun o => decide ((flag G t').key ≤ ((flag G t').turn o).key)) = true := by
      apply List.all_eq_true.mpr
      intro o ho'
      obtain ⟨g,_,rfl⟩ := List.mem_map.mp ho'
      rw [turn_flag ho]
      exact decide_eq_true (hmin (f*g) (mem_univ _))
    simp only [localTest,hm,Bool.not_true,Bool.false_or,decide_eq_true_eq] at a
    rw [show (orders.map fun o => raw ((flag G t').turn o)).sum =
          ∑ g, cost t (f*g) from by
        simpa [orders,List.map_map,Function.comp_def,turn_flag ho,cost,t',Equiv.Perm.mul_apply] using
          plist_sum (fun g => raw (flag G ((t ∘ f) ∘ g)))] at a
    have sameSum : (∑ g, cost t (f*g)) = ∑ g, cost t g := Equiv.sum_comp (Equiv.mulLeft f) (cost t)
    rwa [sameSum] at a
  have allneg := sum_neg (s:=univ) (fun t _ => neg t) univ_nonempty
  rw [sum_comm] at allneg
  have changeOrder (f : Equiv.Perm (Fin 5)) : (∑ t, cost t f) = ∑ t, raw (flag G t) :=
    (Fintype.sum_equiv (Equiv.arrowCongr f (Equiv.refl (Fin n))) (fun t => raw (flag G t))
      (fun t => cost t f) (fun t => by simp [cost,Equiv.arrowCongr,Function.comp_def])).symm
  simp_rw [changeOrder] at allneg
  by_contra! hh
  exact (not_lt_of_ge (sum_nonneg (fun _ _ => hh))) allneg

end LeanCH.Fisher.Five
