import checkpoints.fisher_ssnc.CdfMoment

/-! Collision-aware adjacency flags for five independent draws from a finite digraph. -/
namespace LeanCH.Fisher.Five
open LeanCH.DistFlagUniv LeanCH.DistFlagN4 Finset
set_option autoImplicit false

inductive R | gap | out | inc | same deriving DecidableEq, Repr, Inhabited
open R

def R.rev : R → R | gap => gap | out => inc | inc => out | same => same
def R.digit : R → ℕ | gap => 0 | out => 1 | inc => 2 | same => 3
def palette : List R := [gap,out,inc,same]
theorem in_palette (a : R) : a ∈ palette := by cases a <;> decide

/-- Compatibility of the three pair labels in order 01, 02, 12. -/
def tri (a b c : R) : Bool :=
  if a == same then b == c else if b == same then a == c.rev
  else if c == same then a == b else
    !((a == out && c == out && b == inc) || (a == inc && c == inc && b == out))

def rel {n : ℕ} (G : CH.Digraph) (u v : Fin n) : R :=
  if u = v then same else if G u v then out else if G v u then inc else gap

def Oriented {n : ℕ} (G : CH.Digraph) := ∀ u v : Fin n, G u v = true → G v u = true → False
def NoTriangle {n : ℕ} (G : CH.Digraph) :=
  ∀ u v w : Fin n, G u v = true → G v w = true → G w u = true → False

theorem noShort_laws {n : ℕ} {G : CH.Digraph} (hl : CH.Loopless G n)
    (hf : ¬CH.HasDirectedCycleAtMost G n 3) : Oriented (n:=n) G ∧ NoTriangle (n:=n) G := by
  have h := LeanCH.BR.BRq2.qfree_of_noShort hl hf
  have mem (u : Fin n) : (u : ℕ) ∈ range n := mem_range.mpr u.isLt
  exact ⟨fun u v a b => h u 2 (by decide) (by decide)
    (.step (mem v) a (.step (mem u) b (.refl _))),
    fun u v w a b c => h u 3 (by decide) (by decide)
    (.step (mem v) a (.step (mem w) b (.step (mem u) c (.refl _))))⟩

@[simp] theorem rel_diag {n : ℕ} (G : CH.Digraph) (u : Fin n) : rel G u u = same := by simp [rel]

theorem rel_rev {n : ℕ} {G : CH.Digraph} (ho : Oriented (n := n) G) (u v : Fin n) :
    (rel G u v).rev = rel G v u := by
  by_cases e : u = v
  · subst v; simp [R.rev]
  · have h := ho u v
    cases a : G u v <;> cases b : G v u <;> simp_all [rel,R.rev,Ne.symm e]

theorem rel_edge {n : ℕ} {G : CH.Digraph} (ho : Oriented (n := n) G) (u v : Fin n) :
    rel G u v = out ↔ G u v = true := by
  by_cases e : u=v
  · subst v
    have h : G u u ≠ true := fun a => ho u u a a
    simp [h]
  · simp [rel,e]; cases G u v <;> cases G v u <;> decide

theorem graph_tri {n : ℕ} {G : CH.Digraph} (ho : Oriented (n := n) G) (ht : NoTriangle (n := n) G)
    (u v w : Fin n) : tri (rel G u v) (rel G u w) (rel G v w) = true := by
  by_cases a : u=v
  · subst v; simp [tri]
  by_cases b : u=w
  · subst w
    cases q : rel G u v <;> have z := rel_rev ho u v <;> rw [q] at z <;>
      simp [← z,tri,R.rev]
  by_cases c : v=w
  · subst w; rw [rel_diag]; cases rel G u v <;> decide
  have f := ht u v w
  have g := ht w v u
  have uv := ho u v
  have uw := ho u w
  have vw := ho v w
  cases e : G u v <;> cases h : G v u <;> cases i : G v w <;> cases j : G w v <;>
    cases k : G u w <;> cases l : G w u <;> simp_all [rel,tri]

structure Q where
  ab : R
  ac : R
  bc : R
  ad : R
  bd : R
  cd : R
  deriving DecidableEq, Inhabited, Repr

structure E where
  a : R
  b : R
  c : R
  d : R
  deriving DecidableEq, Inhabited, Repr

def Q.valid (q : Q) := tri q.ab q.ac q.bc && tri q.ab q.ad q.bd &&
  tri q.ac q.ad q.cd && tri q.bc q.bd q.cd
def E.valid (s : E) (q : Q) := tri q.ab s.a s.b && tri q.ac s.a s.c &&
  tri q.bc s.b s.c && tri q.ad s.a s.d && tri q.bd s.b s.d && tri q.cd s.c s.d

def allQ : List Q := do
  let a ← palette
  let b ← palette
  let c ← palette
  let d ← palette
  let e ← palette
  let f ← palette
  let q := Q.mk a b c d e f
  if q.valid then [q] else []

def allE (q : Q) : List E := do
  let a ← palette
  let b ← palette
  let c ← palette
  let d ← palette
  let s := E.mk a b c d
  if s.valid q then [s] else []

theorem mem_allQ {q : Q} (h : q.valid = true) : q ∈ allQ := by
  rcases q with ⟨a,b,c,d,e,f⟩
  simp only [allQ,List.bind_eq_flatMap,List.mem_flatMap]
  exact ⟨a,in_palette _,b,in_palette _,c,in_palette _,d,in_palette _,e,in_palette _,f,in_palette _,by simp [h]⟩

theorem mem_allE {q : Q} {s : E} (h : s.valid q = true) : s ∈ allE q := by
  rcases s with ⟨a,b,c,d⟩
  simp only [allE,List.bind_eq_flatMap,List.mem_flatMap]
  exact ⟨a,in_palette _,b,in_palette _,c,in_palette _,d,in_palette _,by simp [h]⟩

def graphQ {n : ℕ} (G : CH.Digraph) (a b c d : Fin n) : Q :=
  ⟨rel G a b,rel G a c,rel G b c,rel G a d,rel G b d,rel G c d⟩
def graphE {n : ℕ} (G : CH.Digraph) (a b c d v : Fin n) : E :=
  ⟨rel G a v,rel G b v,rel G c v,rel G d v⟩

theorem graphQ_valid {n : ℕ} {G : CH.Digraph} (ho : Oriented (n := n) G) (ht : NoTriangle (n := n) G)
    (a b c d : Fin n) : (graphQ G a b c d).valid = true := by simp [graphQ,Q.valid,graph_tri ho ht]
theorem graphE_valid {n : ℕ} {G : CH.Digraph} (ho : Oriented (n := n) G) (ht : NoTriangle (n := n) G)
    (a b c d v : Fin n) : (graphE G a b c d v).valid (graphQ G a b c d) = true := by
  simp [graphE,graphQ,E.valid,graph_tri ho ht]

def E.code (s : E) : ℕ := s.a.digit+4*(s.b.digit+4*(s.c.digit+4*s.d.digit))
def Q.code (q : Q) : ℕ := q.ab.digit+4*(q.ac.digit+4*(q.bc.digit+4*(q.ad.digit+4*(q.bd.digit+4*q.cd.digit))))

end LeanCH.Fisher.Five
