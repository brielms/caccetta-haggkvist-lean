import checkpoints.triangle_arbitrary_20261202.payment.SquarePorts
import checkpoints.compromise_generic_20261201.cg_RowReplacement

namespace CH.TrianglePayment.Square
open Finset CH.CompromiseSeven CH.CompromiseGeneric.MaxRoot CH.CompromiseGeneric

private theorem classify_external : ∀ w : Fin 4 → Fin 4,
    (∀ i, w i≠3) → (∃ i, w i=0) →
    (∑ i, if w i=0 then (1:ℕ) else 0)=(∑ i, if w i=2 then (1:ℕ) else 0) →
    (∀ i, w i=1 → w (i+1)≠0) → ∃ t : Port, ∀ i, role t i=w i := by decide +kernel

private theorem head_split : ∀ (t : Port) (i : Fin 4), (if role t i=0 then (1:ℤ) else 0)=
    external 0 t i+(if role t (i+1)=3 then 1 else 0) := by decide +kernel
private theorem back_split : ∀ (t : Port) (i : Fin 4), (if role t i=1 then (1:ℤ) else 0)=
    external 1 t i+(if role t (i+3)=3 then 1 else 0) := by decide +kernel
private theorem root_role : ∀ t : Port, root t=true → ∃ i, role t i=3 := by decide +kernel
private theorem no_back : ∀ (t : Port) (i : Fin 4), double t=true → role t i≠1 := by decide +kernel

variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

/-- The finite port description of an actual balanced four-cycle, before imposing an order bound. -/
theorem balanced_square_profile {d t : ℕ}
    (g : RowReplacement.Regular A d) (m : Fin 4 → V) (inj : Function.Injective m)
    (cycle : ∀ i j, A (m i) (m j) ↔ i+1=j) (floor : ∀ i, (inN A (m i)).card+t+1=d)
    (cover : ∀ x, ∃ i, A (m i) x)
    (balance : ∀ x, (∑ i, if A (m i) x then (1:ℕ) else 0)=
      ∑ i, if x∈neutral A (m i) then (1:ℕ) else 0) : ∃ f : V → Port,
    (∀ i, (∑ x, if role (f x) i=0 then (1:ℕ) else 0)=d) ∧
    (∀ i, (∑ x,external 0 (f x) i)=(d:ℤ)-1) ∧
    (∀ i, (∑ x,external 1 (f x) i)=(d:ℤ)-t-2) ∧
    (∀ x y, double (f x)=true → root (f y)=true → ¬A x y) ∧
    (∀ x y, A x y → ∀ j, role (f x) j=0 → role (f y) j≠1) := by
  classical
  let w := fun (x : V) (i : Fin 4) =>
    if x=m i then (3:Fin 4) else if A (m i) x then 0 else if A x (m i) then 1 else 2
  have loopless (x : V) : ¬A x x := fun h => g.digon x x h h
  have head (x : V) (i : Fin 4) : w x i=0 ↔ A (m i) x := by
    by_cases sx : x=m i
    · subst x; simp [w,loopless]
    by_cases edge : A (m i) x <;> by_cases rev : A x (m i) <;> simp [w,sx,edge,rev]
  have back (x : V) (i : Fin 4) : w x i=1 ↔ A x (m i) := by
    by_cases sx : x=m i
    · subst x; simp [w,loopless]
    by_cases edge : A (m i) x
    · simp [w,sx,edge,g.digon _ _ edge]
    by_cases rev : A x (m i) <;> simp [w,sx,edge,rev]
  have neutralRole (x : V) (i : Fin 4) : w x i=2 ↔ x∈neutral A (m i) := by
    by_cases sx : x=m i <;> by_cases edge : A (m i) x <;> by_cases rev : A x (m i) <;>
      simp [w,sx,edge,rev,RowReplacement.neutral_iff]
  have self (x : V) (i : Fin 4) : w x i=3 ↔ x=m i := by
    by_cases sx : x=m i <;> by_cases edge : A (m i) x <;> by_cases rev : A x (m i) <;> simp [w,sx,edge,rev]
  have valid (x : V) : ∃ t, ∀ i, role t i=w x i := by
    by_cases existing : ∃ j, x=m j
    · obtain ⟨j,rfl⟩ := existing
      exact ⟨.root j,by intro i; simp [role,w,inj.eq_iff,cycle,eq_comm]⟩
    · apply classify_external
      · intro i hi; exact existing ⟨i,(self _ _).mp hi⟩
      · obtain ⟨i,hi⟩ := cover x; exact ⟨i,(head _ _).mpr hi⟩
      · simpa only [head,neutralRole] using balance x
      · intro i hi hj
        exact g.triangle _ _ _ ((back _ _).mp hi) ((cycle _ _).mpr rfl) ((head _ _).mp hj)
  choose f fit using valid
  have heads (i : Fin 4) : (∑ x, if role (f x) i=0 then (1:ℕ) else 0)=d := by
    simpa only [fit,head,sum_boole,Nat.cast_id,outN] using (g.degree (m i) : (outN A (m i)).card=d)
  have backs (i : Fin 4) : (∑ x, if role (f x) i=1 then (1:ℕ) else 0)+t+1=d := by
    simpa only [fit,back,sum_boole,Nat.cast_id,inN] using floor i
  have singles (i : Fin 4) : (∑ x, if role (f x) i=3 then (1:ℤ) else 0)=1 := by
    simp only [fit,self]; simp
  refine ⟨f,heads,?_,?_,?_,?_⟩
  · intro i
    have split := sum_congr (s₁:=(univ:Finset V)) rfl (fun x _ => head_split (f x) i)
    rw [sum_add_distrib,singles] at split
    have h : (∑ x, if role (f x) i=0 then (1:ℤ) else 0)=d := by exact_mod_cast heads i
    linarith
  · intro i
    have split := sum_congr (s₁:=(univ:Finset V)) rfl (fun x _ => back_split (f x) i)
    rw [sum_add_distrib,singles] at split
    have h : (∑ x, if role (f x) i=1 then (1:ℤ) else 0)+t+1=d := by exact_mod_cast backs i
    linarith
  · intro x y dx ry xy
    obtain ⟨i,hi⟩ := root_role _ ry
    rw [fit,self] at hi
    apply no_back _ i dx
    rw [fit,back,←hi]; exact xy
  · intro x y xy i hx hy
    rw [fit,head] at hx
    rw [fit,back] at hy
    exact g.triangle _ _ _ hx xy hy

/-- Four marked roots on an induced directed cycle dominating an out-regular
triangle-free graph and balancing its columns impose a quadratic bound on the
degree and the deficit from critical order. -/
theorem balanced_square_bound {d t : ℕ} (pos : 0<d) (order : Fintype.card V+t=3*d)
    (g : RowReplacement.Regular A d) (m : Fin 4 → V) (inj : Function.Injective m)
    (cycle : ∀ i j, A (m i) (m j) ↔ i+1=j) (floor : ∀ i, (inN A (m i)).card+t+1=d)
    (cover : ∀ x, ∃ i, A (m i) x)
    (balance : ∀ x, (∑ i, if A (m i) x then (1:ℕ) else 0)=
      ∑ i, if x∈neutral A (m i) then (1:ℕ) else 0) : 3*(d+t)≤(t+1)^2 := by
  obtain ⟨f,heads,h,b,noRoot,noTri⟩ := balanced_square_profile g m inj cycle floor cover balance
  exact square_envelope (profile_opposite_bound pos order g.digon g.degree f heads h b noRoot noTri)

/-- Four marked roots on an induced directed cycle cannot dominate an
out-regular triangle-free graph at the critical order while balancing every
column and attaining the tight indegree floor. -/
theorem exclude_balanced_square {d : ℕ} (pos : 0<d) (order : Fintype.card V=3*d)
    (g : RowReplacement.Regular A d) (m : Fin 4 → V) (inj : Function.Injective m)
    (cycle : ∀ i j, A (m i) (m j) ↔ i+1=j) (floor : ∀ i, (inN A (m i)).card+1=d)
    (cover : ∀ x, ∃ i, A (m i) x)
    (balance : ∀ x, (∑ i, if A (m i) x then (1:ℕ) else 0)=
      ∑ i, if x∈neutral A (m i) then (1:ℕ) else 0) : False := by
  have h := balanced_square_bound (t:=0) pos (by simpa using order) g m inj cycle (by simpa using floor) cover balance
  omega

end CH.TrianglePayment.Square

/-- info: 'CH.TrianglePayment.Square.exclude_balanced_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.TrianglePayment.Square.exclude_balanced_square
