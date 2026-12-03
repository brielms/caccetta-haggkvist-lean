import checkpoints.triangle_arbitrary_20261202.payment.SquareBridge
import checkpoints.triangle_arbitrary_20261202.payment.SupportClosure

namespace CH.TrianglePayment
open Finset CH.CompromiseSeven CH.CompromiseGeneric CH.CompromiseGeneric.MaxRoot
open CH.CompromiseGeneric.WeightedSeymour
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

/-- Balance supported exactly on an induced directed four-cycle gives each
mark the same weight. Every ambient column therefore balances unweighted. -/
theorem cycle_balance_counts (m : Fin 4 → V) (inj : Function.Injective m)
    (cycle : ∀ i j, A (m i) (m j) ↔ i+1=j) (p : V → ℝ) (pos : 0<p (m 0))
    (off : ∀ u, (∀ i, m i≠u) → p u=0)
    (balance : ∀ x, incomingMass (outN A) p x = incomingMass (neutral A) p x) :
    ∀ x, (∑ i, if A (m i) x then (1:ℕ) else 0)=∑ i, if x∈neutral A (m i) then (1:ℕ) else 0 := by
  classical
  have restrict (Q : V → Prop) [DecidablePred Q] : (∑ u∈univ.filter Q,p u)=
      ∑ i, if Q (m i) then p (m i) else 0 := by
    rw [sum_filter,←sum_image (f:=fun u => if Q u then p u else 0) (fun _ _ _ _ h => inj h)]
    symm
    exact sum_subset (subset_univ _) (fun u _ hu => by
      have zero := off u (fun i e => hu (mem_image.mpr ⟨i,mem_univ _,e⟩))
      simp [zero])
  have cols (x : V) : (∑ i, if A (m i) x then p (m i) else 0)=
      ∑ i, if x∈neutral A (m i) then p (m i) else 0 := by
    have h := balance x
    simp only [incomingMass,restrict,mem_outN] at h
    exact h
  have hh (i j : Fin 4) : A (m j) (m i) ↔ j=i+3 := by rw [cycle]; fin_cases i <;> fin_cases j <;> decide
  have nn (i j : Fin 4) : m i∈neutral A (m j) ↔ j=i+2 := by
    rw [RowReplacement.neutral_iff,inj.ne_iff,cycle,cycle]; fin_cases i <;> fin_cases j <;> decide
  have next (i : Fin 4) : p (m (i+3))=p (m (i+2)) := by simpa [hh,nn] using cols (m i)
  have uniform (i : Fin 4) : p (m i)=p (m 0) := by
    have h₀ : p (m 3)=p (m 2) := next 0
    have h₁ : p (m 0)=p (m 3) := next 1
    have h₂ : p (m 1)=p (m 0) := next 2
    fin_cases i <;> grind
  have count (Q : Fin 4 → Prop) [DecidablePred Q] : (∑ i, if Q i then p (m i) else 0)=
      ((∑ i, if Q i then (1:ℕ) else 0):ℝ)*p (m 0) := by simp [uniform,←sum_filter,nsmul_eq_mul]
  intro x
  have h := cols x
  rw [count,count] at h
  exact_mod_cast mul_right_cancel₀ pos.ne' h

omit [Fintype V] [DecidableRel A] in
/-- A set of at most four vertices supplying a parent to every vertex in a
triangle-free orientation is exactly an induced directed four-cycle. -/
theorem cycle_of_four_parents (di : ∀ u v, A u v → ¬A v u)
    (tri : ∀ u v w, A u v → A v w → ¬A w u) (C : Finset V) (live : C.Nonempty)
    (small : C.card≤4) (parents : ∀ v, ∃ u∈C, A u v) :
    ∃ m : Fin 4 → V, Function.Injective m ∧ (∀ i j, A (m i) (m j) ↔ i+1=j) ∧
      ∀ u, u∈C ↔ ∃ i, m i=u := by
  classical
  obtain ⟨d,hd⟩ := live
  obtain ⟨c,hc,cd⟩ := parents d
  obtain ⟨b,hb,bc⟩ := parents c
  obtain ⟨a,ha,ab⟩ := parents b
  have different : a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d := by grind
  obtain ⟨nab,nac,nad,nbc,nbd,ncd⟩ := different
  have ce : ({a,b,c,d}:Finset V)=C := eq_of_subset_of_card_le (by simp [ha,hb,hc,hd,insert_subset_iff])
    (by simpa [nab,nac,nad,nbc,nbd,ncd] using small)
  obtain ⟨t,ht,ta⟩ := parents a
  rw [←ce] at ht
  simp only [mem_insert,mem_singleton] at ht
  have da : A d a := by rcases ht with rfl|rfl|rfl|rfl <;> grind
  let m : Fin 4 → V := ![a,b,c,d]
  have inject : Function.Injective m := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp [m] at eq ⊢ <;> grind
  refine ⟨m,inject,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [m] <;> grind
  · intro u
    rw [←ce]
    simp only [mem_insert,mem_singleton]
    constructor
    · rintro (rfl|rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp [m]

/-- If a balanced square is impossible on the actual endpoint and the tight
indegree floor holds, five distinct vertices of an irreducible graph
attain this floor and reach their entire neutral row. -/
theorem five_tight_rows_of_exclusion [Nonempty V] {d t : ℕ} (g : RowReplacement.Regular A d) (pos : 0<d)
    (order : Fintype.card V+t=3*d) (floor : ∀ u,d≤(inN A u).card+t+1)
    (irreducible : ∀ K : Finset V, K.Nonempty → (∀ v∈K, ∀ x, A v x → x∈K) → K=univ)
    (exclude : ∀ m : Fin 4 → V, Function.Injective m → (∀ i j, A (m i) (m j) ↔ i+1=j) →
      (∀ i,(inN A (m i)).card+t+1=d) → (∀ x, ∃ i, A (m i) x) →
      (∀ x, (∑ i, if A (m i) x then (1:ℕ) else 0)=∑ i, if x∈neutral A (m i) then (1:ℕ) else 0) → False) :
    5≤(univ.filter fun u => (inN A u).card+t+1=d ∧ second A u=neutral A u).card := by
  classical
  have parts (u : V) : 1+d+(neutral A u).card+(inN A u).card+t=3*d := by
    obtain ⟨e,f⟩ := partition_sizes (fun x h => g.digon x x h h) g.digon u
    rw [g.degree] at e; omega
  have small (u : V) : (neutral A u).card≤(outN A u).card := by
    rw [g.degree]; have := parts u; have := floor u; omega
  have sub := second_subset_neutral g.triangle
  obtain ⟨p,hp,bal,good⟩ := equality_distribution A g.digon (fun u => (card_le_card (sub u)).trans (small u))
  have full (u : V) (pu : 0<p u) : second A u=neutral A u :=
    eq_of_subset_of_card_le (sub u) ((good u pu).symm ▸ small u)
  have tight (u : V) (pu : 0<p u) : (inN A u).card+t+1=d := by
    have e := good u pu; rw [full u pu,g.degree] at e; have := parts u; omega
  obtain ⟨v,_,pv⟩ := (sum_pos_iff_of_nonneg (s:=(univ:Finset V)) (fun x _ => hp.1 x)).mp
    (show 0<∑ x,p x by rw [hp.2]; norm_num)
  obtain ⟨K,kn,first,_,closed⟩ := supported_heads_closed g.digon g.triangle p hp.1 bal full
    ⟨v,pv,card_pos.mp ((g.degree v).symm ▸ pos)⟩
  have allK := irreducible K kn closed
  let S := univ.filter fun u => 0<p u
  have memS (u : V) : u∈S ↔ 0<p u := by simp [S]
  by_contra! few
  have bound := card_le_card (show S⊆univ.filter (fun u => (inN A u).card+t+1=d ∧ second A u=neutral A u) by
    intro u hu; have pu := (memS u).mp hu; exact mem_filter.mpr ⟨mem_univ _,tight u pu,full u pu⟩)
  have parents (x : V) : ∃ u∈S, A u x := by
    obtain ⟨u,pu,ux⟩ := (first x).mp (allK ▸ mem_univ x)
    exact ⟨u,(memS u).mpr pu,ux⟩
  obtain ⟨m,inj,cycle,mark⟩ := cycle_of_four_parents g.digon g.triangle S ⟨v,(memS v).mpr pv⟩ (by omega) parents
  have marked (i : Fin 4) : 0<p (m i) := (memS _).mp ((mark _).mpr ⟨i,rfl⟩)
  have off (u : V) (hu : ∀ i,m i≠u) : p u=0 := by
    apply le_antisymm _ (hp.1 u)
    by_contra! pu
    obtain ⟨i,hi⟩ := (mark u).mp ((memS u).mpr pu)
    exact hu i hi
  have equal (x : V) : incomingMass (outN A) p x=incomingMass (neutral A) p x := by
    rw [bal,incomingMass,incomingMass,sum_filter,sum_filter]
    apply sum_congr rfl
    intro u _
    by_cases pu : 0<p u
    · simp [full u pu]
    · have z := le_antisymm (le_of_not_gt pu) (hp.1 u); simp [z]
  have cover (x : V) : ∃ i, A (m i) x := by
    obtain ⟨u,hu,hux⟩ := parents x
    obtain ⟨i,rfl⟩ := (mark u).mp hu
    exact ⟨i,hux⟩
  exact exclude m inj cycle (fun i => tight _ (marked i)) cover (cycle_balance_counts m inj cycle p (marked 0) off equal)

/-- When the squared order deficit is below the four-cycle bound and the
tight indegree floor holds, five distinct vertices of an irreducible graph
attain this floor and reach their entire neutral row. -/
theorem five_tight_rows_of_deficit [Nonempty V] {d t : ℕ} (g : RowReplacement.Regular A d) (pos : 0<d)
    (order : Fintype.card V+t=3*d) (room : (t+1)^2<3*(d+t)) (floor : ∀ u,d≤(inN A u).card+t+1)
    (irreducible : ∀ K : Finset V, K.Nonempty → (∀ v∈K, ∀ x, A v x → x∈K) → K=univ) :
    5≤(univ.filter fun u => (inN A u).card+t+1=d ∧ second A u=neutral A u).card := by
  apply five_tight_rows_of_exclusion g pos order floor irreducible
  intro m inj cycle tight cover balance
  exact (not_le_of_gt room) (Square.balanced_square_bound pos order g m inj cycle tight cover balance)

/-- At critical order, if the indegree spread leaves a floor of d−1 and the
graph has no proper nonempty outgoing-closed part, five distinct vertices
attain this floor and reach their entire neutral row. -/
theorem five_tight_rows [Nonempty V] {d : ℕ} (g : RowReplacement.Regular A d) (pos : 0<d)
    (order : Fintype.card V=3*d) (floor : ∀ u,d≤(inN A u).card+1)
    (irreducible : ∀ K : Finset V, K.Nonempty → (∀ v∈K, ∀ x, A v x → x∈K) → K=univ) :
    5≤(univ.filter fun u => (inN A u).card+1=d ∧ second A u=neutral A u).card := by
  simpa using five_tight_rows_of_deficit (t:=0) g pos (by simpa using order) (by simp; omega)
    (by simpa using floor) irreducible

/-- One below critical order, if the indegree spread leaves a floor of d−2 and the
graph has no proper nonempty outgoing-closed part, five distinct vertices
attain this floor and reach their entire neutral row. -/
theorem five_tight_rows_one_below [Nonempty V] {d : ℕ} (g : RowReplacement.Regular A d) (pos : 0<d)
    (order : Fintype.card V+1=3*d) (floor : ∀ u,d≤(inN A u).card+2)
    (irreducible : ∀ K : Finset V, K.Nonempty → (∀ v∈K, ∀ x, A v x → x∈K) → K=univ) :
    5≤(univ.filter fun u => (inN A u).card+2=d ∧ second A u=neutral A u).card := by
  simpa [Nat.add_assoc] using five_tight_rows_of_deficit (t:=1) g pos order (by norm_num; omega)
    (by simpa [Nat.add_assoc] using floor) irreducible

end CH.TrianglePayment

/-- info: 'CH.TrianglePayment.cycle_balance_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.TrianglePayment.cycle_balance_counts

/-- info: 'CH.TrianglePayment.five_tight_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.TrianglePayment.five_tight_rows

/-- info: 'CH.TrianglePayment.five_tight_rows_of_deficit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.TrianglePayment.five_tight_rows_of_deficit
