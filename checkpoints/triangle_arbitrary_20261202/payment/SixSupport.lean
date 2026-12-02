import checkpoints.triangle_arbitrary_20261202.payment.FivePrices
import checkpoints.triangle_arbitrary_20261202.deletion.SquareObstruction

namespace CH.TrianglePayment
open Finset CH.CompromiseSeven CH.CompromiseGeneric CH.CompromiseGeneric.MaxRoot
open CH.CompromiseGeneric.WeightedSeymour
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

/-- Every internally source-free positive balanced support has size other
than five. Columns and weights outside the support are unrestricted. -/
theorem not_five_support (di : ∀ u v,A u v → ¬A v u) (tri : ∀ a b c,A a b → A b c → ¬A c a)
    (C : Finset V) (p : V → ℝ) (live : ∀ u∈C,0<p u) (off : ∀ u,u∉C → p u=0)
    (parents : ∀ x∈C,∃u∈C,A u x)
    (balance : ∀ x∈C,incomingMass (outN A) p x=incomingMass (neutral A) p x) : C.card≠5 := by
  classical
  intro size
  obtain ⟨d,hd⟩ := card_pos.mp (by omega : 0<C.card)
  obtain ⟨c,hc,cd⟩ := parents d hd
  obtain ⟨b,hb,bc⟩ := parents c hc
  obtain ⟨a,ha,ab⟩ := parents b hb
  have different : a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d := by grind
  obtain ⟨nab,nac,nad,nbc,nbd,ncd⟩ := different
  let D : Finset V := {a,b,c,d}
  have four : D.card=4 := by simp [D,nab,nac,nad,nbc,nbd,ncd]
  have nonempty : (C \ D).Nonempty := by
    by_contra empty
    have sub : C⊆D := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp empty)
    have := card_le_card sub; omega
  obtain ⟨e,he⟩ := nonempty
  obtain ⟨hem,ne⟩ := mem_sdiff.mp he
  have differentE : e≠a ∧ e≠b ∧ e≠c ∧ e≠d := by simpa [D] using ne
  obtain ⟨nea,neb,nec,ned⟩ := differentE
  let m : Fin 5 → V := ![a,b,c,d,e]
  have inj : Function.Injective m := by
    intro i j eq; fin_cases i <;> fin_cases j <;> simp [m] at eq ⊢ <;> grind
  have inside (i : Fin 5) : m i∈C := by fin_cases i <;> simp [m,ha,hb,hc,hd,hem]
  have imageEq : univ.image m=C := eq_of_subset_of_card_le
    (fun u hu => by obtain ⟨i,_,rfl⟩ := mem_image.mp hu; exact inside i)
    (by simp [card_image_of_injective _ inj,size])
  have restrict (Q : V → Prop) [DecidablePred Q] : (∑ u∈univ.filter Q,p u)=
      ∑ i,if Q (m i) then p (m i) else 0 := by
    rw [sum_filter,←sum_image (f:=fun u => if Q u then p u else 0) (fun _ _ _ _ h => inj h),imageEq]
    exact (sum_subset (subset_univ _) (fun u _ hu => by simp [off u hu])).symm
  apply FivePrices.no_five_columns (fun i j => A (m i) (m j)) (fun i j => di _ _)
    (fun i j k => tri _ _ _) ab bc cd _ (fun i => p (m i)) (fun i => live _ (inside i))
  · intro j
    have equal := balance _ (inside j)
    simp only [incomingMass,restrict,mem_outN,RowReplacement.neutral_iff,inj.ne_iff] at equal
    simpa only [ne_comm (a:=j),and_left_comm,and_comm,and_assoc] using equal
  · intro j; obtain ⟨u,hu,uj⟩ := parents _ (inside j)
    rw [←imageEq] at hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact ⟨i,uj⟩

/-- If a balanced square is impossible on the actual endpoint and the tight
indegree floor holds, six distinct vertices of an irreducible graph
attain this floor and reach their entire neutral row. -/
theorem six_tight_rows_of_exclusion [Nonempty V] {d t : ℕ} (g : RowReplacement.Regular A d) (pos : 0<d)
    (order : Fintype.card V+t=3*d) (floor : ∀ u,d≤(inN A u).card+t+1)
    (irreducible : ∀ K : Finset V, K.Nonempty → (∀ v∈K, ∀ x, A v x → x∈K) → K=univ)
    (exclude : ∀ m : Fin 4 → V, Function.Injective m → (∀ i j, A (m i) (m j) ↔ i+1=j) →
      (∀ i,(inN A (m i)).card+t+1=d) → (∀ x, ∃ i, A (m i) x) →
      (∀ x, (∑ i, if A (m i) x then (1:ℕ) else 0)=∑ i, if x∈neutral A (m i) then (1:ℕ) else 0) → False) :
    6≤(univ.filter fun u => (inN A u).card+t+1=d ∧ second A u=neutral A u).card := by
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
  have supportEq (x : V) : incomingMass (outN A) p x=incomingMass (neutral A) p x := by
    rw [bal,incomingMass,incomingMass,sum_filter,sum_filter]
    apply sum_congr rfl
    intro u _
    by_cases pu : 0<p u
    · simp [full u pu]
    · have z := le_antisymm (le_of_not_gt pu) (hp.1 u); simp [z]
  have notFive := not_five_support g.digon g.triangle S p (fun u hu => (memS u).mp hu)
    (fun u hu => le_antisymm (le_of_not_gt (fun pu => hu ((memS u).mpr pu))) (hp.1 u))
    (fun x _ => parents x) (fun x _ => supportEq x)
  obtain ⟨m,inj,cycle,mark⟩ := cycle_of_four_parents g.digon g.triangle S ⟨v,(memS v).mpr pv⟩ (by omega) parents
  have marked (i : Fin 4) : 0<p (m i) := (memS _).mp ((mark _).mpr ⟨i,rfl⟩)
  have off (u : V) (hu : ∀ i,m i≠u) : p u=0 := by
    apply le_antisymm _ (hp.1 u)
    by_contra! pu
    obtain ⟨i,hi⟩ := (mark u).mp ((memS u).mpr pu)
    exact hu i hi
  have cover (x : V) : ∃ i, A (m i) x := by
    obtain ⟨u,hu,hux⟩ := parents x
    obtain ⟨i,rfl⟩ := (mark u).mp hu
    exact ⟨i,hux⟩
  exact exclude m inj cycle (fun i => tight _ (marked i)) cover (cycle_balance_counts m inj cycle p (marked 0) off supportEq)

/-- At every triangle order the smaller-degree induction forces six tight
full rows at an irreducible endpoint satisfying the tight indegree floor. -/
theorem six_tight_rows [Nonempty V] {d t : ℕ} (g : RowReplacement.Regular A d) (pos : 0<d)
    (order : Fintype.card V+t=3*d) (floor : ∀u,d≤(inN A u).card+t+1)
    (irreducible : ∀ K : Finset V, K.Nonempty → (∀ v∈K, ∀ x, A v x → x∈K) → K=univ)
    (ih : ∀ (U : Finset V) (s : ℕ), U.Nonempty → 0<s → s<d →
      (∀ x∈U, s≤(outN A x∩U).card) → 3*s<U.card) :
    6≤(univ.filter fun u => (inN A u).card+t+1=d ∧ second A u=neutral A u).card :=
  six_tight_rows_of_exclusion g pos order floor irreducible (fun m inj cycle marks cover balance =>
    Square.no_balanced_square pos order g m inj cycle marks cover balance ih)

/-- At one below critical order the six-row consequence needs no smaller-degree induction. -/
theorem six_tight_rows_one_below [Nonempty V] {d : ℕ} (g : RowReplacement.Regular A d) (pos : 0<d)
    (order : Fintype.card V+1=3*d) (floor : ∀u,d≤(inN A u).card+2)
    (irreducible : ∀ K : Finset V, K.Nonempty → (∀ v∈K, ∀ x, A v x → x∈K) → K=univ) :
    6≤(univ.filter fun u => (inN A u).card+2=d ∧ second A u=neutral A u).card := by
  apply six_tight_rows_of_exclusion (t:=1) g pos order (by simpa [Nat.add_assoc] using floor) irreducible
  intro m inj cycle marks cover balance
  have bad := Square.balanced_square_bound pos order g m inj cycle marks cover balance
  norm_num at bad; omega

end CH.TrianglePayment

/-- info: 'CH.TrianglePayment.six_tight_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.TrianglePayment.six_tight_rows

/-- info: 'CH.TrianglePayment.six_tight_rows_one_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.TrianglePayment.six_tight_rows_one_below
