import checkpoints.compromise_generic_20261201.cg_SeymourThree

namespace CH.TrianglePayment
open Finset CH.CompromiseSeven CH.CompromiseGeneric CH.CompromiseGeneric.MaxRoot
open CH.CompromiseGeneric.WeightedSeymour CH.CompromiseGame

variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

/-- Three positive balanced full rows have disjoint outgoing neighbourhoods and
miss some supporting vertex. Consequently their combined degrees fit strictly
below the order of the graph. -/
theorem three_support_packing (di : ∀ u v, A u v → ¬A v u)
    (tri : ∀ u v w, A u v → A v w → ¬A w u)
    (p : V → ℝ) {a b c : V} (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (pa : 0<p a) (pb : 0<p b) (pc : 0<p c)
    (off : ∀ u, u∉({a,b,c}:Finset V) → p u=0)
    (balance : ∀ x, incomingMass (outN A) p x = incomingMass (neutral A) p x) :
    (outN A a).card + (outN A b).card + (outN A c).card < Fintype.card V := by
  classical
  let sign := fun (u x : V) => (if A u x then p u else 0) -
    (if x∈neutral A u then p u else 0)
  have balance' (x : V) : sign a x+sign b x+sign c x=0 := by
    have total : (∑ u, sign u x)=0 := by
      have h := balance x
      simp only [incomingMass,sum_filter,mem_outN] at h
      simpa only [sign,sum_sub_distrib,sub_eq_zero] using h
    have restrict : (∑ u∈({a,b,c}:Finset V), sign u x)=∑ u,sign u x :=
      sum_subset (subset_univ _) (fun u _ miss => by simp [sign,off u miss])
    simpa [ab,ac,bc,add_assoc] using restrict.trans total
  have self (u : V) : sign u u=0 := by
    simp [sign,RowReplacement.neutral_iff,show ¬A u u from fun h => di u u h h]
  have pair (u v : V) (ne : u≠v) :
      (sign u v=p u ∧ sign v u=0) ∨ (sign u v=0 ∧ sign v u=p v) ∨
      (sign u v= -p u ∧ sign v u= -p v) := by
    by_cases uv : A u v
    · exact Or.inl (by simp [sign,RowReplacement.neutral_iff,uv,di u v uv])
    by_cases vu : A v u
    · exact Or.inr (Or.inl (by simp [sign,RowReplacement.neutral_iff,uv,vu]))
    exact Or.inr (Or.inr (by simp [sign,RowReplacement.neutral_iff,ne,ne.symm,uv,vu]))
  have ha := balance' a
  have hb := balance' b
  have hc := balance' c
  rw [self] at ha hb hc
  have weights : p a=p b ∧ p a=p c := by
    rcases pair a b ab with ⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
      rcases pair a c ac with ⟨h₃,h₄⟩|⟨h₃,h₄⟩|⟨h₃,h₄⟩ <;>
      rcases pair b c bc with ⟨h₅,h₆⟩|⟨h₅,h₆⟩|⟨h₅,h₆⟩ <;>
      simp only [h₁,h₂,h₃,h₄,h₅,h₆] at ha hb hc <;> constructor <;> linarith
  have lower (u x : V) : -p u≤sign u x := by
    have nn : 0≤p u := by
      by_cases mem : u∈({a,b,c}:Finset V)
      · simp only [mem_insert,mem_singleton] at mem
        rcases mem with rfl|rfl|rfl <;> positivity
      · rw [off u mem]
    dsimp [sign]; split <;> split <;> linarith
  have head {u x : V} (h : x∈outN A u) : sign u x=p u := by
    have edge := (mem_outN ..).mp h
    simp [sign,edge,RowReplacement.neutral_iff]
  have dab : Disjoint (outN A a) (outN A b) := disjoint_left.mpr (by
    intro x ax bx
    have h := balance' x
    rw [head ax,head bx] at h
    linarith [lower c x,weights.1,weights.2])
  have dac : Disjoint (outN A a) (outN A c) := disjoint_left.mpr (by
    intro x ax cx
    have h := balance' x
    rw [head ax,head cx] at h
    linarith [lower b x,weights.1,weights.2])
  have dbc : Disjoint (outN A b) (outN A c) := disjoint_left.mpr (by
    intro x bx cx
    have h := balance' x
    rw [head bx,head cx] at h
    linarith [lower a x,weights.1,weights.2])
  let heads := outN A a ∪ outN A b ∪ outN A c
  have source : (¬ A b a ∧ ¬ A c a) ∨ (¬ A a b ∧ ¬ A c b) ∨ (¬ A a c ∧ ¬ A b c) := by
    have h₁ := di a b; have h₂ := di a c; have h₃ := di b c
    have h₄ := tri a b c; have h₅ := tri a c b
    tauto
  have loopless (u : V) : ¬A u u := fun h => di u u h h
  have missed : ∃ u, u∉heads := by
    rcases source with ⟨ba,ca⟩|⟨ab',cb⟩|⟨ac',bc'⟩
    · exact ⟨a,by simp [heads,loopless,ba,ca]⟩
    · exact ⟨b,by simp [heads,loopless,ab',cb]⟩
    · exact ⟨c,by simp [heads,loopless,ac',bc']⟩
  obtain ⟨u,hu⟩ := missed
  have size := card_lt_univ_of_notMem hu
  simpa only [heads,card_union_of_disjoint (disjoint_union_left.mpr ⟨dac,dbc⟩),
    card_union_of_disjoint dab] using size

/-- In a hypothetical triangle counterexample whose neutral rows are all
small, four distinct vertices reach their whole neutral class at equality. -/
theorem four_full_rows [Nonempty V] {d : ℕ} (di : ∀ u v, A u v → ¬A v u)
    (tri : ∀ u v w, A u v → A v w → ¬A w u) (pos : 0<d)
    (degree : ∀ u, d≤(outN A u).card) (order : Fintype.card V≤3*d)
    (small : ∀ u, (neutral A u).card≤(outN A u).card) :
    4≤(univ.filter fun u => second A u=neutral A u ∧ (outN A u).card=(neutral A u).card).card := by
  classical
  have sub := second_subset_neutral tri
  obtain ⟨p,hp,bal,good⟩ := equality_distribution A di (fun u => (card_le_card (sub u)).trans (small u))
  let S := univ.filter (fun u => 0<p u)
  have full (u : V) (pu : 0<p u) : second A u=neutral A u :=
    eq_of_subset_of_card_le (sub u) ((good u pu).symm ▸ small u)
  have into : S⊆univ.filter (fun u => second A u=neutral A u ∧ (outN A u).card=(neutral A u).card) := by
    intro u hu
    have pu := (mem_filter.mp hu).2
    exact mem_filter.mpr ⟨mem_univ _,full u pu,(good u pu).symm.trans (congrArg card (full u pu))⟩
  suffices 4≤S.card from this.trans (card_le_card into)
  have many : 3≤S.card := balanced_three (outN A) (second A) p hp bal
    (fun u _ => card_pos.mp (pos.trans_le (degree u)))
    (fun u => disjoint_left.mpr (fun x ho hs => ((mem_second ..).mp hs).2.1 ((mem_outN ..).mp ho)))
    (fun u h => di _ _ ((mem_outN ..).mp h) ((mem_outN ..).mp h)) (fun _ h => ((mem_second ..).mp h).1 rfl)
    (by
      intro a b _ pb ab
      by_cases ba : A b a
      · exact Or.inl ((mem_outN ..).mpr ba)
      by_cases edge : A a b
      · exact Or.inr (Or.inr (Or.inl ((mem_outN ..).mpr edge)))
      exact Or.inr (Or.inl (full b pb ▸ (RowReplacement.neutral_iff ..).mpr ⟨ab,edge,ba⟩)))
  by_contra! few
  obtain ⟨a,b,c,ab,ac,bc,hS⟩ := card_eq_three.mp (by omega : S.card=3)
  have active (u : V) (mem : u∈({a,b,c}:Finset V)) : 0<p u := (mem_filter.mp (hS ▸ mem : u∈S)).2
  have off (u : V) (mem : u∉({a,b,c}:Finset V)) : p u=0 := by
    have absent : u∉S := hS ▸ mem
    exact le_antisymm (le_of_not_gt (fun h => absent (mem_filter.mpr ⟨mem_univ _,h⟩))) (hp.1 u)
  have equal (x : V) : incomingMass (outN A) p x=incomingMass (neutral A) p x := by
    rw [bal,incomingMass,incomingMass,sum_filter,sum_filter]
    apply sum_congr rfl
    intro u _
    by_cases pu : 0<p u
    · simp [full u pu]
    · have z := le_antisymm (le_of_not_gt pu) (hp.1 u); simp [z]
  have packed := three_support_packing di tri p ab ac bc (active a (by simp))
    (active b (by simp)) (active c (by simp)) off equal
  have := degree a; have := degree b; have := degree c; omega

end CH.TrianglePayment

/-- info: 'CH.TrianglePayment.four_full_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.TrianglePayment.four_full_rows
