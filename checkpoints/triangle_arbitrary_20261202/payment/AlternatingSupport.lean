import checkpoints.triangle_arbitrary_20261202.payment.SupportClosure

namespace CH.TrianglePayment.Alternating
open Finset CH.CompromiseSeven CH.CompromiseWeighted CH.CompromiseGeneric CH.CompromiseGeneric.MaxRoot
open CH.CompromiseGeneric.WeightedSeymour CH.CompromiseGame

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Evaluate the incoming weights of a set-valued row family against a
second weight vector, then interchange the two finite sums. -/
theorem pairing (F : V → Finset V) (p w : V → ℝ) :
    (∑x,w x*incomingMass F p x) = ∑y,p y*mass w (F y) := by
  classical
  simp only [incomingMass,sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  simp only [mass,mul_sum]
  rw [←sum_filter]
  have eq : univ.filter (fun x => x∈F y) = F y := by ext; simp
  rw [eq]
  exact sum_congr rfl (fun _ _ => mul_comm ..)

/-- A strictly positive test measure bounds every second row by the first.
The dual distribution then balances every column exactly and is supported
on equality rows for the test measure. -/
theorem positive_complementarity (F G : V → Finset V) (p w : V → ℝ)
    (nn : ∀x,0 ≤ p x) (pos : ∀x,0<w x)
    (col : ∀x,incomingMass F p x ≤ incomingMass G p x)
    (small : ∀x,mass w (G x) ≤ mass w (F x)) :
    (∀x,incomingMass F p x = incomingMass G p x) ∧
      ∀x,0<p x → mass w (F x) = mass w (G x) := by
  have l x := mul_le_mul_of_nonneg_left (col x) (pos x).le
  have r x := mul_le_mul_of_nonneg_left (small x) (nn x)
  have totalL := sum_le_sum (s:=(univ:Finset V)) (fun x _ => l x)
  have totalR := sum_le_sum (s:=(univ:Finset V)) (fun x _ => r x)
  rw [pairing,pairing] at totalL
  constructor
  · intro x
    by_contra neq
    have strict := sum_lt_sum (s:=(univ:Finset V)) (fun u _ => l u)
      ⟨x,mem_univ _,mul_lt_mul_of_pos_left (lt_of_le_of_ne (col x) neq) (pos x)⟩
    rw [pairing,pairing] at strict
    linarith
  · intro x px
    by_contra neq
    have strict := sum_lt_sum (s:=(univ:Finset V)) (fun u _ => r u)
      ⟨x,mem_univ _,mul_lt_mul_of_pos_left (lt_of_le_of_ne (small x) (Ne.symm neq)) px⟩
    linarith

variable {A : V → V → Prop} [DecidableRel A]

/-- If every outgoing row has at least as much positive weight as its
neutral row, there is a distribution which balances incoming and neutral
weight at every target. Every positive mark of the new distribution
reaches every neutral target in two steps. -/
theorem turn [Nonempty V] (di : ∀x y,A x y → ¬A y x)
    (tri : ∀x y z,A x y → A y z → ¬A z x) (w : V → ℝ) (pos : ∀x,0<w x)
    (paid : ∀x,mass w (neutral A x) ≤ outWeight A w x) :
    ∃p∈simplex,(∀x,inWeight A p x = mass p (neutral A x)) ∧
      (∀x,incomingMass (outN A) p x = incomingMass (second A) p x) ∧
      ∀x,0<p x → second A x = neutral A x ∧ outWeight A w x = mass w (neutral A x) := by
  classical
  obtain ⟨p,hp,columns⟩ := second_distribution A di
  have sub := second_subset_neutral tri
  have monotone x := weight_mono w (fun y => (pos y).le) _ _ (sub x)
  obtain ⟨balanced,same⟩ := positive_complementarity (outN A) (second A) p w hp.1 pos columns
    (fun x => (monotone x).trans (paid x))
  have full x (px : 0<p x) : second A x = neutral A x := by
    apply Finset.Subset.antisymm (sub x)
    intro y hy
    by_contra miss
    have bound := weight_mono w (fun t => (pos t).le) _ _ (insert_subset hy (sub x))
    have extra : mass w (insert y (second A x)) = w y+mass w (second A x) := by simp [mass,miss]
    rw [extra] at bound
    have eq := same x px
    have pay := paid x
    change mass w (neutral A x) ≤ mass w (outN A x) at pay
    linarith [pos y]
  refine ⟨p,hp,?_,balanced,fun x px => ⟨full x px,by simpa only [outWeight,full x px] using same x px⟩⟩
  intro x
  have symmN u : x∈neutral A u ↔ u∈neutral A x := by simp only [RowReplacement.neutral_iff]; grind
  have cut : univ.filter (fun u => u∈neutral A x) = neutral A x := by ext; simp
  have colEq : incomingMass (outN A) p x = incomingMass (neutral A) p x := by
    rw [balanced,incomingMass,incomingMass,sum_filter,sum_filter]
    apply sum_congr rfl
    intro u _
    by_cases pu : 0<p u
    · simp [full u pu]
    · have zero := le_antisymm (le_of_not_gt pu) (hp.1 u); simp [zero]
  simpa only [incomingMass,mem_outN,symmN,cut,inWeight,mass,inN] using colEq

/-- In an irreducible orientation the new marks supply a parent to every
old vertex. This preserves the absence of sources when their support is
retained in the opposite direction. -/
theorem turn_cover [Nonempty V] (di : ∀x y,A x y → ¬A y x)
    (tri : ∀x y z,A x y → A y z → ¬A z x) (w : V → ℝ) (pos : ∀x,0<w x)
    (paid : ∀x,mass w (neutral A x) ≤ outWeight A w x)
    (head : ∀x,∃y,A x y)
    (irreducible : ∀K : Finset V,K.Nonempty → (∀v∈K,∀x,A v x → x∈K) → K = univ) :
    ∃p∈simplex,(∀x,inWeight A p x = mass p (neutral A x)) ∧
      (∀x,∃u,0<p u ∧ A u x) ∧
      ∀x,0<p x → second A x = neutral A x ∧ outWeight A w x = mass w (neutral A x) := by
  obtain ⟨p,hp,balanced,cols,full⟩ := turn di tri w pos paid
  obtain ⟨v,_,pv⟩ := (sum_pos_iff_of_nonneg (s:=(univ:Finset V)) (fun x _ => hp.1 x)).mp
    (show 0<∑x,p x by rw [hp.2]; norm_num)
  obtain ⟨a,va⟩ := head v
  obtain ⟨K,kn,first,_,closed⟩ := supported_heads_closed di tri p hp.1 cols (fun u hu => (full u hu).1)
    ⟨v,pv,a,(mem_outN ..).mpr va⟩
  have allK := irreducible K kn closed
  exact ⟨p,hp,balanced,fun x => (first x).mp (allK ▸ mem_univ x),full⟩

end CH.TrianglePayment.Alternating

/-- info: 'CH.TrianglePayment.Alternating.turn_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.TrianglePayment.Alternating.turn_cover
