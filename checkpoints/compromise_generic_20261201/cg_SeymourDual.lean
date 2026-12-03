import checkpoints.compromise_generic_20261201.cg_WeightedSeymour

namespace CH.CompromiseGeneric.WeightedSeymour
open Finset CH.CompromiseSeven CH.CompromiseWeighted CH.CompromiseGame
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

def incomingMass (F : V → Finset V) (p : V → ℝ) (x : V) := ∑ v∈univ.filter (fun v => x∈F v), p v

/-- Transpose any weighted witness theorem to a single probability measure.
Its incoming mass comparison holds simultaneously at every vertex. -/
theorem transpose_witness (F G : V → Finset V)
    (law : ∀ w∈simplex, ∃ v, (∑ x∈F v, w x)≤∑ x∈G v, w x) :
    ∃ p∈simplex, ∀ x, incomingMass F p x ≤ incomingMass G p x := by
  classical
  let M := fun v x => (if x∈G v then (1:ℝ) else 0)-(if x∈F v then 1 else 0)
  have row_eq (w : V → ℝ) (v : V) : row M w v=(∑ x∈G v,w x)-∑ x∈F v,w x := by
    simp [row,M,sub_mul,sum_sub_distrib,ite_mul]
  have col_eq (p : V → ℝ) (x : V) : col M p x=incomingMass G p x-incomingMass F p x := by
    simp [col,M,mul_sub,sum_sub_distrib,mul_ite,incomingMass,sum_filter]
  obtain ⟨p,hp,cols⟩ := (fair_iff_no_bad M).mpr (by
    rintro ⟨w,hw,fail⟩
    obtain ⟨v,cheap⟩ := law w hw
    have neg := fail v
    rw [row_eq] at neg
    linarith)
  exact ⟨p,hp,fun x => sub_nonneg.mp (col_eq p x ▸ cols x)⟩

theorem second_distribution (A : V → V → Prop) [DecidableRel A] (di : ∀ u v, A u v → ¬A v u) :
    ∃ p∈simplex, ∀ x, incomingMass (outN A) p x ≤ incomingMass (second A) p x := by
  apply transpose_witness
  intro w hw
  have live : ∃ x,0<w x := by
    by_contra! zero
    have total := sum_eq_zero (s:=(univ:Finset V)) (fun v _ => (zero v).antisymm (hw.1 v))
    linarith [hw.2]
  obtain ⟨v,_,h⟩ := real_good A di w hw.1 live
  exact ⟨v,h⟩

omit [Nonempty V] in
theorem sum_incoming (F : V → Finset V) (p : V → ℝ) :
    (∑ x, incomingMass F p x)=∑ v, (F v).card*p v := by
  classical
  simp only [incomingMass,sum_filter]
  rw [sum_comm (s:=(univ:Finset V)) (t:=(univ:Finset V)) (f:=fun x v => if x∈F v then p v else 0)]
  apply sum_congr rfl
  intro v _
  rw [←sum_filter]
  simp [nsmul_eq_mul]

/-- If every first neighbourhood is at least as large as its strict second
neighbourhood, the dual measure is supported on equality rows and every
column is balanced. -/
theorem equality_distribution (A : V → V → Prop) [DecidableRel A] (di : ∀ u v, A u v → ¬A v u)
    (small : ∀ v, (second A v).card≤(outN A v).card) :
    ∃ p∈simplex, (∀ x, incomingMass (outN A) p x=incomingMass (second A) p x) ∧
      ∀ v, 0<p v → (second A v).card=(outN A v).card := by
  obtain ⟨p,hp,cols⟩ := second_distribution A di
  have rows (v : V) : ((second A v).card:ℝ)*p v≤(outN A v).card*p v :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast small v) (hp.1 v)
  have colSum := sum_le_sum (s:=(univ:Finset V)) (fun x _ => cols x)
  have rowSum := sum_le_sum (s:=(univ:Finset V)) (fun v _ => rows v)
  rw [←sum_incoming,←sum_incoming] at rowSum
  refine ⟨p,hp,?_,?_⟩
  · intro x
    by_contra diff
    have h := sum_lt_sum (fun v (_ : v∈(univ:Finset V)) => cols v)
      ⟨x,mem_univ _,lt_of_le_of_ne (cols x) diff⟩
    linarith
  · intro v pos
    by_contra ne
    have lt : ((second A v).card:ℝ)<(outN A v).card := by exact_mod_cast lt_of_le_of_ne (small v) ne
    have h := sum_lt_sum (fun x (_ : x∈(univ:Finset V)) => rows x)
      ⟨v,mem_univ _,mul_lt_mul_of_pos_right lt pos⟩
    rw [sum_incoming,sum_incoming] at colSum
    linarith

end CH.CompromiseGeneric.WeightedSeymour

/-- info: 'CH.CompromiseGeneric.WeightedSeymour.equality_distribution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.WeightedSeymour.equality_distribution
