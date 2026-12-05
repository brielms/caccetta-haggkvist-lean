import checkpoints.shen_extension.ReturnParentCounting

namespace LeanCH.BR.ReturnPruning
open Finset BRq2 BRq3 BR45 BRsGen FragmentScoreEquality

/-- Parents left after removing every target of a tight neutral return. -/
def remainingParents (D : CH.Digraph) (U P : Finset ℕ) (t x : ℕ) :=
  P \ ((middles D U x).filter (fun j => (outN D U j).card=t)).biUnion (outN D P)

def nearMiddles (D : CH.Digraph) (U : Finset ℕ) (t x : ℕ) :=
  (middles D U x).filter (fun j => t < (outN D U j).card ∧ (outN D U j).card ≤ t+2)

private theorem triple_pairs {p d s : ℕ} (dp : d ≤ p) (noSingle : s = 0 → d = 0) :
    capacity p d s 3 ≤ if 0<s ∧ s ≤ 2 then (p-2)*d.choose 2 else 0 := by
  by_cases high : 3 ≤ s
  · have empty : (range (3+1)).filter (fun i => s < i)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨r,l⟩ := mem_filter.mp hi
      have := mem_range.mp r
      omega
    simp [capacity,empty]
  have lim : s ≤ 2 := by omega
  have step :=  Nat.choose_succ_right_eq d 2
  change d.choose 3*3=d.choose 2*(d-2) at step
  have add : d ≤ 1 ∨ p-2=p-d+(d-2) := by omega
  rcases add with small | parts
  · interval_cases d <;> interval_cases s <;> norm_num [capacity,sum_filter,sum_range_succ,Nat.choose] at *
  interval_cases s
  · have dd := noSingle rfl
    subst d
    norm_num [capacity,sum_filter,sum_range_succ,Nat.choose]
  · simp [capacity,sum_filter,sum_range_succ]
    rw [parts,add_mul]
    nlinarith
  · simp [capacity,sum_filter,sum_range_succ]
    rw [parts,add_mul]
    nlinarith

/-- Every triple on the remaining parent labels needs a pair in the row
of an intermediate with exactly one or two spare outgoing arcs. -/
theorem pair_budget {D U t x P} (none : ¬ CountExit D U t x)
    (c : OneShortCarrier D U 3 t x) (pp : P ⊆ inN D U x) :
    let R := remainingParents D U P t x
    R.card.choose 3 ≤ (R.card-2)*∑ j ∈ nearMiddles D U t x, (outN D R j).card.choose 2 := by
  let R := remainingParents D U P t x
  have rp : R ⊆ P := sdiff_subset
  have count : R.card.choose 3 ≤ ∑ j ∈ middles D U x,
      capacity R.card (outN D R j).card ((outN D U j).card-t) 3 :=
    Nat.le_of_not_gt (fun few => none ⟨R,rp.trans pp,3,by decide,few⟩)
  change R.card.choose 3 ≤ _
  apply count.trans
  calc
    _ ≤ ∑ j ∈ middles D U x, (if t<(outN D U j).card ∧ (outN D U j).card ≤ t+2
          then (R.card-2)*(outN D R j).card.choose 2 else 0) := by
      apply sum_le_sum
      intro j jm
      have ju := (mem_sdiff.mp (mem_filter.mp jm).1).1
      have ne : j ≠ x := fun eq => (mem_sdiff.mp (mem_filter.mp jm).1).2 (eq ▸ mem_insert_self _ _)
      have deg := c.other j ju ne
      have noSingle (s : (outN D U j).card-t=0) : (outN D R j).card=0 := by
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro p ph
        obtain ⟨pr,jp⟩ := mem_outN.mp ph
        exact (mem_sdiff.mp pr).2 (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨jm,by omega⟩,
          mem_outN.mpr ⟨rp pr,jp⟩⟩)
      have bank := triple_pairs (card_le_card (outN_subset : outN D R j ⊆ R)) noSingle
      simpa only [show (0<(outN D U j).card-t ∧ (outN D U j).card-t ≤ 2) ↔
        (t<(outN D U j).card ∧ (outN D U j).card ≤ t+2) by omega] using bank
    _ = _ := by rw [←sum_filter]; simp [nearMiddles,mul_sum,R]

/-- If p parents have no tight neutral return, the near-quota rows must
supply quadratic total pair capacity on those same parent labels. -/
theorem width_demand {D U t x P d} (none : ¬ CountExit D U t x)
    (c : OneShortCarrier D U 3 t x) (pp : P ⊆ inN D U x)
    (wide : ∀ j ∈ nearMiddles D U t x, (outN D (remainingParents D U P t x) j).card ≤ d)
    (large : 3 ≤ (remainingParents D U P t x).card) :
    let p := (remainingParents D U P t x).card
    p*(p-1) ≤ 3*(nearMiddles D U t x).card*(d*(d-1)) := by
  let R := remainingParents D U P t x
  let p := R.card
  let M := (nearMiddles D U t x).card
  change p*(p-1) ≤ 3*M*(d*(d-1))
  change 3 ≤ p at large
  have count := pair_budget none c pp
  change p.choose 3 ≤ (p-2)*∑ j ∈ nearMiddles D U t x, (outN D R j).card.choose 2 at count
  have cap : (∑ j ∈ nearMiddles D U t x, (outN D R j).card.choose 2) ≤ M*d.choose 2 := by
    calc
      _ ≤ ∑ _j ∈ nearMiddles D U t x, d.choose 2 := sum_le_sum fun j jm => Nat.choose_le_choose 2 (wide j jm)
      _ = _ := by simp [M]
  have pressure := count.trans (Nat.mul_le_mul_left (p-2) cap)
  have p3 := Nat.choose_succ_right_eq p 2
  have p2 := Nat.choose_succ_right_eq p 1
  have d2 := Nat.choose_succ_right_eq d 1
  simp only [Nat.choose_one_right] at p2 d2
  have eq : p*(p-1)*(p-2)=6*p.choose 3 := by nlinarith [congrArg (fun n => n*(p-2)) p2]
  apply Nat.le_of_mul_le_mul_right (c := p-2) _ (by omega)
  rw [eq]
  calc
    6*p.choose 3 ≤ 6*((p-2)*(M*d.choose 2)) := Nat.mul_le_mul_left _ pressure
    _ = _ := by rw [←d2]; ring

#print axioms pair_budget
#print axioms width_demand
end LeanCH.BR.ReturnPruning
