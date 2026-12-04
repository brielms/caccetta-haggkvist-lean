import checkpoints.fisher_ssnc.FractionalStar

namespace LeanCH.Fisher
open Finset LeanCH.BR.FiniteDual
noncomputable section

private def edgeBit (i j : Fin 7) : Bool := (![20,76,56,81,34,11,53] i : ℕ).testBit j
private def secondBit (i j : Fin 7) : Bool := (![42,49,67,38,77,84,10] i : ℕ).testBit j
def sevenHole (i j : Fin 7) : Prop := edgeBit i j = true

theorem seven_only_missing_pair :
    (∀ i j, sevenHole i j → ¬ sevenHole j i) ∧
    ∀ i j, Missing sevenHole i j ↔ (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) := by
  unfold Missing sevenHole
  decide

private theorem paths : ∀ i j, Second sevenHole i j ↔ secondBit i j = true := by
  unfold Second sevenHole
  decide

private def indicator (x : Bool) : ℤ := if x then 1 else 0
private def sevenCost (i j : Fin 7) : ℤ :=
  indicator (secondBit i j) + indicator (edgeBit j i) - 2*indicator (edgeBit i j)
private def integerSkew (i j : Fin 7) : ℤ := indicator (edgeBit i j) - indicator (edgeBit j i)
private def multiplier0 : Fin 7 → ℤ := ![10,75,0,48,54,62,76]
private def multiplier6 : Fin 7 → ℤ := ![6,337,70,148,308,0,103]

private theorem cast_indicator (x : Bool) : (indicator x : ℝ) = bit (x=true) := by
  cases x <;> norm_num [indicator,bit]

private theorem real_cost (i j : Fin 7) : (sevenCost i j : ℝ) = payoffEntry sevenHole 1 i j := by
  simp only [sevenCost,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_ofNat,cast_indicator,
    payoffEntry,paths,sevenHole]
  ring

private theorem real_skew (i j : Fin 7) : (integerSkew i j : ℝ) = skew sevenHole i j := by
  simp [integerSkew,skew,sevenHole,cast_indicator]

private theorem certificates : ∀ i : Fin 7,
    (∑ j, sevenCost i j * multiplier0 j) = 269*indicator (decide (i=0))-6 ∧
    (∑ j, sevenCost i j * multiplier6 j) = 222*indicator (decide (i=6))-20 ∧
    sevenCost i 6 = 2*integerSkew 6 i - indicator (decide (i=0)) := by decide

private theorem real_certificates (i : Fin 7) :
    row (payoffEntry sevenHole 1) (fun j => multiplier0 j) i = 269*bit (i=0)-6 ∧
    row (payoffEntry sevenHole 1) (fun j => multiplier6 j) i = 222*bit (i=6)-20 ∧
    payoffEntry sevenHole 1 i 6 = 2*skew sevenHole 6 i - bit (i=0) := by
  obtain ⟨a,b,c⟩ := certificates i
  have castZ := fun {x y : ℤ} (h : x=y) => congrArg (fun z : ℤ => (z : ℝ)) h
  have a' := castZ a
  have b' := castZ b
  have c' := castZ c
  simpa only [row,Int.cast_sum,Int.cast_mul,Int.cast_sub,Int.cast_ofNat,real_cost,real_skew,
    cast_indicator,decide_eq_true_eq] using And.intro a' (And.intro b' c')

/-- Every normalized Sullivan witness has p(0) ≥ 6/269 and p(6) ≥ 10/111. -/
theorem seven_forced_masses {p : Fin 7 → ℝ} (hp : p ∈ simplex)
    (good : ∀ j, 0 ≤ col (payoffEntry sevenHole 1) p j) :
    6 ≤ 269 * p 0 ∧ 20 ≤ 222 * p 6 := by
  let M := payoffEntry sevenHole 1
  have bounds (c : Fin 7 → ℤ) (hn : ∀ i, 0 ≤ c i) (v : Fin 7) (a b : ℝ)
      (cert : ∀ i, row M (fun j => c j) i = a*bit (i=v)-b) : b ≤ a*p v := by
    have pos : 0 ≤ payoff M (fun j => c j) p := by
      rw [payoff_transpose]
      exact sum_nonneg (fun j _ => mul_nonneg (by exact_mod_cast hn j) (good j))
    have inner (i : Fin 7) : p i * row M (fun j => c j) i = a*(p i * bit (i=v))-p i*b := by
      rw [cert]
      ring
    unfold payoff at pos
    simp only [inner,sum_sub_distrib,← mul_sum,← sum_mul,hp.2,one_mul] at pos
    simpa [bit,mul_ite] using pos
  have nn : (∀ i, 0 ≤ multiplier0 i) ∧ (∀ i, 0 ≤ multiplier6 i) := by decide
  exact ⟨bounds _ nn.1 0 269 6 (fun i => (real_certificates i).1),
         bounds _ nn.2 6 222 20 (fun i => (real_certificates i).2.1)⟩

/-- Any real skew game that agrees with Fisher at row six misses the whole
Sullivan feasible polytope, even if all other rows are freely perturbed. -/
theorem seven_no_skew_fixing_six (K : Fin 7 → Fin 7 → ℝ) (sk : ∀ i j, K i j = -K j i)
    (fixed : ∀ j, K 6 j = skew sevenHole 6 j) :
    ¬ ∃ p ∈ simplex, (∀ i, 0 ≤ row K p i) ∧ ∀ j, 0 ≤ col (payoffEntry sevenHole 1) p j := by
  rintro ⟨p,hp,lose,good⟩
  obtain ⟨mass0,mass6⟩ := seven_forced_masses hp good
  have h6 := zero_on_losing_support sk hp.1 lose 6 (by linarith only [mass6])
  have slack : col (payoffEntry sevenHole 1) p 6 = 2*row K p 6-p 0 := by
    have eq (i : Fin 7) : p i*payoffEntry sevenHole 1 i 6 = 2*(K 6 i*p i)-p i*bit (i=0) := by
      rw [(real_certificates i).2.2,fixed]
      ring
    simp only [col,row,eq,sum_sub_distrib,← mul_sum]
    simp [bit]
  linarith only [good 6,h6,slack,mass0]

/-- Integer primal and opposing strategies independently certify the optimal
Sullivan slack 5/312 on this graph. Their total masses are 624 and 3120. -/
theorem seven_sullivan_optimal_pair :
    ∃ p w : Fin 7 → ℤ, (∀ i, 0 ≤ p i ∧ 0 ≤ w i) ∧ (∑ i,p i)=624 ∧ (∑ i,w i)=3120 ∧
      (∀ j, (10 : ℝ) ≤ ∑ i, (p i : ℝ) * payoffEntry sevenHole 1 i j) ∧
      (∀ i, (∑ j, payoffEntry sevenHole 1 i j * (w j : ℝ)) ≤ 50) := by
  let p : Fin 7 → ℤ := ![26,170,27,83,147,71,100]
  let w : Fin 7 → ℤ := ![96,989,269,407,895,111,353]
  have h : (∀ i, 0 ≤ p i ∧ 0 ≤ w i) ∧ (∑ i,p i)=624 ∧ (∑ i,w i)=3120 ∧
      (∀ j, 10 ≤ ∑ i, p i * sevenCost i j) ∧ (∀ i, (∑ j, sevenCost i j * w j) ≤ 50) := by
    dsimp only [p,w]
    decide
  obtain ⟨nn,pMass,wMass,lo,hi⟩ := h
  refine ⟨p,w,nn,pMass,wMass,fun j => ?_,fun i => ?_⟩
  · simp_rw [← real_cost]
    exact_mod_cast lo j
  · simp_rw [← real_cost]
    exact_mod_cast hi i

end
end LeanCH.Fisher

/-- info: 'LeanCH.Fisher.seven_only_missing_pair' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.seven_only_missing_pair

/-- info: 'LeanCH.Fisher.seven_forced_masses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.seven_forced_masses

/-- info: 'LeanCH.Fisher.seven_no_skew_fixing_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.seven_no_skew_fixing_six

/-- info: 'LeanCH.Fisher.seven_sullivan_optimal_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.seven_sullivan_optimal_pair
