import checkpoints.compromise_generic_20261201.cg_FlagExtension
import checkpoints.compromise_generic_20261201.cg_StarScore

namespace CH.CompromiseGeneric.StarSampling
open Finset
variable {V : Type*} [DecidableEq V]

/-- Choose the anchor before its sample, or inside it. -/
theorem anchor_sum {M : Type*} [AddCommMonoid M] (B : Finset V) (k : ℕ) (f : V → Finset V → M) :
    (∑ T ∈ B.powersetCard (k+1), ∑ x ∈ T, f x (T.erase x)) =
    ∑ x ∈ B, ∑ S ∈ (B.erase x).powersetCard k, f x S := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun a _ => ⟨a.2,a.1.erase a.2⟩) (fun a _ => ⟨insert a.1 a.2,a.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨hT,hx⟩ := mem_sigma.mp ha
    obtain ⟨sub,count⟩ := mem_powersetCard.mp hT
    apply mem_sigma.mpr
    exact ⟨sub hx,mem_powersetCard.mpr ⟨erase_subset_erase _ sub,by rw [card_erase_of_mem hx,count]; omega⟩⟩
  · intro a ha
    obtain ⟨hx,hS⟩ := mem_sigma.mp ha
    obtain ⟨sub,count⟩ := mem_powersetCard.mp hS
    have missing : a.1∉a.2 := fun h => (mem_erase.mp (sub h)).1 rfl
    apply mem_sigma.mpr
    exact ⟨mem_powersetCard.mpr ⟨insert_subset hx (sub.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem missing,count]⟩,mem_insert_self _ _⟩
  · intro a ha
    simp [insert_erase (mem_sigma.mp ha).2]
  · intro a ha
    have sub := (mem_powersetCard.mp (mem_sigma.mp ha).2).1
    have missing : a.1∉a.2 := fun h => (mem_erase.mp (sub h)).1 rfl
    simp [erase_insert missing]
  · intro _ _; rfl

/-- Number of ordered choices of distinct labels in prescribed extension classes. -/
def histories (col : V → ℕ) (B : Finset V) : List ℕ → ℕ
  | [] => 1
  | i::is => ∑ x ∈ B, if col x=i then histories col (B.erase x) is else 0

theorem histories_counts (col : V → ℕ) (B : Finset V) (pat : List ℕ) :
    histories col B pat = fromCounts (fun i => (B.filter fun x => col x=i).card) pat := by
  induction pat generalizing B with
  | nil => rfl
  | cons i is ih =>
    rw [histories,fromCounts,←sum_filter]
    let g := fun j => (B.filter fun x => col x=j).card - if j=i then 1 else 0
    have same (x : V) (hx : x∈B.filter fun u => col u=i) :
        (fun j => ((B.erase x).filter fun v => col v=j).card) = g := by
      obtain ⟨xb,xi⟩ := mem_filter.mp hx
      funext j
      have sets : ((B.erase x).filter fun v => col v=j) = (B.filter fun v => col v=j).erase x := by
        ext y; simp [and_left_comm,and_comm]
      rw [sets]
      by_cases eq : j=i
      · subst j; simp [g,card_erase_of_mem hx]
      · have miss : x ∉ B.filter fun v => col v=j := fun h => eq ((mem_filter.mp h).2.symm.trans xi)
        simp [g,eq,erase_eq_of_notMem miss]
    calc
      _ = ∑ _x ∈ B.filter (fun x => col x=i), fromCounts g is := by
        refine sum_congr rfl fun x hx => ?_
        rw [ih,same x hx]
      _ = _ := by simp [g]

/-- Exact multiplicity of any ordered colour pattern in uniform subsets of arbitrary size. -/
theorem sample_histories (col : V → ℕ) (B : Finset V) (pat : List ℕ) (k : ℕ)
    (fit : pat.length≤k) :
    (∑ S ∈ B.powersetCard k, histories col S pat) =
      (B.card-pat.length).choose (k-pat.length)*histories col B pat := by
  induction pat generalizing B k with
  | nil => simp [histories]
  | cons i is ih =>
    cases k with
    | zero => simp at fit
    | succ k =>
      simp only [histories]
      rw [anchor_sum B k (fun x S => if col x=i then histories col S is else 0)]
      rw [mul_sum]
      refine sum_congr rfl fun x hx => ?_
      by_cases eq : col x=i
      · simp only [eq,ite_true]
        rw [ih _ _ (by simpa using fit),card_erase_of_mem hx]
        simp only [List.length_cons,Nat.add_sub_add_right]
        have : B.card-1-is.length=B.card-(is.length+1) := by omega
        rw [this]
      · simp [eq]

/-- A signed weight may depend on the anchor and so may its extension classes. -/
theorem anchored_histories (B : Finset V) (col : V → V → ℕ) (weight : V → ℤ)
    (pat : List ℕ) (k : ℕ) (fit : pat.length≤k) :
    (∑ T ∈ B.powersetCard (k+1), ∑ u ∈ T, weight u*(histories (col u) (T.erase u) pat : ℤ)) =
    (((B.card-1-pat.length).choose (k-pat.length) : ℕ) : ℤ) *
      ∑ u ∈ B, weight u*(histories (col u) (B.erase u) pat : ℤ) := by
  rw [anchor_sum B k (fun u S => weight u*(histories (col u) S pat : ℤ)),mul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [← mul_sum]
  have eq := sample_histories (col u) (B.erase u) pat k fit
  rw [card_erase_of_mem hu] at eq
  have cast := congrArg (fun z : ℕ => (z : ℤ)) eq
  simp only [Nat.cast_sum,Nat.cast_mul] at cast
  rw [cast]
  ring

theorem sample_normalization (m k j : ℕ) (fit : j≤k) :
    (m+1)*m.descFactorial j*(m-j).choose (k-j) =
      (k+1)*k.descFactorial j*(m+1).choose (k+1) := by
  simp only [Nat.descFactorial_eq_factorial_mul_choose]
  calc
    _ = (m+1)*j.factorial*(m.choose j*(m-j).choose (k-j)) := by ring
    _ = ((m+1)*m.choose k)*(j.factorial*k.choose j) := by rw [←Nat.choose_mul fit]; ring
    _ = _ := by rw [Nat.add_one_mul_choose_eq]; ring

end CH.CompromiseGeneric.StarSampling

/-- info: 'CH.CompromiseGeneric.StarSampling.sample_histories' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.StarSampling.sample_histories

/-- info: 'CH.CompromiseGeneric.StarSampling.anchored_histories' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.StarSampling.anchored_histories
