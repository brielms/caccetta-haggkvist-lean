import checkpoints.compromise_generic_20261201.cg_SeymourThree

namespace CH.TrianglePayment.Modular
open Finset CH.CompromiseSeven CH.CompromiseGeneric CH.CompromiseGeneric.MaxRoot

variable {V : Type*}

/-- A set of weights in one column separates into quotient and remainder
weights whenever neither side has accumulated a full unit of carry. -/
theorem split_column (L R : Finset V) (p : V → ℕ) {m : ℕ} (pos : 0<m)
    (same : (∑ x∈L,p x)=∑ x∈R,p x)
    (lowL : (∑ x∈L,p x%m)<m) (lowR : (∑ x∈R,p x%m)<m) :
    (∑ x∈L,p x%m)=(∑ x∈R,p x%m) ∧ (∑ x∈L,p x/m)=(∑ x∈R,p x/m) := by
  have expand (S : Finset V) : m*(∑ x∈S,p x/m)+(∑ x∈S,p x%m)=∑ x∈S,p x := by
    rw [mul_sum,←sum_add_distrib]
    exact sum_congr rfl (fun x _ => Nat.div_add_mod (p x) m)
  rw [←expand L,←expand R] at same
  have rem := congrArg (·%m) same
  simp only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt lowL,Nat.mod_eq_of_lt lowR] at rem
  exact ⟨rem,Nat.eq_of_mul_eq_mul_left pos (by omega)⟩

/-- A global residue bound splits an entire system of exact subset-sum
balances into two new simultaneous balances on the same original columns. -/
theorem split_all [Fintype V] {I : Type*} (L R : I → Finset V) (p : V → ℕ) {m : ℕ}
    (pos : 0<m) (same : ∀ i,(∑ x∈L i,p x)=∑ x∈R i,p x)
    (small : (∑ x,p x%m)<m) (i : I) :
    (∑ x∈L i,p x%m)=(∑ x∈R i,p x%m) ∧ (∑ x∈L i,p x/m)=(∑ x∈R i,p x/m) := by
  have cap (S : Finset V) : (∑ x∈S,p x%m)<m := lt_of_le_of_lt
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => Nat.zero_le _)) small
  exact split_column _ _ p pos (same i) (cap _) (cap _)

variable [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

/-- Suppose a root points to every other mark with nonzero residue and the
total residue off the root is less than m. Every parent of the root must then
point to all those marks. Their indegrees strictly exceed the root's. -/
theorem indegree_of_residue_domination (di : ∀ u v,A u v → ¬A v u)
    (tri : ∀ u v w,A u v → A v w → ¬A w u) (p : V → ℕ) {m : ℕ} (pos : 0<m)
    (balance : ∀ x,(∑ u∈inN A x,p u)=∑ u∈neutral A x,p u)
    (a : V) (small : (∑ u∈univ.erase a,p u%m)<m)
    (dom : ∀ u,u≠a → 0<p u%m → A a u) {b : V} (different : b≠a) (live : 0<p b%m) :
    (inN A a).card<(inN A b).card := by
  classical
  have ab := dom b different live
  have contained : inN A a⊆inN A b := by
    intro x parent
    have xa := (mem_inN ..).mp parent
    have absent {u : V} (pu : 0<p u%m) : ¬A u x := by
      by_cases ua : u=a
      · subst u; exact di _ _ xa
      exact tri _ _ _ xa (dom u ua pu)
    have incoming : (∑ u∈inN A x,p u%m)=0 := by
      apply sum_eq_zero
      intro u hu
      by_contra! nonzero
      exact absent (Nat.pos_of_ne_zero nonzero) ((mem_inN ..).mp hu)
    have sub : neutral A x⊆univ.erase a := by
      intro u hu
      exact mem_erase.mpr ⟨fun ua => ((RowReplacement.neutral_iff ..).mp hu).2.2 (ua ▸ xa),mem_univ _⟩
    have cap : (∑ u∈neutral A x,p u%m)<m := lt_of_le_of_lt
      (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)) small
    have zero := (split_column _ _ p pos (balance x) (incoming ▸ pos) cap).1
    have notNeutral : b∉neutral A x := by
      intro hit
      have lower := single_le_sum (f:=fun u => p u%m) (fun u _ => Nat.zero_le _) hit
      omega
    apply (mem_inN ..).mpr
    by_contra xb
    have bx : b≠x := fun eq => di _ _ xa (eq ▸ ab)
    exact notNeutral ((RowReplacement.neutral_iff ..).mpr ⟨bx,absent live,xb⟩)
  apply card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨contained,?_⟩)
  intro eq
  have hit : a∈inN A b := (mem_inN ..).mpr ab
  have self := (mem_inN ..).mp (eq ▸ hit : a∈inN A a)
  exact di _ _ self self

end CH.TrianglePayment.Modular

/-- info: 'CH.TrianglePayment.Modular.indegree_of_residue_domination' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.TrianglePayment.Modular.indegree_of_residue_domination
