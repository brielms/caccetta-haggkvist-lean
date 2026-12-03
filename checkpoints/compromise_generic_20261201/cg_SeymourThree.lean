import checkpoints.compromise_generic_20261201.cg_SeymourDual
import checkpoints.compromise_generic_20261201.cg_SeymourPartner
import checkpoints.compromise_generic_20261201.cg_RowReplacement

namespace CH.CompromiseGeneric.WeightedSeymour
open Finset CH.CompromiseSeven CH.CompromiseWeighted CH.CompromiseGame MaxRoot
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

omit [Nonempty V] in
theorem transfer_support (F G : V → Finset V) (p : V → ℝ) (nn : ∀ u, 0≤p u)
    (balanced : ∀ x, incomingMass F p x≤ incomingMass G p x) {a x : V} (pos : 0<p a) (hit : x∈F a) :
    ∃ v, 0<p v ∧ x∈G v := by
  classical
  have lower : p a≤ incomingMass F p x :=
    single_le_sum (f:=p) (fun u _ => nn u) (mem_filter.mpr ⟨mem_univ a,hit⟩)
  have positive := (pos.trans_le lower).trans_le (balanced x)
  obtain ⟨v,hv,hp⟩ := (sum_pos_iff_of_nonneg (fun u (_ : u∈univ.filter (fun z => x∈G z)) => nn u)).mp positive
  exact ⟨v,hp,(mem_filter.mp hv).2⟩

omit [Nonempty V] in
/-- Two points can carry a balanced measure on disjoint irreflexive rows only
if neither point belongs to either row of the other. -/
theorem balanced_three (F G : V → Finset V) (p : V → ℝ) (hp : p∈simplex)
    (balance : ∀ x, incomingMass F p x=incomingMass G p x)
    (live : ∀ u, 0<p u → (F u).Nonempty) (sep : ∀ u, Disjoint (F u) (G u))
    (selfF : ∀ u, u∉F u) (selfG : ∀ u, u∉G u)
    (cover : ∀ a b, 0<p a → 0<p b → a≠b → a∈F b ∨ a∈G b ∨ b∈F a ∨ b∈G a) :
    3≤(univ.filter fun u => 0<p u).card := by
  classical
  let S := univ.filter (fun u => 0<p u)
  have witness : ∃ a,0<p a := by
    by_contra! zero
    have e := sum_eq_zero (s:=univ) (fun v _ => (zero v).antisymm (hp.1 v))
    linarith [hp.2]
  obtain ⟨a,pa⟩ := witness
  obtain ⟨x,xa⟩ := live a pa
  have fg {u x : V} (hu : 0<p u) (hx : x∈F u) := transfer_support F G p hp.1 (fun z => (balance z).le) hu hx
  have gf {u x : V} (hu : 0<p u) (hx : x∈G u) := transfer_support G F p hp.1 (fun z => (balance z).ge) hu hx
  obtain ⟨b,pb,xb⟩ := fg pa xa
  have ab : a≠b := by rintro rfl; exact disjoint_left.mp (sep a) xa xb
  by_contra small
  have sub : ({a,b}:Finset V)⊆S := by simp [S,insert_subset_iff,pa,pb]
  have eq : ({a,b}:Finset V)=S := eq_of_subset_of_card_le sub (by simp [ab]; change ¬3≤S.card at small; omega)
  have only (v : V) (pv : 0<p v) : v=a ∨ v=b := by
    have mem : v∈S := mem_filter.mpr ⟨mem_univ _,pv⟩
    rwa [←eq,mem_insert,mem_singleton] at mem
  have absent {c d : V} (pd : 0<p d) (two : ∀ v, 0<p v → v=c ∨ v=d) :
      c∉F d ∧ c∉G d := by
    constructor
    · intro hit
      obtain ⟨v,pv,other⟩ := fg pd hit
      rcases two v pv with rfl|rfl
      · exact selfG _ other
      · exact disjoint_left.mp (sep _) hit other
    · intro hit
      obtain ⟨v,pv,other⟩ := gf pd hit
      rcases two v pv with rfl|rfl
      · exact selfF _ other
      · exact disjoint_left.mp (sep _) other hit
  have c1 := absent pb only
  have c2 := absent pa (fun v pv => (only v pv).symm)
  exact (cover a b pa pb ab).elim c1.1 (fun e => e.elim c1.2 (fun f => f.elim c2.1 c2.2))

variable {A : V → V → Prop} [DecidableRel A]

omit [Nonempty V] in
theorem second_subset_neutral (tri : ∀ a b c, A a b → A b c → ¬A c a) (u : V) : second A u⊆neutral A u := by
  intro x hx
  obtain ⟨xu,miss,b,ub,bx⟩ := (mem_second ..).mp hx
  exact (RowReplacement.neutral_iff ..).mpr ⟨xu,tri _ _ _ ub bx,miss⟩

/-- Whenever every neutral class is at most as large as its outgoing row, at
least three vertices have the entire neutral class as their strict second row. -/
theorem three_full_rows (di : ∀ u v, A u v → ¬A v u) (tri : ∀ a b c, A a b → A b c → ¬A c a)
    (live : ∀ u, (outN A u).Nonempty) (small : ∀ u, (neutral A u).card≤(outN A u).card) :
    3≤(univ.filter fun u => second A u=neutral A u ∧ (outN A u).card=(neutral A u).card).card := by
  have sub := second_subset_neutral tri
  obtain ⟨p,hp,bal,good⟩ := equality_distribution A di (fun u => (card_le_card (sub u)).trans (small u))
  have full (u : V) (pos : 0<p u) : second A u=neutral A u :=
    eq_of_subset_of_card_le (sub u) ((good u pos).symm ▸ small u)
  have many := balanced_three (outN A) (second A) p hp bal (fun u _ => live u)
    (fun u => disjoint_left.mpr (fun x ho hs => ((mem_second ..).mp hs).2.1 ((mem_outN ..).mp ho)))
    (fun u h => di _ _ ((mem_outN ..).mp h) ((mem_outN ..).mp h)) (fun _ h => ((mem_second ..).mp h).1 rfl)
    (by
      intro a b _ pb ab
      by_cases ba : A b a
      · exact Or.inl ((mem_outN ..).mpr ba)
      by_cases arc : A a b
      · exact Or.inr (Or.inr (Or.inl ((mem_outN ..).mpr arc)))
      exact Or.inr (Or.inl (full b pb ▸ (RowReplacement.neutral_iff ..).mpr ⟨ab,arc,ba⟩)))
  apply many.trans (card_le_card ?_)
  intro u hu
  have pos := (mem_filter.mp hu).2
  exact mem_filter.mpr ⟨mem_univ _,full u pos,(good u pos).symm.trans (congrArg card (full u pos))⟩

theorem three_low_indegrees {d : ℕ} (g : RowReplacement.Regular A d) (pos : 0<d) (order : Fintype.card V≤3*d)
    (floor : ∀ x, d≤(inN A x).card+1) :
    Fintype.card V=3*d ∧ 3≤(univ.filter fun u => (inN A u).card+1=d).card := by
  have parts (u : V) : 1+d+(neutral A u).card+(inN A u).card=Fintype.card V := by
    obtain ⟨e,f⟩ := partition_sizes (fun x h => g.digon x x h h) g.digon u
    rw [g.degree] at e; omega
  have small (u : V) : (neutral A u).card≤(outN A u).card := by have := parts u; have := floor u; rw [g.degree]; omega
  have many := three_full_rows g.digon g.triangle (fun u => card_pos.mp ((g.degree u).symm ▸ pos)) small
  have into (u : V) (hu : (outN A u).card=(neutral A u).card) : Fintype.card V=3*d ∧ (inN A u).card+1=d := by
    rw [g.degree] at hu; have := floor u; have := parts u; omega
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0<(univ.filter (fun u => second A u=neutral A u ∧ (outN A u).card=(neutral A u).card)).card)
  exact ⟨(into a (mem_filter.mp ha).2.2).1,many.trans (card_le_card (fun u hu =>
    mem_filter.mpr ⟨mem_univ _,(into u (mem_filter.mp hu).2.2).2⟩))⟩

end CH.CompromiseGeneric.WeightedSeymour

/-- info: 'CH.CompromiseGeneric.WeightedSeymour.three_low_indegrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.WeightedSeymour.three_low_indegrees