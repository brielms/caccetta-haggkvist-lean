import checkpoints.laws_external_20261130.results.ext_p1_wide_window

namespace LeanCH.BR.ExtP1WideWindow
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtUniformFar ClaudeLawS6

/-- At a wide top, pick the last flat below it. The strictly wide layers
above that flat pay the length of the window, independently of depth. -/
theorem wide_from_earlier_source {D : CH.Digraph} {V : Finset ℕ} {u q r K P X C : ℕ}
    (hu : u ∈ V) (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (H : GP D V (bfs D V u) q r K u) (root : (bfs D V u 1).card = r)
    (p1 : 1 ≤ P) (pk : P ≤ K - 1) (wide : r < (bfs D V u P).card)
    (past : ∀ m, 1 ≤ m → m < P →
      r + (Tl D V (bfs D V u) m).card ≤ (bfs D V u m).card)
    (mass : suffixExcess (bfs D V u) r 0 K ≤ (X : ℤ))
    (escape : ∀ B, 1 ≤ B → B < P → ∀ j, 1 ≤ j → j < B → ∀ x ∈ Tl D V (bfs D V u) j,
      ∃ a, 1 ≤ a ∧ a + 2 ≤ B ∧ ∃ y ∈ Yc D V (bfs D V u) a, ∃ n ≤ X, Walk D V x y n)
    (tri : 2 * r ≤ C * (C + 1)) (fit : C + X ≤ r) (clock : P - 1 + C+2*X ≤ q)
    (slack : r + X + 1 ≤ q) (long : r + 2 * X ≤ q + 1) : r+(Tl D V (bfs D V u) P).card ≤ (bfs D V u P).card := by
  classical
  let L := bfs D V u
  let e := fun i => (L i).card-r
  let all := Icc 1 (K-1)
  have intsum {s : Finset ℕ} (inc : s ⊆ all) :
      ((∑ i ∈ s, e i : ℕ):ℤ)=∑ i ∈ s, (((L i).card:ℤ)-r) := by
    rw [Nat.cast_sum]
    exact sum_congr rfl (fun i im => Nat.cast_sub (H.lo i (mem_Icc.mp (inc im)).1 (mem_Icc.mp (inc im)).2))
  have cost : (∑ i ∈ all, e i) ≤ X := by
    have eq : ((∑ i ∈ all,e i : ℕ):ℤ) = suffixExcess L r 0 K := intsum (s := all) subset_rfl
    exact_mod_cast eq.le.trans mass
  have price {s : Finset ℕ} (inc : s ⊆ all) : (∑ i ∈ s,e i) ≤ X :=
    (sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => Nat.zero_le _)).trans cost
  have p2 : 2 ≤ P := by
    by_contra! low
    rw [show P=1 by omega,root] at wide
    omega
  let flats := (Icc 1 (P-1)).filter (fun i => (L i).card=r)
  have ne : flats.Nonempty := ⟨1,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,by omega⟩,root⟩⟩
  let B := flats.max' ne
  have props : B ∈ Icc 1 (P-1) ∧ (L B).card=r := mem_filter.mp (max'_mem flats ne)
  obtain ⟨⟨b1,bp'⟩,flat⟩ := (show (1 ≤ B ∧ B ≤ P-1) ∧ (L B).card=r from ⟨mem_Icc.mp props.1,props.2⟩)
  let run := Icc (B+1) P
  have runIn : run ⊆ all := by
    intro i im
    obtain ⟨_,hi⟩ := mem_Icc.mp im
    have := (mem_Icc.mp im).1
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have runPaid : P-B ≤ ∑ i ∈ run,e i := by
    have positive (i : ℕ) (im : i ∈ run) : 1 ≤ e i := by
      obtain ⟨lo,hi⟩ := mem_Icc.mp im
      have base := H.lo i (by omega) (by omega)
      by_cases top : i=P
      · subst i
        change 1 ≤ (bfs D V u P).card-r; omega
      have diff : (L i).card ≠ r := by
        intro eq
        have inF : i ∈ flats := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,eq⟩
        have upper : i ≤ B := le_max' flats i inF
        omega
      change r ≤ (L i).card at base
      change 1 ≤ (L i).card-r; omega
    have count := sum_le_sum positive
    simpa [run] using count
  apply wide_window_step_source_cases (B := B) (X := X) (C := C) hu degree H b1 (by omega) pk flat
    (fun m m1 mB => by
      have size := card_sdiff_add_card_eq_card (Tl_sub (D := D) (V := V) (L := L) (ℓ := m))
      have charge := past m m1 (by omega)
      change r+(Tl D V L m).card ≤ (L m).card at charge
      change r ≤ (L m \ Tl D V L m).card
      omega) mass (escape B b1 (by omega)) tri fit clock
  · intro j j1 near
    have jall : j ∈ all := mem_Icc.mpr ⟨j1,by omega⟩
    have jnot : j ∉ run := fun h => by have := (mem_Icc.mp h).1; omega
    have together := price (insert_subset jall runIn)
    rw [sum_insert jnot] at together
    have s1 : 1 ≤ X := by have := price runIn; omega
    have sz := card_le_card (show Yc D V L j ⊆ L j from sdiff_subset)
    change (Yc D V L j).card+(P-B)+1 ≤ q
    have total : (L j).card-r+(P-B) ≤ X := (Nat.add_le_add_left runPaid (e j)).trans together
    omega
  have seg : Icc B P ⊆ all := Icc_subset_Icc b1 pk
  have sumCap : (∑ i ∈ Icc B P, (((L i).card:ℤ)-r)) ≤ (X:ℤ) := by
    rw [←intsum seg]
    exact_mod_cast price seg
  have h := runPaid.trans (price runIn)
  by_cases short : P=B+1
  · left
    change (∑ i ∈ Icc B P, (((L i).card:ℤ)-r)) + r + ((P-B:ℕ):ℤ) ≤ q
    omega
  right
  refine ⟨by omega,?_⟩
  change (∑ i ∈ Icc B P, (((L i).card:ℤ)-r)) + r + ((P-B-1:ℕ):ℤ) ≤ q
  omega

theorem wide_from_earlier {D : CH.Digraph} {V : Finset ℕ} {u q r K P X C : ℕ}
    (hu : u ∈ V) (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (H : GP D V (bfs D V u) q r K u) (root : (bfs D V u 1).card = r)
    (p1 : 1 ≤ P) (pk : P ≤ K - 1) (wide : r < (bfs D V u P).card)
    (past : ∀ m, 1 ≤ m → m < P →
      r + (Tl D V (bfs D V u) m).card ≤ (bfs D V u m).card)
    (mass : suffixExcess (bfs D V u) r 0 K ≤ (X : ℤ))
    (escape : ∀ B, 1 ≤ B → B < P → ∀ j, 1 ≤ j → j < B → ∀ x ∈ Tl D V (bfs D V u) j,
      ∃ a, 1 ≤ a ∧ a + 2 ≤ B ∧ ∃ y ∈ Yc D V (bfs D V u) a, ∃ n ≤ X, Walk D V x y n)
    (tri : 2 * (r + X) ≤ C * (C + 1)) (fit : C + X ≤ r) (clock : P - 1 + C+2*X ≤ q)
    (slack : r + X + 1 ≤ q) (long : r + 2 * X ≤ q + 1) : r+(Tl D V (bfs D V u) P).card ≤ (bfs D V u P).card :=
  wide_from_earlier_source hu degree H root p1 pk wide past mass escape
    ((Nat.mul_le_mul_left 2 (Nat.le_add_right r X)).trans tri) fit clock slack long

#print axioms wide_from_earlier_source
#print axioms wide_from_earlier
end LeanCH.BR.ExtP1WideWindow
