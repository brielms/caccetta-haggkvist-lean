import checkpoints.laws_external_20261130.results.ext_tight_dip_and_window

/-! Same-cutoff strip induction, using the first failed cumulative floor.
The ball and high-excess cases follow ExtTightDipAndWindow.ch_inductive_step. -/
set_option linter.style.longLine false
namespace LeanCH.BR.ExtRowInduction
open Finset BRq2 BRq3 ShapeClimbRoot ExtTightDipAndWindow

def CHdegAt (q d : ℕ) : Prop :=
  ∀ (D : CH.Digraph) (W : Finset ℕ), W.Nonempty →
    (∀ v ∈ W, d ≤ (outN D W v).card) → QFree D W q → q*d < W.card

theorem shortCycle_of_CHdegAt {N d q : ℕ} (hch : CHdegAt q d) (hN : N ≤ q * d) :
    ShortCycle N d q := fun D W ne hW deg free => by
  have := hch D W ne deg free
  omega

def CVLaw' (q r : ℕ) : Prop :=
  ∀ (D : CH.Digraph) (V : Finset ℕ) (u k : ℕ), QFree D V q →
    (∀ v ∈ V, (outN D V v).card = r) → u ∈ V →
    1 ≤ k → k + 1 ≤ q - q / 2 →
    (∀ t, 1 ≤ t → t ≤ k → r * t ≤ ∑ i ∈ Icc 1 t, (bfs D V u i).card) →
    (∑ i ∈ Icc 1 k, (bfs D V u i).card) - r * k ≤ q - r →
    r * (k + 1) ≤ ∑ i ∈ Icc 1 (k + 1), (bfs D V u i).card


def WindowLaw' (q r : ℕ) : Prop :=
  ∀ (D : CH.Digraph) (V : Finset ℕ) (u k : ℕ), QFree D V q →
    (∀ v ∈ V, (outN D V v).card = r) → u ∈ V →
    1 ≤ k → k + 1 ≤ q - q / 2 →
    (∀ t, 1 ≤ t → t ≤ k → r * t ≤ ∑ i ∈ Icc 1 t, (bfs D V u i).card) →
    q - r < (∑ i ∈ Icc 1 k, (bfs D V u i).card) - r * k →
    (∑ i ∈ Icc 1 k, (bfs D V u i).card) - r * k < r →
    q * (((∑ i ∈ Icc 1 k, (bfs D V u i).card) - r * k) + 1) < ∑ i ∈ Icc 1 k, (bfs D V u i).card →
    r * (k + 1) ≤ ∑ i ∈ Icc 1 (k + 1), (bfs D V u i).card


theorem ch_inductive_step' {q r : ℕ} (q2 : 2 ≤ q) (r1 : 1 ≤ r) (rq : r ≤ q)
    (ihCH : ∀ d, 1 ≤ d → d < r → CHdegAt q d)
    (hCV : CVLaw' q r) (hWin : WindowLaw' q r)
    {D : CH.Digraph} {V : Finset ℕ} (free : QFree D V q) (ne : V.Nonempty)
    (deg : ∀ v ∈ V, r ≤ (outN D V v).card) :
    q * r < V.card := by
  refine order_of_avgMidSumReg (q := q) (r := r) ?_ free ne deg
  intro E W freeE regE
  -- Show pointwise cumulative floor `r * j ≤ ∑_{i=1}^j |bfs i|` for all `1 ≤ j ≤ q - q / 2`
  have hfloor : ∀ u ∈ W, ∀ j, 1 ≤ j → j ≤ q - q / 2 → r * j ≤ ∑ i ∈ Icc 1 j, (bfs E W u i).card := by
    intro u hu j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      cases j with
      | zero => intro h1 _; omega
      | succ j =>
        intro _ hjle
        rcases Nat.eq_zero_or_pos j with rfl | jpos
        · have h11 : Icc 1 1 = {1} := by decide
          rw [h11, sum_singleton, bfs_pos one_ne_zero, layer_one_card freeE (by omega) hu (regE u hu)]
          omega
        · have floors : ∀ t, 1 ≤ t → t ≤ j → r*t ≤ ∑ i ∈ Icc 1 t, (bfs E W u i).card :=
            fun t ht htj => ih t (by omega) ht (by omega)
          have hprev := floors j jpos le_rfl
          set S := ∑ i ∈ Icc 1 j, (bfs E W u i).card with hSdef
          set Ek := S - r * j with hEkdef
          have hSeq : S = r * j + Ek := by omega
          by_cases hcv : Ek ≤ q - r
          · exact hCV E W u j freeE regE hu jpos hjle floors hcv
          by_cases hbig : r ≤ Ek
          · have hstep : ∑ i ∈ Icc 1 (j + 1), (bfs E W u i).card = S + (bfs E W u (j + 1)).card := by
              rw [Finset.sum_Icc_succ_top (by omega)]
            have : r * (j + 1) = r * j + r := by ring
            omega
          by_cases htop : Ek = r - 1
          · have hStepSum : ∑ i ∈ Icc 1 (j + 1), (bfs E W u i).card = S + (bfs E W u (j + 1)).card := by
              rw [Finset.sum_Icc_succ_top (by omega)]
            rcases (bfs E W u (j + 1)).eq_empty_or_nonempty with hj1e | hj1ne
            · exfalso
              set U := (Icc 1 j).biUnion (bfs E W u) with hUdef
              have hUV : U ⊆ W := fun v hv => by
                obtain ⟨i, _, hi⟩ := mem_biUnion.mp hv; exact bfs_sub hu i hi
              have hUcard : U.card = S := by
                rw [hUdef, card_biUnion (fun a _ b _ hab => bfs_disj a b hab)]
              have hUne : U.Nonempty := card_pos.mp (by
                rw [hUcard]
                have : 1 ≤ r * j := Nat.mul_pos (by omega) jpos
                omega)
              have hdegU : ∀ v ∈ U, r - 1 ≤ (outN E U v).card := by
                intro v hv
                obtain ⟨i, hi, vi⟩ := mem_biUnion.mp hv
                obtain ⟨i1, ij⟩ := mem_Icc.mp hi
                refine (show r - 1 ≤ r by omega).trans ((regE v (bfs_sub hu i vi)).ge.trans (card_le_card ?_))
                intro x xo
                obtain ⟨m, mle, xm⟩ := bfs_step freeE hu i i1 (by omega) v vi x xo
                rcases Nat.eq_zero_or_pos m with rfl | mpos
                · have e := BRq3.walk_zero (bfs_depth 0 x xm)
                  have wk := bfs_depth i v vi
                  rw [e] at wk
                  exact (freeE x (i + 1) (by omega) (by omega)
                    (wk.snoc (mem_outN.mp xo).1 (mem_outN.mp xo).2)).elim
                · by_cases hmj1 : m = j + 1
                  · subst hmj1; rw [hj1e] at xm; exact (notMem_empty x xm).elim
                  · exact mem_outN.mpr ⟨mem_biUnion.mpr ⟨m, mem_Icc.mpr ⟨mpos, by omega⟩, xm⟩,
                      (mem_outN.mp xo).2⟩
              -- Since `q - r < Ek = r - 1`, `2 * r ≥ q + 2`, so `S = r * (j + 1) - 1 ≤ q * (r - 1)`.
              have hSqr : S ≤ q * (r - 1) := by
                have hr2 : q + 2 ≤ 2 * r := by omega
                have hq3 : 3 ≤ q := by omega
                have hjmul : r * (j + 1) ≤ r * (q - q / 2) := Nat.mul_le_mul_left r hjle
                have hrq2 : q ≤ r * (q / 2) := by
                  by_cases hq4 : q = 3
                  · subst hq4; omega
                  · have h4 : 4 ≤ q := by omega
                    have hmul : (q + 2) * (q - 1) ≤ (2 * r) * (2 * (q / 2)) :=
                      Nat.mul_le_mul hr2 (by omega)
                    have h4q : 4 * q ≤ (q + 2) * (q - 1) := by
                      have : 4 * (q - 1) ≤ (q - 1) * (q - 1) + 3 * (q - 1) := by
                        have hq3' : 3 ≤ q - 1 := by omega
                        have := Nat.mul_le_mul_right (q - 1) hq3'
                        omega
                      have hmul2 : (q + 2) * (q - 1) = (q - 1) * (q - 1) + 3 * (q - 1) := by
                        have : q + 2 = (q - 1) + 3 := by omega
                        rw [this, Nat.add_mul]
                      have hsq : 3 * (q - 1) ≤ (q - 1) * (q - 1) :=
                        Nat.mul_le_mul_right (q - 1) (by omega)
                      omega
                    have h4rhs : (2 * r) * (2 * (q / 2)) = 4 * (r * (q / 2)) := by ring
                    omega
                have h1 : r * (q - q / 2) + r * (q / 2) = r * q := by
                  rw [← Nat.mul_add]; congr 1; omega
                have h2 : q * (r - 1) + q = r * q := by
                  rw [Nat.mul_sub, Nat.mul_one, Nat.mul_comm q r]
                  have := Nat.mul_le_mul_left q r1
                  omega
                have h3 : r * (j + 1) = r * j + r := by ring
                omega
              exact shortCycle_of_CHdegAt (N := S) (ihCH (r - 1) (by omega) (by omega))
                hSqr E U hUne (by rw [hUcard]) hdegU (freeE.mono_set hUV)
            · have hpos : 1 ≤ (bfs E W u (j + 1)).card := card_pos.mpr hj1ne
              have : r * (j + 1) = r * j + r := by ring
              omega
          by_cases hwin : q * (Ek + 1) < S
          · exact hWin E W u j freeE regE hu jpos hjle floors (by omega) (by omega) hwin
          · -- High-excess regime `S ≤ q * (Ek + 1)` with `1 ≤ Ek + 1 < r`: fire `hx_abstract` + `ihCH`!
            have hStepSum : ∑ i ∈ Icc 1 (j + 1), (bfs E W u i).card = S + (bfs E W u (j + 1)).card := by
              rw [Finset.sum_Icc_succ_top (by omega)]
            rcases (bfs E W u j).eq_empty_or_nonempty with hje | hjne
            · -- If `bfs j = ∅`, then `L 1 ∪ … ∪ L (j - 1)` is closed of size `S ≤ q * (Ek + 1)` with deg `≥ r`!
              exfalso
              set U := (Icc 1 (j - 1)).biUnion (bfs E W u) with hUdef
              have hUV : U ⊆ W := fun v hv => by
                obtain ⟨i, _, hi⟩ := mem_biUnion.mp hv; exact bfs_sub hu i hi
              have hUcard : U.card = S := by
                rw [hUdef, card_biUnion (fun a _ b _ hab => bfs_disj a b hab)]
                have hmem : j ∈ Icc 1 j := mem_Icc.mpr ⟨jpos, le_rfl⟩
                have h1 := Finset.add_sum_erase (Icc 1 j) (fun i => (bfs E W u i).card) hmem
                have her : (Icc 1 j).erase j = Icc 1 (j - 1) := by
                  ext x; simp only [mem_erase, mem_Icc]; omega
                rw [her, hje, card_empty, zero_add] at h1
                exact h1
              have hUne : U.Nonempty := card_pos.mp (by
                rw [hUcard]
                have : 1 ≤ r * j := Nat.mul_pos (by omega) jpos
                omega)
              have hdegU : ∀ v ∈ U, Ek + 1 ≤ (outN E U v).card := by
                intro v hv
                obtain ⟨i, hi, vi⟩ := mem_biUnion.mp hv
                obtain ⟨i1, ij1⟩ := mem_Icc.mp hi
                refine (show Ek + 1 ≤ r by omega).trans ((regE v (bfs_sub hu i vi)).ge.trans (card_le_card ?_))
                intro x xo
                obtain ⟨m, mle, xm⟩ := bfs_step freeE hu i i1 (by omega) v vi x xo
                rcases Nat.eq_zero_or_pos m with rfl | mpos
                · have e := BRq3.walk_zero (bfs_depth 0 x xm)
                  have wk := bfs_depth i v vi
                  rw [e] at wk
                  exact (freeE x (i + 1) (by omega) (by omega)
                    (wk.snoc (mem_outN.mp xo).1 (mem_outN.mp xo).2)).elim
                · by_cases hmj : m = j
                  · subst hmj; rw [hje] at xm; exact (notMem_empty x xm).elim
                  · exact mem_outN.mpr ⟨mem_biUnion.mpr ⟨m, mem_Icc.mpr ⟨mpos, by omega⟩, xm⟩,
                      (mem_outN.mp xo).2⟩
              exact shortCycle_of_CHdegAt (N := S) (ihCH (Ek + 1) (by omega) (by omega))
                (by omega) E U hUne (by rw [hUcard]) hdegU (freeE.mono_set hUV)
            · -- `(bfs j).Nonempty`: invoke `hx_abstract` with `shortCycle_of_CHdeg`!
              obtain ⟨_, _, _, hpay⟩ := hx_abstract (L := bfs E W u) (q := q) (r := r) (k := j)
                (t := Ek) (u := u) freeE (bfs_sub hu) jpos (by omega) (by omega)
                (fun i _ x hx => bfs_depth i x hx)
                (fun i _ _ v hv => (regE v (bfs_sub hu i hv)).ge)
                (fun i i1 ij => bfs_step freeE hu i i1 (by omega))
                hjne (shortCycle_of_CHdegAt (N := S) (ihCH (Ek + 1) (by omega) (by omega)) (by omega))
              have : r * (j + 1) = r * j + r := by ring
              omega
  have hpt : ∀ u ∈ W, r * q ≤
      ∑ i ∈ Icc 1 (q / 2), (bfs E W u i).card + ∑ i ∈ Icc 1 (q - q / 2), (bfs E W u i).card := by
    intro u hu
    have h1 := hfloor u hu (q / 2) (by omega) (by omega)
    have h2 := hfloor u hu (q - q / 2) (by omega) le_rfl
    have hqeq : r * q = r * (q / 2) + r * (q - q / 2) := by
      rw [← Nat.mul_add]; congr 1; omega
    omega
  calc
    W.card * (r * q) = ∑ _u ∈ W, (r * q) := (Finset.sum_const_nat (fun _ _ => rfl)).symm
    _ ≤ ∑ u ∈ W, (∑ i ∈ Icc 1 (q / 2), (bfs E W u i).card +
          ∑ i ∈ Icc 1 (q - q / 2), (bfs E W u i).card) := Finset.sum_le_sum hpt


theorem base_one {q : ℕ} : CHdegAt q 1 := by
  intro D W ne deg free
  have := chvatal_szemeredi q D W 1 ne (by decide) deg free
  omega

theorem base_two {q : ℕ} (hq : 1 ≤ q) : CHdegAt q 2 := by
  intro D W ne deg free
  have := corB hq free deg ne
  omega

theorem ch_on_row {q : ℕ} (hq : 2 ≤ q)
    (cv : ∀ r, 3 ≤ r → r ≤ q → CVLaw' q r)
    (win : ∀ r, 3 ≤ r → r ≤ q → WindowLaw' q r) :
    ∀ r, 1 ≤ r → r ≤ q → CHdegAt q r := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr hrq
    by_cases h1 : r = 1
    · subst r; exact base_one
    by_cases h2 : r = 2
    · subst r; exact base_two (by omega)
    intro D W ne deg free
    exact ch_inductive_step' hq hr hrq (fun d hd hdr => ih d hdr hd (by omega))
      (cv r (by omega) hrq) (win r (by omega) hrq) free ne deg

#print axioms ch_inductive_step'
#print axioms base_one
#print axioms base_two
#print axioms ch_on_row
end LeanCH.BR.ExtRowInduction
