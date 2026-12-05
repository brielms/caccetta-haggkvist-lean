import LeanCH.BR.BRWeightedOutUniformContraction

namespace LeanCH.BR.CommonExitMargin
open Finset BRq2 BRq3 BR45 BRsub WeightedSD

/-- Exterior rows alone force a ceiling on the mass of all common exits
of a bank. The rows in the bank may have any scores. -/
theorem common_exit_ceiling {q : ℕ} {D : CH.Digraph} {V M P : Finset ℕ} {w : ℕ → ℚ}
    (small : SmallerSmallRow q V.card) (free : QFree D V q)
    (mv : M ⊆ V) (two : 2 ≤ M.card) (outside : P ⊆ V \ M)
    (common : ∀ x ∈ M, ∀ y ∈ P, D x y = true) (nn : ∀ x ∈ V, 0 ≤ w x)
    (strict : ∀ x ∈ V \ M, mass V w < row q D V w x) :
    mass M w + q * mass P w ≤ mass V w := by
  classical
  let F : CH.Digraph := fun x y => if x ∈ M ∧ y ∉ M then decide (y ∈ P) else D x y
  have sub (a b : ℕ) (edge : F a b=true) : D a b=true := by
    by_cases cut : a ∈ M ∧ b ∉ M
    · exact common a cut.1 b (by simpa [F,cut] using edge)
    · simpa [F,cut] using edge
  have uniform : OutUniform F V M := by intro a am b bm z _ zn; simp [F,am,bm,zn]
  obtain ⟨m,hm⟩ := card_pos.mp (by omega : 0<M.card)
  have quotient := smaller_outContract_smallRow (r := m) small (qfree_sub sub free) mv hm two uniform
  obtain ⟨x,xm,rowle⟩ := quotient _ (contractWeight_nonneg mv hm nn) ⟨m,mem_insert_self _ _⟩
  rw [contractWeight_mass mv hm] at rowle
  by_cases root : x=m
  · subst x
    rw [outContract_root_row F hm] at rowle
    have exactMass : outW F (V \ M) w m=mass P w := by
      unfold outW mass
      calc
        _ = ∑ y ∈ V \ M, if y ∈ P then w y else 0 := by
          apply sum_congr rfl
          intro y ym
          simp [F,hm,(mem_sdiff.mp ym).2]
        _ = ∑ y ∈ (V \ M).filter (fun y => y ∈ P), w y := (sum_filter _ _).symm
        _ = _ := by rw [show (V \ M).filter (fun y => y ∈ P)=P from
                          ext (fun y => by simp only [mem_filter]; exact ⟨And.right,fun h => ⟨outside h,h⟩⟩)]
    rwa [exactMass] at rowle
  · have extx : x ∈ V \ M := mem_sdiff.mpr (representative_outside xm root)
    have same : row q F V w x = row q D V w x := by simp [row,outW,F,(mem_sdiff.mp extx).2]
    have gain := outContract_exterior_row_le (D := F) (q := q) mv hm extx (fun i hi => nn i (mv hi))
    exact ((strict x extx).not_ge ((same ▸ gain).trans rowle)).elim

/-- On a strict proper bank, some row must pay its entire strict margin
from outgoing mass beyond the common exterior heads. -/
theorem some_row_pays {q : ℕ} {D : CH.Digraph} {V M P : Finset ℕ} {w : ℕ → ℚ}
    (small : SmallerSmallRow q V.card) (free : QFree D V q)
    (mv : M ⊆ V) (two : 2 ≤ M.card) (proper : M ≠ V)
    (outside : P ⊆ V \ M) (common : ∀ x ∈ M, ∀ y ∈ P, D x y = true)
    (nn : ∀ x ∈ V, 0 ≤ w x) (strict : ∀ x ∈ V \ M, mass V w < row q D V w x) :
    ∃ x ∈ M, row q D V w x - mass V w ≤ q * (outW D (V \ M) w x - mass P w) := by
  have cap := common_exit_ceiling small free mv two outside common nn strict
  obtain ⟨x,xm,low⟩ := small.induced free M mv proper w (fun i hi => nn i (mv hi))
    (card_pos.mp (by omega : 0<M.card))
  refine ⟨x,xm,?_⟩
  rw [row,outW_split mv w x]
  unfold row at low
  linarith

/-- Each exterior vertex is counted once if an arc of A goes from a
row that sees it to a row that misses it. -/
def lostHeads (D : CH.Digraph) (V M : Finset ℕ) (A : Finset (ℕ × ℕ)) : Finset ℕ :=
  (V \ M).filter (fun y => ∃ e ∈ A, D e.1 y=true ∧ D e.2 y=false)

def link (A : Finset (ℕ × ℕ)) : CH.Digraph := fun x y => decide ((x,y) ∈ A)

/-- Any strongly connected list of comparisons on a proper bank must
account for the smallest strict row margin. Repeated losses of the same
head contribute only once, including when A is a long directed cycle. -/
theorem connected_loss_floor {q : ℕ} {D : CH.Digraph} {V M : Finset ℕ}
    {A : Finset (ℕ × ℕ)} {w : ℕ → ℚ} {c : ℚ}
    (small : SmallerSmallRow q V.card) (free : QFree D V q)
    (mv : M ⊆ V) (two : 2 ≤ M.card) (proper : M ≠ V)
    (targets : ∀ e ∈ A, e.2 ∈ M)
    (connected : ∀ x ∈ M, ∀ y ∈ M, ∃ k, Walk (link A) M x y k)
    (nn : ∀ x ∈ V, 0 ≤ w x) (strict : ∀ x ∈ V \ M, mass V w < row q D V w x)
    (scores : ∀ x ∈ M, c ≤ row q D V w x) :
    c - mass V w ≤ q * mass (lostHeads D V M A) w := by
  classical
  let P := (V \ M).filter (fun y => ∀ i ∈ M, D i y=true)
  let L := lostHeads D V M A
  have ps : P ⊆ V \ M := filter_subset _ _
  have ls : L ⊆ V \ M := filter_subset _ _
  have common : ∀ i ∈ M, ∀ y ∈ P, D i y=true := fun i im _ ym => (mem_filter.mp ym).2 i im
  obtain ⟨x,xm,price⟩ := some_row_pays small free mv two proper ps common nn strict
  have sub : outN D (V \ M) x ⊆ P ∪ L := by
    intro y yo
    obtain ⟨yext,xy⟩ := mem_outN.mp yo
    by_cases pay : y ∈ L
    · exact mem_union_right _ pay
    apply mem_union_left
    apply mem_filter.mpr
    refine ⟨yext,?_⟩
    have carry {a b : ℕ} (ab : link A a b = true) (hit : D a y=true) : D b y=true := by
      by_contra miss
      exact pay (mem_filter.mpr ⟨yext,(show ∃ e ∈ A, D e.1 y=true ∧ D e.2 y=false from
        ⟨(a,b),of_decide_eq_true ab,hit,Bool.eq_false_iff.mpr miss⟩)⟩)
    have follow {a b k} (p : Walk (link A) M a b k) : D a y=true → D b y=true := by
      induction p with
      | refl => exact fun h => h
      | step _ ab _ ih => exact fun h => ih (carry ab h)
    intro z zm
    obtain ⟨_,path⟩ := connected x xm z zm
    exact follow path xy
  have dis : Disjoint P L := by
    apply disjoint_left.mpr
    intro y yp yl
    obtain ⟨e,ea,_,miss⟩ := (mem_filter.mp yl).2
    exact Bool.noConfusion ((common _ (targets e ea) _ yp).symm.trans miss)
  have bound := mass_mono (w := w) sub (fun v vm =>
    nn v ((mem_sdiff.mp ((union_subset ps ls) vm)).1))
  rw [show mass (P ∪ L) w=mass P w + mass L w from sum_union dis] at bound
  rw [outW_eq_mass] at price
  have paid := mul_le_mul_of_nonneg_left (show mass (outN D (V \ M) x) w - mass P w ≤ mass L w by linarith)
    (Nat.cast_nonneg q : (0:ℚ) ≤ q)
  exact (sub_le_sub_right (scores x xm) _).trans (price.trans paid)

/-- The seed hypothesis supplied on every capstone leaf specializes the
comparison bound to its actual excess over the total mass. -/
theorem equalized_connected_loss {q : ℕ} {D : CH.Digraph} {V : Finset ℕ} {w : ℕ → ℚ} {c : ℚ}
    (small : SmallerSmallRow q V.card) (free : QFree D V q)
    (nn : ∀ x ∈ V, 0 ≤ w x) (high : mass V w < c) (equal : ∀ x ∈ V, row q D V w x = c)
    {M : Finset ℕ} {A : Finset (ℕ × ℕ)} (mv : M ⊆ V) (two : 2 ≤ M.card)
    (proper : M ≠ V) (targets : ∀ e ∈ A, e.2 ∈ M)
    (connected : ∀ x ∈ M, ∀ y ∈ M, ∃ k, Walk (link A) M x y k) :
    c - mass V w ≤ q * mass (lostHeads D V M A) w := by
  apply connected_loss_floor small free mv two proper targets connected nn
  · intro x hx
    rwa [equal x (mem_sdiff.mp hx).1]
  · exact fun x hx => (equal x (mv hx)).ge

#print axioms equalized_connected_loss
#print axioms connected_loss_floor

#print axioms common_exit_ceiling
#print axioms some_row_pays
end LeanCH.BR.CommonExitMargin
