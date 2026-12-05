import checkpoints.r10_20261128.claude_LawS19
import checkpoints.r10_20261128.claude_LawS20
import checkpoints.laws_external_20261130.results.ext_p1_source_charge

namespace LeanCH.BR.ExtP1WideWindow
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtUniformFar ClaudeLawS6

private theorem ancestor {D : CH.Digraph} {V : Finset ℕ} {u b i : ℕ}
    (hu : u ∈ V) (b1 : 1 ≤ b) (bi : b ≤ i) :
    ∀ v ∈ bfs D V u i, ∃ p ∈ bfs D V u b, Walk D V p v (i-b) := by
  induction i, bi using Nat.le_induction with
  | base => exact fun v vm => ⟨v,vm,by simpa using (Walk.refl (D := D) (W := V) v)⟩
  | succ i bi ih =>
    intro v vm
    obtain ⟨z,zm,zv⟩ := ExtFlatTopTail.bfs_parent hu (by omega : 1 ≤ i) vm
    obtain ⟨p,pm,path⟩ := ih z zm
    exact ⟨p,pm,by rw [show i+1-b=(i-b)+1 by omega]; exact path.snoc (bfs_sub hu _ vm) zv⟩

/-- The last flat shell controls a whole terminal window. A point returning
to any earlier core can reach a BFS ancestor in that flat shell. An earlier
tail head is charged the length of its escape to an earlier core. -/
theorem wide_window_step_with {D : CH.Digraph} {V : Finset ℕ} {u q r K B P X C : ℕ}
    (hu : u ∈ V) (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (H : GP D V (bfs D V u) q r K u)
    (b1 : 1 ≤ B) (bp : B < P) (pk : P ≤ K - 1)
    (flat : (bfs D V u B).card = r)
    (cores : ∀ m, 1 ≤ m → m ≤ B → r ≤ (Yc D V (bfs D V u) m).card)
    (mass : suffixExcess (bfs D V u) r 0 K ≤ (X : ℤ))
    (escape : ∀ j, 1 ≤ j → j < B → ∀ x ∈ Tl D V (bfs D V u) j,
      ∃ a, 1 ≤ a ∧ a + 2 ≤ B ∧ ∃ y ∈ Yc D V (bfs D V u) a, ∃ n ≤ X, Walk D V x y n)
    (tri : 2 * r ≤ C * (C + 1)) (fit : C + X ≤ r) (clock : P - 1 + C+2*X ≤ q)
    (nearClock : ∀ j, 1 ≤ j → j + 1 = B →
      (Yc D V (bfs D V u) j).card + (P - B) + 1 ≤ q)
    (supply : (∀ i, B ≤ i → i ≤ P → ∀ v ∈ bfs D V u i, ∀ x ∈ outN D V v,
      ∀ j, j < B → x ∉ bfs D V u j) → ∃ s ∈ Yc D V (bfs D V u) (P - 1),
        outN D V s ⊆ bfs D V u P \ Tl D V (bfs D V u) P) :
    r+(Tl D V (bfs D V u) P).card ≤ (bfs D V u P).card := by
  classical
  let L := bfs D V u
  let Y := Yc D V L
  have sub (m : ℕ) : Y m ⊆ L m := sdiff_subset
  have small (m : ℕ) (m1 : 1 ≤ m) (mB : m ≤ B) : (Y m).card ≤ q :=
    (card_le_card (sub m)).trans (by have h := H.width_le m1 (by omega : m ≤ K-1); change (bfs D V u m).card ≤ q; omega)
  have clear : ∀ i, B ≤ i → i ≤ P → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∀ j, j < B → x ∉ L j := by
    intro i bi ip v vm x xo j jb xj
    have j1 : 1 ≤ j := by
      by_contra! low
      exact H.noRoot (by omega : 1 ≤ i) (by omega : i ≤ K) vm xo (by simpa [show j=0 by omega] using xj)
    obtain ⟨p,pm,down⟩ := ancestor hu b1 bi v vm
    have close {a y n : ℕ} (a1 : 1 ≤ a) (deep : a+2 ≤ B) (ys : y ∈ Y a)
        (cost : n ≤ X) (xy : Walk D V x y n) : False := by
      have before : suffixExcess L r 0 B ≤ (X:ℤ) := (H.suffix_le (m := 0) (by omega : B ≤ K)).trans mass
      obtain ⟨c,admit,big⟩ := ExtP1SourceCharge.start_triangle (L := L)
        (fun m m1 mb => H.lo m m1 (by omega)) before tri a1 (by omega) (card_le_card (sub a))
      obtain ⟨t,tr,back⟩ := ExtP1ReachClock.bfs_reach (Y := Y) (C := c) (g := C+X)
        H.free hu degree deep (fun m _ _ => sub m) (fun m am mB => small m (by omega) mB.le)
        (fun _ _ _ _ ym => Yc_closed ym)
        (fun m am mB => by
          have lower := H.suffix_nonneg (m := m) (by omega : B ≤ K)
          have card := cores m (by omega) mB.le
          change r ≤ (Y m).card at card
          omega)
        admit big flat.le pm ys
      exact H.free v _ (by omega) (by omega)
        ((Walk.step (mem_outN.mp xo).1 (mem_outN.mp xo).2 xy).append (back.append down))
    by_cases xs : x ∈ Y j
    · by_cases near : j+1=B
      · obtain ⟨h,rank⟩ := ExtTightDipAndWindow.exists_rank (Y j)
          (H.free.mono_set ((sub j).trans (bfs_sub hu j))) (small j j1 jb.le)
        obtain ⟨s,sm,⟨n,cost,path⟩,sink⟩ := ExtLawSB3.Rch_sink ((sub j).trans (bfs_sub hu j)) rank xs
        have sc := ExtLawSB3.Rch_sub sm
        have all : outN D V s ⊆ L B := by
          intro z zo
          have loc := Yc_closed sc zo
          rw [near] at loc
          exact (mem_union.mp loc).resolve_left (fun sy => sink z sy (mem_outN.mp zo).2)
        have eq := eq_of_subset_of_card_le all (flat.le.trans (degree s (bfs_sub hu j (sub j sc))))
        have pointed := (mem_outN.mp (eq.symm ▸ (show p ∈ L B from pm))).2
        have length := card_le_card (ExtLawSB3.Rch_sub (D := D) (P := Y j) (w := x))
        have nonzero := card_pos.mpr (show (Y j).Nonempty from ⟨x,xs⟩)
        have budget := nearClock j j1 near
        change (Y j).card+(P-B)+1 ≤ q at budget
        exact H.free v _ (by omega) (by omega)
          (.step (mem_outN.mp xo).1 (mem_outN.mp xo).2 ((path.snoc (bfs_sub hu B pm) pointed).append down))
      exact close j1 (by omega) xs (by omega : 0 ≤ X) (.refl _)
    have xt : x ∈ Tl D V L j := by
      by_contra no
      exact xs (mem_sdiff.mpr ⟨xj,no⟩)
    obtain ⟨a,a1,deep,y,ys,n,cost,xy⟩ := escape j j1 jb x xt
    exact close a1 deep ys cost xy
  obtain ⟨s,sm,out⟩ := supply clear
  have paid := (H.quota (P-1) (by omega) (by omega) s (mem_sdiff.mp sm).1).trans (card_le_card out)
  have count := card_sdiff_add_card_eq_card (Tl_sub (D := D) (V := V) (L := L) (ℓ := P))
  change r ≤ (L P \ Tl D V L P).card at paid
  change (L P \ Tl D V L P).card+(Tl D V L P).card=(L P).card at count
  change r+(Tl D V L P).card ≤ (L P).card
  omega

theorem wide_window_step_source_cases {D : CH.Digraph} {V : Finset ℕ} {u q r K B P X C : ℕ}
    (hu : u ∈ V) (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (H : GP D V (bfs D V u) q r K u)
    (b1 : 1 ≤ B) (bp : B < P) (pk : P ≤ K - 1)
    (flat : (bfs D V u B).card = r)
    (cores : ∀ m, 1 ≤ m → m ≤ B → r ≤ (Yc D V (bfs D V u) m).card)
    (mass : suffixExcess (bfs D V u) r 0 K ≤ (X : ℤ))
    (escape : ∀ j, 1 ≤ j → j < B → ∀ x ∈ Tl D V (bfs D V u) j,
      ∃ a, 1 ≤ a ∧ a + 2 ≤ B ∧ ∃ y ∈ Yc D V (bfs D V u) a, ∃ n ≤ X, Walk D V x y n)
    (tri : 2 * r ≤ C * (C + 1)) (fit : C + X ≤ r) (clock : P - 1 + C+2*X ≤ q)
    (nearClock : ∀ j, 1 ≤ j → j + 1 = B →
      (Yc D V (bfs D V u) j).card + (P - B) + 1 ≤ q)
    (bill : ((∑ i ∈ Icc B P, (((bfs D V u i).card : ℤ) - r)) + r + ((P - B : ℕ) : ℤ) ≤ q) ∨
      B + 2 ≤ P ∧ (∑ i ∈ Icc B P, (((bfs D V u i).card : ℤ) - r)) + r + ((P - B - 1:ℕ) : ℤ) ≤ q) :
    r+(Tl D V (bfs D V u) P).card ≤ (bfs D V u P).card  := by
  apply wide_window_step_with hu degree H b1 bp pk flat cores mass escape tri fit clock nearClock
  intro clear
  rcases bill with short | ⟨length,long⟩
  · exact H.Tl_window b1 bp pk clear short
  exact H.Tl_window1 b1 length pk clear long

theorem wide_window_step_cases {D : CH.Digraph} {V : Finset ℕ} {u q r K B P X C : ℕ}
    (hu : u ∈ V) (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (H : GP D V (bfs D V u) q r K u)
    (b1 : 1 ≤ B) (bp : B < P) (pk : P ≤ K - 1)
    (flat : (bfs D V u B).card = r)
    (cores : ∀ m, 1 ≤ m → m ≤ B → r ≤ (Yc D V (bfs D V u) m).card)
    (mass : suffixExcess (bfs D V u) r 0 K ≤ (X : ℤ))
    (escape : ∀ j, 1 ≤ j → j < B → ∀ x ∈ Tl D V (bfs D V u) j,
      ∃ a, 1 ≤ a ∧ a + 2 ≤ B ∧ ∃ y ∈ Yc D V (bfs D V u) a, ∃ n ≤ X, Walk D V x y n)
    (tri : 2 * (r + X) ≤ C * (C + 1)) (fit : C + X ≤ r) (clock : P - 1 + C+2*X ≤ q)
    (nearClock : ∀ j, 1 ≤ j → j + 1 = B →
      (Yc D V (bfs D V u) j).card + (P - B) + 1 ≤ q)
    (bill : ((∑ i ∈ Icc B P, (((bfs D V u i).card : ℤ) - r)) + r + ((P - B : ℕ) : ℤ) ≤ q) ∨
      B + 2 ≤ P ∧ (∑ i ∈ Icc B P, (((bfs D V u i).card : ℤ) - r)) + r + ((P - B - 1:ℕ) : ℤ) ≤ q) :
    r+(Tl D V (bfs D V u) P).card ≤ (bfs D V u P).card :=
  wide_window_step_source_cases hu degree H b1 bp pk flat cores mass escape
    ((Nat.mul_le_mul_left 2 (Nat.le_add_right r X)).trans tri) fit clock nearClock bill

theorem wide_window_step {D : CH.Digraph} {V : Finset ℕ} {u q r K B P X C : ℕ}
    (hu : u ∈ V) (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (H : GP D V (bfs D V u) q r K u)
    (b1 : 1 ≤ B) (bp : B < P) (pk : P ≤ K - 1)
    (flat : (bfs D V u B).card = r)
    (cores : ∀ m, 1 ≤ m → m ≤ B → r ≤ (Yc D V (bfs D V u) m).card)
    (mass : suffixExcess (bfs D V u) r 0 K ≤ (X : ℤ))
    (escape : ∀ j, 1 ≤ j → j < B → ∀ x ∈ Tl D V (bfs D V u) j,
      ∃ a, 1 ≤ a ∧ a + 2 ≤ B ∧ ∃ y ∈ Yc D V (bfs D V u) a, ∃ n ≤ X, Walk D V x y n)
    (tri : 2 * (r + X) ≤ C * (C + 1)) (fit : C + X ≤ r) (clock : P - 1 + C+2*X ≤ q)
    (nearClock : ∀ j, 1 ≤ j → j + 1 = B →
      (Yc D V (bfs D V u) j).card + (P - B) + 1 ≤ q)
    (bill : (∑ i ∈ Icc B P, (((bfs D V u i).card : ℤ) - r)) + r + ((P - B : ℕ) : ℤ) ≤ q) :
    r+(Tl D V (bfs D V u) P).card ≤ (bfs D V u P).card :=
  wide_window_step_cases hu degree H b1 bp pk flat cores mass escape tri fit clock nearClock (Or.inl bill)

#print axioms wide_window_step_with
#print axioms wide_window_step_source_cases
#print axioms wide_window_step_cases
#print axioms wide_window_step
end LeanCH.BR.ExtP1WideWindow
