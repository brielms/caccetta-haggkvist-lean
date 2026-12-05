import checkpoints.laws_external_20261130.results.ext_diagonal_flat_core
import checkpoints.laws_external_20261130.results.ext_marked_puncture
import checkpoints.laws_external_20261130.results.ext_row_induction

namespace LeanCH.BR.ExtInboxFlatSuffix
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtMarkedPuncture ExtRowInduction

/-- Every row in the suffix has all its heads inside the suffix or its successor.
Only the layers through J have a prescribed width. -/
theorem suffix_heads {D : CH.Digraph} {V : Finset ℕ} {u q r J K : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ x ∈ V, r ≤ (outN D V x).card)
    (start : 1 ≤ J) (span : J ≤ K) (time : K + 1 ≤ q) (clock : r + (K - J) + 1 ≤ q)
    (flat : ∀ i, 1 ≤ i → i ≤ J → (bfs D V u i).card = r) :
    ∀ z ∈ (Icc J K).biUnion (bfs D V u), outN D V z ⊆
      (Icc J K).biUnion (bfs D V u) ∪ bfs D V u (K+1) := by
  classical
  let L := bfs D V u
  have sub : ∀ i, L i ⊆ V := bfs_sub hu
  have keep := ExtLawSF2Diag.noBack_lt L free sub (by omega : r < q) (by omega : J < q)
    (fun i _ => bfs_depth i) (fun i hi hj => flat i hi hj.le)
    (fun i _ _ v vm => deg v (sub i vm)) (fun i hi hj => bfs_step free hu i hi (by omega))
  have chain (n : ℕ) : ∀ z ∈ L (J+n), ∃ p ∈ L J, Walk D V p z n := by
    induction n with
    | zero =>
      intro z zm
      exact ⟨z,by simpa using zm,.refl _⟩
    | succ n ih =>
      intro z zm
      obtain ⟨a,am,az⟩ := ExtFlatTopTail.bfs_parent hu (by omega : 1 ≤ J+n) zm
      obtain ⟨p,pm,w⟩ := ih a am
      exact ⟨p,pm,w.snoc (sub _ zm) az⟩
  intro z zm x xm
  obtain ⟨i,im,zi⟩ := mem_biUnion.mp zm
  obtain ⟨ji,ik⟩ := mem_Icc.mp im
  obtain ⟨j,hj,xj⟩ := bfs_step free hu i (by omega) (by omega) z zi x xm
  by_cases jr : J ≤ j
  · by_cases jk : j ≤ K
    · exact mem_union_left _ (mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨jr,jk⟩,xj⟩)
    · exact mem_union_right _ ((by omega : j=K+1) ▸ xj)
  exfalso
  have arc := (mem_outN.mp xm).2
  have xv := (mem_outN.mp xm).1
  by_cases jz : j=0
  · subst j
    have root := BRq3.walk_zero (bfs_depth 0 x xj)
    have w := bfs_depth i z zi
    rw [root] at w
    exact free x _ (by omega) (by omega) (w.snoc xv arc)
  obtain ⟨p,pm,path⟩ := chain (i-J) z (by simpa only [show J+(i-J)=i by omega] using zi)
  obtain ⟨m,hm,road⟩ := ExtLawSF2Diag.reach_max L free sub (by omega : r < q)
    (by omega : j < J) (fun l jl lj => flat l (by omega) lj)
    (fun l _ _ v vm => deg v (sub l vm)) (fun l jl lj => keep l (by omega) lj) xj pm
  exact free x _ (by omega) (by omega) ((road.append path).snoc xv arc)

/-- Certified smaller-degree CH on the retained suffix. Intermediate widths are free. -/
theorem suffix_order {D : CH.Digraph} {V : Finset ℕ} {u q r J K d e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ x ∈ V, r ≤ (outN D V x).card)
    (rpos : 0 < r) (start : 1 ≤ J) (span : J ≤ K) (time : K + 1 ≤ q)
    (clock : r + (K - J) + 1 ≤ q) (flat : ∀ i, 1 ≤ i → i ≤ J → (bfs D V u i).card = r)
    (terminal : (puncture D V u K).card = r * K + e)
    (loss : (bfs D V u (K + 1)).card + d ≤ r) (cert : CHdegAt q d) :
    q*d < r*(K-J+1)+e := by
  classical
  let L := bfs D V u
  let U := (Icc J K).biUnion L
  let P := puncture D V u (J-1)
  have uv : U ⊆ V := by
    intro x xm
    obtain ⟨i,_,xi⟩ := mem_biUnion.mp xm
    exact bfs_sub hu i xi
  have ne : U.Nonempty := by
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (L J).card by rw [flat J start le_rfl]; exact rpos)
    exact ⟨z,mem_biUnion.mpr ⟨J,mem_Icc.mpr ⟨le_rfl,span⟩,hz⟩⟩
  have bound := cert D U ne (fun z zm => by
    have cover : outN D V z ⊆ outN D U z ∪ L (K+1) := by
      intro x xm
      rcases mem_union.mp (suffix_heads free hu deg start span time clock flat z zm xm) with xin | xt
      · exact mem_union_left _ (mem_outN.mpr ⟨xin,(mem_outN.mp xm).2⟩)
      · exact mem_union_right _ xt
    have pay := (deg z (uv zm)).trans ((card_le_card cover).trans (card_union_le _ _))
    change (L (K+1)).card+d ≤ r at loss
    omega) (free.mono_set uv)
  have sep : Disjoint P U := by
    apply disjoint_left.mpr
    intro z zp zu
    obtain ⟨i,hi,zi⟩ := mem_biUnion.mp zp
    obtain ⟨j,hj,zj⟩ := mem_biUnion.mp zu
    exact disjoint_left.mp (bfs_disj i j (by have := (mem_Icc.mp hi).2; have := (mem_Icc.mp hj).1; omega)) zi zj
  have splitset : puncture D V u K = P ∪ U := by
    ext z
    simp only [P,U,puncture,mem_union,mem_biUnion,mem_Icc,L]
    constructor
    · rintro ⟨i,⟨lo,hi⟩,hz⟩
      by_cases inU : J ≤ i
      · exact Or.inr ⟨i,⟨inU,hi⟩,hz⟩
      · exact Or.inl ⟨i,⟨lo,by omega⟩,hz⟩
    · rintro (⟨i,⟨lo,hi⟩,hz⟩ | ⟨i,⟨lo,hi⟩,hz⟩)
      · exact ⟨i,⟨lo,by omega⟩,hz⟩
      · exact ⟨i,⟨by omega,hi⟩,hz⟩
  have pc : P.card = r*(J-1) := by
    rw [show P = puncture D V u (J-1) by rfl,puncture_card]
    calc
      _ = ∑ _i ∈ Icc 1 (J-1), r := sum_congr rfl fun i hi =>
        flat i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
      _ = _ := by simp [Nat.card_Icc,Nat.mul_comm]
  have mult : r*K = r*(J-1)+r*(K-J+1) := by
    rw [← Nat.mul_add,show J-1+(K-J+1)=K by omega]
  rw [splitset,card_union_of_disjoint sep,pc] at terminal
  rw [mult,Nat.add_assoc] at terminal
  have uc : U.card = r*(K-J+1)+e := Nat.add_left_cancel terminal
  rw [← uc]
  exact bound

/-- A cheap failing endpoint requires strictly positive cumulative excess
somewhere through J. X may take arbitrary nonnegative values thereafter. -/
theorem early_excess {D : CH.Digraph} {V : Finset ℕ} {u q r J K d e a : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ x ∈ V, r ≤ (outN D V x).card)
    (rpos : 0 < r) (start : 1 ≤ J) (span : J ≤ K) (time : K + 1 ≤ q)
    (clock : r + (K - J) + 1 ≤ q) (X : ℕ → ℕ) (zero : X 0 = 0)
    (width : ∀ i, i < J → X i + (bfs D V u (i + 1)).card = X (i + 1) + r)
    (terminal : (puncture D V u K).card = r * K + e)
    (fail : (bfs D V u (K + 1)).card + e + a < r) (aux : d ≤ e + a + 1)
    (cert : CHdegAt q d) (cheap : r * (K - J + 1) + e ≤ q * d) :
    ∃ j, 1 ≤ j ∧ j ≤ J ∧ 0 < X j := by
  by_contra! no
  have old (i : ℕ) (ij : i ≤ J) : X i = 0 := by
    by_cases z : i=0
    · simpa only [z] using zero
    · have := no i (by omega) ij; omega
  apply Nat.not_lt_of_ge cheap
  apply suffix_order free hu deg rpos start span time clock _ terminal (by omega) cert
  intro i ii ij
  have w := width (i-1) (by omega)
  rw [show i-1+1=i by omega,old i ij,old (i-1) (by omega)] at w
  simpa using w

/-- At a single arbitrary top of width at most q, the clean vertex pays r. -/
theorem one_top {D : CH.Digraph} {V : Finset ℕ} {u q r k : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r3 : 3 ≤ r) (slack : r + 2 ≤ q) (k1 : 1 ≤ k) (time : k + 2 ≤ q)
    (flat : ∀ i, 1 ≤ i → i ≤ k → (bfs D V u i).card = r)
    (top : (bfs D V u (k + 1)).card ≤ q) : r ≤ (bfs D V u (k+2)).card := by
  exact ClaudeLawS2.clean_payment (bfs D V u) free (bfs_sub hu) r3 slack
    (by omega : 2 ≤ k+1) (by omega) (fun i _ => bfs_depth i)
    (fun i ip ik => flat i ip (by omega)) top (bfs_disj _ _ (by omega))
    (fun i _ _ z zi => deg z (bfs_sub hu i zi)) (fun i ip ik => bfs_step free hu i ip (by omega))
    (fun z zm => by simpa only [Nat.add_sub_cancel] using ExtFlatTopTail.bfs_parent hu k1 zm)

#print axioms suffix_heads
#print axioms suffix_order
#print axioms early_excess
#print axioms one_top
end LeanCH.BR.ExtInboxFlatSuffix
