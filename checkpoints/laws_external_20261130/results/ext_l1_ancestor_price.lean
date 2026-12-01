import checkpoints.laws_external_20261130.results.ext_l1_landing_integral
import checkpoints.laws_external_20261130.results.ext_wide_top_core

namespace LeanCH.BR.ExtL1AncestorPrice
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtRowInduction ClaudeLawS6 ExtWideTopCore

/-- The truncated triangle followed by its constant part, with no division. -/
theorem triangular_plateau (M K T : ℕ) :
    2*(∑ i ∈ range T, (min M (i+1)-K)) =
      (min M T-K)*(min M T-K+1) + 2*(T-min M T)*(min M T-K) := by
  induction T with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ,Nat.mul_add,ih]
    by_cases growing : t<M
    · simp only [min_eq_right growing.le,min_eq_right (Nat.succ_le_of_lt growing),Nat.sub_self,
        Nat.mul_zero,Nat.zero_mul,Nat.add_zero]
      by_cases paid : K≤t
      · rw [show t+1-K=(t-K)+1 by omega]
        ring
      simp [show t-K=0 by omega,show t+1-K=0 by omega]
    · have done : M ≤ t := by omega
      simp only [min_eq_left done,min_eq_left (show M ≤ t+1 by omega)]
      rw [show t+1-M=(t-M)+1 by omega]
      ring

/-- The lower bound on the complete reverse ball inside B can be applied to
any anchor a that leads to a returning row v. Every head in H is charged. -/
theorem anchored_price {D : CH.Digraph} {V A B H : Finset ℕ} {q r d T c a v : ℕ}
    (free : QFree D V q) (av : A ⊆ V) (bv : B ⊆ V) (rows : ∀ x ∈ A, outN D V x ⊆ A ∪ B)
    (deg : ∀ x ∈ A, r ≤ (outN D V x).card) (ch : CHdegAt q d) (order : A.card ≤ q*d)
    (clock : T+c+1 ≤ q) (ha : H ⊆ A) (hne : H.Nonempty) (am : a ∈ B)
    (path : Walk D V a v c) (heads : H ⊆ outN D V v) :
    let M := (ancestors D B a).card
    let K := B.card+d-(r+1)
    let J := min M T
    let h := J-K
    2*H.card + h*(h+1) + 2*(T-J)*h ≤ 2*A.card := by
  classical
  let Z := nearbyAncestors D B a
  let M := (ancestors D B a).card
  let K := B.card+d-(r+1)
  have budget := ExtL1LandingIntegral.rectangle_sum (Z := Z) (b := c+1) (T := T)
    free av rows deg ch order (by omega) ha hne (by
      intro i _ z zm y ym
      obtain ⟨_,l,li,za⟩ := mem_nearbyAncestors.mp zm
      obtain ⟨yv,vy⟩ := mem_outN.mp (heads ym)
      exact ⟨(l+c)+1,by omega,by omega,((za.mono bv).append path).snoc yv vy⟩)
  have paid (i : ℕ) : min M (i+1)-K ≤ r+1-((B \ Z i).card+d) := by
    have adj : Z i ⊆ B := fun x xm => (mem_nearbyAncestors.mp xm).1
    have eq := card_sdiff_add_card_eq_card adj
    have near := nearbyAncestors_growth (D := D) am i
    change min M (i+1) ≤ (Z i).card at near
    dsimp [K]
    omega
  have bound := (Nat.add_le_add_left (sum_le_sum (s := range T) (fun i _ => paid i)) H.card).trans budget
  have two := Nat.mul_le_mul_left 2 bound
  rw [Nat.mul_add,triangular_plateau] at two
  change 2*H.card+(min M T-K)*(min M T-K+1)+2*(T-min M T)*(min M T-K) ≤ 2*A.card
  omega

/-- For an adjacent return, the anchor is the raw row itself. Its entire
within-shell ancestor set is counted even if the landing core is cyclic. -/
theorem adjacent_price {D : CH.Digraph} {V : Finset ℕ} {u q r d j v : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ y ∈ V, r ≤ (outN D V y).card)
    (ch : CHdegAt q d) (order : (Yc D V (bfs D V u) j).card ≤ q*d)
    (q1 : 1 ≤ q) (vm : v ∈ bfs D V u (j+1))
    (back : (outN D V v ∩ Yc D V (bfs D V u) j).Nonempty) :
    let A := Yc D V (bfs D V u) j
    let B := bfs D V u (j+1)
    let K := B.card+d-(r+1)
    let J := min (ancestors D B v).card (q-1)
    let h := J-K
    2*(outN D V v ∩ A).card + h*(h+1) + 2*(q-1-J)*h ≤ 2*A.card := by
  let A := Yc D V (bfs D V u) j
  have av : A ⊆ V := (show A ⊆ bfs D V u j from sdiff_subset).trans (bfs_sub hu j)
  exact anchored_price (T := q-1) free av (bfs_sub hu (j+1)) (fun _ ym => Yc_closed ym)
    (fun z zm => deg z (av zm)) ch order (by omega) inter_subset_right back vm (.refl v) inter_subset_left

#print axioms triangular_plateau
#print axioms anchored_price
#print axioms adjacent_price
end LeanCH.BR.ExtL1AncestorPrice
