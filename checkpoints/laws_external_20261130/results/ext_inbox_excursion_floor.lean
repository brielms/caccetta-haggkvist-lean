import checkpoints.laws_external_20261130.results.ext_inbox_excursion_trace

namespace LeanCH.BR.ExtInboxExcursionFloor
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ExtRowInduction
open ExtInboxWindowPeak ExtInboxPairCredit ExtInboxExcursionTrace

/-- Charge the entire earlier excursion to the pair budget. The potential
can depend on the two most recent excesses at each prior layer. -/
theorem width_floor {D : CH.Digraph} {V : Finset ℕ} {u q r k e x N d loss T C cap : ℕ}
    {F : ℕ → ℕ → ℕ → ℕ} (table : PriceTable q r T cap F)
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ z ∈ V, r ≤ (outN D V z).card)
    (r3 : 3 ≤ r) (rq : r ≤ q) (k1 : 1 ≤ k) (root : (bfs D V u 1).card = r)
    (half : 2 * k ≤ q) (time : k + 3 ≤ q) (ind : ∀ m, 1 ≤ m → m < r → CHdegAt q m)
    (width : (bfs D V u (k + 1)).card = N) (np : 0 < N) (size : N ≤ 2 * q)
    (safe : 1 ≤ loss ∨ N ≤ q) (d2 : 2 ≤ d) (dr : d ≤ r) (win : 2 * d - 5 ≤ q) (dk : d ≤ k + 2)
    (low : ∀ v ∈ V, ∀ i, i < k + 2 → r * i ≤ (puncture D V v i).card)
    (previous : (puncture D V u k).card = r * k + x)
    (terminal : (puncture D V u (k + 1)).card = r * (k + 1) + e)
    (ends : max x e ≤ cap) (tri : 2 * r ≤ C * (C + 1)) (fit : C + T ≤ r)
    (slack : r + T + 1 ≤ q) (prices : Prices q r T) (clock : k + C + 2*T ≤ q)
    (bounded : budget r k e x N < demand q r k loss N d x + (r : ℤ) * (cap + 1))
    (credit : budget r k e x N < demand q r k loss N d x + (r : ℤ) * (F k x e)) :
    r ≤ (bfs D V u (k+2)).card+loss := by
  classical
  by_contra! short
  let X := fun i => (puncture D V u i).card-r*i
  let area := ∑ i ∈ range k, X i
  have rep (i : ℕ) (hi : i < k+2) : (puncture D V u i).card = r*i+X i := by
    have b := low u hu i hi
    dsimp [X]
    omega
  have castArea : (area:ℤ) = ∑ i ∈ range k, (((puncture D V u i).card:ℤ)-(r:ℤ)*i) := by
    dsimp only [area]
    rw [Nat.cast_sum]
    apply sum_congr rfl
    intro i hi
    dsimp only [X]
    rw [Nat.cast_sub (low u hu i (by have := mem_range.mp hi; omega)),Nat.cast_mul]
  have bill := area_cost free hu deg half (by omega) width np size safe d2 dr (dr.trans rq)
    win dk short low previous terminal
  rw [← castArea] at bill
  have acap : area ≤ cap := by
    by_contra! big
    have le : (cap:ℤ)+1 ≤ (area:ℤ) := by exact_mod_cast big
    have paid := mul_le_mul_of_nonneg_left le (show 0 ≤ (r:ℤ) by positivity)
    linarith only [bill,paid,bounded]
  have xend : X k = x := by dsimp [X]; rw [previous]; omega
  have eend : X (k+1) = e := by dsimp [X]; rw [terminal]; omega
  have small (i : ℕ) (hi : i ≤ k+1) : X i ≤ cap := by
    by_cases old : i < k
    · exact (single_le_sum (f := X) (fun _ _ => Nat.zero_le _) (mem_range.mpr old)).trans acap
    rcases (show i=k ∨ i=k+1 by omega) with rfl | rfl <;> omega
  have zero : X 0 = 0 := by simp [X,puncture]
  have one : X 1 = 0 := by
    have v := @ExtFloorDepth.next_card D V u 0
    change (puncture D V u 1).card = (puncture D V u 0).card+(bfs D V u 1).card at v
    rw [show (puncture D V u 0).card=0 by simp [puncture],zero_add,root] at v
    simp [X,v]
  have local_ok (m : ℕ) (m1 : 1 ≤ m) (mk : m < k) :
      May q r m (X m) (X (m+1)) (X (m+2)) :=
    may_step free hu deg r3 rq m1 (by omega) (by omega) ind
      (fun v hv i hi => low v hv i (by omega)) (rep _ (by omega)) (rep _ (by omega)) (rep _ (by omega))
  have peak (j : ℕ) (jk : j < k+2) : (puncture D V u j).card ≤ r*j+T := by
    by_contra! bad
    have excess : T < X j := by have := rep j jk; omega
    have pos : 1 ≤ j := by
      by_contra! smallj
      have eq : j=0 := by omega
      rw [eq,zero] at excess
      omega
    have price := table_sound table one k k1 small local_ok ⟨j,pos,by omega,excess⟩
    rw [xend,eend] at price
    have NatPrice : F k x e ≤ area := price
    have paid := mul_le_mul_of_nonneg_left (show (F k x e:ℤ) ≤ (area:ℤ) by exact_mod_cast NatPrice)
      (show 0 ≤ (r:ℤ) by positivity)
    linarith only [bill,credit,paid]
  have floor := no_dip (K := k+2) free hu deg r3 root time peak tri fit slack prices
    (by simpa using clock) (k+2) (by omega) le_rfl
  omega

#print axioms width_floor
end LeanCH.BR.ExtInboxExcursionFloor
