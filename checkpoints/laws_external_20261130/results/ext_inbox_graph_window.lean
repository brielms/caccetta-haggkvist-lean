import checkpoints.laws_external_20261130.results.ext_inbox_pair_credit
import checkpoints.laws_external_20261130.results.ext_inbox_window_peak

namespace LeanCH.BR.ExtInboxGraphWindow
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ExtInboxWindowPeak ExtInboxPairCredit

/-- A scalar certificate at free terminal excess e rules out every history
at those endpoints. The earlier peak bound is derived inside the proof. -/
theorem width_floor {D : CH.Digraph} {V : Finset ℕ} {u q r k e x N d loss T C : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ z ∈ V, r ≤ (outN D V z).card)
    (r3 : 3 ≤ r) (root : (bfs D V u 1).card = r)
    (half : 2 * k ≤ q) (time : k + 3 ≤ q)
    (width : (bfs D V u (k + 1)).card = N) (np : 0 < N) (size : N ≤ 2 * q)
    (safe : 1 ≤ loss ∨ N ≤ q) (d2 : 2 ≤ d) (dr : d ≤ r) (dq : d ≤ q)
    (win : 2 * d - 5 ≤ q) (dk : d ≤ k + 2)
    (low : ∀ v ∈ V, ∀ i, i < k + 2 → r * i ≤ (puncture D V v i).card)
    (previous : (puncture D V u k).card = r * k+x)
    (terminal : (puncture D V u (k + 1)).card = r * (k + 1) + e)
    (ends : max x e ≤ T) (tri : 2 * r ≤ C * (C + 1)) (fit : C + T ≤ r)
    (slack : r + T + 1 ≤ q) (prices : Prices q r T) (clock : k + C + 2*T ≤ q)
    (credit : budget r k e x N < demand q r k loss N d x + (r : ℤ) * (T + 1)) :
    r ≤ (bfs D V u (k+2)).card+loss := by
  by_contra! short
  have charged := peak_cost free hu deg half (by omega) width np size safe d2 dr dq win dk
    short low previous terminal
  have peak (j : ℕ) (jk : j<k+2) : (puncture D V u j).card ≤ r*j+T := by
    by_cases old : j<k
    · have bill := charged j old
      by_contra! large
      have diff : (T:ℤ)+1 ≤ ((puncture D V u j).card:ℤ)-(r:ℤ)*j := by
        exact_mod_cast (show (T:ℤ)+1 ≤ (((puncture D V u j).card:ℤ)-(r*j:ℕ)) from by omega)
      have amt := mul_le_mul_of_nonneg_left diff (show 0 ≤ (r:ℤ) by positivity)
      linarith only [credit,bill,amt]
    rcases (show j=k ∨ j=k+1 by omega) with rfl | rfl
    · omega
    · omega
  have allwide := no_dip (K := k+2) free hu deg r3 root time peak tri fit slack prices
    (by simpa using clock) (k+2) (by omega) le_rfl
  omega

/-- info: 'LeanCH.BR.ExtInboxGraphWindow.width_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms width_floor
end LeanCH.BR.ExtInboxGraphWindow
