import checkpoints.laws_external_20261130.results.ext_internal_dip

namespace LeanCH.BR.ExtPositiveReturn
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow

/-- A return of size x≥2 is impossible over an earlier prefix of order ≤2r.
The widths of the individual earlier shells can be arbitrary. -/
theorem no_large_paid_return {D : CH.Digraph} {V : Finset ℕ} {u q r k x : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r10 : 10 ≤ r) (rq : r ≤ q) (room : 12 ≤ r ∨ r < q) (kq : k + 2 ≤ q)
    (early : (puncture D V u k).card ≤ 2 * r) (x2 : 2 ≤ x) (xr : x < r)
    (wide : (bfs D V u (k + 1)).card = r + 1+x) :
    r < (bfs D V u (k+2)).card+x := by
  have cut : ∀ d e : ℕ, 1 ≤ e → e < d → d ≤ r → 2*d-5 ≤ q →
      2*r+(d+1+x)+(d+1+x)*(d-(e+1))+(r+1+x-q) ≤ q*d →
      r ≤ (bfs D V u (k+2)).card+e := by
    intro d e e1 ed dr win bill
    apply ExtInternalDip.internal_width_floor (k := k) (d := d) (h := d+1+x)
      free hu deg kq (by omega) (by omega) (by omega) (by omega) e1 ed (by omega) win
    rw [wide]
    omega
  by_cases xeq : x=2
  · have f := cut 4 1 (by decide) (by decide) (by omega) (by omega) (by rcases room with h | h <;> omega)
    omega
  by_cases xthree : x=3
  · have f := cut 4 2 (by decide) (by decide) (by omega) (by omega) (by omega)
    omega
  by_cases xfour : x=4
  · have f := cut 4 3 (by decide) (by decide) (by omega) (by omega) (by omega)
    omega
  · have f := cut 5 4 (by decide) (by decide) (by omega) (by omega) (by omega)
    omega

/-- At slack at least two, the positive-x excursion cannot realize its
narrow layer at all. Includes both the one-unit and larger returns. -/
theorem no_positive_return_above {D : CH.Digraph} {V : Finset ℕ} {u q r k x : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r10 : 10 ≤ r) (slack : r + 2 ≤ q) (kq : k + 2 ≤ q)
    (early : (puncture D V u k).card ≤ 2 * r) (x1 : 1 ≤ x) (xr : x < r)
    (wide : (bfs D V u (k + 1)).card = r + 1+x) :
    r < (bfs D V u (k+2)).card+x := by
  by_cases eq : x=1
  · subst x
    obtain ⟨_,_,_,lb⟩ := ExtRetainedSegment.retained_segment (k := k) (d := 4) (h := 6) (t := 1)
      free hu deg kq (by omega) (by decide) (by decide) (by omega) (by omega) (by decide)
      (by omega) (ExtCapstoneDegree.capstone_degree (by decide) (by omega) (by omega))
    exact lb
  exact no_large_paid_return free hu deg r10 (by omega) (Or.inr (by omega)) kq early (by omega) xr wide

#print axioms no_large_paid_return
#print axioms no_positive_return_above
end LeanCH.BR.ExtPositiveReturn
