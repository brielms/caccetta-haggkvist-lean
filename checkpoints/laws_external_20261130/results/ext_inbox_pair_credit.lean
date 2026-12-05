import checkpoints.laws_external_20261130.results.ext_pair_sharp

namespace LeanCH.BR.ExtInboxPairCredit
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ExtPairSharp

def budget (r k e x N : ℕ) : ℤ :=
  (r:ℤ)*k*((r:ℤ)-1)+2*r*k*e+(x:ℤ)^2-x+2*((N:ℤ)-r)*x

def demand (q r k loss N d x : ℕ) : ℤ :=
  let f := ramp (height q r k loss N d) r k
  (r:ℤ)*(∑ i ∈ range k, f (i+1))+(x:ℤ)*f k

/-- At an actual short shell, the pair bill pays at least r for every unit
of every earlier signed excess, including a peak that was repaid later. The
terminal cumulative excess and the proposed successor loss are independent. -/
theorem area_cost {D : CH.Digraph} {V : Finset ℕ} {u q r k e x N d loss : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ z ∈ V, r ≤ (outN D V z).card)
    (half : 2 * k ≤ q) (time : k + 2 ≤ q)
    (width : (bfs D V u (k + 1)).card = N) (np : 0 < N) (size : N ≤ 2 * q)
    (safe : 1 ≤ loss ∨ N ≤ q) (d2 : 2 ≤ d) (dr : d ≤ r) (dq : d ≤ q)
    (win : 2 * d - 5 ≤ q) (dk : d ≤ k + 2)
    (short : (bfs D V u (k + 2)).card + loss < r)
    (low : ∀ v ∈ V, ∀ i, i < k + 2 → r * i ≤ (puncture D V v i).card)
    (previous : (puncture D V u k).card = r * k+x)
    (terminal : (puncture D V u (k + 1)).card = r * (k + 1) + e) :
    demand q r k loss N d x+
      (r:ℤ)*(∑ i ∈ range k, (((puncture D V u i).card:ℤ)-(r:ℤ)*i)) ≤ budget r k e x N := by
  classical
  subst N
  let N := (bfs D V u (k+1)).card
  let h := max 1 (N+d-r)
  let H := height q r k loss N d
  let f := ramp H r k
  let w := fun i => ((bfs D V u (i+1)).card:ℤ)
  let P := fun i => ((puncture D V u i).card:ℤ)
  let X := fun i => P i-(r:ℤ)*i
  let n := (N:ℤ)-r
  have plus (i : ℕ) : P (i+1)=P i+w i := by
    dsimp only [P,w]; rw [ExtFloorDepth.next_card,Nat.cast_add]
  have bal (i : ℕ) : w i=(r:ℤ)+X (i+1)-X i := by
    dsimp only [X]; rw [plus,Nat.cast_succ]; ring
  have x0 : X 0=0 := by simp [X,P,puncture]
  have nonneg (i : ℕ) (ik : i<k+2) : 0 ≤ X i := by
    have z := low u hu i ik
    dsimp only [X,P]
    exact sub_nonneg.mpr (by exact_mod_cast z)
  have xend : X k=(x:ℤ) := by
    dsimp only [X,P]
    rw [previous,Nat.cast_add,Nat.cast_mul]
    ring
  have eend : X k+n=(e:ℤ) := by
    have z := (plus k).symm
    change P k+(N:ℤ)=P (k+1) at z
    dsimp only [P] at z
    rw [terminal,previous] at z
    push_cast at z
    dsimp only [n]
    linarith only [z,xend]
  have raw := ExtPairTheorem.graph_budget free hu deg half time size
    (le_max_left 1 (N+d-r)) (by change h ≤ N; dsimp [h]; change 0<N at np; omega)
    (by change N+d ≤ r+h; dsimp [h]; omega) safe d2 dq win dk short low H (by
      change H ≤ ((d*(q-k):ℕ):ℤ)-((h+h*(d-(loss+1))+(N-q):ℕ):ℤ)+(N:ℤ)-r
      rw [add_sub_assoc]; exact le_rfl)
  have weights (i : ℕ) : f (i+1)=max 0 (H-(r:ℤ)*((k:ℤ)-1-i)) := by
    dsimp only [f,ramp]; rw [Nat.cast_succ]; congr 2; ring
  change (∑ i ∈ range k, w i*max 0 (H-(r:ℤ)*((k:ℤ)-1-i))) ≤
    (r:ℤ)*k*((r:ℤ)-1)+2*r*k*(X k+n)-2*r*(∑ i ∈ range k,X i)+(X k)^2-X k+2*n*X k at raw
  simp_rw [← weights] at raw
  rw [eend,xend] at raw
  have ident := weighted_identity (r:ℤ) w X f k x0 bal
  rw [xend] at ident
  have charge : (∑ i ∈ range k,X i*(f (i+1)-f i)) ≤ (r:ℤ)*(∑ i ∈ range k,X i) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [mul_comm (r:ℤ)]
    apply mul_le_mul_of_nonneg_left _ (nonneg i (by have := mem_range.mp hi; omega))
    have inc := excess_coefficient H r k i
    change (r:ℤ) ≤ 2*r-(f (i+1)-f i) at inc
    omega
  change (r:ℤ)*(∑ i ∈ range k, f (i+1))+(x:ℤ)*f k+(r:ℤ)*(∑ i ∈ range k,X i) ≤
    (r:ℤ)*k*((r:ℤ)-1)+2*r*k*e+(x:ℤ)^2-x+2*n*x
  linarith only [raw,ident,charge]

/-- The charge for a single earlier peak follows by nonnegativity of all signed excesses. -/
theorem peak_cost {D : CH.Digraph} {V : Finset ℕ} {u q r k e x N d loss : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ z ∈ V, r ≤ (outN D V z).card)
    (half : 2 * k ≤ q) (time : k + 2 ≤ q)
    (width : (bfs D V u (k + 1)).card = N) (np : 0 < N) (size : N ≤ 2 * q)
    (safe : 1 ≤ loss ∨ N ≤ q) (d2 : 2 ≤ d) (dr : d ≤ r) (dq : d ≤ q)
    (win : 2 * d - 5 ≤ q) (dk : d ≤ k + 2)
    (short : (bfs D V u (k + 2)).card + loss < r)
    (low : ∀ v ∈ V, ∀ i, i < k + 2 → r * i ≤ (puncture D V v i).card)
    (previous : (puncture D V u k).card = r * k+x)
    (terminal : (puncture D V u (k + 1)).card = r * (k + 1) + e) :
    ∀ j<k, demand q r k loss N d x+
      (r:ℤ)*(((puncture D V u j).card:ℤ)-(r:ℤ)*j) ≤ budget r k e x N := by
  classical
  intro j jk
  have area := area_cost free hu deg half time width np size safe d2 dr dq win dk short low previous terminal
  let X := fun i => ((puncture D V u i).card:ℤ)-(r:ℤ)*i
  have nonneg (i : ℕ) (im : i ∈ range k) : 0 ≤ X i := by
    have bound := low u hu i (by have := mem_range.mp im; omega)
    exact sub_nonneg.mpr (by exact_mod_cast bound)
  have one := mul_le_mul_of_nonneg_left (single_le_sum (f := X) nonneg (mem_range.mpr jk))
    (show 0 ≤ (r:ℤ) by positivity)
  change demand q r k loss N d x+(r:ℤ)*(∑ i ∈ range k,X i) ≤ budget r k e x N at area
  change demand q r k loss N d x+(r:ℤ)*X j ≤ budget r k e x N
  linarith only [area,one]

#print axioms area_cost
#print axioms peak_cost
end LeanCH.BR.ExtInboxPairCredit
