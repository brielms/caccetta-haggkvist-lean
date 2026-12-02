import checkpoints.compromise_generic_20261201.cg_StarSampling
import checkpoints.compromise_generic_20261201.cg_MomentPopulation

namespace CH.CompromiseGeneric.StarSampling
open Finset
open CH.CompromiseEleven.Flags (mode reverse_mode)
variable {V : Type*} [DecidableEq V]

theorem falling_eq (n j : ℕ) : falling n j=n.descFactorial j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [falling,Nat.descFactorial_succ,ih]

def frequencies (S : Finset V) (col : V → ℕ) (i : ℕ) := (S.filter fun x => col x=i).card

def observed (b : ℕ → ℕ) (col : V → ℕ) (typ : V → V → ℕ) (ws : List Weight) (T : Finset V) : ℤ :=
  ∑ u ∈ T, eval b (col u) (frequencies (T.erase u) (typ u)) ws

/-- The sum of vertex polynomials sampled on (k+1)-sets equals the binomial
multiplicity times the polynomial on all vertices of the population. -/
theorem transfer (B : Finset V) (col : V → ℕ) (typ : V → V → ℕ) (k : ℕ) (ws : List Weight)
    (fit : ∀ w ∈ ws, w.pattern.length≤k) :
    (∑ T ∈ B.powersetCard (k+1), observed (sampleScale B.card) col typ ws T) =
    ((B.card.choose (k+1) : ℕ) : ℤ)*observed (stateScale k) col typ ws B := by
  induction ws with
  | nil => simp [observed,eval]
  | cons w ws ih =>
    have fw := fit w (by simp)
    have ft : ∀ v ∈ ws, v.pattern.length≤k := fun v hv => fit v (by simp [hv])
    have single (b : ℕ → ℕ) (T : Finset V) :
        observed b col typ (w::ws) T =
        (b w.pattern.length : ℤ)*(∑ u ∈ T, (if w.colour=col u then w.value else 0)*
          (histories (typ u) (T.erase u) w.pattern : ℤ)) + observed b col typ ws T := by
      unfold observed
      rw [mul_sum,←sum_add_distrib]
      refine sum_congr rfl fun u _ => ?_
      have counts : histories (typ u) (T.erase u) w.pattern =
          fromCounts (frequencies (T.erase u) (typ u)) w.pattern := histories_counts ..
      rw [counts]
      by_cases eq : w.colour=col u <;> simp [eval,eq,mul_left_comm,mul_assoc]
    simp_rw [single]
    rw [sum_add_distrib,←mul_sum,anchored_histories _ _ _ _ _ fw,ih ft,mul_add]
    by_cases empty : B=∅
    · simp [empty]
    have bp := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
    have size : B.card-1+1=B.card := by omega
    have norm := sample_normalization (B.card-1) k w.pattern.length fw
    rw [size] at norm
    have coeff : (sampleScale B.card w.pattern.length : ℤ)*
        ((B.card-1-w.pattern.length).choose (k-w.pattern.length) : ℕ) =
        (B.card.choose (k+1) : ℤ)*(stateScale k w.pattern.length : ℤ) := by
      unfold sampleScale stateScale
      simp only [falling_eq]
      exact_mod_cast norm.trans (Nat.mul_comm _ _)
    linear_combination (∑ u ∈ B, (if w.colour=col u then w.value else 0)*
          (histories (typ u) (B.erase u) w.pattern : ℤ))*coeff

variable {adj : V → V → Prop} [DecidableRel adj]

theorem frequencies_three (col : V → ℕ) (b c d : V) (bc : b≠c) (bd : b≠d) (cd : c≠d) :
    frequencies {b,c,d} col=three (col b) (col c) (col d) := by
  funext i
  unfold frequencies three
  simp only [filter_insert,filter_singleton]
  split_ifs <;> simp_all

theorem observed_on_four (di : ∀ u v, adj u v → ¬adj v u) (pop : ℕ) (col : V → ℕ)
    (ws : List Weight) (a b c d : V) (ab : a≠b) (ac : a≠c) (ad : a≠d)
    (bc : b≠c) (bd : b≠d) (cd : c≠d) :
    observed (sampleScale pop) col (fun u x => code (col x) (mode adj u x)) ws {a,b,c,d} =
    sampleScore pop ws (col a) (col b) (col c) (col d)
      (mode adj a b) (mode adj a c) (mode adj a d) (mode adj b c) (mode adj b d) (mode adj c d) := by
  simp [observed,sampleScore,ab,ac,ad,bc,bd,cd,erase_insert_of_ne,
    frequencies_three,reverse_mode di,add_assoc]

end CH.CompromiseGeneric.StarSampling

/-- info: 'CH.CompromiseGeneric.StarSampling.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.StarSampling.transfer
