import checkpoints.flag_sos_20261202.FlagSOSBase
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Prod

/-! Lexicographic products amplify a triangle-free graph with minimum degree
`r` on `n` vertices to graphs whose degree-to-order ratios approach `r/(n-1)`. -/

namespace LeanCH.FlagSOS

open Finset

/-- A strict inequality on finitely many flags survives a small rational change
in its coefficients. The bound uses only the finiteness of the flag space. -/
theorem exists_strict_tilt {s : ℕ} (F Y : FinDigraph s → ℤ)
    (neg : ∀ H : FinDigraph s, H.TriFree → symmetrize F H < 0) :
    ∃ k : ℕ, 0 < k ∧ ∀ H : FinDigraph s, H.TriFree →
      symmetrize (fun J => (k : ℤ) * F J + Y J) H < 0 := by
  classical
  let bound := ∑ A : Fin s → Fin s → Bool, (symmetrize Y ⟨A⟩).natAbs
  refine ⟨bound + 1, by omega, ?_⟩
  intro H free
  have habs : (symmetrize Y H).natAbs ≤ bound :=
    Finset.single_le_sum (f := fun A : Fin s → Fin s → Bool => (symmetrize Y ⟨A⟩).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ H.adj)
  have hy : symmetrize Y H < (bound : ℤ) + 1 := by omega
  have hf : symmetrize F H ≤ -1 := by have := neg H free; omega
  have hprod := mul_le_mul_of_nonneg_left hf (by positivity : (0 : ℤ) ≤ (bound : ℤ) + 1)
  change (∑ σ : Equiv.Perm (Fin s), (((bound + 1 : ℕ) : ℤ) * F (H.permute σ) + Y (H.permute σ))) < 0
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  change ((bound + 1 : ℕ) : ℤ) * symmetrize F H + symmetrize Y H < 0
  push_cast
  linarith

private def row {n : ℕ} (A : FinDigraph n) (x : Fin n) : Finset (Fin n) :=
  univ.filter fun y => A.adj x y = true

private def natGraph {n : ℕ} (A : FinDigraph n) : CH.Digraph := fun x y =>
  if hx : x < n then if hy : y < n then A.adj ⟨x, hx⟩ ⟨y, hy⟩ else false else false

private theorem natGraph_free {n : ℕ} {A : FinDigraph n} (h : A.TriFree) :
    CH.Loopless (natGraph A) n ∧ ¬ CH.HasDirectedCycleAtMost (natGraph A) n 3 := by
  constructor
  · intro x hx
    simpa [natGraph, hx] using h.1 (⟨x, hx⟩ : Fin n)
  · rintro ⟨l, cyc, len⟩
    match l with
    | [] => exact cyc
    | [_] => exact cyc.1 rfl
    | [a,b] =>
      obtain ⟨_, _, mem, ⟨ab, _⟩, ba⟩ := cyc
      have ha := mem a (by simp)
      have hb := mem b (by simp)
      simp [natGraph, List.getLastD, ha, hb] at ab ba
      exact Bool.noConfusion ((h.2.1 _ _ ab).symm.trans ba)
    | [a,b,c] =>
      obtain ⟨_, _, mem, ⟨ab, bc, _⟩, ca⟩ := cyc
      have ha := mem a (by simp)
      have hb := mem b (by simp)
      have hc := mem c (by simp)
      simp [natGraph, List.getLastD, ha, hb, hc] at ab bc ca
      exact Bool.noConfusion ((h.2.2 _ _ _ ab bc).symm.trans ca)
    | _ :: _ :: _ :: _ :: _ => simp at len

private theorem of_minDegree {n r : ℕ} {G : CH.Digraph} (h : CH.MinOutdegreeAtLeast G n r)
    (x : Fin n) : r ≤ (row (induced G id) x).card := by
  classical
  obtain ⟨l, len, nodup, mem⟩ := h x x.isLt
  have sub : l.toFinset ⊆ (row (induced G id) x).image Fin.val := by
    intro y hy
    obtain ⟨lt, edge⟩ := mem y (List.mem_toFinset.mp hy)
    exact mem_image.mpr ⟨⟨y, lt⟩, mem_filter.mpr ⟨mem_univ _, edge⟩, rfl⟩
  calc
    r = l.toFinset.card := by rw [List.toFinset_card_of_nodup nodup, len]
    _ ≤ _ := card_le_card sub
    _ ≤ _ := card_image_le

private theorem to_minDegree {n d : ℕ} {A : FinDigraph n} (h : ∀ x, d ≤ (row A x).card) :
    CH.MinOutdegreeAtLeast (natGraph A) n d := by
  classical
  intro x hx
  obtain ⟨S, sub, card⟩ := exists_subset_card_eq (h ⟨x, hx⟩)
  let val : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  refine ⟨(S.map val).toList, by simpa using card, (S.map val).nodup_toList, ?_⟩
  intro y hy
  obtain ⟨z,hz,rfl⟩ := mem_map.mp (Finset.mem_toList.mp hy)
  have edge := (mem_filter.mp (sub hz)).2
  exact ⟨z.isLt, by simpa [val, natGraph, hx, z.isLt] using edge⟩

private def lexArc {n m : ℕ} (A : FinDigraph n) (B : FinDigraph m)
    (x y : Fin n × Fin m) : Bool :=
  if x.1 = y.1 then B.adj x.2 y.2 else A.adj x.1 y.1

private def lexGraph {n m : ℕ} (A : FinDigraph n) (B : FinDigraph m) : FinDigraph (n*m) :=
  ⟨fun u v => lexArc A B (finProdFinEquiv.symm u) (finProdFinEquiv.symm v)⟩

private theorem lex_free {n m : ℕ} {A : FinDigraph n} {B : FinDigraph m}
    (ha : A.TriFree) (hb : B.TriFree) : (lexGraph A B).TriFree := by
  obtain ⟨_, a2, a3⟩ := ha
  obtain ⟨b1, b2, b3⟩ := hb
  refine ⟨fun x => ?_, fun x y xy => ?_, fun x y z xy yz => ?_⟩
  · simp [lexGraph, lexArc, b1]
  · change lexArc A B _ _ = true at xy
    change lexArc A B _ _ = false
    grind [lexArc]
  · change lexArc A B _ _ = true at xy yz
    change lexArc A B _ _ = false
    grind [lexArc]

private theorem lex_degree {n m d r : ℕ} {A : FinDigraph n} {B : FinDigraph m}
    (free : A.TriFree) (a : ∀ x, d ≤ (row A x).card) (b : ∀ x, r ≤ (row B x).card)
    (u : Fin (n * m)) : d*m+r ≤ (row (lexGraph A B) u).card := by
  classical
  let x : Fin n × Fin m := finProdFinEquiv.symm u
  let outer := row A x.1 ×ˢ (univ : Finset (Fin m))
  let inner := {x.1} ×ˢ row B x.2
  have dis : Disjoint outer inner := by
    refine Finset.disjoint_left.mpr ?_
    intro y ho hi
    have hxy : y.1 = x.1 := by simpa [inner] using (mem_product.mp hi).1
    have edge := (mem_filter.mp (mem_product.mp ho).1).2
    rw [hxy, free.1] at edge
    contradiction
  have sub : (outer ∪ inner).map finProdFinEquiv.toEmbedding ⊆ row (lexGraph A B) u := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_map.mp hy
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    change lexArc A B x (finProdFinEquiv.symm (finProdFinEquiv z)) = true
    rw [Equiv.symm_apply_apply]
    rcases mem_union.mp hz with ho | hi
    · have edge := (mem_filter.mp (mem_product.mp ho).1).2
      have ne : x.1 ≠ z.1 := fun eq => by rw [← eq, free.1] at edge; contradiction
      simpa [lexArc, ne] using edge
    · have eq : x.1 = z.1 := (mem_singleton.mp (mem_product.mp hi).1).symm
      simpa [lexArc, eq] using (mem_filter.mp (mem_product.mp hi).2).2
  have hc := card_le_card sub
  rw [card_map, card_union_of_disjoint dis] at hc
  simp [outer, inner] at hc
  exact le_trans (Nat.add_le_add (Nat.mul_le_mul_right m (a x.1)) (b x.2)) hc

/-- A threshold valid just below `p/q` gives a finite-order bound using `n-1`. -/
theorem triangle_of_strict_density {p q k : ℕ} (hp : 0 < p) (hk : 0 < k)
    (bound : ∀ {N d : ℕ} (D : CH.Digraph), 0 < N → CH.Loopless D N →
      CH.MinOutdegreeAtLeast D N d → (p * k - 1) * N ≤ (q * k) * d → CH.HasDirectedCycleAtMost D N 3)
    {n r : ℕ} (G : CH.Digraph) (hn : 1 < n) (loop : CH.Loopless G n)
    (deg : CH.MinOutdegreeAtLeast G n r) (ratio : p * (n - 1) ≤ q * r) :
    CH.HasDirectedCycleAtMost G n 3 := by
  by_contra hno
  let base := induced G (id : Fin n → Fin n)
  have free : base.TriFree := induced_triFree loop hno id
  have rows : ∀ x, r ≤ (row base x).card := of_minDegree deg
  have init : p*n ≤ q*r+p := by
    have eq : n-1+1 = n := by omega
    have := congrArg (p * ·) eq
    simp only [Nat.mul_add, Nat.mul_one] at this
    omega
  have grow (t : ℕ) : ∃ N d, t < N ∧ ∃ A : FinDigraph N,
      A.TriFree ∧ (∀ x, d ≤ (row A x).card) ∧ p*N ≤ q*d+p := by
    induction t with
    | zero => exact ⟨n, r, by omega, base, free, rows, init⟩
    | succ t ih =>
      obtain ⟨N,d,large,A,af,ar,inv⟩ := ih
      refine ⟨N*n, d*n+r, ?_, lexGraph A base, lex_free af free, lex_degree af ar rows, ?_⟩
      · nlinarith [Nat.mul_le_mul_left N (show 2 ≤ n by omega)]
      · nlinarith [Nat.mul_le_mul_right n inv]
  obtain ⟨N,d,large,A,af,ar,inv⟩ := grow (p*k)
  obtain ⟨aloop, ano⟩ := natGraph_free af
  apply ano (bound (natGraph A) (by omega) aloop (to_minDegree ar) ?_)
  have pos : 0 < p*k := Nat.mul_pos hp hk
  have eq : (p*k-1+1)*N = (p*k)*N := by congr 1; omega
  rw [Nat.add_mul, Nat.one_mul] at eq
  nlinarith [Nat.mul_le_mul_right k inv]

/-- Convert a strict finite flag certificate to a bound on `n-1`.
`S` is the sum-of-squares term, and `Y` multiplies the degree equation. -/
theorem triangle_pred_of_flag {s p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (S Y E : FinDigraph s → ℤ)
    (squares : ∀ {v : ℕ} (D : CH.Digraph), 0 ≤ ∑ τ : Fin s → Fin v, S (induced D τ))
    (degree_eq : ∀ {v : ℕ} (D : CH.Digraph) (a b : ℤ),
      (∀ x : Fin v, b * (outDeg D v x : ℤ) = a * (v : ℤ)) →
      (∑ τ : Fin s → Fin v, Y (induced D τ) * (b * E (induced D τ) - a)) = 0)
    (neg : ∀ H : FinDigraph s, H.TriFree →
      symmetrize (fun J => S J + Y J * ((q : ℤ) * E J - p)) H < 0)
    {n r : ℕ} (G : CH.Digraph) (hn : 1 < n) (loop : CH.Loopless G n)
    (deg : CH.MinOutdegreeAtLeast G n r) (ratio : p*(n-1) ≤ q*r) :
    CH.HasDirectedCycleAtMost G n 3 := by
  obtain ⟨k, hk, strict⟩ := exists_strict_tilt _ Y neg
  apply triangle_of_strict_density hp hk (q := q) (k := k) ?_ G hn loop deg ratio
  intro v d D hv loops degrees threshold
  by_contra none
  obtain ⟨D', hloop, hnone, reg⟩ :=
    exists_out_regular_blowup (Nat.mul_pos hq hk) threshold loops none degrees
  have pos : 0 < p*k := Nat.mul_pos hp hk
  have pred_eq : ((p*k-1 : ℕ) : ℤ) = (p : ℤ)*k-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p*k)]
    push_cast
    rfl
  have hz := degree_eq D' ((p*k-1 : ℕ) : ℤ) ((q*k : ℕ) : ℤ) reg
  rw [pred_eq, Nat.cast_mul] at hz
  apply false_of_sum_nonneg_of_symmetrize_neg (Nat.mul_pos (Nat.mul_pos hq hk) hv) hloop hnone _ ?_ strict
  have split (J : FinDigraph s) :
      (k : ℤ) * (S J + Y J * ((q : ℤ) * E J - p)) + Y J =
      (k : ℤ) * S J + Y J * (((q : ℤ)*k) * E J - ((p : ℤ)*k-1)) := by ring
  simp only [split, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hz, add_zero]
  exact mul_nonneg (by positivity) (squares D')

end LeanCH.FlagSOS
