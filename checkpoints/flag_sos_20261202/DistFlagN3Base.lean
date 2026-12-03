import LeanCH.BR.CH.Conjecture
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Finite-`n` Zero-Blowup Layered-Ball Distance Flag-Algebra Engine (`N = 3`, All `q ≥ 3`)

Proves `CH.HasDirectedCycleAtMost G n q` for arbitrary finite loopless digraphs `G`
on `n ≥ 1` vertices with `CH.MinOutdegreeAtLeast G n r` and `p * n ≤ qden * r`
directly by strong induction on `n` — with **zero** blow-up, **zero** edge deletion,
**zero** `o(1)` error, and **zero** `native_decide`.
-/

namespace LeanCH.DistFlagN3

open Finset

/-! ### 1. Directed Walks, Simple Cycles, and Truncated Shortest-Path Distance -/

/-- `ReachLe G n k u v` means there is a directed walk of length `≤ k` from `u` to `v`
inside `Fin n`. -/
def ReachLe (G : CH.Digraph) (n : ℕ) : ℕ → Fin n → Fin n → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ReachLe G n k u v ∨ ∃ w : Fin n, ReachLe G n k u w ∧ G w.val v.val = true

lemma reachLe_refl (G : CH.Digraph) (n : ℕ) : ∀ k (u : Fin n), ReachLe G n k u u
  | 0, _ => rfl
  | k + 1, u => Or.inl (reachLe_refl G n k u)

lemma reachLe_mono {G : CH.Digraph} {n : ℕ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {u v : Fin n}
    (h : ReachLe G n k₁ u v) : ReachLe G n k₂ u v := by
  induction hk with
  | refl => exact h
  | step _ ih => exact Or.inl ih

lemma reachLe_of_edge {G : CH.Digraph} {n : ℕ} {u v : Fin n} (h : G u.val v.val = true) :
    ReachLe G n 1 u v :=
  Or.inr ⟨u, rfl, h⟩

lemma reachLe_one_iff {G : CH.Digraph} {n : ℕ} {u v : Fin n} :
    ReachLe G n 1 u v ↔ u = v ∨ G u.val v.val = true := by
  constructor
  · rintro (rfl | ⟨w, rfl, hw⟩)
    · exact Or.inl rfl
    · exact Or.inr hw
  · rintro (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr ⟨u, rfl, h⟩

lemma reachLe_trans {G : CH.Digraph} {n : ℕ} {k₁ k₂ : ℕ} {u w v : Fin n}
    (h1 : ReachLe G n k₁ u w) (h2 : ReachLe G n k₂ w v) :
    ReachLe G n (k₁ + k₂) u v := by
  induction k₂ generalizing v with
  | zero =>
    rw [Nat.add_zero]
    exact h2 ▸ h1
  | succ k₂ ih =>
    rcases h2 with h2 | ⟨x, hx, hxv⟩
    · exact Or.inl (ih h2)
    · exact Or.inr ⟨x, ih hx, hxv⟩

/-- Nonempty directed walk of length `≥ 1` from `u` to `v` in `Fin n`. -/
def PosWalk (G : CH.Digraph) (n : ℕ) (u v : Fin n) (l : List ℕ) : Prop :=
  l ≠ [] ∧ (∀ x ∈ l, x < n) ∧ CH.EdgesFrom G u.val l ∧ l.getLastD u.val = v.val

lemma edgesFrom_append {G : CH.Digraph} {u : ℕ} {l₁ l₂ : List ℕ}
    (h1 : CH.EdgesFrom G u l₁) (h2 : CH.EdgesFrom G (l₁.getLastD u) l₂) :
    CH.EdgesFrom G u (l₁ ++ l₂) := by
  induction l₁ generalizing u with
  | nil => exact h2
  | cons a as ih =>
    rcases h1 with ⟨hua, has⟩
    refine ⟨hua, ih has ?_⟩
    cases as with
    | nil => exact h2
    | cons b bs => exact h2

lemma getLastD_of_ne_nil {α : Type*} {l : List α} (hl : l ≠ []) (d₁ d₂ : α) :
    l.getLastD d₁ = l.getLastD d₂ := by
  induction l generalizing d₁ d₂ with
  | nil => exact (hl rfl).elim
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs => exact ih (List.cons_ne_nil b bs) a a

lemma getLastD_append_of_ne_nil {α : Type*} {d : α} {l₁ l₂ : List α} (h₂ : l₂ ≠ []) :
    (l₁ ++ l₂).getLastD d = l₂.getLastD d := by
  induction l₁ generalizing d with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil =>
      cases l₂ with
      | nil => exact (h₂ rfl).elim
      | cons b bs => exact getLastD_of_ne_nil (List.cons_ne_nil b bs) a d
    | cons c cs =>
      exact ih

lemma getLastD_map {α β : Type*} (f : α → β) (a : α) (l : List α) :
    (l.map f).getLastD (f a) = f (l.getLastD a) := by
  induction l generalizing a with
  | nil => rfl
  | cons b bs ih =>
    cases bs with
    | nil => rfl
    | cons c cs =>
      simpa only [List.map_cons, List.getLastD_cons] using ih b

lemma reachLe_to_posWalk {G : CH.Digraph} {n : ℕ} {k : ℕ} {u v : Fin n}
    (h : ReachLe G n k u v) (hne : u ≠ v) :
    ∃ l : List ℕ, l.length ≤ k ∧ PosWalk G n u v l := by
  induction k generalizing v with
  | zero => exact (hne h).elim
  | succ k ih =>
    rcases h with hk | ⟨w, hw, hwv⟩
    · obtain ⟨l, hlen, hwalk⟩ := ih hk hne
      exact ⟨l, Nat.le_succ_of_le hlen, hwalk⟩
    · by_cases huw : u = w
      · subst huw
        refine ⟨[v.val], by simp, List.cons_ne_nil _ _, ?_, ⟨hwv, trivial⟩, rfl⟩
        intro x hx; simp at hx; subst hx; exact v.isLt
      · obtain ⟨l, hlen, _, hlt, hedges, hlast⟩ := ih hw huw
        refine ⟨l ++ [v.val], by simp; omega, by simp, ?_, ?_, ?_⟩
        · intro x hx
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hlt x hx
          · exact v.isLt
        · exact edgesFrom_append hedges ⟨hlast ▸ hwv, trivial⟩
        · rw [getLastD_append_of_ne_nil (List.cons_ne_nil _ _)]; rfl

private lemma edgesFrom_drop {G : CH.Digraph} :
    ∀ (l : List ℕ) (prev : ℕ) (i : ℕ) (hi : i < l.length),
      CH.EdgesFrom G prev l → CH.EdgesFrom G l[i] (l.drop (i + 1))
  | [], _, _, hi, _ => (Nat.not_lt_zero _ hi).elim
  | _ :: _, _, 0, _, ⟨_, has⟩ => has
  | a :: as, _, i + 1, hi, ⟨_, has⟩ =>
    edgesFrom_drop as a i (Nat.lt_of_succ_lt_succ hi) has

private lemma edgesFrom_take {G : CH.Digraph} :
    ∀ (l : List ℕ) (prev : ℕ) (m : ℕ),
      CH.EdgesFrom G prev l → CH.EdgesFrom G prev (l.take m)
  | [], _, _, _ => by simp [CH.EdgesFrom]
  | _, _, 0, _ => by simp [CH.EdgesFrom]
  | a :: as, prev, m + 1, ⟨hpa, has⟩ => ⟨hpa, edgesFrom_take as a m has⟩

private lemma getLastD_eq_getElem {l : List ℕ} {d : ℕ} (hl : 0 < l.length) :
    l.getLastD d = l[l.length - 1]'(by omega) := by
  induction l generalizing d with
  | nil => simp at hl
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs =>
      have hpos : 0 < (b :: bs).length := by simp
      have h1 : (a :: b :: bs).getLastD d = (b :: bs).getLastD a := rfl
      rw [h1, ih hpos]
      rfl

/-- Every nonempty closed walk of length `L` in a loopless digraph contains a simple
directed cycle of length `≤ L`. -/
theorem closed_walk_has_cycle {G : CH.Digraph} {n : ℕ}
    (hloop : CH.Loopless G n) :
    ∀ (L : ℕ) (u : Fin n) (l : List ℕ),
      l.length = L → PosWalk G n u u l →
      CH.HasDirectedCycleAtMost G n L := by
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
    intro u l hlen ⟨hne_l, hlt, hedges, hlast⟩
    have hLpos : 0 < L := by
      rw [← hlen]
      exact List.length_pos_of_ne_nil hne_l
    by_cases hL1 : L = 1
    · cases l with
      | nil => exact (hne_l rfl).elim
      | cons a as =>
        cases as with
        | nil =>
          simp only [List.getLastD] at hlast
          have hua : G u.val u.val = true := hlast ▸ hedges.1
          rw [hloop u.val u.isLt] at hua
          exact Bool.noConfusion hua
        | cons _ _ => simp at hlen; omega
    have hL2 : 2 ≤ L := by omega
    let w : List ℕ := l.take (L - 1)
    have hwlen : w.length = L - 1 := by simp [w, hlen]
    have hwne : w ≠ [] := by intro h; rw [h] at hwlen; simp at hwlen; omega
    have hcyc_len : (u.val :: w).length = L := by simp [hwlen]; omega
    have hcyc_lt : ∀ x ∈ u.val :: w, x < n := by
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact u.isLt
      · exact hlt x (List.mem_of_mem_take hx)
    have hcyc_edges : CH.EdgesFrom G u.val w := edgesFrom_take l u.val (L - 1) hedges
    have hcyc_last : G (w.getLastD u.val) u.val = true := by
      have hwpos : 0 < w.length := by omega
      rw [getLastD_eq_getElem hwpos]
      have h1 : w[w.length - 1] = l[L - 2]'(by omega) := by
        simp only [w, List.getElem_take]
        congr 1
        rw [show (l.take (L - 1)).length = L - 1 from hwlen]
        omega
      rw [h1]
      have hdrop := edgesFrom_drop l u.val (L - 2) (by omega) hedges
      have hdrop_eq : l.drop (L - 2 + 1) = [l[L - 1]'(by omega)] := by
        have hdrop_len : (l.drop (L - 2 + 1)).length = 1 := by simp [hlen]; omega
        cases hd : l.drop (L - 2 + 1) with
        | nil => rw [hd] at hdrop_len; simp at hdrop_len
        | cons x xs =>
          rw [hd] at hdrop_len
          cases xs with
          | nil =>
            have hx : x = l[L - 1]'(by omega) := by
              have h0 : (l.drop (L - 2 + 1))[0]'(by rw [hd]; simp) = x := by simp [hd]
              rw [List.getElem_drop] at h0
              simpa [show L - 2 + 1 + 0 = L - 1 by omega] using h0.symm
            rw [hx]
          | cons _ _ => simp at hdrop_len
      rw [hdrop_eq] at hdrop
      have hl_last : l[L - 1]'(by omega) = u.val := by
        have := getLastD_eq_getElem (l := l) (d := u.val) (by omega)
        rw [hlast] at this
        simpa [hlen] using this.symm
      rw [hl_last] at hdrop
      exact hdrop.1
    by_cases hnd : (u.val :: w).Nodup
    · exact ⟨u.val :: w, ⟨hwne, hnd, hcyc_lt, hcyc_edges, hcyc_last⟩, by omega⟩
    · rw [List.nodup_cons] at hnd
      by_cases huw : u.val ∈ w
      · obtain ⟨i, hi, hwi⟩ := List.mem_iff_getElem.mp huw
        let l' := w.take (i + 1)
        have hl'_len : l'.length = i + 1 := by simp [l']; omega
        have hl'_lt_L : l'.length < L := by omega
        have hwalk' : PosWalk G n u u l' := by
          refine ⟨by intro h; rw [h] at hl'_len; simp at hl'_len, ?_, ?_, ?_⟩
          · intro x hx; exact hlt x (List.mem_of_mem_take (List.mem_of_mem_take hx))
          · exact edgesFrom_take w u.val (i + 1) hcyc_edges
          · rw [getLastD_eq_getElem (by omega)]
            simp [l', hl'_len, hwi]
        obtain ⟨cyc, hc, hclen⟩ := ih l'.length hl'_lt_L u l' rfl hwalk'
        exact ⟨cyc, hc, by omega⟩
      · have hwnnd : ¬ w.Nodup := fun h => hnd ⟨huw, h⟩
        have hex : ∃ i j : ℕ, i < j ∧ ∃ (hi : i < w.length) (hj : j < w.length), w[i] = w[j] := by
          by_contra hall
          apply hwnnd
          rw [List.nodup_iff_injective_getElem]
          intro ⟨i, hi⟩ ⟨j, hj⟩ hij
          apply Fin.ext
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt_ij | hgt_ij
          · exact hall ⟨i, j, hlt_ij, hi, hj, hij⟩
          · exact hall ⟨j, i, hgt_ij, hj, hi, hij.symm⟩
        obtain ⟨i, j, hij, hi, hj, hwij⟩ := hex
        let v : Fin n := ⟨w[i], hcyc_lt _ (List.mem_cons_of_mem _ (List.getElem_mem hi))⟩
        let l' := (w.drop (i + 1)).take (j - i)
        have hl'_len : l'.length = j - i := by simp [l']; omega
        have hl'_lt_L : l'.length < L := by omega
        have hwalk' : PosWalk G n v v l' := by
          refine ⟨by intro h; rw [h] at hl'_len; simp at hl'_len; omega, ?_, ?_, ?_⟩
          · intro x hx
            exact hlt x (List.mem_of_mem_take (List.mem_of_mem_drop (List.mem_of_mem_take hx)))
          · exact edgesFrom_take (w.drop (i + 1)) w[i] (j - i) (edgesFrom_drop w u.val i hi hcyc_edges)
          · rw [getLastD_eq_getElem (by omega)]
            have hidx : l'.length - 1 = j - i - 1 := by omega
            simp only [l', List.getElem_take, List.getElem_drop, hidx]
            have heq : i + 1 + (j - i - 1) = j := by omega
            simpa [v, heq] using hwij.symm
        obtain ⟨cyc, hc, hclen⟩ := ih l'.length hl'_lt_L v l' rfl hwalk'
        exact ⟨cyc, hc, by omega⟩

/-- Truncated directed shortest-path distance `distCap G n q u v ∈ {0, ..., q}`. -/
noncomputable def distCap (G : CH.Digraph) (n q : ℕ) (u v : Fin n) : ℕ :=
  open Classical in
  if h : ∃ k, k ≤ q ∧ ReachLe G n k u v then Nat.find h else q

lemma distCap_le_q (G : CH.Digraph) (n q : ℕ) (u v : Fin n) :
    distCap G n q u v ≤ q := by
  classical
  unfold distCap
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact le_rfl

lemma distCap_eq_zero_iff (G : CH.Digraph) {n q : ℕ} (hq : 0 < q) (u v : Fin n) :
    distCap G n q u v = 0 ↔ u = v := by
  classical
  unfold distCap
  constructor
  · intro h0
    split_ifs at h0 with h
    · have hs := (Nat.find_spec h).2
      rw [h0] at hs
      exact hs
    · omega
  · rintro rfl
    have hex : ∃ k, k ≤ q ∧ ReachLe G n k u u := ⟨0, Nat.zero_le q, rfl⟩
    simp only [hex, ↓reduceDIte]
    exact Nat.eq_zero_of_le_zero (Nat.find_min' hex ⟨Nat.zero_le q, rfl⟩)

lemma distCap_le_iff {G : CH.Digraph} {n q k : ℕ} (hk : k < q) (u v : Fin n) :
    distCap G n q u v ≤ k ↔ ReachLe G n k u v := by
  classical
  unfold distCap
  constructor
  · intro hle
    split_ifs at hle with h
    · exact reachLe_mono hle (Nat.find_spec h).2
    · omega
  · intro hr
    have hex : ∃ m, m ≤ q ∧ ReachLe G n m u v := ⟨k, Nat.le_of_lt hk, hr⟩
    simp only [hex, ↓reduceDIte]
    exact Nat.find_min' hex ⟨Nat.le_of_lt hk, hr⟩

lemma distCap_eq_one_iff {G : CH.Digraph} {n q : ℕ} (hq : 1 < q)
    (hloop : CH.Loopless G n) (u v : Fin n) :
    distCap G n q u v = 1 ↔ G u.val v.val = true := by
  have h1 := distCap_le_iff (G := G) (n := n) (q := q) (k := 1) hq u v
  have h0 := distCap_eq_zero_iff G (q := q) (by omega) u v
  rw [reachLe_one_iff] at h1
  constructor
  · intro hd
    have hle : distCap G n q u v ≤ 1 := by omega
    rcases h1.mp hle with rfl | hedge
    · have := h0.mpr rfl; omega
    · exact hedge
  · intro hedge
    have hne : u ≠ v := by
      rintro rfl
      rw [hloop u.val u.isLt] at hedge
      exact Bool.noConfusion hedge
    have hle : distCap G n q u v ≤ 1 := h1.mpr (Or.inr hedge)
    have hnz : distCap G n q u v ≠ 0 := mt h0.mp hne
    omega

lemma distCap_triangle (G : CH.Digraph) (n q : ℕ) (u w v : Fin n) :
    distCap G n q u v ≤ distCap G n q u w + distCap G n q w v := by
  by_cases hsum : distCap G n q u w + distCap G n q w v < q
  · have h1 : distCap G n q u w < q := by omega
    have h2 : distCap G n q w v < q := by omega
    have hr1 : ReachLe G n (distCap G n q u w) u w := (distCap_le_iff h1 u w).mp le_rfl
    have hr2 : ReachLe G n (distCap G n q w v) w v := (distCap_le_iff h2 w v).mp le_rfl
    exact (distCap_le_iff hsum u v).mpr (reachLe_trans hr1 hr2)
  · have hq := distCap_le_q G n q u v
    omega

lemma distCap_girth {G : CH.Digraph} {n q : ℕ} (hq : 0 < q)
    (hloop : CH.Loopless G n) (hnoq : ¬ CH.HasDirectedCycleAtMost G n q)
    {u v : Fin n} (hne : u ≠ v) :
    q + 1 ≤ distCap G n q u v + distCap G n q v u := by
  by_contra hlt
  have hle : distCap G n q u v + distCap G n q v u ≤ q := by omega
  have h1pos : 1 ≤ distCap G n q u v := by
    have := mt (distCap_eq_zero_iff G hq u v).mp hne; omega
  have h2pos : 1 ≤ distCap G n q v u := by
    have := mt (distCap_eq_zero_iff G hq v u).mp hne.symm; omega
  have h1lt : distCap G n q u v < q := by omega
  have h2lt : distCap G n q v u < q := by omega
  have hr1 : ReachLe G n (distCap G n q u v) u v := (distCap_le_iff h1lt u v).mp le_rfl
  have hr2 : ReachLe G n (distCap G n q v u) v u := (distCap_le_iff h2lt v u).mp le_rfl
  obtain ⟨l1, hl1, hw1⟩ := reachLe_to_posWalk hr1 hne
  obtain ⟨l2, hl2, hw2⟩ := reachLe_to_posWalk hr2 hne.symm
  have hwalk : PosWalk G n u u (l1 ++ l2) := by
    refine ⟨by simp [hw1.1], ?_, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_append] at hx
      rcases hx with hx | hx
      · exact hw1.2.1 x hx
      · exact hw2.2.1 x hx
    · exact edgesFrom_append hw1.2.2.1 (hw1.2.2.2.symm ▸ hw2.2.2.1)
    · rw [getLastD_append_of_ne_nil hw2.1, getLastD_of_ne_nil hw2.1 u.val v.val]
      exact hw2.2.2.2
  obtain ⟨cyc, hc, hclen⟩ := closed_walk_has_cycle hloop (l1 ++ l2).length u (l1 ++ l2) rfl hwalk
  apply hnoq
  exact ⟨cyc, hc, by simp at hclen; omega⟩

/-! ### 2. Exact Finite-`n` Induced-Subgraph Expansion & Exclusion (Zero Blowup!) -/

/-- Out-degree of vertex `v` inside a subset `S : Finset (Fin n)`. -/
def outDegIn (G : CH.Digraph) {n : ℕ} (S : Finset (Fin n)) (v : Fin n) : ℕ :=
  (S.filter (fun w => G v.val w.val = true)).card

lemma outDeg_ge_of_minOutdegree {G : CH.Digraph} {n r : ℕ}
    (hdeg : CH.MinOutdegreeAtLeast G n r) (v : Fin n) :
    r ≤ outDegIn G Finset.univ v := by
  obtain ⟨l, hlen, hnodup, hin⟩ := hdeg v.val v.isLt
  let T : Finset (Fin n) := Finset.univ.filter (fun w : Fin n => w.val ∈ l)
  have hsub : T ⊆ Finset.univ.filter (fun w : Fin n => G v.val w.val = true) := by
    intro w hw
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact (hin w.val hw).2
  have hcard : T.card = r := by
    have hbij : T.card = l.toFinset.card := by
      refine Finset.card_bij (fun (w : Fin n) _ => w.val) ?_ ?_ ?_
      · intro w hw
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        exact List.mem_toFinset.mpr hw
      · intro a _ b _ hab; exact Fin.ext hab
      · intro x hx
        have hxl : x ∈ l := List.mem_toFinset.mp hx
        exact ⟨⟨x, (hin x hxl).1⟩, by simp [T, hxl], rfl⟩
    rw [hbij, List.toFinset_card_of_nodup hnodup, hlen]
  calc r = T.card := hcard.symm
    _ ≤ outDegIn G Finset.univ v := Finset.card_le_card hsub

/-- Strong-induction witness: every proper nonempty subset `S ⊊ Fin n` contains a
vertex `x ∈ S` with `qden * outDegIn G S x ≤ p * S.card`. -/
theorem exists_low_outDeg_in_subset {G : CH.Digraph} {n q p qden : ℕ}
    (hloop : CH.Loopless G n) (hnoq : ¬ CH.HasDirectedCycleAtMost G n q)
    (ih : ∀ m, m < n → 0 < m → ∀ (H : CH.Digraph) (r' : ℕ),
      CH.Loopless H m → CH.MinOutdegreeAtLeast H m r' → p * m ≤ qden * r' →
      CH.HasDirectedCycleAtMost H m q)
    {S : Finset (Fin n)} (hSne : S.Nonempty) (hSlt : S.card < n) :
    ∃ x ∈ S, qden * outDegIn G S x ≤ p * S.card := by
  obtain ⟨x, hxS, hmin⟩ := Finset.exists_min_image S (fun y => outDegIn G S y) hSne
  refine ⟨x, hxS, ?_⟩
  by_contra hgt
  let m := S.card
  have hm_pos : 0 < m := Finset.card_pos.mpr hSne
  let e : Fin m ≃ {y : Fin n // y ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let emb : ℕ → ℕ := fun i => if hi : i < m then (e ⟨i, hi⟩).val.val else 0
  let H : CH.Digraph := fun i j =>
    if hi : i < m then
      if hj : j < m then G (e ⟨i, hi⟩).val.val (e ⟨j, hj⟩).val.val else false
    else false
  have hH_loop : CH.Loopless H m := by
    intro i hi
    simp only [H, hi, ↓reduceDIte]
    exact hloop _ (e ⟨i, hi⟩).val.isLt
  have hH_deg : CH.MinOutdegreeAtLeast H m (outDegIn G S x) := by
    intro i hi
    let u : Fin n := (e ⟨i, hi⟩).val
    have huS : u ∈ S := (e ⟨i, hi⟩).property
    have hdu : outDegIn G S x ≤ outDegIn G S u := hmin u huS
    let N_u : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => G u.val (e j).val.val = true)
    have hNu_card : N_u.card = outDegIn G S u := by
      unfold outDegIn
      refine Finset.card_bij (fun (j : Fin m) _ => (e j).val) ?_ ?_ ?_
      · intro j hj
        simp only [N_u, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_filter.mpr ⟨(e j).property, hj⟩
      · intro a _ b _ hab
        exact e.injective (Subtype.ext hab)
      · intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwS, hgw⟩
        refine ⟨e.symm ⟨w, hwS⟩, ?_, by simp⟩
        simp only [N_u, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
        exact hgw
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (hNu_card ▸ hdu)
    refine ⟨(T.map ⟨Fin.val, Fin.val_injective⟩).toList, ?_, Finset.nodup_toList _, ?_⟩
    · rw [Finset.length_toList, Finset.card_map, hTcard]
    · intro w hw
      rw [Finset.mem_toList, Finset.mem_map] at hw
      rcases hw with ⟨j, hjT, rfl⟩
      dsimp only [Function.Embedding.coeFn_mk]
      refine ⟨j.isLt, ?_⟩
      simp only [H, hi, j.isLt, ↓reduceDIte]
      have hjN := hTsub hjT
      simp only [N_u, Finset.mem_filter, Finset.mem_univ, true_and] at hjN
      exact hjN
  have hH_cyc : CH.HasDirectedCycleAtMost H m q :=
    ih m hSlt hm_pos H (outDegIn G S x) hH_loop hH_deg (by dsimp only [m]; omega)
  apply hnoq
  rcases hH_cyc with ⟨verts, hc, hclen⟩
  cases verts with
  | nil => exact hc.elim
  | cons a rest =>
    rcases hc with ⟨hrest_ne, hnd, hlt, hedges, hlast⟩
    have ha_lt : a < m := hlt a (List.Mem.head rest)
    have hmap_inj : ∀ i j, i < m → j < m → emb i = emb j → i = j := by
      intro i j hi hj heq
      simp only [emb, hi, hj, ↓reduceDIte] at heq
      have := e.injective (Subtype.ext (Fin.ext heq))
      exact congrArg Fin.val this
    have hmap_edge : ∀ i j, i < m → j < m → H i j = true → G (emb i) (emb j) = true := by
      intro i j hi hj hij
      simp only [H, hi, hj, ↓reduceDIte] at hij
      simp only [emb, hi, hj, ↓reduceDIte]
      exact hij
    refine ⟨(a :: rest).map emb, ?_, by simp; exact hclen⟩
    have hnd_map : ((a :: rest).map emb).Nodup := by
      rw [List.nodup_map_iff_inj_on hnd]
      intro i hi j hj hij
      exact hmap_inj i j (hlt i hi) (hlt j hj) hij
    simp only [List.map_cons] at hnd_map ⊢
    refine ⟨by simp [hrest_ne], hnd_map, ?_, ?_, ?_⟩
    · intro v hv
      simp only [List.mem_cons, List.mem_map] at hv
      rcases hv with rfl | ⟨y, hy, rfl⟩
      · simp only [emb, ha_lt, ↓reduceDIte]; exact (e ⟨a, ha_lt⟩).val.isLt
      · have hy_lt := hlt y (List.mem_cons_of_mem _ hy)
        simp only [emb, hy_lt, ↓reduceDIte]; exact (e ⟨y, hy_lt⟩).val.isLt
    · have hwalk : ∀ prev l, prev < m → (∀ y ∈ l, y < m) →
          CH.EdgesFrom H prev l → CH.EdgesFrom G (emb prev) (l.map emb) := by
        intro prev l
        induction l generalizing prev with
        | nil => intros; trivial
        | cons b bs ihw =>
          intro hprev hbs ⟨hpb, hrest⟩
          exact ⟨hmap_edge prev b hprev (hbs b (List.Mem.head bs)) hpb,
            ihw b (hbs b (List.Mem.head bs)) (fun y hy => hbs y (List.mem_cons_of_mem _ hy)) hrest⟩
      exact hwalk a rest ha_lt (fun y hy => hlt y (List.mem_cons_of_mem _ hy)) hedges
    · rw [getLastD_map emb a rest]
      have hlast_lt : rest.getLastD a < m := by
        have : rest.getLastD a ∈ a :: rest := by
          cases rest with
          | nil => exact (hrest_ne rfl).elim
          | cons b bs =>
            exact List.mem_cons_of_mem a (by
              rw [getLastD_eq_getElem (by simp)]
              exact List.getElem_mem _)
        exact hlt _ this
      exact hmap_edge _ _ hlast_lt ha_lt hlast

/-- **Exact Finite-`n` Layered-Ball Expansion:** for ANY nonempty `S ⊆ Fin n` and `S_next`
with `S ⊆ S_next` and `N⁺(S) ⊆ S_next`. -/
theorem finite_expansion_nonneg {G : CH.Digraph} {n r q p qden : ℕ}
    (hloop : CH.Loopless G n) (hdeg : CH.MinOutdegreeAtLeast G n r)
    (hbound : p * n ≤ qden * r) (hnoq : ¬ CH.HasDirectedCycleAtMost G n q)
    (ih : ∀ m, m < n → 0 < m → ∀ (H : CH.Digraph) (r' : ℕ),
      CH.Loopless H m → CH.MinOutdegreeAtLeast H m r' → p * m ≤ qden * r' →
      CH.HasDirectedCycleAtMost H m q)
    {S S_next : Finset (Fin n)} (hSne : S.Nonempty)
    (hSsub : S ⊆ S_next)
    (hstep : ∀ x ∈ S, ∀ y : Fin n, G x.val y.val = true → y ∈ S_next) :
    (0 : ℤ) ≤ (qden : ℤ) * ((S_next.card : ℤ) - (S.card : ℤ)) +
              (p : ℤ) * ((S.card : ℤ) - (n : ℤ)) := by
  by_cases hfull : S.card = n
  · have hSn : S_next.card = n := by
      have h1 : S_next.card ≤ n := by simpa using Finset.card_le_univ S_next
      have h2 : S.card ≤ S_next.card := Finset.card_le_card hSsub
      omega
    rw [hfull, hSn]; ring_nf; exact le_rfl
  · have hSlt : S.card < n := by
      have : S.card ≤ n := by simpa using Finset.card_le_univ S
      omega
    obtain ⟨x, hxS, hlow⟩ := exists_low_outDeg_in_subset hloop hnoq ih hSne hSlt
    let N_all := Finset.univ.filter (fun y : Fin n => G x.val y.val = true)
    let N_in := S.filter (fun y : Fin n => G x.val y.val = true)
    let N_out := N_all \ S
    have hdisj : Disjoint N_in N_out := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      exact (Finset.mem_sdiff.mp hy2).2 (Finset.mem_filter.mp hy1).1
    have hunion : N_in ∪ N_out = N_all := by
      ext y; simp only [N_in, N_out, N_all, Finset.mem_union, Finset.mem_sdiff,
        Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hcard_eq : N_in.card + N_out.card = N_all.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hNout_sub : N_out ⊆ S_next \ S := by
      intro y hy
      rcases Finset.mem_sdiff.mp hy with ⟨hyall, hynotS⟩
      exact Finset.mem_sdiff.mpr ⟨hstep x hxS y (Finset.mem_filter.mp hyall).2, hynotS⟩
    have hdiff_ge : N_out.card ≤ S_next.card - S.card := by
      rw [← Finset.card_sdiff_of_subset hSsub]
      exact Finset.card_le_card hNout_sub
    have hS_le_Sn : S.card ≤ S_next.card := Finset.card_le_card hSsub
    have hNall_ge : r ≤ N_all.card := outDeg_ge_of_minOutdegree hdeg x
    have h1 : p * n ≤ qden * N_all.card := le_trans hbound (Nat.mul_le_mul_left qden hNall_ge)
    have h2 : qden * N_in.card ≤ p * S.card := hlow
    have h3 : qden * N_out.card ≤ qden * (S_next.card - S.card) :=
      Nat.mul_le_mul_left qden hdiff_ge
    zify [hS_le_Sn] at h1 h2 h3 hcard_eq
    nlinarith

/-- **Exact Finite-`n` Global `Reach_q` Exclusion:** for ANY nonempty `S ⊆ Fin n` and `F ⊆ Fin n`
disjoint from `S` and from `N⁺(S)`. -/
theorem finite_exclusion_nonneg {G : CH.Digraph} {n r q p qden : ℕ}
    (hloop : CH.Loopless G n) (hdeg : CH.MinOutdegreeAtLeast G n r)
    (hbound : p * n ≤ qden * r) (hnoq : ¬ CH.HasDirectedCycleAtMost G n q)
    (ih : ∀ m, m < n → 0 < m → ∀ (H : CH.Digraph) (r' : ℕ),
      CH.Loopless H m → CH.MinOutdegreeAtLeast H m r' → p * m ≤ qden * r' →
      CH.HasDirectedCycleAtMost H m q)
    {S F : Finset (Fin n)} (hSne : S.Nonempty)
    (hdisjSF : Disjoint S F)
    (hnoedge : ∀ x ∈ S, ∀ y ∈ F, G x.val y.val = false) :
    (0 : ℤ) ≤ (qden : ℤ) * ((n : ℤ) - (S.card : ℤ) - (F.card : ℤ)) +
              (p : ℤ) * ((S.card : ℤ) - (n : ℤ)) := by
  let S_next : Finset (Fin n) := Finset.univ \ F
  have hSsub : S ⊆ S_next := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hdisjSF hx⟩
  have hstep : ∀ x ∈ S, ∀ y : Fin n, G x.val y.val = true → y ∈ S_next := by
    intro x hx y hxy
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun hyF => ?_⟩
    rw [hnoedge x hx y hyF] at hxy
    exact Bool.noConfusion hxy
  have hexp := finite_expansion_nonneg hloop hdeg hbound hnoq ih hSne hSsub hstep
  have hFcard : S_next.card = n - F.card := by
    simp only [S_next, Finset.card_sdiff_of_subset (Finset.subset_univ F),
      Finset.card_univ, Fintype.card_fin]
  have hFle : F.card ≤ n := by simpa using Finset.card_le_univ F
  zify [hFle] at hFcard
  rw [hFcard] at hexp
  have heq : (qden : ℤ) * ((n : ℤ) - (F.card : ℤ) - (S.card : ℤ)) + (p : ℤ) * ((S.card : ℤ) - (n : ℤ)) =
      (qden : ℤ) * ((n : ℤ) - (S.card : ℤ) - (F.card : ℤ)) + (p : ℤ) * ((S.card : ℤ) - (n : ℤ)) := by
    ring
  linarith

/-! ### 3. Pure-Integer Certificate Definitions and Master Contradiction Engine -/

/-- Fast kernel-native negativity test on `ℤ` (zero `Decidable` overhead). -/
def isNegInt : ℤ → Bool
  | Int.negSucc _ => true
  | Int.ofNat _ => false

lemma lt_zero_of_isNegInt {x : ℤ} (h : isNegInt x = true) : x < 0 := by
  cases x with
  | ofNat _ => simp [isNegInt] at h
  | negSucc _ => exact Int.negSucc_lt_zero _

/-- Valid truncated distance pair `(a, b) = (d(u, v), d(v, u))` for a `C₂..C_q`-free digraph. -/
def validPairBool (q a b : ℕ) : Bool :=
  Nat.ble a q && Nat.ble b q &&
    ((a == 0 && b == 0) || (Nat.ble 1 a && Nat.ble 1 b && Nat.ble (q + 1) (a + b)))

/-- Flat pair code `a * (q + 1) + b`. -/
def pairCode (q a b : ℕ) : ℕ := a * (q + 1) + b

/-- Complete list of all valid distance pairs `(a, b)` for parameter `q`. -/
def validPairs (q : ℕ) : List (ℕ × ℕ) :=
  ((List.range (q + 1)).flatMap fun a => (List.range (q + 1)).map fun b => (a, b)).filter
    (fun p => validPairBool q p.1 p.2)

lemma mem_validPairs {q a b : ℕ} (h : validPairBool q a b = true) :
    (a, b) ∈ validPairs q := by
  simp only [validPairs, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range]
  refine ⟨⟨a, ?_, b, ?_, rfl⟩, h⟩
  · simp only [validPairBool, Bool.and_eq_true, Nat.ble_eq] at h; omega
  · simp only [validPairBool, Bool.and_eq_true, Nat.ble_eq] at h; omega

/-- Triangle-inequality validity check on an ordered triple of distance pairs `(p01, p02, p12)`. -/
def validTripleBool (p01 p02 p12 : ℕ × ℕ) : Bool :=
  Nat.ble p01.1 (p02.1 + p12.2) &&
  Nat.ble p01.2 (p12.1 + p02.2) &&
  Nat.ble p02.1 (p01.1 + p12.1) &&
  Nat.ble p02.2 (p12.2 + p01.2) &&
  Nat.ble p12.1 (p01.2 + p02.1) &&
  Nat.ble p12.2 (p02.2 + p01.1)

/-- Monotone Boolean operator on `(B_{k1}^+(u), B_{k2}^+(v))`:
`0 = OnlyU`, `1 = OnlyV`, `2 = Or`, `3 = And`. -/
structure DistCut where
  wt : ℕ
  ta : ℕ
  tb : ℕ
  op : ℕ
  k1 : ℕ
  k2 : ℕ

/-- Decidable witness check guaranteeing `S` is nonempty whenever `(d(u, v), d(v, u)) = (ta, tb)`. -/
def witBool (ta tb op k1 k2 : ℕ) : Bool :=
  match op with
  | 0 => true
  | 1 => true
  | 2 => true
  | 3 => Nat.ble tb k2 || Nat.ble ta k1
  | _ => false

def cutValid (q : ℕ) (c : DistCut) : Bool :=
  Nat.blt c.k1 q && Nat.blt c.k2 q && witBool c.ta c.tb c.op c.k1 c.k2

def inSBool (op k1 k2 d02 d12 : ℕ) : Bool :=
  match op with
  | 0 => Nat.ble d02 k1
  | 1 => Nat.ble d12 k2
  | 2 => Nat.ble d02 k1 || Nat.ble d12 k2
  | 3 => Nat.ble d02 k1 && Nat.ble d12 k2
  | _ => false

def inFBool (q op k1 k2 d20 d21 : ℕ) : Bool :=
  match op with
  | 0 => Nat.ble 1 d20 && Nat.ble d20 (q - 1 - k1)
  | 1 => Nat.ble 1 d21 && Nat.ble d21 (q - 1 - k2)
  | 2 => Nat.ble 1 d20 && Nat.ble d20 (q - 1 - k1) && Nat.ble 1 d21 && Nat.ble d21 (q - 1 - k2)
  | 3 => (Nat.ble 1 d20 && Nat.ble d20 (q - 1 - k1)) || (Nat.ble 1 d21 && Nat.ble d21 (q - 1 - k2))
  | _ => false

def expAtom (p qden : ℕ) (c : DistCut) (p02 p12 : ℕ × ℕ) : ℤ :=
  if inSBool c.op c.k1 c.k2 p02.1 p12.1 then
    if inSBool c.op (c.k1 + 1) (c.k2 + 1) p02.1 p12.1 then 0 else -(qden : ℤ)
  else
    if inSBool c.op (c.k1 + 1) (c.k2 + 1) p02.1 p12.1 then (qden : ℤ) - (p : ℤ) else -(p : ℤ)

private lemma expAtom_eq (p qden : ℕ) (c : DistCut) (p02 p12 : ℕ × ℕ) :
    expAtom p qden c p02 p12 =
      (qden : ℤ) * ((if inSBool c.op (c.k1 + 1) (c.k2 + 1) p02.1 p12.1 then (1 : ℤ) else 0) -
                    (if inSBool c.op c.k1 c.k2 p02.1 p12.1 then (1 : ℤ) else 0)) +
      (p : ℤ) * ((if inSBool c.op c.k1 c.k2 p02.1 p12.1 then (1 : ℤ) else 0) - 1) := by
  unfold expAtom
  cases inSBool c.op c.k1 c.k2 p02.1 p12.1 <;>
    cases inSBool c.op (c.k1 + 1) (c.k2 + 1) p02.1 p12.1 <;>
    (simp; try ring)

def excAtom (q p qden : ℕ) (c : DistCut) (p02 p12 : ℕ × ℕ) : ℤ :=
  if inSBool c.op c.k1 c.k2 p02.1 p12.1 then
    if inFBool q c.op c.k1 c.k2 p02.2 p12.2 then -(qden : ℤ) else 0
  else
    if inFBool q c.op c.k1 c.k2 p02.2 p12.2 then -(p : ℤ) else (qden : ℤ) - (p : ℤ)

private lemma excAtom_eq (q p qden : ℕ) (c : DistCut) (p02 p12 : ℕ × ℕ) :
    excAtom q p qden c p02 p12 =
      (qden : ℤ) * (1 - (if inSBool c.op c.k1 c.k2 p02.1 p12.1 then (1 : ℤ) else 0) -
                        (if inFBool q c.op c.k1 c.k2 p02.2 p12.2 then (1 : ℤ) else 0)) +
      (p : ℤ) * ((if inSBool c.op c.k1 c.k2 p02.1 p12.1 then (1 : ℤ) else 0) - 1) := by
  unfold excAtom
  cases inSBool c.op c.k1 c.k2 p02.1 p12.1 <;>
    cases inFBool q c.op c.k1 c.k2 p02.2 p12.2 <;>
    (simp; try ring)

def expListEval (q p qden : ℕ) (cuts : List DistCut) (p01 p02 p12 : ℕ × ℕ) : ℤ :=
  cuts.foldl (fun acc c =>
    if c.ta == p01.1 && c.tb == p01.2 && cutValid q c then
      acc + (c.wt : ℤ) * expAtom p qden c p02 p12
    else acc) 0

def excListEval (q p qden : ℕ) (cuts : List DistCut) (p01 p02 p12 : ℕ × ℕ) : ℤ :=
  cuts.foldl (fun acc c =>
    if c.ta == p01.1 && c.tb == p01.2 && cutValid q c then
      acc + (c.wt : ℤ) * excAtom q p qden c p02 p12
    else acc) 0

/-- Complete pure-integer certificate for `N = 3` Layered-Ball Distance Flags. -/
structure DistCert (q p qden : ℕ) where
  outY : Array ℕ
  psdL : Array (Array ℤ)
  psdQ : Array (Array ℤ)
  expByPair : Array (List DistCut)
  excByPair : Array (List DistCut)

def rawVal {q p qden : ℕ} (cert : DistCert q p qden) (p01 p02 p12 : ℕ × ℕ) : ℤ :=
  let c01 := pairCode q p01.1 p01.2
  let c02 := pairCode q p02.1 p02.2
  let yTerm : ℤ := (cert.outY.getD c01 0 : ℤ) *
    (if p02.1 == 1 then (qden : ℤ) - (p : ℤ) else -(p : ℤ))
  let qTerm : ℤ := (cert.psdQ.getD c01 #[]).getD c02 0
  let eTerm : ℤ := expListEval q p qden (cert.expByPair.getD c01 []) p01 p02 p12
  let xTerm : ℤ := excListEval q p qden (cert.excByPair.getD c01 []) p01 p02 p12
  yTerm + qTerm + eTerm + xTerm

def revPair (p : ℕ × ℕ) : ℕ × ℕ := (p.2, p.1)

/-- Exact `S₃`-symmetrized certificate value on an ordered triple `(p01, p02, p12)`. -/
def symVal {q p qden : ℕ} (cert : DistCert q p qden) (p01 p02 p12 : ℕ × ℕ) : ℤ :=
  rawVal cert p01 p02 p12 +
  rawVal cert (revPair p01) p12 p02 +
  rawVal cert p02 p01 (revPair p12) +
  rawVal cert (revPair p02) (revPair p12) p01 +
  rawVal cert p12 (revPair p01) (revPair p02) +
  rawVal cert (revPair p12) (revPair p02) (revPair p01)

/-- Kernel-decidable check that `psdQ = psdLᵀ * psdL` on all valid pairs. -/
def checkPsdQ {q p qden : ℕ} (cert : DistCert q p qden) : Bool :=
  let vp := validPairs q
  vp.all fun p1 =>
    let c1 := pairCode q p1.1 p1.2
    vp.all fun p2 =>
      let c2 := pairCode q p2.1 p2.2
      (cert.psdQ.getD c1 #[]).getD c2 0 ==
        (List.range cert.psdL.size).foldl (fun acc r =>
          acc + (cert.psdL.getD r #[]).getD c1 0 * (cert.psdL.getD r #[]).getD c2 0) 0

/-- Symmetry-breaking filter: `p01` minimizes `pairCode` among all 6 oriented edges of the triple. -/
def isMinEdge (q : ℕ) (p01 p02 p12 : ℕ × ℕ) : Bool :=
  let c01 := pairCode q p01.1 p01.2
  Nat.ble c01 (pairCode q p01.2 p01.1) &&
  Nat.ble c01 (pairCode q p02.1 p02.2) &&
  Nat.ble c01 (pairCode q p02.2 p02.1) &&
  Nat.ble c01 (pairCode q p12.1 p12.2) &&
  Nat.ble c01 (pairCode q p12.2 p12.1)

/-- Per-pair slice of the certificate check (allows chunked kernel reduction by `p01`). -/
def checkPair {q p qden : ℕ} (cert : DistCert q p qden) (p01 : ℕ × ℕ) : Bool :=
  let vp := validPairs q
  vp.all fun p02 =>
    vp.all fun p12 =>
      !(validTripleBool p01 p02 p12 && isMinEdge q p01 p02 p12) ||
      isNegInt (symVal cert p01 p02 p12)

/-- List of symmetry-reduced outer pairs `(a, b) ∈ validPairs q` with `a ≤ b`. -/
def halfValidPairs (q : ℕ) : List (ℕ × ℕ) :=
  (validPairs q).filter fun p => Nat.ble p.1 p.2

/-- Full kernel-decidable check that `symVal < 0` on all symmetry-reduced valid distance triples. -/
def checkAllTriples {q p qden : ℕ} (cert : DistCert q p qden) : Bool :=
  (halfValidPairs q).all (checkPair cert)

lemma checkAllTriples_of_forall {q p qden : ℕ} (cert : DistCert q p qden)
    (h : ∀ p01 ∈ halfValidPairs q, checkPair cert p01 = true) :
    checkAllTriples cert = true :=
  List.all_eq_true.mpr h

private lemma foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℤ) (init : ℤ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring

private lemma foldl_range_eq_fin_sum (m : ℕ) (f : ℕ → ℤ) :
    (List.range m).foldl (fun acc r => acc + f r) 0 = ∑ r : Fin m, f r.val := by
  rw [foldl_add_eq_sum, zero_add]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Fin.sum_univ_castSucc]
    rfl

private lemma s_nonempty_of_wit {G : CH.Digraph} {n q : ℕ} (hq : 0 < q)
    (u v : Fin n) (c : DistCut)
    (hta : c.ta = distCap G n q u v) (htb : c.tb = distCap G n q v u)
    (hwit : witBool c.ta c.tb c.op c.k1 c.k2 = true) :
    (Finset.univ.filter (fun z : Fin n =>
      inSBool c.op c.k1 c.k2 (distCap G n q u z) (distCap G n q v z) = true)).Nonempty := by
  have huu : distCap G n q u u = 0 := (distCap_eq_zero_iff G hq u u).mpr rfl
  have hvv : distCap G n q v v = 0 := (distCap_eq_zero_iff G hq v v).mpr rfl
  rcases c with ⟨wt, ta, tb, op, k1, k2⟩
  dsimp only at hta htb hwit ⊢
  match op with
  | 0 =>
    refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩⟩
    simp [inSBool, huu]
  | 1 =>
    refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩⟩
    simp [inSBool, hvv]
  | 2 =>
    refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩⟩
    simp [inSBool, huu]
  | 3 =>
    simp only [witBool, Bool.or_eq_true, Nat.ble_eq] at hwit
    rcases hwit with hle | hle
    · refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩⟩
      simp only [inSBool, Bool.and_eq_true, Nat.ble_eq]
      exact ⟨by omega, by omega⟩
    · refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩⟩
      simp only [inSBool, Bool.and_eq_true, Nat.ble_eq]
      exact ⟨by omega, by omega⟩
  | op' + 4 =>
    simp [witBool] at hwit

private lemma sum_expListEval_nonneg {G : CH.Digraph} {n r q p qden : ℕ}
    (hq : 1 < q) (hloop : CH.Loopless G n) (hdeg : CH.MinOutdegreeAtLeast G n r)
    (hbound : p * n ≤ qden * r) (hnoq : ¬ CH.HasDirectedCycleAtMost G n q)
    (ih : ∀ m, m < n → 0 < m → ∀ (H : CH.Digraph) (r' : ℕ),
      CH.Loopless H m → CH.MinOutdegreeAtLeast H m r' → p * m ≤ qden * r' →
      CH.HasDirectedCycleAtMost H m q)
    (u v : Fin n) (cuts : List DistCut) :
    (0 : ℤ) ≤ ∑ z : Fin n,
      expListEval q p qden cuts
        (distCap G n q u v, distCap G n q v u)
        (distCap G n q u z, distCap G n q z u)
        (distCap G n q v z, distCap G n q z v) := by
  let p01 := (distCap G n q u v, distCap G n q v u)
  let term : DistCut → Fin n → ℤ := fun c z =>
    if c.ta == p01.1 && c.tb == p01.2 && cutValid q c then
      (c.wt : ℤ) * expAtom p qden c (distCap G n q u z, distCap G n q z u)
        (distCap G n q v z, distCap G n q z v)
    else 0
  have hfold : ∀ z : Fin n,
      expListEval q p qden cuts p01
        (distCap G n q u z, distCap G n q z u)
        (distCap G n q v z, distCap G n q z v) =
      (cuts.map (fun c => term c z)).sum := by
    intro z
    unfold expListEval
    have hstep : (fun acc c =>
        if c.ta == p01.1 && c.tb == p01.2 && cutValid q c then
          acc + (c.wt : ℤ) * expAtom p qden c (distCap G n q u z, distCap G n q z u)
            (distCap G n q v z, distCap G n q z v)
        else acc) = (fun acc c => acc + term c z) := by
      funext acc c
      dsimp only [term]
      split_ifs <;> ring
    rw [hstep, foldl_add_eq_sum, zero_add]
  rw [Finset.sum_congr rfl fun z _ => hfold z]
  clear hfold
  induction cuts with
  | nil => simp only [List.map_nil, List.sum_nil, Finset.sum_const_zero, le_rfl]
  | cons c cs ihc =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    refine add_nonneg ?_ ihc
    dsimp only [term]
    by_cases hcond : (c.ta == p01.1 && c.tb == p01.2 && cutValid q c) = true
    · simp only [hcond, ↓reduceIte, ← Finset.mul_sum]
      refine mul_nonneg (Nat.cast_nonneg c.wt) ?_
      simp only [Bool.and_eq_true, beq_iff_eq, cutValid, Nat.blt_eq] at hcond
      rcases hcond with ⟨⟨hta, htb⟩, ⟨_, _⟩, hwit⟩
      let S : Finset (Fin n) := Finset.univ.filter
        (fun z => inSBool c.op c.k1 c.k2 (distCap G n q u z) (distCap G n q v z) = true)
      let S_next : Finset (Fin n) := Finset.univ.filter
        (fun z => inSBool c.op (c.k1 + 1) (c.k2 + 1) (distCap G n q u z) (distCap G n q v z) = true)
      have hSne : S.Nonempty := s_nonempty_of_wit (by omega) u v c hta htb hwit
      have hSsub : S ⊆ S_next := by
        intro z hz
        simp only [S, S_next, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        rcases c with ⟨_, _, _, op, k1, k2⟩
        dsimp only at hz ⊢
        match op with
        | 0 => simp only [inSBool, Nat.ble_eq] at hz ⊢; omega
        | 1 => simp only [inSBool, Nat.ble_eq] at hz ⊢; omega
        | 2 => simp only [inSBool, Bool.or_eq_true, Nat.ble_eq] at hz ⊢; omega
        | 3 => simp only [inSBool, Bool.and_eq_true, Nat.ble_eq] at hz ⊢; omega
        | op' + 4 => simp [inSBool] at hz
      have hstepS : ∀ x ∈ S, ∀ y : Fin n, G x.val y.val = true → y ∈ S_next := by
        intro x hx y hxy
        have hdxy : distCap G n q x y = 1 := (distCap_eq_one_iff hq hloop x y).mpr hxy
        have htri_u := distCap_triangle G n q u x y
        have htri_v := distCap_triangle G n q v x y
        simp only [S, S_next, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rcases c with ⟨_, _, _, op, k1, k2⟩
        dsimp only at hx ⊢
        match op with
        | 0 => simp only [inSBool, Nat.ble_eq] at hx ⊢; omega
        | 1 => simp only [inSBool, Nat.ble_eq] at hx ⊢; omega
        | 2 => simp only [inSBool, Bool.or_eq_true, Nat.ble_eq] at hx ⊢; omega
        | 3 => simp only [inSBool, Bool.and_eq_true, Nat.ble_eq] at hx ⊢; omega
        | op' + 4 => simp [inSBool] at hx
      have hge := finite_expansion_nonneg hloop hdeg hbound hnoq ih hSne hSsub hstepS
      have hsum_eq : ∑ z : Fin n,
          expAtom p qden c (distCap G n q u z, distCap G n q z u)
            (distCap G n q v z, distCap G n q z v) =
          (qden : ℤ) * ((S_next.card : ℤ) - (S.card : ℤ)) +
          (p : ℤ) * ((S.card : ℤ) - (n : ℤ)) := by
        simp_rw [expAtom_eq]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
          Finset.sum_boole, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, S, S_next]
      rw [hsum_eq]
      exact hge
    · simp [hcond]

private lemma sum_excListEval_nonneg {G : CH.Digraph} {n r q p qden : ℕ}
    (hq : 1 < q) (hloop : CH.Loopless G n) (hdeg : CH.MinOutdegreeAtLeast G n r)
    (hbound : p * n ≤ qden * r) (hnoq : ¬ CH.HasDirectedCycleAtMost G n q)
    (ih : ∀ m, m < n → 0 < m → ∀ (H : CH.Digraph) (r' : ℕ),
      CH.Loopless H m → CH.MinOutdegreeAtLeast H m r' → p * m ≤ qden * r' →
      CH.HasDirectedCycleAtMost H m q)
    (u v : Fin n) (cuts : List DistCut) :
    (0 : ℤ) ≤ ∑ z : Fin n,
      excListEval q p qden cuts
        (distCap G n q u v, distCap G n q v u)
        (distCap G n q u z, distCap G n q z u)
        (distCap G n q v z, distCap G n q z v) := by
  let p01 := (distCap G n q u v, distCap G n q v u)
  let term : DistCut → Fin n → ℤ := fun c z =>
    if c.ta == p01.1 && c.tb == p01.2 && cutValid q c then
      (c.wt : ℤ) * excAtom q p qden c (distCap G n q u z, distCap G n q z u)
        (distCap G n q v z, distCap G n q z v)
    else 0
  have hfold : ∀ z : Fin n,
      excListEval q p qden cuts p01
        (distCap G n q u z, distCap G n q z u)
        (distCap G n q v z, distCap G n q z v) =
      (cuts.map (fun c => term c z)).sum := by
    intro z
    unfold excListEval
    have hstep : (fun acc c =>
        if c.ta == p01.1 && c.tb == p01.2 && cutValid q c then
          acc + (c.wt : ℤ) * excAtom q p qden c (distCap G n q u z, distCap G n q z u)
            (distCap G n q v z, distCap G n q z v)
        else acc) = (fun acc c => acc + term c z) := by
      funext acc c
      dsimp only [term]
      split_ifs <;> ring
    rw [hstep, foldl_add_eq_sum, zero_add]
  rw [Finset.sum_congr rfl fun z _ => hfold z]
  clear hfold
  induction cuts with
  | nil => simp only [List.map_nil, List.sum_nil, Finset.sum_const_zero, le_rfl]
  | cons c cs ihc =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    refine add_nonneg ?_ ihc
    dsimp only [term]
    by_cases hcond : (c.ta == p01.1 && c.tb == p01.2 && cutValid q c) = true
    · simp only [hcond, ↓reduceIte, ← Finset.mul_sum]
      refine mul_nonneg (Nat.cast_nonneg c.wt) ?_
      simp only [Bool.and_eq_true, beq_iff_eq, cutValid, Nat.blt_eq] at hcond
      rcases hcond with ⟨⟨hta, htb⟩, ⟨hk1, hk2⟩, hwit⟩
      let S : Finset (Fin n) := Finset.univ.filter
        (fun z => inSBool c.op c.k1 c.k2 (distCap G n q u z) (distCap G n q v z) = true)
      let F : Finset (Fin n) := Finset.univ.filter
        (fun z => inFBool q c.op c.k1 c.k2 (distCap G n q z u) (distCap G n q z v) = true)
      have hSne : S.Nonempty := s_nonempty_of_wit (by omega) u v c hta htb hwit
      have hno_close : ∀ x ∈ S, ∀ y ∈ F, ¬ (distCap G n q x y ≤ 1) := by
        intro x hx y hy hdxy
        have hbad : ∀ (w : Fin n) (k : ℕ), k < q →
            distCap G n q w x ≤ k → 1 ≤ distCap G n q y w → distCap G n q y w ≤ q - 1 - k → False := by
          intro w k hk hwx hyw1 hyw2
          have hne : w ≠ y := by
            intro heq; subst heq
            have := (distCap_eq_zero_iff G (q := q) (by omega) w w).mpr rfl; omega
          have htri := distCap_triangle G n q w x y
          have hgirth := distCap_girth (by omega) hloop hnoq hne
          omega
        simp only [S, F, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        rcases c with ⟨_, _, _, op, k1, k2⟩
        dsimp only at hk1 hk2 hx hy
        match op with
        | 0 =>
          simp only [inSBool, inFBool, Bool.and_eq_true, Nat.ble_eq] at hx hy
          exact hbad u k1 hk1 hx hy.1 hy.2
        | 1 =>
          simp only [inSBool, inFBool, Bool.and_eq_true, Nat.ble_eq] at hx hy
          exact hbad v k2 hk2 hx hy.1 hy.2
        | 2 =>
          simp only [inSBool, inFBool, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at hx hy
          rcases hx with hx1 | hx2
          · exact hbad u k1 hk1 hx1 hy.1.1.1 hy.1.1.2
          · exact hbad v k2 hk2 hx2 hy.1.2 hy.2
        | 3 =>
          simp only [inSBool, inFBool, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at hx hy
          rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hbad u k1 hk1 hx.1 h1 h2
          · exact hbad v k2 hk2 hx.2 h1 h2
        | op' + 4 =>
          simp [inSBool] at hx
      have hdisjSF : Disjoint S F := by
        rw [Finset.disjoint_left]
        intro x hxS hxF
        have hxx : distCap G n q x x = 0 := (distCap_eq_zero_iff G (q := q) (by omega) x x).mpr rfl
        exact hno_close x hxS x hxF (by omega)
      have hnoedge : ∀ x ∈ S, ∀ y ∈ F, G x.val y.val = false := by
        intro x hxS y hyF
        cases hxy : G x.val y.val with
        | false => rfl
        | true =>
          have hdxy : distCap G n q x y = 1 := (distCap_eq_one_iff hq hloop x y).mpr hxy
          exact (hno_close x hxS y hyF (by omega)).elim
      have hge := finite_exclusion_nonneg hloop hdeg hbound hnoq ih hSne hdisjSF hnoedge
      have hsum_eq : ∑ z : Fin n,
          excAtom q p qden c (distCap G n q u z, distCap G n q z u)
            (distCap G n q v z, distCap G n q z v) =
          (qden : ℤ) * ((n : ℤ) - (S.card : ℤ) - (F.card : ℤ)) +
          (p : ℤ) * ((S.card : ℤ) - (n : ℤ)) := by
        simp_rw [excAtom_eq]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
          Finset.sum_boole, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, S, F]
      rw [hsum_eq]
      exact hge
    · simp [hcond]

/-- **Master Exact Finite-`n` Theorem for `N = 3` Layered-Ball Distance Flag Algebras.**
Given any certificate `cert : DistCert q p qden` (`q ≥ 2`) passing the two pure-kernel
Boolean checks `checkPsdQ cert = true` and `checkAllTriples cert = true`, every finite
loopless digraph on `n ≥ 1` vertices with `CH.MinOutdegreeAtLeast G n r` and
`p * n ≤ qden * r` contains a directed cycle of length at most `q`. -/
theorem ch_of_distCert {q p qden : ℕ} (hq : 1 < q)
    (cert : DistCert q p qden)
    (hpsd : checkPsdQ cert = true)
    (htri : checkAllTriples cert = true) :
    ∀ {n r : ℕ} (G : CH.Digraph),
      0 < n → CH.Loopless G n → CH.MinOutdegreeAtLeast G n r → p * n ≤ qden * r →
      CH.HasDirectedCycleAtMost G n q := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro r G hn hloop hdeg hbound
    by_contra hnoq
    let P : Fin n → Fin n → ℕ × ℕ := fun u v => (distCap G n q u v, distCap G n q v u)
    have hP_valid : ∀ u v : Fin n, P u v ∈ validPairs q := by
      intro u v
      apply mem_validPairs
      simp only [validPairBool, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq]
      refine ⟨⟨distCap_le_q G n q u v, distCap_le_q G n q v u⟩, ?_⟩
      by_cases huv : u = v
      · subst huv
        have h0 := (distCap_eq_zero_iff G (q := q) (by omega) u u).mpr rfl
        exact Or.inl ⟨h0, h0⟩
      · have h1 := mt (distCap_eq_zero_iff G (q := q) (by omega) u v).mp huv
        have h2 := mt (distCap_eq_zero_iff G (q := q) (by omega) v u).mp (Ne.symm huv)
        have hg := distCap_girth (by omega) hloop hnoq huv
        exact Or.inr ⟨⟨by omega, by omega⟩, hg⟩
    have hT_valid : ∀ u v z : Fin n, validTripleBool (P u v) (P u z) (P v z) = true := by
      intro u v z
      simp only [validTripleBool, Bool.and_eq_true, Nat.ble_eq, P]
      exact ⟨⟨⟨⟨⟨distCap_triangle G n q u z v, distCap_triangle G n q v z u⟩,
                 distCap_triangle G n q u v z⟩, distCap_triangle G n q z v u⟩,
               distCap_triangle G n q v u z⟩, distCap_triangle G n q z u v⟩
    have hraw_nonneg : (0 : ℤ) ≤ ∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n,
        rawVal cert (P u v) (P u z) (P v z) := by
      have hsplit : ∀ u v z : Fin n,
          rawVal cert (P u v) (P u z) (P v z) =
          ((cert.outY.getD (pairCode q (P u v).1 (P u v).2) 0 : ℤ) *
            (if (P u z).1 == 1 then (qden : ℤ) - (p : ℤ) else -(p : ℤ))) +
          ((cert.psdQ.getD (pairCode q (P u v).1 (P u v).2) #[]).getD
            (pairCode q (P u z).1 (P u z).2) 0) +
          expListEval q p qden (cert.expByPair.getD (pairCode q (P u v).1 (P u v).2) [])
            (P u v) (P u z) (P v z) +
          excListEval q p qden (cert.excByPair.getD (pairCode q (P u v).1 (P u v).2) [])
            (P u v) (P u z) (P v z) := fun _ _ _ => rfl
      simp_rw [hsplit]
      simp only [Finset.sum_add_distrib]
      refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
      · refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_
        rw [← Finset.mul_sum]
        refine mul_nonneg (Nat.cast_nonneg _) ?_
        have hsum_deg : ∑ z : Fin n, (if (P u z).1 == 1 then (qden : ℤ) - (p : ℤ) else -(p : ℤ)) =
            (qden : ℤ) * (outDegIn G Finset.univ u : ℤ) - (p : ℤ) * (n : ℤ) := by
          have hrew : ∀ z : Fin n,
              (if (P u z).1 == 1 then (qden : ℤ) - (p : ℤ) else -(p : ℤ)) =
              (qden : ℤ) * (if (P u z).1 == 1 then (1 : ℤ) else 0) - (p : ℤ) := by
            intro z; cases (P u z).1 == 1 <;> simp
          simp_rw [hrew]
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_comm (n : ℤ) (p : ℤ)]
          congr 2
          have hfilter : (Finset.univ.filter (fun z : Fin n => (P u z).1 == 1)) =
              (Finset.univ.filter (fun z : Fin n => G u.val z.val = true)) := by
            ext z
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq, P]
            exact distCap_eq_one_iff hq hloop u z
          rw [Finset.sum_boole, hfilter]
          rfl
        rw [hsum_deg]
        have hdu := outDeg_ge_of_minOutdegree hdeg u
        have h1 : p * n ≤ qden * outDegIn G Finset.univ u :=
          le_trans hbound (Nat.mul_le_mul_left qden hdu)
        zify at h1
        linarith
      · refine Finset.sum_nonneg fun u _ => ?_
        have hQ_eq : ∀ v z : Fin n,
            (cert.psdQ.getD (pairCode q (P u v).1 (P u v).2) #[]).getD
              (pairCode q (P u z).1 (P u z).2) 0 =
            ∑ ri : Fin cert.psdL.size,
              (cert.psdL.getD ri.val #[]).getD (pairCode q (P u v).1 (P u v).2) 0 *
              (cert.psdL.getD ri.val #[]).getD (pairCode q (P u z).1 (P u z).2) 0 := by
          intro v z
          unfold checkPsdQ at hpsd
          rw [List.all_eq_true] at hpsd
          have h1 := hpsd (P u v) (hP_valid u v)
          rw [List.all_eq_true] at h1
          have h2 := h1 (P u z) (hP_valid u z)
          rw [beq_iff_eq] at h2
          rw [h2, foldl_range_eq_fin_sum]
        simp_rw [hQ_eq]
        rw [Finset.sum_comm]
        have hswap : (∑ z : Fin n, ∑ v : Fin n, ∑ ri : Fin cert.psdL.size,
            (cert.psdL.getD ri.val #[]).getD (pairCode q (P u v).1 (P u v).2) 0 *
            (cert.psdL.getD ri.val #[]).getD (pairCode q (P u z).1 (P u z).2) 0) =
            ∑ ri : Fin cert.psdL.size,
              (∑ v : Fin n, (cert.psdL.getD ri.val #[]).getD (pairCode q (P u v).1 (P u v).2) 0) *
              (∑ z : Fin n, (cert.psdL.getD ri.val #[]).getD (pairCode q (P u z).1 (P u z).2) 0) := by
          calc ∑ z : Fin n, ∑ v : Fin n, ∑ ri : Fin cert.psdL.size,
                (cert.psdL.getD ri.val #[]).getD (pairCode q (P u v).1 (P u v).2) 0 *
                (cert.psdL.getD ri.val #[]).getD (pairCode q (P u z).1 (P u z).2) 0
              = ∑ z : Fin n, ∑ ri : Fin cert.psdL.size, ∑ v : Fin n,
                (cert.psdL.getD ri.val #[]).getD (pairCode q (P u v).1 (P u v).2) 0 *
                (cert.psdL.getD ri.val #[]).getD (pairCode q (P u z).1 (P u z).2) 0 := by
                refine Finset.sum_congr rfl fun z _ => Finset.sum_comm
            _ = ∑ ri : Fin cert.psdL.size, ∑ z : Fin n, ∑ v : Fin n,
                (cert.psdL.getD ri.val #[]).getD (pairCode q (P u v).1 (P u v).2) 0 *
                (cert.psdL.getD ri.val #[]).getD (pairCode q (P u z).1 (P u z).2) 0 :=
                Finset.sum_comm
            _ = ∑ ri : Fin cert.psdL.size,
                (∑ v : Fin n, (cert.psdL.getD ri.val #[]).getD (pairCode q (P u v).1 (P u v).2) 0) *
                (∑ z : Fin n, (cert.psdL.getD ri.val #[]).getD (pairCode q (P u z).1 (P u z).2) 0) := by
                refine Finset.sum_congr rfl fun ri _ => ?_
                rw [Finset.sum_mul_sum, Finset.sum_comm]
        rw [hswap]
        refine Finset.sum_nonneg fun ri _ => mul_self_nonneg _
      · exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
          sum_expListEval_nonneg hq hloop hdeg hbound hnoq
            (fun m hm hmpos H r' hl hd hb => ih m hm H hmpos hl hd hb) u v _
      · exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
          sum_excListEval_nonneg hq hloop hdeg hbound hnoq
            (fun m hm hmpos H r' hl hd hb => ih m hm H hmpos hl hd hb) u v _
    have hsym_sum : (∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n,
        symVal cert (P u v) (P u z) (P v z)) =
        6 * (∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n,
          rawVal cert (P u v) (P u z) (P v z)) := by
      let f : Fin n → Fin n → Fin n → ℤ := fun a b c => rawVal cert (P a b) (P a c) (P b c)
      have hf : ∀ u v z : Fin n, symVal cert (P u v) (P u z) (P v z) =
          f u v z + f v u z + f u z v + f z u v + f v z u + f z v u := fun _ _ _ => rfl
      simp_rw [hf]
      simp only [Finset.sum_add_distrib]
      have h_uvz : (∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n, f v u z) =
          ∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n, f u v z := Finset.sum_comm
      have h_uzv : (∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n, f u z v) =
          ∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n, f u v z :=
        Finset.sum_congr rfl fun u _ => Finset.sum_comm
      have h_zuv : (∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n, f z u v) =
          ∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n, f u v z := by
        calc ∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n, f z u v
            = ∑ u : Fin n, ∑ z : Fin n, ∑ v : Fin n, f z u v :=
              Finset.sum_congr rfl fun u _ => Finset.sum_comm
          _ = ∑ z : Fin n, ∑ u : Fin n, ∑ v : Fin n, f z u v := Finset.sum_comm
      have h_vzu : (∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n, f v z u) =
          ∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n, f u v z := by
        calc ∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n, f v z u
            = ∑ v : Fin n, ∑ u : Fin n, ∑ z : Fin n, f v z u := Finset.sum_comm
          _ = ∑ v : Fin n, ∑ z : Fin n, ∑ u : Fin n, f v z u :=
              Finset.sum_congr rfl fun v _ => Finset.sum_comm
      have h_zvu : (∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n, f z v u) =
          ∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n, f u v z := by
        calc ∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n, f z v u
            = ∑ u : Fin n, ∑ z : Fin n, ∑ v : Fin n, f z v u :=
              Finset.sum_congr rfl fun u _ => Finset.sum_comm
          _ = ∑ z : Fin n, ∑ u : Fin n, ∑ v : Fin n, f z v u := Finset.sum_comm
          _ = ∑ z : Fin n, ∑ v : Fin n, ∑ u : Fin n, f z v u :=
              Finset.sum_congr rfl fun z _ => Finset.sum_comm
      rw [h_uvz, h_uzv, h_zuv, h_vzu, h_zvu]
      ring
    have hterm_neg : ∀ u v z : Fin n, symVal cert (P u v) (P u z) (P v z) < 0 := by
      have hmin_neg : ∀ a b d : Fin n,
          isMinEdge q (P a b) (P a d) (P b d) = true →
          symVal cert (P a b) (P a d) (P b d) < 0 := by
        intro a b d hmin
        have hab_le : Nat.ble (P a b).1 (P a b).2 = true := by
          simp only [isMinEdge, Bool.and_eq_true, Nat.ble_eq, pairCode] at hmin ⊢
          have hcode : (P a b).1 * (q + 1) + (P a b).2 ≤ (P a b).2 * (q + 1) + (P a b).1 :=
            hmin.1.1.1.1
          have hmul : (P a b).1 * q ≤ (P a b).2 * q := by linarith
          exact Nat.le_of_mul_le_mul_right hmul (by omega)
        have hmem_half : P a b ∈ halfValidPairs q :=
          List.mem_filter.mpr ⟨hP_valid a b, hab_le⟩
        unfold checkAllTriples at htri
        rw [List.all_eq_true] at htri
        have hcp := htri (P a b) hmem_half
        unfold checkPair at hcp
        rw [List.all_eq_true] at hcp
        have h2 := hcp (P a d) (hP_valid a d)
        rw [List.all_eq_true] at h2
        have h3 := h2 (P b d) (hP_valid b d)
        simp only [Bool.or_eq_true, Bool.not_eq_true'] at h3
        rcases h3 with hfalse | hneg
        · rw [hT_valid a b d, hmin] at hfalse; exact Bool.noConfusion hfalse
        · exact lt_zero_of_isNegInt hneg
      intro u v z
      let f : Fin n → Fin n → Fin n → ℤ := fun a b c => rawVal cert (P a b) (P a c) (P b c)
      let c : Fin n → Fin n → ℕ := fun x y => pairCode q (P x y).1 (P x y).2
      have hpick : ∃ a b d : Fin n,
          symVal cert (P u v) (P u z) (P v z) = symVal cert (P a b) (P a d) (P b d) ∧
          isMinEdge q (P a b) (P a d) (P b d) = true := by
        have hle_min : ∀ x₁ x₂ x₃ x₄ x₅ x₆ : ℕ,
            (x₁ ≤ x₂ ∧ x₁ ≤ x₃ ∧ x₁ ≤ x₄ ∧ x₁ ≤ x₅ ∧ x₁ ≤ x₆) ∨
            (x₂ ≤ x₁ ∧ x₂ ≤ x₃ ∧ x₂ ≤ x₄ ∧ x₂ ≤ x₅ ∧ x₂ ≤ x₆) ∨
            (x₃ ≤ x₁ ∧ x₃ ≤ x₂ ∧ x₃ ≤ x₄ ∧ x₃ ≤ x₅ ∧ x₃ ≤ x₆) ∨
            (x₄ ≤ x₁ ∧ x₄ ≤ x₂ ∧ x₄ ≤ x₃ ∧ x₄ ≤ x₅ ∧ x₄ ≤ x₆) ∨
            (x₅ ≤ x₁ ∧ x₅ ≤ x₂ ∧ x₅ ≤ x₃ ∧ x₅ ≤ x₄ ∧ x₅ ≤ x₆) ∨
            (x₆ ≤ x₁ ∧ x₆ ≤ x₂ ∧ x₆ ≤ x₃ ∧ x₆ ≤ x₄ ∧ x₆ ≤ x₅) := by
          intro x₁ x₂ x₃ x₄ x₅ x₆
          let m := min (min (min x₁ x₂) (min x₃ x₄)) (min x₅ x₆)
          have h1 : m ≤ x₁ := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
          have h2 : m ≤ x₂ := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
          have h3 : m ≤ x₃ := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
          have h4 : m ≤ x₄ := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
          have h5 : m ≤ x₅ := le_trans (min_le_right _ _) (min_le_left _ _)
          have h6 : m ≤ x₆ := le_trans (min_le_right _ _) (min_le_right _ _)
          rcases min_choice (min (min x₁ x₂) (min x₃ x₄)) (min x₅ x₆) with hm | hm
          · rcases min_choice (min x₁ x₂) (min x₃ x₄) with ha | ha
            · rcases min_choice x₁ x₂ with hb | hb
              · left; rw [← hb, ← ha, ← hm]; exact ⟨h2, h3, h4, h5, h6⟩
              · right; left; rw [← hb, ← ha, ← hm]; exact ⟨h1, h3, h4, h5, h6⟩
            · rcases min_choice x₃ x₄ with hb | hb
              · right; right; left; rw [← hb, ← ha, ← hm]; exact ⟨h1, h2, h4, h5, h6⟩
              · right; right; right; left; rw [← hb, ← ha, ← hm]; exact ⟨h1, h2, h3, h5, h6⟩
          · rcases min_choice x₅ x₆ with hb | hb
            · right; right; right; right; left; rw [← hb, ← hm]; exact ⟨h1, h2, h3, h4, h6⟩
            · right; right; right; right; right; rw [← hb, ← hm]; exact ⟨h1, h2, h3, h4, h5⟩
        have hsym_eq : ∀ a b d : Fin n, symVal cert (P a b) (P a d) (P b d) =
            f a b d + f b a d + f a d b + f d a b + f b d a + f d b a := fun _ _ _ => rfl
        rcases hle_min (c u v) (c v u) (c u z) (c z u) (c v z) (c z v) with
          h | h | h | h | h | h
        · refine ⟨u, v, z, rfl, ?_⟩
          simp only [isMinEdge, Bool.and_eq_true, Nat.ble_eq]; exact ⟨⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2.1⟩, h.2.2.2.2⟩
        · refine ⟨v, u, z, by rw [hsym_eq, hsym_eq]; ring, ?_⟩
          simp only [isMinEdge, Bool.and_eq_true, Nat.ble_eq]; exact ⟨⟨⟨⟨h.1, h.2.2.2.1⟩, h.2.2.2.2⟩, h.2.1⟩, h.2.2.1⟩
        · refine ⟨u, z, v, by rw [hsym_eq, hsym_eq]; ring, ?_⟩
          simp only [isMinEdge, Bool.and_eq_true, Nat.ble_eq]; exact ⟨⟨⟨⟨h.2.2.1, h.1⟩, h.2.1⟩, h.2.2.2.2⟩, h.2.2.2.1⟩
        · refine ⟨z, u, v, by rw [hsym_eq, hsym_eq]; ring, ?_⟩
          simp only [isMinEdge, Bool.and_eq_true, Nat.ble_eq]; exact ⟨⟨⟨⟨h.2.2.1, h.2.2.2.2⟩, h.2.2.2.1⟩, h.1⟩, h.2.1⟩
        · refine ⟨v, z, u, by rw [hsym_eq, hsym_eq]; ring, ?_⟩
          simp only [isMinEdge, Bool.and_eq_true, Nat.ble_eq]; exact ⟨⟨⟨⟨h.2.2.2.2, h.2.1⟩, h.1⟩, h.2.2.2.1⟩, h.2.2.1⟩
        · refine ⟨z, v, u, by rw [hsym_eq, hsym_eq]; ring, ?_⟩
          simp only [isMinEdge, Bool.and_eq_true, Nat.ble_eq]; exact ⟨⟨⟨⟨h.2.2.2.2, h.2.2.2.1⟩, h.2.2.1⟩, h.2.1⟩, h.1⟩
      obtain ⟨a, b, d, heq, hmin⟩ := hpick
      rw [heq]
      exact hmin_neg a b d hmin
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hsum_neg : ∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n,
        symVal cert (P u v) (P u z) (P v z) < 0 := by
      have h1 : ∀ u ∈ (Finset.univ : Finset (Fin n)),
          ∑ v : Fin n, ∑ z : Fin n, symVal cert (P u v) (P u z) (P v z) < 0 := by
        intro u _
        have h2 : ∀ v ∈ (Finset.univ : Finset (Fin n)),
            ∑ z : Fin n, symVal cert (P u v) (P u z) (P v z) < 0 := by
          intro v _
          have := Finset.sum_lt_sum_of_nonempty hne
            (f := fun z : Fin n => symVal cert (P u v) (P u z) (P v z))
            (g := fun _ => (0 : ℤ)) (fun z _ => hterm_neg u v z)
          simpa using this
        have := Finset.sum_lt_sum_of_nonempty hne
          (f := fun v : Fin n => ∑ z : Fin n, symVal cert (P u v) (P u z) (P v z))
          (g := fun _ => (0 : ℤ)) h2
        simpa using this
      have := Finset.sum_lt_sum_of_nonempty hne
        (f := fun u : Fin n => ∑ v : Fin n, ∑ z : Fin n, symVal cert (P u v) (P u z) (P v z))
        (g := fun _ => (0 : ℤ)) h1
      simpa using this
    linarith

end LeanCH.DistFlagN3
