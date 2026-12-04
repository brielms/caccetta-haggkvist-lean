import LeanCH.BR.CH.Conjecture
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

/-!
# Exact Finite-`n` Zero-Blowup Layered-Ball Distance Flag-Algebra Engine (`N = 4`, `q = 4`)

Proves `CH.HasDirectedCycleAtMost G n 4` for arbitrary finite loopless digraphs `G`
on `n ≥ 1` vertices with `CH.MinOutdegreeAtLeast G n r` and `p * n ≤ qden * r`
directly by strong induction on `n` — with **zero** blow-up, **zero** edge deletion,
**zero** `o(1)` error, and **zero** `native_decide`.

Upgrade over `N = 3`:
1. Full `(Fin n)⁴` sum with exact zero-blowup diagonal `(0, 0)` handling.
2. Three integer SOS blocks: `t = 1` (`11 × 11`) plus the two dominant `t = 2` blocks
   `t2_1_4` (`78 × 78`) and `t2_2_3` (`95 × 95`).
3. Pair-conditioned inductive cuts combining BOTH out-balls `B_k^+(r) = {x : d(r, x) ≤ k}`
   AND **co-in-balls `C_k^-(r) = {x : d(x, r) ≥ k}`** via `single / Or / And`.
4. 3-vertex-conditioned inductive cuts on `(u, v, w)` where `w` also serves as an exact
   nonemptiness witness for `And(B_{k1}^+(u), B_{k2}^+(v))`.
5. Pure-kernel `S₄` symmetry-reduced check (`isMinQuad4`) over all `46,916` zero-blowup quads.
-/

namespace LeanCH.DistFlagN4

open Finset

/-! ### 1. Directed Walks, Simple Cycles, and Truncated Shortest-Path Distance -/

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
  | zero => rw [Nat.add_zero]; exact h2 ▸ h1
  | succ k₂ ih =>
    rcases h2 with h2 | ⟨x, hx, hxv⟩
    · exact Or.inl (ih h2)
    · exact Or.inr ⟨x, ih hx, hxv⟩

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
    | cons _ _ => exact h2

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
    | cons _ _ => exact ih

lemma getLastD_map {α β : Type*} (f : α → β) (a : α) (l : List α) :
    (l.map f).getLastD (f a) = f (l.getLastD a) := by
  induction l generalizing a with
  | nil => rfl
  | cons b bs ih =>
    cases bs with
    | nil => rfl
    | cons _ _ => simpa only [List.map_cons, List.getLastD_cons] using ih b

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
      rw [h1, ih hpos]; rfl

theorem closed_walk_has_cycle {G : CH.Digraph} {n : ℕ}
    (hloop : CH.Loopless G n) :
    ∀ (L : ℕ) (u : Fin n) (l : List ℕ),
      l.length = L → PosWalk G n u u l →
      CH.HasDirectedCycleAtMost G n L := by
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
    intro u l hlen ⟨hne_l, hlt, hedges, hlast⟩
    have hLpos : 0 < L := by rw [← hlen]; exact List.length_pos_of_ne_nil hne_l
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
        congr 1; rw [show (l.take (L - 1)).length = L - 1 from hwlen]; omega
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
        rw [hlast] at this; simpa [hlen] using this.symm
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
          · rw [getLastD_eq_getElem (by omega)]; simp [l', hl'_len, hwi]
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
    · have hs := (Nat.find_spec h).2; rw [h0] at hs; exact hs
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
      rintro rfl; rw [hloop u.val u.isLt] at hedge; exact Bool.noConfusion hedge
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
  · have hq := distCap_le_q G n q u v; omega

lemma distCap_girth {G : CH.Digraph} {n q : ℕ} (hq : 0 < q)
    (hloop : CH.Loopless G n) (hnoq : ¬ CH.HasDirectedCycleAtMost G n q)
    {u v : Fin n} (hne : u ≠ v) :
    q + 1 ≤ distCap G n q u v + distCap G n q v u := by
  by_contra hlt
  have hle : distCap G n q u v + distCap G n q v u ≤ q := by omega
  have h1pos : 1 ≤ distCap G n q u v := by have := mt (distCap_eq_zero_iff G hq u v).mp hne; omega
  have h2pos : 1 ≤ distCap G n q v u := by have := mt (distCap_eq_zero_iff G hq v u).mp hne.symm; omega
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
    intro i hi; simp only [H, hi, ↓reduceDIte]; exact hloop _ (e ⟨i, hi⟩).val.isLt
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
      · intro a _ b _ hab; exact e.injective (Subtype.ext hab)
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
            exact List.mem_cons_of_mem a (by rw [getLastD_eq_getElem (by simp)]; exact List.getElem_mem _)
        exact hlt _ this
      exact hmap_edge _ _ hlast_lt ha_lt hlast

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
        Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hcard_eq : N_in.card + N_out.card = N_all.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hNout_sub : N_out ⊆ S_next \ S := by
      intro y hy
      rcases Finset.mem_sdiff.mp hy with ⟨hyall, hynotS⟩
      exact Finset.mem_sdiff.mpr ⟨hstep x hxS y (Finset.mem_filter.mp hyall).2, hynotS⟩
    have hdiff_ge : N_out.card ≤ S_next.card - S.card := by
      rw [← Finset.card_sdiff_of_subset hSsub]; exact Finset.card_le_card hNout_sub
    have hS_le_Sn : S.card ≤ S_next.card := Finset.card_le_card hSsub
    have hNall_ge : r ≤ N_all.card := outDeg_ge_of_minOutdegree hdeg x
    have h1 : p * n ≤ qden * N_all.card := le_trans hbound (Nat.mul_le_mul_left qden hNall_ge)
    have h2 : qden * N_in.card ≤ p * S.card := hlow
    have h3 : qden * N_out.card ≤ qden * (S_next.card - S.card) := Nat.mul_le_mul_left qden hdiff_ge
    zify [hS_le_Sn] at h1 h2 h3 hcard_eq
    nlinarith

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
    intro x hx; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hdisjSF hx⟩
  have hstep : ∀ x ∈ S, ∀ y : Fin n, G x.val y.val = true → y ∈ S_next := by
    intro x hx y hxy
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun hyF => ?_⟩
    rw [hnoedge x hx y hyF] at hxy; exact Bool.noConfusion hxy
  have hexp := finite_expansion_nonneg hloop hdeg hbound hnoq ih hSne hSsub hstep
  have hFcard : S_next.card = n - F.card := by
    simp only [S_next, Finset.card_sdiff_of_subset (Finset.subset_univ F),
      Finset.card_univ, Fintype.card_fin]
  have hFle : F.card ≤ n := by simpa using Finset.card_le_univ F
  zify [hFle] at hFcard
  rw [hFcard] at hexp
  have heq : (qden : ℤ) * ((n : ℤ) - (F.card : ℤ) - (S.card : ℤ)) + (p : ℤ) * ((S.card : ℤ) - (n : ℤ)) =
      (qden : ℤ) * ((n : ℤ) - (S.card : ℤ) - (F.card : ℤ)) + (p : ℤ) * ((S.card : ℤ) - (n : ℤ)) := by ring
  linarith

/-! ### 3. Pure-Integer `N = 4`, `q = 4` Zero-Blowup Certificate Structures & Evaluators -/

def isNegInt : ℤ → Bool
  | Int.negSucc _ => true
  | Int.ofNat _ => false

lemma lt_zero_of_isNegInt {x : ℤ} (h : isNegInt x = true) : x < 0 := by
  cases x with
  | ofNat _ => simp [isNegInt] at h
  | negSucc _ => exact Int.negSucc_lt_zero _

/-- Valid truncated distance pair `(a, b)` for `q = 4` (`11` valid pairs incl. `(0, 0)`). -/
def validPairBool4 (a b : ℕ) : Bool :=
  Nat.ble a 4 && Nat.ble b 4 &&
    ((a == 0 && b == 0) || (Nat.ble 1 a && Nat.ble 1 b && Nat.ble 5 (a + b)))

/-- Flat pair code `a * 5 + b ∈ {0..24}`. -/
@[inline] def pairCode4 (p : ℕ × ℕ) : ℕ := p.1 * 5 + p.2

@[inline] def revPair (p : ℕ × ℕ) : ℕ × ℕ := (p.2, p.1)

/-- Compact index `0..10` for the 11 valid `q = 4` pairs (else `11`). -/
def pairId4 (p : ℕ × ℕ) : ℕ :=
  match p.1, p.2 with
  | 0, 0 => 0
  | 1, 4 => 1
  | 2, 3 => 2
  | 2, 4 => 3
  | 3, 2 => 4
  | 3, 3 => 5
  | 3, 4 => 6
  | 4, 1 => 7
  | 4, 2 => 8
  | 4, 3 => 9
  | 4, 4 => 10
  | _, _ => 11

/-- All 11 valid `q = 4` pairs in exact `pairId4` order. -/
def validPairs4 : List (ℕ × ℕ) :=
  [(0, 0), (1, 4), (2, 3), (2, 4), (3, 2), (3, 3), (3, 4), (4, 1), (4, 2), (4, 3), (4, 4)]

/-- Symmetry-reduced outer pairs `(a, b) ∈ validPairs4` with `a ≤ b` (`7` pairs). -/
def halfValidPairs4 : List (ℕ × ℕ) :=
  [(0, 0), (1, 4), (2, 3), (2, 4), (3, 3), (3, 4), (4, 4)]

lemma mem_validPairs4 {a b : ℕ} (h : validPairBool4 a b = true) : (a, b) ∈ validPairs4 := by
  simp only [validPairBool4, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] at h
  rcases h with ⟨⟨ha, hb⟩, ⟨rfl, rfl⟩ | ⟨⟨h1, h2⟩, h5⟩⟩
  · decide
  · interval_cases a <;> interval_cases b <;> first | omega | decide

lemma pairId4_lt_11 {p : ℕ × ℕ} (hp : p ∈ validPairs4) : pairId4 p < 11 := by
  rcases p with ⟨a, b⟩
  simp only [validPairs4, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h <;> cases h <;> decide

/-- Triangle-inequality check on an ordered triple `(p01, p02, p12)`. -/
def validTripleBool (p01 p02 p12 : ℕ × ℕ) : Bool :=
  Nat.ble p01.1 (p02.1 + p12.2) &&
  Nat.ble p01.2 (p12.1 + p02.2) &&
  Nat.ble p02.1 (p01.1 + p12.1) &&
  Nat.ble p02.2 (p12.2 + p01.2) &&
  Nat.ble p12.1 (p01.2 + p02.1) &&
  Nat.ble p12.2 (p02.2 + p01.1)

/-- Compact triple code `(pairId p01 * 11 + pairId p02) * 11 + pairId p12 ∈ {0..1330}`. -/
@[inline] def tripleCode4 (p01 p02 p12 : ℕ × ℕ) : ℕ :=
  (pairId4 p01 * 11 + pairId4 p02) * 11 + pairId4 p12

/-- Atomic distance predicate (`kind = 0`: out-ball `B_k^+(r)`; `kind = 1`: co-in-ball `C_k^-(r)`). -/
@[inline] def atomInS (kind k drx dxr : ℕ) : Bool :=
  if kind == 0 then Nat.ble drx k else Nat.ble k dxr

@[inline] def atomInSn (kind k drx dxr : ℕ) : Bool :=
  if kind == 0 then Nat.ble drx (k + 1) else Nat.ble (k - 1) dxr

@[inline] def atomInF (kind k dxr : ℕ) : Bool :=
  if kind == 0 then Nat.ble 1 dxr && Nat.ble dxr (3 - k)
  else Nat.ble dxr (k - 2)

@[inline] def atomValid (kind k : ℕ) : Bool :=
  if kind == 0 then Nat.blt k 4 else (Nat.ble 2 k && Nat.ble k 4)

/-- Pair-conditioned cut on `(u, v)` supporting BOTH out-balls `B_k^+` AND co-in-balls `C_k^-`. -/
structure PairCut where
  wt : ℕ
  mode : ℕ     -- 0 = exp, 1 = exc
  op : ℕ       -- 0 = single, 1 = or, 2 = and
  k1Kind : ℕ   -- 0 = B+, 1 = C-
  k1Root : ℕ   -- 0 = u, 1 = v
  k1Val : ℕ
  k2Kind : ℕ
  k2Root : ℕ
  k2Val : ℕ

@[inline] def pairAtomS (kind root val : ℕ) (p0x p1x : ℕ × ℕ) : Bool :=
  if root == 0 then atomInS kind val p0x.1 p0x.2 else atomInS kind val p1x.1 p1x.2

@[inline] def pairAtomSn (kind root val : ℕ) (p0x p1x : ℕ × ℕ) : Bool :=
  if root == 0 then atomInSn kind val p0x.1 p0x.2 else atomInSn kind val p1x.1 p1x.2

@[inline] def pairAtomF (kind root val : ℕ) (p0x p1x : ℕ × ℕ) : Bool :=
  if root == 0 then atomInF kind val p0x.2 else atomInF kind val p1x.2

def pairCutInS (c : PairCut) (p0x p1x : ℕ × ℕ) : Bool :=
  let s1 := pairAtomS c.k1Kind c.k1Root c.k1Val p0x p1x
  match c.op with
  | 0 => s1
  | 1 => s1 || pairAtomS c.k2Kind c.k2Root c.k2Val p0x p1x
  | 2 => s1 && pairAtomS c.k2Kind c.k2Root c.k2Val p0x p1x
  | _ => false

def pairCutInSn (c : PairCut) (p0x p1x : ℕ × ℕ) : Bool :=
  let s1 := pairAtomSn c.k1Kind c.k1Root c.k1Val p0x p1x
  match c.op with
  | 0 => s1
  | 1 => s1 || pairAtomSn c.k2Kind c.k2Root c.k2Val p0x p1x
  | 2 => s1 && pairAtomSn c.k2Kind c.k2Root c.k2Val p0x p1x
  | _ => false

def pairCutInF (c : PairCut) (p0x p1x : ℕ × ℕ) : Bool :=
  let f1 := pairAtomF c.k1Kind c.k1Root c.k1Val p0x p1x
  match c.op with
  | 0 => f1
  | 1 => f1 && pairAtomF c.k2Kind c.k2Root c.k2Val p0x p1x
  | 2 => f1 || pairAtomF c.k2Kind c.k2Root c.k2Val p0x p1x
  | _ => false

/-- Soundness + nonemptiness witness check for `PairCut` given `(p01) = (P u v)`. -/
def pairCutValid (p01 : ℕ × ℕ) (c : PairCut) : Bool :=
  let v1 := atomValid c.k1Kind c.k1Val
  let v2 := if c.op == 0 then true else atomValid c.k2Kind c.k2Val
  let opOk := Nat.ble c.op 2
  let witU := pairCutInS c (0, 0) (revPair p01)
  let witV := pairCutInS c p01 (0, 0)
  v1 && v2 && opOk && (witU || witV)

@[inline] def expAtomVal (p qden : ℕ) (inS inSn : Bool) : ℤ :=
  if inS then (if inSn then 0 else -(qden : ℤ))
  else (if inSn then (qden : ℤ) - (p : ℤ) else -(p : ℤ))

@[inline] def excAtomVal (p qden : ℕ) (inS inF : Bool) : ℤ :=
  if inS then (if inF then -(qden : ℤ) else 0)
  else (if inF then -(p : ℤ) else (qden : ℤ) - (p : ℤ))

def pairCutEval (p qden : ℕ) (p01 p03 p13 : ℕ × ℕ) (c : PairCut) : ℤ :=
  if pairCutValid p01 c then
    let inS := pairCutInS c p03 p13
    let atom :=
      if c.mode == 0 then expAtomVal p qden inS (pairCutInSn c p03 p13)
      else excAtomVal p qden inS (pairCutInF c p03 p13)
    (c.wt : ℤ) * atom
  else 0

/-- 3-vertex-conditioned cut on `(u, v, w)` (`op = 0`: OnlyU, `1`: Or(u,v), `2`: And(u,v),
with `u, v, w` all eligible nonemptiness witnesses!). -/
structure TriCut where
  wt : ℕ
  mode : ℕ   -- 0 = exp, 1 = exc
  op : ℕ     -- 0 = OnlyU(k1), 1 = Or(u,v), 2 = And(u,v)
  k1 : ℕ
  k2 : ℕ

def triCutInS (c : TriCut) (p0x p1x : ℕ × ℕ) : Bool :=
  match c.op with
  | 0 => Nat.ble p0x.1 c.k1
  | 1 => Nat.ble p0x.1 c.k1 || Nat.ble p1x.1 c.k2
  | 2 => Nat.ble p0x.1 c.k1 && Nat.ble p1x.1 c.k2
  | _ => false

def triCutInSn (c : TriCut) (p0x p1x : ℕ × ℕ) : Bool :=
  match c.op with
  | 0 => Nat.ble p0x.1 (c.k1 + 1)
  | 1 => Nat.ble p0x.1 (c.k1 + 1) || Nat.ble p1x.1 (c.k2 + 1)
  | 2 => Nat.ble p0x.1 (c.k1 + 1) && Nat.ble p1x.1 (c.k2 + 1)
  | _ => false

def triCutInF (c : TriCut) (p0x p1x : ℕ × ℕ) : Bool :=
  match c.op with
  | 0 => Nat.ble 1 p0x.2 && Nat.ble p0x.2 (3 - c.k1)
  | 1 => Nat.ble 1 p0x.2 && Nat.ble p0x.2 (3 - c.k1) &&
         Nat.ble 1 p1x.2 && Nat.ble p1x.2 (3 - c.k2)
  | 2 => (Nat.ble 1 p0x.2 && Nat.ble p0x.2 (3 - c.k1)) ||
         (Nat.ble 1 p1x.2 && Nat.ble p1x.2 (3 - c.k2))
  | _ => false

def triCutValid (p01 p02 p12 : ℕ × ℕ) (c : TriCut) : Bool :=
  Nat.blt c.k1 4 && Nat.blt c.k2 4 && Nat.ble c.op 2 &&
    (triCutInS c (0, 0) (revPair p01) || triCutInS c p01 (0, 0) || triCutInS c p02 p12)

def triCutEval (p qden : ℕ) (p01 p02 p12 p03 p13 : ℕ × ℕ) (c : TriCut) : ℤ :=
  if triCutValid p01 p02 p12 c then
    let inS := triCutInS c p03 p13
    let atom :=
      if c.mode == 0 then expAtomVal p qden inS (triCutInSn c p03 p13)
      else excAtomVal p qden inS (triCutInF c p03 p13)
    (c.wt : ℤ) * atom
  else 0

/-- Fast pure-kernel `O(log N)` balanced binary tree lookup (zero `Array` linear scans!). -/
inductive BinTree (α : Type*) where
  | leaf (v : α)
  | node (l r : BinTree α)

def BinTree.get {α : Type*} : BinTree α → ℕ → α
  | .leaf v, _ => v
  | .node l r, k =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => l.get (Nat.shiftRight k 1)
    | false => r.get (Nat.shiftRight k 1)

def BinTree.all {α : Type*} (P : α → Bool) : BinTree α → Bool
  | .leaf v => P v
  | .node l r => l.all P && r.all P

private lemma BinTree.get_of_all {α : Type*} {P : α → Bool} :
    ∀ (t : BinTree α), t.all P = true → ∀ k, P (t.get k) = true
  | .leaf _, h, _ => h
  | .node l r, h, k => by
    simp only [BinTree.all, Bool.and_eq_true] at h
    unfold BinTree.get
    cases Nat.beq (Nat.land k 1) 0
    · exact get_of_all r h.2 _
    · exact get_of_all l h.1 _

/-- Complete pure-integer certificate for `N = 4`, `q = 4` zero-blowup Layered-Ball Distance Flags. -/
structure DistCert4 (p qden : ℕ) where
  -- t = 1 SOS block (11 x 11)
  rk1 : ℕ
  psdL1 : BinTree (BinTree ℤ)
  psdQ1 : BinTree (BinTree ℤ)
  -- t = 2 SOS block on p01 = (1, 4) (size nf14, flagMap14 : BinTree ℕ over 0..120)
  nf14 : ℕ
  rk14 : ℕ
  flagMap14 : BinTree ℕ
  psdL14 : BinTree (BinTree ℤ)
  psdQ14 : BinTree (BinTree ℤ)
  -- t = 2 SOS block on p01 = (2, 3) (size nf23, flagMap23 : BinTree ℕ over 0..120)
  nf23 : ℕ
  rk23 : ℕ
  flagMap23 : BinTree ℕ
  psdL23 : BinTree (BinTree ℤ)
  psdQ23 : BinTree (BinTree ℤ)
  -- Pair-level out-degree & B+/C- cuts (indexed by pairId4 p01 ∈ 0..10)
  pairOutY : BinTree ℕ
  pairCuts : BinTree (List PairCut)
  -- Triple-level out-degree & cuts (indexed by tripleCode4 p01 p02 p12 ∈ 0..1330)
  triOutY : BinTree ℕ
  triCuts : BinTree (List TriCut)

/-- Single-row PSD check `Q[i][j] = ∑_{r < rk} L[r][i] * L[r][j]` for `j ∈ 0..nf`. -/
def checkPsdRow (nf rk : ℕ) (psdL psdQ : BinTree (BinTree ℤ)) (i : ℕ) : Bool :=
  let qi := psdQ.get i
  (List.range (nf + 1)).all fun j =>
    qi.get j ==
      (List.range rk).foldl (fun acc r =>
        let lr := psdL.get r
        acc + lr.get i * lr.get j) 0

/-- Full PSD block check over `i ∈ 0..nf`. -/
def checkPsdBlock (nf rk : ℕ) (psdL psdQ : BinTree (BinTree ℤ)) : Bool :=
  (List.range (nf + 1)).all fun i => checkPsdRow nf rk psdL psdQ i

def checkAllPsd {p qden : ℕ} (cert : DistCert4 p qden) : Bool :=
  checkPsdBlock 11 cert.rk1 cert.psdL1 cert.psdQ1 &&
  checkPsdBlock cert.nf14 cert.rk14 cert.psdL14 cert.psdQ14 &&
  checkPsdBlock cert.nf23 cert.rk23 cert.psdL23 cert.psdQ23 &&
  cert.flagMap14.all (fun v => Nat.ble v cert.nf14) &&
  cert.flagMap23.all (fun v => Nat.ble v cert.nf23)

def rawVal4 {p qden : ℕ} (cert : DistCert4 p qden)
    (p01 p02 p03 p12 p13 _p23 : ℕ × ℕ) : ℤ :=
  let i01 := pairId4 p01
  let i02 := pairId4 p02
  let i03 := pairId4 p03
  let i12 := pairId4 p12
  let i13 := pairId4 p13
  let t1Term : ℤ := (cert.psdQ1.get i02).get i03
  let t2Term : ℤ :=
    if i01 == 1 then
      let fL := cert.flagMap14.get (i02 * 11 + i12)
      let fR := cert.flagMap14.get (i03 * 11 + i13)
      (cert.psdQ14.get fL).get fR
    else if i01 == 2 then
      let fL := cert.flagMap23.get (i02 * 11 + i12)
      let fR := cert.flagMap23.get (i03 * 11 + i13)
      (cert.psdQ23.get fL).get fR
    else 0
  let degAtom : ℤ := if p03.1 == 1 then (qden : ℤ) - (p : ℤ) else -(p : ℤ)
  let pOutTerm : ℤ := (cert.pairOutY.get i01 : ℤ) * degAtom
  let pCutTerm : ℤ :=
    (cert.pairCuts.get i01).foldl (fun acc c => acc + pairCutEval p qden p01 p03 p13 c) 0
  let tc := (i01 * 11 + i02) * 11 + i12
  let tOutTerm : ℤ := (cert.triOutY.get tc : ℤ) * degAtom
  let tCutTerm : ℤ :=
    (cert.triCuts.get tc).foldl (fun acc c => acc + triCutEval p qden p01 p02 p12 p03 p13 c) 0
  t1Term + t2Term + pOutTerm + pCutTerm + tOutTerm + tCutTerm

/-- Lookup distance pair `(P a b)` for indices `a, b ∈ {0,1,2,3}` given the 6 upper pairs. -/
@[inline] def pairAt (p01 p02 p03 p12 p13 p23 : ℕ × ℕ) (a b : Fin 4) : ℕ × ℕ :=
  match a.val, b.val with
  | 0, 1 => p01 | 1, 0 => revPair p01
  | 0, 2 => p02 | 2, 0 => revPair p02
  | 0, 3 => p03 | 3, 0 => revPair p03
  | 1, 2 => p12 | 2, 1 => revPair p12
  | 1, 3 => p13 | 3, 1 => revPair p13
  | 2, 3 => p23 | 3, 2 => revPair p23
  | _, _ => (0, 0)

/-- All 24 permutations of `Fin 4` as a fixed list for fast pure-kernel `S₄` symmetrization. -/
def perms4List : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(0,1,2,3),(0,1,3,2),(0,2,1,3),(0,2,3,1),(0,3,1,2),(0,3,2,1),
   (1,0,2,3),(1,0,3,2),(1,2,0,3),(1,2,3,0),(1,3,0,2),(1,3,2,0),
   (2,0,1,3),(2,0,3,1),(2,1,0,3),(2,1,3,0),(2,3,0,1),(2,3,1,0),
   (3,0,1,2),(3,0,2,1),(3,1,0,2),(3,1,2,0),(3,2,0,1),(3,2,1,0)]

/-- Exact `S₄`-symmetrized certificate value on `(p01, p02, p03, p12, p13, p23)`. -/
def symVal4 {p qden : ℕ} (cert : DistCert4 p qden)
    (p01 p02 p03 p12 p13 p23 : ℕ × ℕ) : ℤ :=
  let g := pairAt p01 p02 p03 p12 p13 p23
  perms4List.foldl (fun acc ⟨a, b, c, d⟩ =>
    acc + rawVal4 cert (g a b) (g a c) (g a d) (g b c) (g b d) (g c d)) 0

/-- Symmetry-breaking check: `p01` minimizes `pairCode4` among all 12 oriented edges,
and `(p02, p12) ≤ (p03, p13)` lexicographically by `pairId4`. -/
def isMinQuad4 (p01 p02 p03 p12 p13 p23 : ℕ × ℕ) : Bool :=
  let c01 := pairCode4 p01
  Nat.ble c01 (pairCode4 (revPair p01)) &&
  Nat.ble c01 (pairCode4 p02) && Nat.ble c01 (pairCode4 (revPair p02)) &&
  Nat.ble c01 (pairCode4 p03) && Nat.ble c01 (pairCode4 (revPair p03)) &&
  Nat.ble c01 (pairCode4 p12) && Nat.ble c01 (pairCode4 (revPair p12)) &&
  Nat.ble c01 (pairCode4 p13) && Nat.ble c01 (pairCode4 (revPair p13)) &&
  Nat.ble c01 (pairCode4 p23) && Nat.ble c01 (pairCode4 (revPair p23)) &&
  Nat.ble (pairId4 p02 * 11 + pairId4 p12) (pairId4 p03 * 11 + pairId4 p13)

/-- Valid `(p02, p12)` flags for a given outer pair `p01` (pre-filtered by `validTripleBool`). -/
def validFlagsFor (p01 : ℕ × ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (validPairs4.flatMap fun p02 =>
    (validPairs4.filter fun p12 => validTripleBool p01 p02 p12).map fun p12 => (p02, p12))

/-- Check one `(p01, (p02, p12))` slice over all `(p03, p13) ≥ (p02, p12)` and valid `p23`. -/
def checkFlagSlice {p qden : ℕ} (cert : DistCert4 p qden)
    (p01 p02 p12 : ℕ × ℕ) : Bool :=
  let c01 := pairCode4 p01
  if !(Nat.ble c01 (pairCode4 p02) && Nat.ble c01 (pairCode4 (revPair p02)) &&
       Nat.ble c01 (pairCode4 p12) && Nat.ble c01 (pairCode4 (revPair p12))) then true
  else
    let kL := pairId4 p02 * 11 + pairId4 p12
    (validFlagsFor p01).all fun ⟨p03, p13⟩ =>
      if !(Nat.ble kL (pairId4 p03 * 11 + pairId4 p13) &&
           Nat.ble c01 (pairCode4 p03) && Nat.ble c01 (pairCode4 (revPair p03)) &&
           Nat.ble c01 (pairCode4 p13) && Nat.ble c01 (pairCode4 (revPair p13))) then true
      else
        validPairs4.all fun p23 =>
          if !(validTripleBool p02 p03 p23 && validTripleBool p12 p13 p23 &&
               Nat.ble c01 (pairCode4 p23) && Nat.ble c01 (pairCode4 (revPair p23))) then true
          else isNegInt (symVal4 cert p01 p02 p03 p12 p13 p23)

/-- Full pure-kernel check over all symmetry-reduced valid zero-blowup `N = 4` quads. -/
def checkAllQuads4 {p qden : ℕ} (cert : DistCert4 p qden) : Bool :=
  halfValidPairs4.all fun p01 =>
    (validFlagsFor p01).all fun ⟨p02, p12⟩ => checkFlagSlice cert p01 p02 p12

lemma checkAllQuads4_of_forall {p qden : ℕ} (cert : DistCert4 p qden)
    (h : ∀ p01 ∈ halfValidPairs4, ∀ f ∈ validFlagsFor p01, checkFlagSlice cert p01 f.1 f.2 = true) :
    checkAllQuads4 cert = true :=
  List.all_eq_true.mpr fun p01 hp01 => List.all_eq_true.mpr fun f hf => h p01 hp01 f hf

/-! ### 4. Soundness Proofs for Every Certificate Term -/

private lemma foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℤ) (init : ℤ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a as ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring

private lemma foldl_range_eq_fin_sum (m : ℕ) (f : ℕ → ℤ) :
    (List.range m).foldl (fun acc r => acc + f r) 0 = ∑ r : Fin m, f r.val := by
  rw [foldl_add_eq_sum, zero_add]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Fin.sum_univ_castSucc]; rfl

private lemma expAtomVal_eq (p qden : ℕ) (inS inSn : Bool) :
    expAtomVal p qden inS inSn =
      (qden : ℤ) * ((if inSn then (1 : ℤ) else 0) - (if inS then (1 : ℤ) else 0)) +
      (p : ℤ) * ((if inS then (1 : ℤ) else 0) - 1) := by
  unfold expAtomVal; cases inS <;> cases inSn <;> (simp; try ring)

private lemma excAtomVal_eq (p qden : ℕ) (inS inF : Bool) :
    excAtomVal p qden inS inF =
      (qden : ℤ) * (1 - (if inS then (1 : ℤ) else 0) - (if inF then (1 : ℤ) else 0)) +
      (p : ℤ) * ((if inS then (1 : ℤ) else 0) - 1) := by
  unfold excAtomVal; cases inS <;> cases inF <;> (simp; try ring)

private lemma atom_sub {kind k drx dxr : ℕ}
    (h : atomInS kind k drx dxr = true) : atomInSn kind k drx dxr = true := by
  unfold atomInS at h; unfold atomInSn
  split_ifs at h ⊢ <;> simp only [Nat.ble_eq] at h ⊢ <;> omega

private lemma atom_step {G : CH.Digraph} {n : ℕ} (hloop : CH.Loopless G n)
    {kind k : ℕ} (r x y : Fin n) (hxy : G x.val y.val = true)
    (hx : atomInS kind k (distCap G n 4 r x) (distCap G n 4 x r) = true) :
    atomInSn kind k (distCap G n 4 r y) (distCap G n 4 y r) = true := by
  have hdxy : distCap G n 4 x y = 1 := (distCap_eq_one_iff (by omega) hloop x y).mpr hxy
  have htri1 := distCap_triangle G n 4 r x y
  have htri2 := distCap_triangle G n 4 x y r
  unfold atomInS at hx; unfold atomInSn
  split_ifs at hx ⊢ <;> simp only [Nat.ble_eq] at hx ⊢ <;> omega

private lemma atom_no_close {G : CH.Digraph} {n : ℕ}
    (hloop : CH.Loopless G n) (hnoq : ¬ CH.HasDirectedCycleAtMost G n 4)
    {kind k : ℕ} (hv : atomValid kind k = true) (r x y : Fin n)
    (hx : atomInS kind k (distCap G n 4 r x) (distCap G n 4 x r) = true)
    (hy : atomInF kind k (distCap G n 4 y r) = true)
    (hdxy : distCap G n 4 x y ≤ 1) : False := by
  unfold atomValid at hv; unfold atomInS at hx; unfold atomInF at hy
  split_ifs at hv hx hy with hk
  · simp only [Nat.blt_eq] at hv
    simp only [Nat.ble_eq] at hx
    simp only [Bool.and_eq_true, Nat.ble_eq] at hy
    have hne : r ≠ y := by
      intro heq; subst heq
      have := (distCap_eq_zero_iff G (q := 4) (by omega) r r).mpr rfl; omega
    have htri := distCap_triangle G n 4 r x y
    have hgirth := distCap_girth (by omega) hloop hnoq hne
    omega
  · simp only [Bool.and_eq_true, Nat.ble_eq] at hv
    simp only [Nat.ble_eq] at hx hy
    have htri := distCap_triangle G n 4 x y r
    omega

private lemma sum_psd_block_nonneg {n nf rk : ℕ} {psdL psdQ : BinTree (BinTree ℤ)}
    (hchk : checkPsdBlock nf rk psdL psdQ = true)
    (f : Fin n → ℕ) (hf : ∀ w : Fin n, f w ≤ nf) :
    (0 : ℤ) ≤ ∑ w : Fin n, ∑ z : Fin n, (psdQ.get (f w)).get (f z) := by
  have hQ_eq : ∀ w z : Fin n,
      (psdQ.get (f w)).get (f z) =
      ∑ r : Fin rk, (psdL.get r.val).get (f w) * (psdL.get r.val).get (f z) := by
    intro w z
    unfold checkPsdBlock at hchk
    rw [List.all_eq_true] at hchk
    have h1 := hchk (f w) (List.mem_range.mpr (Nat.lt_succ_of_le (hf w)))
    unfold checkPsdRow at h1
    rw [List.all_eq_true] at h1
    have h2 := h1 (f z) (List.mem_range.mpr (Nat.lt_succ_of_le (hf z)))
    rw [beq_iff_eq] at h2
    rw [h2, foldl_range_eq_fin_sum]
  simp_rw [hQ_eq]
  have hswap : (∑ w : Fin n, ∑ z : Fin n, ∑ r : Fin rk,
      (psdL.get r.val).get (f w) * (psdL.get r.val).get (f z)) =
      ∑ r : Fin rk,
        (∑ w : Fin n, (psdL.get r.val).get (f w)) *
        (∑ z : Fin n, (psdL.get r.val).get (f z)) := by
    calc ∑ w : Fin n, ∑ z : Fin n, ∑ r : Fin rk,
          (psdL.get r.val).get (f w) * (psdL.get r.val).get (f z)
        = ∑ w : Fin n, ∑ r : Fin rk, ∑ z : Fin n,
          (psdL.get r.val).get (f w) * (psdL.get r.val).get (f z) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r : Fin rk, ∑ w : Fin n, ∑ z : Fin n,
          (psdL.get r.val).get (f w) * (psdL.get r.val).get (f z) :=
          Finset.sum_comm
      _ = ∑ r : Fin rk,
          (∑ w : Fin n, (psdL.get r.val).get (f w)) *
          (∑ z : Fin n, (psdL.get r.val).get (f z)) :=
          Finset.sum_congr rfl fun _ _ => (Finset.sum_mul_sum _ _ _ _).symm
  rw [hswap]
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private lemma sum_pairCutEval_nonneg {G : CH.Digraph} {n r p qden : ℕ}
    (hloop : CH.Loopless G n) (hdeg : CH.MinOutdegreeAtLeast G n r)
    (hbound : p * n ≤ qden * r) (hnoq : ¬ CH.HasDirectedCycleAtMost G n 4)
    (ih : ∀ m, m < n → 0 < m → ∀ (H : CH.Digraph) (r' : ℕ),
      CH.Loopless H m → CH.MinOutdegreeAtLeast H m r' → p * m ≤ qden * r' →
      CH.HasDirectedCycleAtMost H m 4)
    (u v : Fin n) (c : PairCut) :
    (0 : ℤ) ≤ ∑ z : Fin n,
      pairCutEval p qden
        (distCap G n 4 u v, distCap G n 4 v u)
        (distCap G n 4 u z, distCap G n 4 z u)
        (distCap G n 4 v z, distCap G n 4 z v) c := by
  let P : Fin n → Fin n → ℕ × ℕ := fun a b => (distCap G n 4 a b, distCap G n 4 b a)
  change (0 : ℤ) ≤ ∑ z : Fin n, pairCutEval p qden (P u v) (P u z) (P v z) c
  unfold pairCutEval
  by_cases hval : pairCutValid (P u v) c = true
  · simp only [hval, ↓reduceIte, ← Finset.mul_sum]
    refine mul_nonneg (Nat.cast_nonneg c.wt) ?_
    have hv' := hval
    unfold pairCutValid at hv'
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at hv'
    rcases hv' with ⟨⟨⟨hv1, hv2⟩, hop⟩, hwit⟩
    let S : Finset (Fin n) := Finset.univ.filter (fun z => pairCutInS c (P u z) (P v z) = true)
    have hPuu : P u u = (0, 0) := by
      have h0 := (distCap_eq_zero_iff G (q := 4) (by omega) u u).mpr rfl
      simp [P, h0]
    have hPvv : P v v = (0, 0) := by
      have h0 := (distCap_eq_zero_iff G (q := 4) (by omega) v v).mpr rfl
      simp [P, h0]
    have hPvu : P v u = revPair (P u v) := rfl
    have hSne : S.Nonempty := by
      rcases hwit with hwU | hwV
      · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, by rw [hPuu, hPvu]; exact hwU⟩⟩
      · exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, by rw [hPvv]; exact hwV⟩⟩
    by_cases hmode : (c.mode == 0) = true
    · simp only [hmode, ↓reduceIte]
      let S_next : Finset (Fin n) := Finset.univ.filter (fun z => pairCutInSn c (P u z) (P v z) = true)
      have hSsub : S ⊆ S_next := by
        intro z hz
        simp only [S, S_next, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        have haSub : ∀ knd rt vl, pairAtomS knd rt vl (P u z) (P v z) = true →
            pairAtomSn knd rt vl (P u z) (P v z) = true := by
          intro knd rt vl h; unfold pairAtomS at h; unfold pairAtomSn
          split_ifs at h ⊢ <;> exact atom_sub h
        unfold pairCutInS at hz; unfold pairCutInSn
        rcases c with ⟨_, _, op, _, _, _, _, _, _⟩; dsimp only at hz ⊢ hop
        match op with
        | 0 => exact haSub _ _ _ hz
        | 1 =>
          simp only [Bool.or_eq_true] at hz ⊢
          exact hz.elim (fun h => Or.inl (haSub _ _ _ h)) (fun h => Or.inr (haSub _ _ _ h))
        | 2 =>
          simp only [Bool.and_eq_true] at hz ⊢
          exact ⟨haSub _ _ _ hz.1, haSub _ _ _ hz.2⟩
        | op' + 3 => omega
      have hstep : ∀ x ∈ S, ∀ y : Fin n, G x.val y.val = true → y ∈ S_next := by
        intro x hx y hxy
        simp only [S, S_next, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        have haStep : ∀ knd rt vl, pairAtomS knd rt vl (P u x) (P v x) = true →
            pairAtomSn knd rt vl (P u y) (P v y) = true := by
          intro knd rt vl h; unfold pairAtomS at h; unfold pairAtomSn
          split_ifs at h ⊢
          · exact atom_step hloop u x y hxy h
          · exact atom_step hloop v x y hxy h
        unfold pairCutInS at hx; unfold pairCutInSn
        rcases c with ⟨_, _, op, _, _, _, _, _, _⟩; dsimp only at hx ⊢ hop
        match op with
        | 0 => exact haStep _ _ _ hx
        | 1 =>
          simp only [Bool.or_eq_true] at hx ⊢
          exact hx.elim (fun h => Or.inl (haStep _ _ _ h)) (fun h => Or.inr (haStep _ _ _ h))
        | 2 =>
          simp only [Bool.and_eq_true] at hx ⊢
          exact ⟨haStep _ _ _ hx.1, haStep _ _ _ hx.2⟩
        | op' + 3 => omega
      have hge := finite_expansion_nonneg hloop hdeg hbound hnoq ih hSne hSsub hstep
      have hsum_eq : ∑ z : Fin n, expAtomVal p qden (pairCutInS c (P u z) (P v z))
            (pairCutInSn c (P u z) (P v z)) =
          (qden : ℤ) * ((S_next.card : ℤ) - (S.card : ℤ)) +
          (p : ℤ) * ((S.card : ℤ) - (n : ℤ)) := by
        simp_rw [expAtomVal_eq]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
          Finset.sum_boole, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, S, S_next]
      rw [hsum_eq]; exact hge
    · simp only [Bool.not_eq_true] at hmode; simp only [hmode, Bool.false_eq_true, ↓reduceIte]
      let F : Finset (Fin n) := Finset.univ.filter (fun z => pairCutInF c (P u z) (P v z) = true)
      have hno_close : ∀ x ∈ S, ∀ y ∈ F, ¬ (distCap G n 4 x y ≤ 1) := by
        intro x hx y hy hdxy
        simp only [S, F, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        have haBad : ∀ knd rt vl, atomValid knd vl = true →
            pairAtomS knd rt vl (P u x) (P v x) = true →
            pairAtomF knd rt vl (P u y) (P v y) = true → False := by
          intro knd rt vl hv hs hf
          unfold pairAtomS at hs; unfold pairAtomF at hf
          split_ifs at hs hf
          · exact atom_no_close hloop hnoq hv u x y hs hf hdxy
          · exact atom_no_close hloop hnoq hv v x y hs hf hdxy
        unfold pairCutInS at hx; unfold pairCutInF at hy
        rcases c with ⟨_, _, op, _, _, _, _, _, _⟩; dsimp only at hv1 hv2 hop hx hy
        match op with
        | 0 => exact haBad _ _ _ hv1 hx hy
        | 1 =>
          simp only [Bool.or_eq_true, Bool.and_eq_true] at hx hy
          simp only [show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hv2
          rcases hx with hx1 | hx2
          · exact haBad _ _ _ hv1 hx1 hy.1
          · exact haBad _ _ _ hv2 hx2 hy.2
        | 2 =>
          simp only [Bool.and_eq_true, Bool.or_eq_true] at hx hy
          simp only [show (2 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hv2
          rcases hy with hy1 | hy2
          · exact haBad _ _ _ hv1 hx.1 hy1
          · exact haBad _ _ _ hv2 hx.2 hy2
        | op' + 3 => omega
      have hdisjSF : Disjoint S F := by
        rw [Finset.disjoint_left]
        intro x hxS hxF
        have hxx := (distCap_eq_zero_iff G (q := 4) (by omega) x x).mpr rfl
        exact hno_close x hxS x hxF (by omega)
      have hnoedge : ∀ x ∈ S, ∀ y ∈ F, G x.val y.val = false := by
        intro x hxS y hyF
        cases hxy : G x.val y.val with
        | false => rfl
        | true =>
          have hdxy := (distCap_eq_one_iff (q := 4) (by omega) hloop x y).mpr hxy
          exact (hno_close x hxS y hyF (by omega)).elim
      have hge := finite_exclusion_nonneg hloop hdeg hbound hnoq ih hSne hdisjSF hnoedge
      have hsum_eq : ∑ z : Fin n, excAtomVal p qden (pairCutInS c (P u z) (P v z))
            (pairCutInF c (P u z) (P v z)) =
          (qden : ℤ) * ((n : ℤ) - (S.card : ℤ) - (F.card : ℤ)) +
          (p : ℤ) * ((S.card : ℤ) - (n : ℤ)) := by
        simp_rw [excAtomVal_eq]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
          Finset.sum_boole, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, S, F]
      rw [hsum_eq]; exact hge
  · simp [hval]

private lemma sum_triCutEval_nonneg {G : CH.Digraph} {n r p qden : ℕ}
    (hloop : CH.Loopless G n) (hdeg : CH.MinOutdegreeAtLeast G n r)
    (hbound : p * n ≤ qden * r) (hnoq : ¬ CH.HasDirectedCycleAtMost G n 4)
    (ih : ∀ m, m < n → 0 < m → ∀ (H : CH.Digraph) (r' : ℕ),
      CH.Loopless H m → CH.MinOutdegreeAtLeast H m r' → p * m ≤ qden * r' →
      CH.HasDirectedCycleAtMost H m 4)
    (u v w : Fin n) (c : TriCut) :
    (0 : ℤ) ≤ ∑ z : Fin n,
      triCutEval p qden
        (distCap G n 4 u v, distCap G n 4 v u)
        (distCap G n 4 u w, distCap G n 4 w u)
        (distCap G n 4 v w, distCap G n 4 w v)
        (distCap G n 4 u z, distCap G n 4 z u)
        (distCap G n 4 v z, distCap G n 4 z v) c := by
  let P : Fin n → Fin n → ℕ × ℕ := fun a b => (distCap G n 4 a b, distCap G n 4 b a)
  change (0 : ℤ) ≤ ∑ z : Fin n, triCutEval p qden (P u v) (P u w) (P v w) (P u z) (P v z) c
  unfold triCutEval
  by_cases hval : triCutValid (P u v) (P u w) (P v w) c = true
  · simp only [hval, ↓reduceIte, ← Finset.mul_sum]
    refine mul_nonneg (Nat.cast_nonneg c.wt) ?_
    have hv' := hval
    unfold triCutValid at hv'
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at hv'
    rcases hv' with ⟨⟨⟨hk1, hk2⟩, hop⟩, hwit⟩
    let S : Finset (Fin n) := Finset.univ.filter (fun z => triCutInS c (P u z) (P v z) = true)
    have hPuu : P u u = (0, 0) := by
      have h0 := (distCap_eq_zero_iff G (q := 4) (by omega) u u).mpr rfl; simp [P, h0]
    have hPvv : P v v = (0, 0) := by
      have h0 := (distCap_eq_zero_iff G (q := 4) (by omega) v v).mpr rfl; simp [P, h0]
    have hPvu : P v u = revPair (P u v) := rfl
    have hSne : S.Nonempty := by
      rcases hwit with (hwU | hwV) | hwW
      · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, by rw [hPuu, hPvu]; exact hwU⟩⟩
      · exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, by rw [hPvv]; exact hwV⟩⟩
      · exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwW⟩⟩
    by_cases hmode : (c.mode == 0) = true
    · simp only [hmode, ↓reduceIte]
      let S_next : Finset (Fin n) := Finset.univ.filter (fun z => triCutInSn c (P u z) (P v z) = true)
      have hSsub : S ⊆ S_next := by
        intro z hz
        simp only [S, S_next, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        rcases c with ⟨_, _, op, k1, k2⟩; dsimp only at hz ⊢ hop
        match op with
        | 0 => simp only [triCutInS, triCutInSn, Nat.ble_eq] at hz ⊢; omega
        | 1 => simp only [triCutInS, triCutInSn, Bool.or_eq_true, Nat.ble_eq] at hz ⊢; omega
        | 2 => simp only [triCutInS, triCutInSn, Bool.and_eq_true, Nat.ble_eq] at hz ⊢; omega
        | op' + 3 => omega
      have hstep : ∀ x ∈ S, ∀ y : Fin n, G x.val y.val = true → y ∈ S_next := by
        intro x hx y hxy
        have hdxy := (distCap_eq_one_iff (q := 4) (by omega) hloop x y).mpr hxy
        have htri_u := distCap_triangle G n 4 u x y
        have htri_v := distCap_triangle G n 4 v x y
        simp only [S, S_next, Finset.mem_filter, Finset.mem_univ, true_and, P] at hx ⊢
        rcases c with ⟨_, _, op, k1, k2⟩; dsimp only at hx ⊢ hop
        match op with
        | 0 => simp only [triCutInS, triCutInSn, Nat.ble_eq] at hx ⊢; omega
        | 1 => simp only [triCutInS, triCutInSn, Bool.or_eq_true, Nat.ble_eq] at hx ⊢; omega
        | 2 => simp only [triCutInS, triCutInSn, Bool.and_eq_true, Nat.ble_eq] at hx ⊢; omega
        | op' + 3 => omega
      have hge := finite_expansion_nonneg hloop hdeg hbound hnoq ih hSne hSsub hstep
      have hsum_eq : ∑ z : Fin n, expAtomVal p qden (triCutInS c (P u z) (P v z))
            (triCutInSn c (P u z) (P v z)) =
          (qden : ℤ) * ((S_next.card : ℤ) - (S.card : ℤ)) +
          (p : ℤ) * ((S.card : ℤ) - (n : ℤ)) := by
        simp_rw [expAtomVal_eq]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
          Finset.sum_boole, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, S, S_next]
      rw [hsum_eq]; exact hge
    · simp only [Bool.not_eq_true] at hmode; simp only [hmode, Bool.false_eq_true, ↓reduceIte]
      let F : Finset (Fin n) := Finset.univ.filter (fun z => triCutInF c (P u z) (P v z) = true)
      have hno_close : ∀ x ∈ S, ∀ y ∈ F, ¬ (distCap G n 4 x y ≤ 1) := by
        intro x hx y hy hdxy
        have hbad : ∀ (r0 : Fin n) (k : ℕ), k < 4 →
            distCap G n 4 r0 x ≤ k → 1 ≤ distCap G n 4 y r0 → distCap G n 4 y r0 ≤ 3 - k → False := by
          intro r0 k hk hrx hyr1 hyr2
          have hne : r0 ≠ y := by
            intro heq; subst heq
            have := (distCap_eq_zero_iff G (q := 4) (by omega) r0 r0).mpr rfl; omega
          have htri := distCap_triangle G n 4 r0 x y
          have hgirth := distCap_girth (by omega) hloop hnoq hne
          omega
        simp only [S, F, Finset.mem_filter, Finset.mem_univ, true_and, P] at hx hy
        rcases c with ⟨_, _, op, k1, k2⟩; dsimp only at hk1 hk2 hop hx hy
        match op with
        | 0 =>
          simp only [triCutInS, triCutInF, Bool.and_eq_true, Nat.ble_eq] at hx hy
          exact hbad u k1 hk1 hx hy.1 hy.2
        | 1 =>
          simp only [triCutInS, triCutInF, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at hx hy
          rcases hx with hx1 | hx2
          · exact hbad u k1 hk1 hx1 hy.1.1.1 hy.1.1.2
          · exact hbad v k2 hk2 hx2 hy.1.2 hy.2
        | 2 =>
          simp only [triCutInS, triCutInF, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at hx hy
          rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hbad u k1 hk1 hx.1 h1 h2
          · exact hbad v k2 hk2 hx.2 h1 h2
        | op' + 3 => omega
      have hdisjSF : Disjoint S F := by
        rw [Finset.disjoint_left]
        intro x hxS hxF
        have hxx := (distCap_eq_zero_iff G (q := 4) (by omega) x x).mpr rfl
        exact hno_close x hxS x hxF (by omega)
      have hnoedge : ∀ x ∈ S, ∀ y ∈ F, G x.val y.val = false := by
        intro x hxS y hyF
        cases hxy : G x.val y.val with
        | false => rfl
        | true =>
          have hdxy := (distCap_eq_one_iff (q := 4) (by omega) hloop x y).mpr hxy
          exact (hno_close x hxS y hyF (by omega)).elim
      have hge := finite_exclusion_nonneg hloop hdeg hbound hnoq ih hSne hdisjSF hnoedge
      have hsum_eq : ∑ z : Fin n, excAtomVal p qden (triCutInS c (P u z) (P v z))
            (triCutInF c (P u z) (P v z)) =
          (qden : ℤ) * ((n : ℤ) - (S.card : ℤ) - (F.card : ℤ)) +
          (p : ℤ) * ((S.card : ℤ) - (n : ℤ)) := by
        simp_rw [excAtomVal_eq]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
          Finset.sum_boole, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, S, F]
      rw [hsum_eq]; exact hge
  · simp [hval]

private lemma sum_degAtom_nonneg {G : CH.Digraph} {n r p qden : ℕ}
    (hloop : CH.Loopless G n) (hdeg : CH.MinOutdegreeAtLeast G n r)
    (hbound : p * n ≤ qden * r) (u : Fin n) :
    (0 : ℤ) ≤ ∑ z : Fin n, (if distCap G n 4 u z == 1 then (qden : ℤ) - (p : ℤ) else -(p : ℤ)) := by
  have hrew : ∀ z : Fin n,
      (if distCap G n 4 u z == 1 then (qden : ℤ) - (p : ℤ) else -(p : ℤ)) =
      (qden : ℤ) * (if distCap G n 4 u z == 1 then (1 : ℤ) else 0) - (p : ℤ) := by
    intro z; cases (distCap G n 4 u z == 1) <;> simp
  simp_rw [hrew]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_comm (n : ℤ) (p : ℤ)]
  have hfilter : (Finset.univ.filter (fun z : Fin n => distCap G n 4 u z == 1)) =
      (Finset.univ.filter (fun z : Fin n => G u.val z.val = true)) := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq]
    exact distCap_eq_one_iff (by omega) hloop u z
  rw [Finset.sum_boole, hfilter]
  have hdu := outDeg_ge_of_minOutdegree hdeg u
  have h1 : p * n ≤ qden * outDegIn G Finset.univ u := le_trans hbound (Nat.mul_le_mul_left qden hdu)
  unfold outDegIn at h1
  zify at h1
  linarith

/-! ### 5. `S₄` Sum Reindexing and Master Zero-Blowup `q = 4` Contradiction Engine -/

private lemma sum4_perm_eq {n : ℕ} (f : Fin n → Fin n → Fin n → Fin n → ℤ)
    (σ : Equiv.Perm (Fin 4)) :
    (∑ v : Fin 4 → Fin n, f (v (σ 0)) (v (σ 1)) (v (σ 2)) (v (σ 3))) =
    (∑ v : Fin 4 → Fin n, f (v 0) (v 1) (v 2) (v 3)) := by
  refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl (Fin n))).symm _ _ fun v => ?_
  simp [Equiv.arrowCongr]

private lemma sum4_nested_eq {n : ℕ} (f : Fin n → Fin n → Fin n → Fin n → ℤ) :
    (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n, f u v w z) =
    (∑ t : Fin 4 → Fin n, f (t 0) (t 1) (t 2) (t 3)) := by
  let e : (Fin n × Fin n × Fin n × Fin n) ≃ (Fin 4 → Fin n) :=
    { toFun := fun ⟨u, v, w, z⟩ i => match i.val with | 0 => u | 1 => v | 2 => w | _ => z
      invFun := fun t => (t 0, t 1, t 2, t 3)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun t => by funext i; fin_cases i <;> rfl }
  rw [← Fintype.sum_equiv e (fun x => f x.1 x.2.1 x.2.2.1 x.2.2.2) (fun t => f (t 0) (t 1) (t 2) (t 3))
    (fun ⟨_, _, _, _⟩ => rfl)]
  simp only [Fintype.sum_prod_type]

/-- Explicit `Equiv.Perm (Fin 4)` from a 4-tuple of distinct elements of `Fin 4`. -/
private noncomputable def permOf4 (a b c d : Fin 4)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Equiv.Perm (Fin 4) :=
  Equiv.ofBijective (fun i : Fin 4 => match i.val with | 0 => a | 1 => b | 2 => c | _ => d)
    ((Finite.injective_iff_bijective).mp fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp_all [Ne.symm])

private lemma perms4List_sum_eq_perm_sum (g : Fin 4 × Fin 4 × Fin 4 × Fin 4 → ℤ) :
    (perms4List.map g).sum = ∑ τ : Equiv.Perm (Fin 4), g (τ 0, τ 1, τ 2, τ 3) := by
  let toTuple : Equiv.Perm (Fin 4) → Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
    fun τ => (τ 0, τ 1, τ 2, τ 3)
  have hInj : Function.Injective toTuple := by
    intro τ₁ τ₂ h
    apply Equiv.ext; intro i
    have h0 : τ₁ 0 = τ₂ 0 := congrArg Prod.fst h
    have h1 : τ₁ 1 = τ₂ 1 := congrArg (fun x => x.2.1) h
    have h2 : τ₁ 2 = τ₂ 2 := congrArg (fun x => x.2.2.1) h
    have h3 : τ₁ 3 = τ₂ 3 := congrArg (fun x => x.2.2.2) h
    fin_cases i <;> assumption
  have hNodup : perms4List.Nodup := by decide
  have hMem : ∀ τ : Equiv.Perm (Fin 4), toTuple τ ∈ perms4List := by
    intro τ
    have h01 : τ 0 ≠ τ 1 := τ.injective.ne (by decide)
    have h02 : τ 0 ≠ τ 2 := τ.injective.ne (by decide)
    have h03 : τ 0 ≠ τ 3 := τ.injective.ne (by decide)
    have h12 : τ 1 ≠ τ 2 := τ.injective.ne (by decide)
    have h13 : τ 1 ≠ τ 3 := τ.injective.ne (by decide)
    have h23 : τ 2 ≠ τ 3 := τ.injective.ne (by decide)
    dsimp only [toTuple]
    generalize τ 0 = a at h01 h02 h03 ⊢
    generalize τ 1 = b at h01 h12 h13 ⊢
    generalize τ 2 = c at h02 h12 h23 ⊢
    generalize τ 3 = d at h03 h13 h23 ⊢
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      first | exact (h01 rfl).elim | exact (h02 rfl).elim | exact (h03 rfl).elim
            | exact (h12 rfl).elim | exact (h13 rfl).elim | exact (h23 rfl).elim
            | decide
  have hCard : perms4List.toFinset = Finset.univ.image toTuple := by
    have hsub : Finset.univ.image toTuple ⊆ perms4List.toFinset := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨τ, _, rfl⟩
      exact List.mem_toFinset.mpr (hMem τ)
    have hlen : (Finset.univ.image toTuple).card = perms4List.toFinset.card := by
      rw [Finset.card_image_of_injective _ hInj, List.toFinset_card_of_nodup hNodup,
        Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      decide
    exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hlen.symm)).symm
  rw [← List.sum_toFinset _ hNodup, hCard, Finset.sum_image (fun x _ y _ h => hInj h)]

private lemma sum_perms4List_eq {n : ℕ} (f : Fin n → Fin n → Fin n → Fin n → ℤ) :
    (∑ t : Fin 4 → Fin n,
      (perms4List.map fun ⟨a, b, c, d⟩ => f (t a) (t b) (t c) (t d)).sum) =
    24 * (∑ t : Fin 4 → Fin n, f (t 0) (t 1) (t 2) (t 3)) := by
  simp_rw [perms4List_sum_eq_perm_sum]
  rw [Finset.sum_comm]
  have hconst : ∀ τ : Equiv.Perm (Fin 4),
      (∑ t : Fin 4 → Fin n, f (t (τ 0)) (t (τ 1)) (t (τ 2)) (t (τ 3))) =
      (∑ t : Fin 4 → Fin n, f (t 0) (t 1) (t 2) (t 3)) :=
    fun τ => sum4_perm_eq f τ
  simp_rw [hconst]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rfl

private lemma symVal4_perm_eq {p qden : ℕ} (cert : DistCert4 p qden)
    {n : ℕ} (P : Fin n → Fin n → ℕ × ℕ)
    (hPdiag : ∀ u, P u u = (0, 0)) (hPrev : ∀ u v, P v u = revPair (P u v))
    (t : Fin 4 → Fin n) (σ : Equiv.Perm (Fin 4)) :
    symVal4 cert (P (t (σ 0)) (t (σ 1))) (P (t (σ 0)) (t (σ 2))) (P (t (σ 0)) (t (σ 3)))
                 (P (t (σ 1)) (t (σ 2))) (P (t (σ 1)) (t (σ 3))) (P (t (σ 2)) (t (σ 3))) =
    symVal4 cert (P (t 0) (t 1)) (P (t 0) (t 2)) (P (t 0) (t 3))
                 (P (t 1) (t 2)) (P (t 1) (t 3)) (P (t 2) (t 3)) := by
  have hpairAt : ∀ (s : Fin 4 → Fin n) (a b : Fin 4),
      pairAt (P (s 0) (s 1)) (P (s 0) (s 2)) (P (s 0) (s 3))
             (P (s 1) (s 2)) (P (s 1) (s 3)) (P (s 2) (s 3)) a b = P (s a) (s b) := by
    intro s a b
    fin_cases a <;> fin_cases b <;> (simp only [pairAt, hPdiag, ← hPrev]; try rfl)
  have hsym_F : ∀ (s : Fin 4 → Fin n),
      symVal4 cert (P (s 0) (s 1)) (P (s 0) (s 2)) (P (s 0) (s 3))
                   (P (s 1) (s 2)) (P (s 1) (s 3)) (P (s 2) (s 3)) =
      ∑ τ : Equiv.Perm (Fin 4),
        rawVal4 cert (P (s (τ 0)) (s (τ 1))) (P (s (τ 0)) (s (τ 2))) (P (s (τ 0)) (s (τ 3)))
                     (P (s (τ 1)) (s (τ 2))) (P (s (τ 1)) (s (τ 3))) (P (s (τ 2)) (s (τ 3))) := by
    intro s
    unfold symVal4
    rw [foldl_add_eq_sum, zero_add]
    have hrew : (perms4List.map fun ⟨a, b, c, d⟩ =>
        rawVal4 cert (pairAt (P (s 0) (s 1)) (P (s 0) (s 2)) (P (s 0) (s 3))
                             (P (s 1) (s 2)) (P (s 1) (s 3)) (P (s 2) (s 3)) a b)
                     (pairAt (P (s 0) (s 1)) (P (s 0) (s 2)) (P (s 0) (s 3))
                             (P (s 1) (s 2)) (P (s 1) (s 3)) (P (s 2) (s 3)) a c)
                     (pairAt (P (s 0) (s 1)) (P (s 0) (s 2)) (P (s 0) (s 3))
                             (P (s 1) (s 2)) (P (s 1) (s 3)) (P (s 2) (s 3)) a d)
                     (pairAt (P (s 0) (s 1)) (P (s 0) (s 2)) (P (s 0) (s 3))
                             (P (s 1) (s 2)) (P (s 1) (s 3)) (P (s 2) (s 3)) b c)
                     (pairAt (P (s 0) (s 1)) (P (s 0) (s 2)) (P (s 0) (s 3))
                             (P (s 1) (s 2)) (P (s 1) (s 3)) (P (s 2) (s 3)) b d)
                     (pairAt (P (s 0) (s 1)) (P (s 0) (s 2)) (P (s 0) (s 3))
                             (P (s 1) (s 2)) (P (s 1) (s 3)) (P (s 2) (s 3)) c d)) =
        (perms4List.map fun ⟨a, b, c, d⟩ =>
          rawVal4 cert (P (s a) (s b)) (P (s a) (s c)) (P (s a) (s d))
                       (P (s b) (s c)) (P (s b) (s d)) (P (s c) (s d))) := by
      refine List.map_congr_left fun x _ => ?_
      rcases x with ⟨a, b, c, d⟩
      simp only [hpairAt]
    rw [hrew, perms4List_sum_eq_perm_sum]
  exact (hsym_F (t ∘ σ)).trans ((Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun _ => rfl).trans (hsym_F t).symm)

/-- **Master Exact Finite-`n` Theorem for `N = 4`, `q = 4` Layered-Ball Distance Flag Algebras.**
Given any certificate `cert : DistCert4 p qden` passing `checkAllPsd cert = true` and
`checkAllQuads4 cert = true`, every finite loopless digraph on `n ≥ 1` vertices with
`CH.MinOutdegreeAtLeast G n r` and `p * n ≤ qden * r` has a directed cycle of length `≤ 4`. -/
theorem ch_of_distCert4 {p qden : ℕ}
    (cert : DistCert4 p qden)
    (hpsd : checkAllPsd cert = true)
    (hquads : checkAllQuads4 cert = true) :
    ∀ {n r : ℕ} (G : CH.Digraph),
      0 < n → CH.Loopless G n → CH.MinOutdegreeAtLeast G n r → p * n ≤ qden * r →
      CH.HasDirectedCycleAtMost G n 4 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro r G hn hloop hdeg hbound
    by_contra hnoq
    let P : Fin n → Fin n → ℕ × ℕ := fun u v => (distCap G n 4 u v, distCap G n 4 v u)
    have hPdiag : ∀ u : Fin n, P u u = (0, 0) := by
      intro u; have h0 := (distCap_eq_zero_iff G (q := 4) (by omega) u u).mpr rfl; simp [P, h0]
    have hPrev : ∀ u v : Fin n, P v u = revPair (P u v) := fun _ _ => rfl
    have hP_valid : ∀ u v : Fin n, P u v ∈ validPairs4 := by
      intro u v
      apply mem_validPairs4
      simp only [validPairBool4, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq]
      refine ⟨⟨distCap_le_q G n 4 u v, distCap_le_q G n 4 v u⟩, ?_⟩
      by_cases huv : u = v
      · subst huv
        have h0 := (distCap_eq_zero_iff G (q := 4) (by omega) u u).mpr rfl
        exact Or.inl ⟨h0, h0⟩
      · have h1 := mt (distCap_eq_zero_iff G (q := 4) (by omega) u v).mp huv
        have h2 := mt (distCap_eq_zero_iff G (q := 4) (by omega) v u).mp (Ne.symm huv)
        have hg := distCap_girth (q := 4) (by omega) hloop hnoq huv
        exact Or.inr ⟨⟨by omega, by omega⟩, hg⟩
    have hT_valid : ∀ u v w : Fin n, validTripleBool (P u v) (P u w) (P v w) = true := by
      intro u v w
      simp only [validTripleBool, Bool.and_eq_true, Nat.ble_eq, P]
      exact ⟨⟨⟨⟨⟨distCap_triangle G n 4 u w v, distCap_triangle G n 4 v w u⟩,
                 distCap_triangle G n 4 u v w⟩, distCap_triangle G n 4 w v u⟩,
               distCap_triangle G n 4 v u w⟩, distCap_triangle G n 4 w u v⟩
    -- Extract PSD block checks
    have hpsd' := hpsd
    unfold checkAllPsd at hpsd'
    simp only [Bool.and_eq_true] at hpsd'
    rcases hpsd' with ⟨⟨⟨⟨hpsd1, hpsd14⟩, hpsd23⟩, hfm14⟩, hfm23⟩
    have hfm14_le : ∀ idx : ℕ, cert.flagMap14.get idx ≤ cert.nf14 := fun idx =>
      Nat.ble_eq.mp (BinTree.get_of_all cert.flagMap14 hfm14 idx)
    have hfm23_le : ∀ idx : ℕ, cert.flagMap23.get idx ≤ cert.nf23 := fun idx =>
      Nat.ble_eq.mp (BinTree.get_of_all cert.flagMap23 hfm23 idx)
    -- 1. Total sum of rawVal4 over (Fin n)^4 is ≥ 0
    have hraw_nonneg : (0 : ℤ) ≤ ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n,
        rawVal4 cert (P u v) (P u w) (P u z) (P v w) (P v z) (P w z) := by
      have hsplit : ∀ u v w z : Fin n,
          rawVal4 cert (P u v) (P u w) (P u z) (P v w) (P v z) (P w z) =
          ((cert.psdQ1.get (pairId4 (P u w))).get (pairId4 (P u z))) +
          (if pairId4 (P u v) == 1 then
              (cert.psdQ14.get (cert.flagMap14.get (pairId4 (P u w) * 11 + pairId4 (P v w)))).get
                (cert.flagMap14.get (pairId4 (P u z) * 11 + pairId4 (P v z)))
            else if pairId4 (P u v) == 2 then
              (cert.psdQ23.get (cert.flagMap23.get (pairId4 (P u w) * 11 + pairId4 (P v w)))).get
                (cert.flagMap23.get (pairId4 (P u z) * 11 + pairId4 (P v z)))
            else 0) +
          ((cert.pairOutY.get (pairId4 (P u v)) : ℤ) *
            (if (P u z).1 == 1 then (qden : ℤ) - (p : ℤ) else -(p : ℤ))) +
          ((cert.pairCuts.get (pairId4 (P u v))).foldl
            (fun acc c => acc + pairCutEval p qden (P u v) (P u z) (P v z) c) 0) +
          ((cert.triOutY.get (tripleCode4 (P u v) (P u w) (P v w)) : ℤ) *
            (if (P u z).1 == 1 then (qden : ℤ) - (p : ℤ) else -(p : ℤ))) +
          ((cert.triCuts.get (tripleCode4 (P u v) (P u w) (P v w))).foldl
            (fun acc c => acc + triCutEval p qden (P u v) (P u w) (P v w) (P u z) (P v z) c) 0) :=
        fun _ _ _ _ => rfl
      simp_rw [hsplit]
      simp only [Finset.sum_add_distrib]
      refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_) ?_
      · -- t1 PSD
        exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun _ _ =>
          sum_psd_block_nonneg hpsd1 (fun w => pairId4 (P u w))
            (fun w => le_of_lt (pairId4_lt_11 (hP_valid u w)))
      · -- t2_1_4 and t2_2_3 PSD
        refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_
        split_ifs
        · exact sum_psd_block_nonneg hpsd14
            (fun w => cert.flagMap14.get (pairId4 (P u w) * 11 + pairId4 (P v w)))
            (fun w => hfm14_le _)
        · exact sum_psd_block_nonneg hpsd23
            (fun w => cert.flagMap23.get (pairId4 (P u w) * 11 + pairId4 (P v w)))
            (fun w => hfm23_le _)
        · simp
      · -- pairOutY
        refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun _ _ => ?_
        rw [← Finset.mul_sum]
        exact mul_nonneg (Nat.cast_nonneg _) (sum_degAtom_nonneg hloop hdeg hbound u)
      · -- pairCuts
        refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun _ _ => ?_
        have hfold : ∀ z : Fin n,
            (cert.pairCuts.get (pairId4 (P u v))).foldl
              (fun acc c => acc + pairCutEval p qden (P u v) (P u z) (P v z) c) 0 =
            ((cert.pairCuts.get (pairId4 (P u v))).map
              (fun c => pairCutEval p qden (P u v) (P u z) (P v z) c)).sum := by
          intro z; rw [foldl_add_eq_sum, zero_add]
        simp_rw [hfold]
        generalize cert.pairCuts.get (pairId4 (P u v)) = cs
        induction cs with
        | nil => simp
        | cons c cs ihc =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
          exact add_nonneg (sum_pairCutEval_nonneg hloop hdeg hbound hnoq
            (fun m hm hmpos H r' hl hd hb => ih m hm H hmpos hl hd hb) u v c) ihc
      · -- triOutY
        refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun w _ => ?_
        rw [← Finset.mul_sum]
        exact mul_nonneg (Nat.cast_nonneg _) (sum_degAtom_nonneg hloop hdeg hbound u)
      · -- triCuts
        refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun w _ => ?_
        have hfold : ∀ z : Fin n,
            (cert.triCuts.get (tripleCode4 (P u v) (P u w) (P v w))).foldl
              (fun acc c => acc + triCutEval p qden (P u v) (P u w) (P v w) (P u z) (P v z) c) 0 =
            ((cert.triCuts.get (tripleCode4 (P u v) (P u w) (P v w))).map
              (fun c => triCutEval p qden (P u v) (P u w) (P v w) (P u z) (P v z) c)).sum := by
          intro z; rw [foldl_add_eq_sum, zero_add]
        simp_rw [hfold]
        generalize cert.triCuts.get (tripleCode4 (P u v) (P u w) (P v w)) = cs
        induction cs with
        | nil => simp
        | cons c cs ihc =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
          exact add_nonneg (sum_triCutEval_nonneg hloop hdeg hbound hnoq
            (fun m hm hmpos H r' hl hd hb => ih m hm H hmpos hl hd hb) u v w c) ihc
    -- 2. Sum of symVal4 over (Fin n)^4 equals 24 * sum of rawVal4 ≥ 0
    let Fraw : Fin n → Fin n → Fin n → Fin n → ℤ :=
      fun a b c d => rawVal4 cert (P a b) (P a c) (P a d) (P b c) (P b d) (P c d)
    have hsym_sum : (∑ t : Fin 4 → Fin n,
        symVal4 cert (P (t 0) (t 1)) (P (t 0) (t 2)) (P (t 0) (t 3))
                     (P (t 1) (t 2)) (P (t 1) (t 3)) (P (t 2) (t 3))) =
        24 * (∑ t : Fin 4 → Fin n, Fraw (t 0) (t 1) (t 2) (t 3)) := by
      have hpairAt : ∀ (t : Fin 4 → Fin n) (a b : Fin 4),
          pairAt (P (t 0) (t 1)) (P (t 0) (t 2)) (P (t 0) (t 3))
                 (P (t 1) (t 2)) (P (t 1) (t 3)) (P (t 2) (t 3)) a b = P (t a) (t b) := by
        intro t a b; fin_cases a <;> fin_cases b <;> (simp only [pairAt, hPdiag, ← hPrev]; try rfl)
      have hrew : ∀ t : Fin 4 → Fin n,
          symVal4 cert (P (t 0) (t 1)) (P (t 0) (t 2)) (P (t 0) (t 3))
                       (P (t 1) (t 2)) (P (t 1) (t 3)) (P (t 2) (t 3)) =
          (perms4List.map fun ⟨a, b, c, d⟩ => Fraw (t a) (t b) (t c) (t d)).sum := by
        intro t
        unfold symVal4
        rw [foldl_add_eq_sum, zero_add]
        refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
        rcases x with ⟨a, b, c, d⟩
        simp only [hpairAt, Fraw]
      simp_rw [hrew]
      exact sum_perms4List_eq Fraw
    rw [sum4_nested_eq Fraw] at hraw_nonneg
    -- 3. Every term symVal4 < 0 via S4 symmetry reduction to isMinQuad4!
    have hterm_neg : ∀ t : Fin 4 → Fin n,
        symVal4 cert (P (t 0) (t 1)) (P (t 0) (t 2)) (P (t 0) (t 3))
                     (P (t 1) (t 2)) (P (t 1) (t 3)) (P (t 2) (t 3)) < 0 := by
      have hmin_neg : ∀ s : Fin 4 → Fin n,
          isMinQuad4 (P (s 0) (s 1)) (P (s 0) (s 2)) (P (s 0) (s 3))
                     (P (s 1) (s 2)) (P (s 1) (s 3)) (P (s 2) (s 3)) = true →
          symVal4 cert (P (s 0) (s 1)) (P (s 0) (s 2)) (P (s 0) (s 3))
                       (P (s 1) (s 2)) (P (s 1) (s 3)) (P (s 2) (s 3)) < 0 := by
        intro s hmin
        unfold isMinQuad4 at hmin
        simp only [Bool.and_eq_true, Nat.ble_eq] at hmin
        rcases hmin with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h01r, h02⟩, h02r⟩, h03⟩, h03r⟩, h12⟩, h12r⟩, h13⟩, h13r⟩, h23⟩, h23r⟩, hfl⟩
        have hmem_half : P (s 0) (s 1) ∈ halfValidPairs4 := by
          have hpv := hP_valid (s 0) (s 1)
          have hle : (P (s 0) (s 1)).1 ≤ (P (s 0) (s 1)).2 := by
            simp only [pairCode4, revPair] at h01r; omega
          generalize P (s 0) (s 1) = x at hpv hle ⊢
          rcases x with ⟨a, b⟩
          simp only [validPairs4, List.mem_cons, List.not_mem_nil, or_false] at hpv
          rcases hpv with h | h | h | h | h | h | h | h | h | h | h <;> cases h <;> first | omega | decide
        have hmem_f1 : (P (s 0) (s 2), P (s 1) (s 2)) ∈ validFlagsFor (P (s 0) (s 1)) := by
          unfold validFlagsFor
          rw [List.mem_flatMap]
          refine ⟨P (s 0) (s 2), hP_valid (s 0) (s 2), List.mem_map.mpr ⟨P (s 1) (s 2), ?_, rfl⟩⟩
          exact List.mem_filter.mpr ⟨hP_valid (s 1) (s 2), hT_valid (s 0) (s 1) (s 2)⟩
        have hmem_f2 : (P (s 0) (s 3), P (s 1) (s 3)) ∈ validFlagsFor (P (s 0) (s 1)) := by
          unfold validFlagsFor
          rw [List.mem_flatMap]
          refine ⟨P (s 0) (s 3), hP_valid (s 0) (s 3), List.mem_map.mpr ⟨P (s 1) (s 3), ?_, rfl⟩⟩
          exact List.mem_filter.mpr ⟨hP_valid (s 1) (s 3), hT_valid (s 0) (s 1) (s 3)⟩
        unfold checkAllQuads4 at hquads
        rw [List.all_eq_true] at hquads
        have h1 := hquads (P (s 0) (s 1)) hmem_half
        rw [List.all_eq_true] at h1
        have h2 := h1 (P (s 0) (s 2), P (s 1) (s 2)) hmem_f1
        unfold checkFlagSlice at h2
        have hcond1 : (Nat.ble (pairCode4 (P (s 0) (s 1))) (pairCode4 (P (s 0) (s 2))) &&
            Nat.ble (pairCode4 (P (s 0) (s 1))) (pairCode4 (revPair (P (s 0) (s 2)))) &&
            Nat.ble (pairCode4 (P (s 0) (s 1))) (pairCode4 (P (s 1) (s 2))) &&
            Nat.ble (pairCode4 (P (s 0) (s 1))) (pairCode4 (revPair (P (s 1) (s 2))))) = true := by
          simp only [Bool.and_eq_true, Nat.ble_eq]; exact ⟨⟨⟨h02, h02r⟩, h12⟩, h12r⟩
        simp only [hcond1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at h2
        have h3 := h2 (P (s 0) (s 3), P (s 1) (s 3)) hmem_f2
        have hcond2 : (Nat.ble (pairId4 (P (s 0) (s 2)) * 11 + pairId4 (P (s 1) (s 2)))
              (pairId4 (P (s 0) (s 3)) * 11 + pairId4 (P (s 1) (s 3))) &&
            Nat.ble (pairCode4 (P (s 0) (s 1))) (pairCode4 (P (s 0) (s 3))) &&
            Nat.ble (pairCode4 (P (s 0) (s 1))) (pairCode4 (revPair (P (s 0) (s 3)))) &&
            Nat.ble (pairCode4 (P (s 0) (s 1))) (pairCode4 (P (s 1) (s 3))) &&
            Nat.ble (pairCode4 (P (s 0) (s 1))) (pairCode4 (revPair (P (s 1) (s 3))))) = true := by
          simp only [Bool.and_eq_true, Nat.ble_eq]; exact ⟨⟨⟨⟨hfl, h03⟩, h03r⟩, h13⟩, h13r⟩
        simp only [hcond2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at h3
        have h4 := h3 (P (s 2) (s 3)) (hP_valid (s 2) (s 3))
        have hcond3 : (validTripleBool (P (s 0) (s 2)) (P (s 0) (s 3)) (P (s 2) (s 3)) &&
            validTripleBool (P (s 1) (s 2)) (P (s 1) (s 3)) (P (s 2) (s 3)) &&
            Nat.ble (pairCode4 (P (s 0) (s 1))) (pairCode4 (P (s 2) (s 3))) &&
            Nat.ble (pairCode4 (P (s 0) (s 1))) (pairCode4 (revPair (P (s 2) (s 3))))) = true := by
          simp only [Bool.and_eq_true, Nat.ble_eq]
          exact ⟨⟨⟨hT_valid (s 0) (s 2) (s 3), hT_valid (s 1) (s 2) (s 3)⟩, h23⟩, h23r⟩
        simp only [hcond3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h4
        exact lt_zero_of_isNegInt h4
      intro t
      -- Pick the permutation σ minimizing pairCode4 (P (t (σ 0)) (t (σ 1))) then flagKey(σ 2) ≤ flagKey(σ 3)!
      let edges : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun x => x.1 ≠ x.2
      have hedges_ne : edges.Nonempty := ⟨(0, 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩⟩
      obtain ⟨⟨a, b⟩, hab_mem, hab_min⟩ :=
        Finset.exists_min_image edges (fun x => pairCode4 (P (t x.1) (t x.2))) hedges_ne
      have hab_ne : a ≠ b := (Finset.mem_filter.mp hab_mem).2
      -- Find the remaining two distinct elements c, d ∈ Fin 4 \ {a, b}
      have hrem : ∃ c d : Fin 4, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
        fin_cases a <;> fin_cases b <;> first | exact (hab_ne rfl).elim | decide
      obtain ⟨c0, d0, hac0, had0, hbc0, hbd0, hcd0⟩ := hrem
      let kC := pairId4 (P (t a) (t c0)) * 11 + pairId4 (P (t b) (t c0))
      let kD := pairId4 (P (t a) (t d0)) * 11 + pairId4 (P (t b) (t d0))
      have hpick_cd : ∃ c d : Fin 4,
          a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
          pairId4 (P (t a) (t c)) * 11 + pairId4 (P (t b) (t c)) ≤
          pairId4 (P (t a) (t d)) * 11 + pairId4 (P (t b) (t d)) := by
        by_cases hle : kC ≤ kD
        · exact ⟨c0, d0, hac0, had0, hbc0, hbd0, hcd0, hle⟩
        · exact ⟨d0, c0, had0, hac0, hbd0, hbc0, hcd0.symm, by omega⟩
      obtain ⟨c, d, hac, had, hbc, hbd, hcd, hfl_le⟩ := hpick_cd
      let σ : Equiv.Perm (Fin 4) := permOf4 a b c d hab_ne hac had hbc hbd hcd
      have hσ0 : σ 0 = a := rfl
      have hσ1 : σ 1 = b := rfl
      have hσ2 : σ 2 = c := rfl
      have hσ3 : σ 3 = d := rfl
      rw [← symVal4_perm_eq cert P hPdiag hPrev t σ]
      apply hmin_neg (t ∘ σ)
      have hle_edge : ∀ x y : Fin 4, x ≠ y →
          pairCode4 (P (t a) (t b)) ≤ pairCode4 (P (t x) (t y)) := fun x y hxy =>
        hab_min (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩)
      unfold isMinQuad4
      simp only [Function.comp_apply, hσ0, hσ1, hσ2, hσ3, Bool.and_eq_true, Nat.ble_eq, ← hPrev]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hle_edge b a hab_ne.symm, hle_edge a c hac⟩, hle_edge c a hac.symm⟩,
        hle_edge a d had⟩, hle_edge d a had.symm⟩, hle_edge b c hbc⟩, hle_edge c b hbc.symm⟩,
        hle_edge b d hbd⟩, hle_edge d b hbd.symm⟩, hle_edge c d hcd⟩, hle_edge d c hcd.symm⟩, hfl_le⟩
    -- 4. Contradiction: sum of strictly negative integers over nonempty (Fin 4 → Fin n) is < 0!
    have hne4 : (Finset.univ : Finset (Fin 4 → Fin n)).Nonempty :=
      ⟨fun _ => ⟨0, hn⟩, Finset.mem_univ _⟩
    have hsum_neg : ∑ t : Fin 4 → Fin n,
        symVal4 cert (P (t 0) (t 1)) (P (t 0) (t 2)) (P (t 0) (t 3))
                     (P (t 1) (t 2)) (P (t 1) (t 3)) (P (t 2) (t 3)) < 0 := by
      have := Finset.sum_lt_sum_of_nonempty hne4
        (f := fun t : Fin 4 → Fin n =>
          symVal4 cert (P (t 0) (t 1)) (P (t 0) (t 2)) (P (t 0) (t 3))
                       (P (t 1) (t 2)) (P (t 1) (t 3)) (P (t 2) (t 3)))
        (g := fun _ => (0 : ℤ)) (fun t _ => hterm_neg t)
      simpa using this
    linarith

/-! ### 5. Fast Collapsed `S₄` Pure-Kernel Evaluator (`FastTables4`) -/

/-- Inverse of `pairId4` on `0..10`. -/
def idToPair4 : ℕ → ℕ × ℕ
  | 0 => (0, 0) | 1 => (1, 4) | 2 => (2, 3) | 3 => (2, 4) | 4 => (3, 2)
  | 5 => (3, 3) | 6 => (3, 4) | 7 => (4, 1) | 8 => (4, 2) | 9 => (4, 3)
  | _ => (4, 4)

/-- Reversed pair ID (`pairId4 (revPair p)`). -/
def revId4 : ℕ → ℕ
  | 0 => 0 | 1 => 7 | 2 => 4 | 3 => 8 | 4 => 2
  | 5 => 5 | 6 => 9 | 7 => 1 | 8 => 3 | 9 => 6
  | _ => 10

/-- Forward distance `p.1` from `pairId4 p`. -/
def d1OfId4 : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2 | 4 => 3 | 5 => 3 | 6 => 3 | _ => 4

private lemma idToPair4_pairId4 {p : ℕ × ℕ} (hp : p ∈ validPairs4) : idToPair4 (pairId4 p) = p := by
  rcases p with ⟨a, b⟩
  simp only [validPairs4, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h <;> cases h <;> rfl

private lemma revId4_pairId4 {p : ℕ × ℕ} (hp : p ∈ validPairs4) : revId4 (pairId4 p) = pairId4 (revPair p) := by
  rcases p with ⟨a, b⟩
  simp only [validPairs4, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h <;> cases h <;> rfl

private lemma d1OfId4_pairId4 {p : ℕ × ℕ} (hp : p ∈ validPairs4) : d1OfId4 (pairId4 p) = p.1 := by
  rcases p with ⟨a, b⟩
  simp only [validPairs4, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h <;> cases h <;> rfl

private lemma revPair_mem_validPairs4 {p : ℕ × ℕ} (hp : p ∈ validPairs4) : revPair p ∈ validPairs4 := by
  rcases p with ⟨a, b⟩
  simp only [validPairs4, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h <;> cases h <;> decide

private lemma psdQ_symm_of_checkPsdBlock {nf rk : ℕ} {psdL psdQ : BinTree (BinTree ℤ)}
    (hchk : checkPsdBlock nf rk psdL psdQ = true) {i j : ℕ} (hi : i ≤ nf) (hj : j ≤ nf) :
    (psdQ.get i).get j = (psdQ.get j).get i := by
  have hQ : ∀ a b : ℕ, a ≤ nf → b ≤ nf →
      (psdQ.get a).get b = ∑ r : Fin rk, (psdL.get r.val).get a * (psdL.get r.val).get b := by
    intro a b ha hb
    unfold checkPsdBlock at hchk; rw [List.all_eq_true] at hchk
    have h1 := hchk a (List.mem_range.mpr (Nat.lt_succ_of_le ha))
    unfold checkPsdRow at h1; rw [List.all_eq_true] at h1
    have h2 := h1 b (List.mem_range.mpr (Nat.lt_succ_of_le hb))
    rw [beq_iff_eq] at h2; rw [h2, foldl_range_eq_fin_sum]
  rw [hQ i j hi hj, hQ j i hj hi]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Precomputed auxiliary lookup tables for fast `S₄`-collapsed pure-kernel evaluation. -/
structure FastTables4 where
  tri6Sum : BinTree ℤ
  triEntry : BinTree (ℕ × ℕ × ℕ)

/-- Combined `(t1 + pairOut + pairCuts)` base function on ordered triple IDs `(i01, i03, i13)`. -/
def rawBase3 {p qden : ℕ} (cert : DistCert4 p qden) (i01 i03 i13 : ℕ) : ℤ :=
  let p01 := idToPair4 i01
  let p03 := idToPair4 i03
  let p13 := idToPair4 i13
  (cert.psdQ1.get i01).get i03 +
  (cert.pairOutY.get i01 : ℤ) * (if p03.1 == 1 then (qden : ℤ) - (p : ℤ) else -(p : ℤ)) +
  (cert.pairCuts.get i01).foldl (fun acc c => acc + pairCutEval p qden p01 p03 p13 c) 0

/-- Row checker for `tri6Sum` (`11 × 11` per `i01`). -/
def checkTri6SumRow {p qden : ℕ} (cert : DistCert4 p qden) (tri6Sum : BinTree ℤ) (i01 : ℕ) : Bool :=
  (List.range 11).all fun i02 =>
    (List.range 11).all fun i12 =>
      let r01 := revId4 i01; let r02 := revId4 i02; let r12 := revId4 i12
      tri6Sum.get ((i01 * 11 + i02) * 11 + i12) ==
        rawBase3 cert i01 i02 i12 +
        rawBase3 cert i02 i01 r12 +
        rawBase3 cert r01 i12 i02 +
        rawBase3 cert i12 r01 r02 +
        rawBase3 cert r02 r12 i01 +
        rawBase3 cert r12 r02 r01

def checkTri6Sum {p qden : ℕ} (cert : DistCert4 p qden) (tri6Sum : BinTree ℤ) : Bool :=
  (List.range 11).all (checkTri6SumRow cert tri6Sum)

@[inline] def expFast (p qden : ℕ) (inS inSn : Bool) : ℤ :=
  if inS then 0 else if inSn then (qden : ℤ) - (p : ℤ) else -(p : ℤ)

private lemma expFast_eq_expAtomVal (p qden : ℕ) {inS inSn : Bool} (himp : inS = true → inSn = true) :
    expFast p qden inS inSn = expAtomVal p qden inS inSn := by
  unfold expFast expAtomVal; cases inS <;> cases inSn <;> simp_all

/-- Fast inline evaluator for a single packed `TriCut` (`0` = empty, `1..11` = exp templates). -/
@[inline] def evalTriPacked (p qden packed d03 d13 : ℕ) : ℤ :=
  if Nat.beq packed 0 then 0
  else
    let wt : ℤ := Int.ofNat (Nat.shiftRight packed 4)
    let atom : ℤ :=
      match Nat.land packed 15 with
      | 1  => expFast p qden (Nat.ble d03 1 && Nat.ble d13 1) (Nat.ble d03 2 && Nat.ble d13 2)
      | 2  => expFast p qden (Nat.ble d03 1 && Nat.ble d13 2) (Nat.ble d03 2 && Nat.ble d13 3)
      | 3  => expFast p qden (Nat.ble d03 1 && Nat.ble d13 3) (Nat.ble d03 2 && Nat.ble d13 4)
      | 4  => expFast p qden (Nat.ble d03 2 && Nat.ble d13 1) (Nat.ble d03 3 && Nat.ble d13 2)
      | 5  => expFast p qden (Nat.ble d03 2 && Nat.ble d13 2) (Nat.ble d03 3 && Nat.ble d13 3)
      | 6  => expFast p qden (Nat.ble d03 3 && Nat.ble d13 1) (Nat.ble d03 4 && Nat.ble d13 2)
      | 7  => expFast p qden (Nat.ble d03 3 && Nat.ble d13 2) (Nat.ble d03 4 && Nat.ble d13 3)
      | 8  => expFast p qden (Nat.ble d03 1 || Nat.ble d13 1) (Nat.ble d03 2 || Nat.ble d13 2)
      | 9  => expFast p qden (Nat.ble d03 2 || Nat.ble d13 2) (Nat.ble d03 3 || Nat.ble d13 3)
      | 10 => expFast p qden (Nat.ble d03 1) (Nat.ble d03 2)
      | 11 => expFast p qden (Nat.ble d03 2) (Nat.ble d03 3)
      | _  => 0
    wt * atom

/-- Fast combined `(triOutY + up to 2 triCuts)` evaluator for a triple entry `(outY, c1, c2)`. -/
@[inline] def evalTriEntry (p qden : ℕ) (e : ℕ × ℕ × ℕ) (d03 d13 : ℕ) : ℤ :=
  (if Nat.beq e.1 0 then 0 else Int.ofNat e.1 * (if Nat.beq d03 1 then (qden : ℤ) - (p : ℤ) else -(p : ℤ))) +
  evalTriPacked p qden e.2.1 d03 d13 +
  evalTriPacked p qden e.2.2 d03 d13

def checkPackedCut (p01 p02 p12 : ℕ × ℕ) (c : TriCut) (packed : ℕ) : Bool :=
  let tpl := Nat.land packed 15
  let wt := Nat.shiftRight packed 4
  !(Nat.beq packed 0) &&
  Nat.beq c.wt wt && Nat.beq c.mode 0 && triCutValid p01 p02 p12 c &&
  match tpl with
  | 1  => Nat.beq c.op 2 && Nat.beq c.k1 1 && Nat.beq c.k2 1
  | 2  => Nat.beq c.op 2 && Nat.beq c.k1 1 && Nat.beq c.k2 2
  | 3  => Nat.beq c.op 2 && Nat.beq c.k1 1 && Nat.beq c.k2 3
  | 4  => Nat.beq c.op 2 && Nat.beq c.k1 2 && Nat.beq c.k2 1
  | 5  => Nat.beq c.op 2 && Nat.beq c.k1 2 && Nat.beq c.k2 2
  | 6  => Nat.beq c.op 2 && Nat.beq c.k1 3 && Nat.beq c.k2 1
  | 7  => Nat.beq c.op 2 && Nat.beq c.k1 3 && Nat.beq c.k2 2
  | 8  => Nat.beq c.op 1 && Nat.beq c.k1 1 && Nat.beq c.k2 1
  | 9  => Nat.beq c.op 1 && Nat.beq c.k1 2 && Nat.beq c.k2 2
  | 10 => Nat.beq c.op 0 && Nat.beq c.k1 1
  | 11 => Nat.beq c.op 0 && Nat.beq c.k1 2
  | _  => false

def checkTriEntryOne (p01 p02 p12 : ℕ × ℕ) (outY : ℕ) (cuts : List TriCut) (e : ℕ × ℕ × ℕ) : Bool :=
  Nat.beq e.1 outY &&
  match cuts with
  | [] => Nat.beq e.2.1 0 && Nat.beq e.2.2 0
  | [c1] => checkPackedCut p01 p02 p12 c1 e.2.1 && Nat.beq e.2.2 0
  | [c1, c2] => checkPackedCut p01 p02 p12 c1 e.2.1 && checkPackedCut p01 p02 p12 c2 e.2.2
  | _ => false

def checkTriEntryRow {p qden : ℕ} (cert : DistCert4 p qden) (triEntry : BinTree (ℕ × ℕ × ℕ)) (i01 : ℕ) : Bool :=
  let p01 := idToPair4 i01
  (List.range 11).all fun i02 =>
    let p02 := idToPair4 i02
    (List.range 11).all fun i12 =>
      let p12 := idToPair4 i12
      let tc := (i01 * 11 + i02) * 11 + i12
      checkTriEntryOne p01 p02 p12 (cert.triOutY.get tc) (cert.triCuts.get tc) (triEntry.get tc)

def checkTriEntry {p qden : ℕ} (cert : DistCert4 p qden) (triEntry : BinTree (ℕ × ℕ × ℕ)) : Bool :=
  (List.range 11).all (checkTriEntryRow cert triEntry)

def checkFastTables {p qden : ℕ} (cert : DistCert4 p qden) (ft : FastTables4) : Bool :=
  checkTri6Sum cert ft.tri6Sum && checkTriEntry cert ft.triEntry

private lemma evalTriPacked_eq_cut (p qden : ℕ) (p01 p02 p12 p03 p13 : ℕ × ℕ)
    (c : TriCut) (packed : ℕ) (h : checkPackedCut p01 p02 p12 c packed = true) :
    evalTriPacked p qden packed p03.1 p13.1 = triCutEval p qden p01 p02 p12 p03 p13 c := by
  unfold checkPackedCut at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] at h
  rcases h with ⟨⟨⟨⟨hp0, hwt⟩, hmode⟩, hval⟩, htpl⟩
  unfold evalTriPacked triCutEval
  simp only [hp0, Bool.false_eq_true, ↓reduceIte, hval, hmode, show (0 == 0) = true from rfl]
  rw [hwt]
  congr 1
  have hlt16 : Nat.land packed 15 < 16 := by
    have hle : packed &&& 15 ≤ 15 := Nat.and_le_right
    exact Nat.lt_succ_of_le hle
  generalize Nat.land packed 15 = tpl at hlt16 htpl ⊢
  rcases c with ⟨cwt, cmode, cop, ck1, ck2⟩
  dsimp only at htpl ⊢
  interval_cases tpl <;> simp only [Bool.and_eq_true, Nat.beq_eq] at htpl
  · exact Bool.noConfusion htpl
  · rcases htpl with ⟨⟨rfl, rfl⟩, rfl⟩
    exact expFast_eq_expAtomVal p qden (by simp only [Bool.and_eq_true, Nat.ble_eq]; omega)
  · rcases htpl with ⟨⟨rfl, rfl⟩, rfl⟩
    exact expFast_eq_expAtomVal p qden (by simp only [Bool.and_eq_true, Nat.ble_eq]; omega)
  · rcases htpl with ⟨⟨rfl, rfl⟩, rfl⟩
    exact expFast_eq_expAtomVal p qden (by simp only [Bool.and_eq_true, Nat.ble_eq]; omega)
  · rcases htpl with ⟨⟨rfl, rfl⟩, rfl⟩
    exact expFast_eq_expAtomVal p qden (by simp only [Bool.and_eq_true, Nat.ble_eq]; omega)
  · rcases htpl with ⟨⟨rfl, rfl⟩, rfl⟩
    exact expFast_eq_expAtomVal p qden (by simp only [Bool.and_eq_true, Nat.ble_eq]; omega)
  · rcases htpl with ⟨⟨rfl, rfl⟩, rfl⟩
    exact expFast_eq_expAtomVal p qden (by simp only [Bool.and_eq_true, Nat.ble_eq]; omega)
  · rcases htpl with ⟨⟨rfl, rfl⟩, rfl⟩
    exact expFast_eq_expAtomVal p qden (by simp only [Bool.and_eq_true, Nat.ble_eq]; omega)
  · rcases htpl with ⟨⟨rfl, rfl⟩, rfl⟩
    exact expFast_eq_expAtomVal p qden (by simp only [Bool.or_eq_true, Nat.ble_eq]; omega)
  · rcases htpl with ⟨⟨rfl, rfl⟩, rfl⟩
    exact expFast_eq_expAtomVal p qden (by simp only [Bool.or_eq_true, Nat.ble_eq]; omega)
  · rcases htpl with ⟨rfl, rfl⟩
    exact expFast_eq_expAtomVal p qden (by simp only [Nat.ble_eq]; omega)
  · rcases htpl with ⟨rfl, rfl⟩
    exact expFast_eq_expAtomVal p qden (by simp only [Nat.ble_eq]; omega)
  · exact Bool.noConfusion htpl
  · exact Bool.noConfusion htpl
  · exact Bool.noConfusion htpl
  · exact Bool.noConfusion htpl

private lemma evalTriEntry_eq (p qden : ℕ) (p01 p02 p12 p03 p13 : ℕ × ℕ)
    (outY : ℕ) (cuts : List TriCut) (e : ℕ × ℕ × ℕ)
    (h : checkTriEntryOne p01 p02 p12 outY cuts e = true) :
    evalTriEntry p qden e p03.1 p13.1 =
      (outY : ℤ) * (if p03.1 == 1 then (qden : ℤ) - (p : ℤ) else -(p : ℤ)) +
      cuts.foldl (fun acc c => acc + triCutEval p qden p01 p02 p12 p03 p13 c) 0 := by
  unfold checkTriEntryOne at h
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  rcases h with ⟨hout, hcuts⟩
  unfold evalTriEntry
  have houtTerm : (if Nat.beq e.1 0 then 0 else Int.ofNat e.1 * (if Nat.beq p03.1 1 then (qden : ℤ) - (p : ℤ) else -(p : ℤ))) =
      (outY : ℤ) * (if p03.1 == 1 then (qden : ℤ) - (p : ℤ) else -(p : ℤ)) := by
    rw [hout]
    by_cases hz : Nat.beq outY 0 = true
    · have h0 : outY = 0 := Nat.beq_eq.mp hz
      subst h0; simp
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]; rfl
  rw [houtTerm]
  match cuts with
  | [] =>
    simp only [Bool.and_eq_true, Nat.beq_eq] at hcuts
    rcases hcuts with ⟨h1, h2⟩
    rw [h1, h2]; simp [evalTriPacked]
  | [c1] =>
    simp only [Bool.and_eq_true, Nat.beq_eq] at hcuts
    rcases hcuts with ⟨h1, h2⟩
    rw [h2, evalTriPacked_eq_cut p qden p01 p02 p12 p03 p13 c1 e.2.1 h1]
    simp [evalTriPacked]
  | [c1, c2] =>
    simp only [Bool.and_eq_true] at hcuts
    rcases hcuts with ⟨h1, h2⟩
    rw [evalTriPacked_eq_cut p qden p01 p02 p12 p03 p13 c1 e.2.1 h1,
        evalTriPacked_eq_cut p qden p01 p02 p12 p03 p13 c2 e.2.2 h2]
    simp [add_assoc]
  | _ :: _ :: _ :: _ => simp at hcuts

/-- Single undirected-edge `t = 2` SOS contribution (sum of both orientations). -/
@[inline] def t2EdgeTerm {p qden : ℕ} (cert : DistCert4 p qden)
    (iab iba iac ibc iad ibd : ℕ) : ℤ :=
  (if Nat.beq iab 1 then
    (cert.psdQ14.get (cert.flagMap14.get (iac * 11 + ibc))).get
      (cert.flagMap14.get (iad * 11 + ibd))
  else if Nat.beq iab 2 then
    (cert.psdQ23.get (cert.flagMap23.get (iac * 11 + ibc))).get
      (cert.flagMap23.get (iad * 11 + ibd))
  else 0) +
  (if Nat.beq iba 1 then
    (cert.psdQ14.get (cert.flagMap14.get (ibc * 11 + iac))).get
      (cert.flagMap14.get (ibd * 11 + iad))
  else if Nat.beq iba 2 then
    (cert.psdQ23.get (cert.flagMap23.get (ibc * 11 + iac))).get
      (cert.flagMap23.get (ibd * 11 + iad))
  else 0)

/-- Fast `S₄`-collapsed evaluator using precomputed `tri6Sum`, 6-edge `t2`, and `triEntry`. -/
def symVal4Fast {p qden : ℕ} (cert : DistCert4 p qden) (ft : FastTables4)
    (i01 i02 i03 i12 i13 i23 : ℕ) : ℤ :=
  let i10 := revId4 i01; let i20 := revId4 i02; let i30 := revId4 i03
  let i21 := revId4 i12; let i31 := revId4 i13; let i32 := revId4 i23
  let d01 := d1OfId4 i01; let d10 := d1OfId4 i10
  let d02 := d1OfId4 i02; let d20 := d1OfId4 i20
  let d03 := d1OfId4 i03; let d30 := d1OfId4 i30
  let d12 := d1OfId4 i12; let d21 := d1OfId4 i21
  let d13 := d1OfId4 i13; let d31 := d1OfId4 i31
  let d23 := d1OfId4 i23; let d32 := d1OfId4 i32
  let s3 : ℤ :=
    ft.tri6Sum.get ((i01 * 11 + i02) * 11 + i12) +
    ft.tri6Sum.get ((i01 * 11 + i03) * 11 + i13) +
    ft.tri6Sum.get ((i02 * 11 + i03) * 11 + i23) +
    ft.tri6Sum.get ((i12 * 11 + i13) * 11 + i23)
  let s2 : ℤ := 2 * (
    t2EdgeTerm cert i01 i10 i02 i12 i03 i13 +
    t2EdgeTerm cert i02 i20 i01 i21 i03 i23 +
    t2EdgeTerm cert i03 i30 i01 i31 i02 i32 +
    t2EdgeTerm cert i12 i21 i10 i20 i13 i23 +
    t2EdgeTerm cert i13 i31 i10 i30 i12 i32 +
    t2EdgeTerm cert i23 i32 i20 i30 i21 i31)
  let st : ℤ :=
    evalTriEntry p qden (ft.triEntry.get ((i01 * 11 + i02) * 11 + i12)) d03 d13 +
    evalTriEntry p qden (ft.triEntry.get ((i02 * 11 + i01) * 11 + i21)) d03 d23 +
    evalTriEntry p qden (ft.triEntry.get ((i10 * 11 + i12) * 11 + i02)) d13 d03 +
    evalTriEntry p qden (ft.triEntry.get ((i12 * 11 + i10) * 11 + i20)) d13 d23 +
    evalTriEntry p qden (ft.triEntry.get ((i20 * 11 + i21) * 11 + i01)) d23 d03 +
    evalTriEntry p qden (ft.triEntry.get ((i21 * 11 + i20) * 11 + i10)) d23 d13 +
    evalTriEntry p qden (ft.triEntry.get ((i01 * 11 + i03) * 11 + i13)) d02 d12 +
    evalTriEntry p qden (ft.triEntry.get ((i03 * 11 + i01) * 11 + i31)) d02 d32 +
    evalTriEntry p qden (ft.triEntry.get ((i10 * 11 + i13) * 11 + i03)) d12 d02 +
    evalTriEntry p qden (ft.triEntry.get ((i13 * 11 + i10) * 11 + i30)) d12 d32 +
    evalTriEntry p qden (ft.triEntry.get ((i30 * 11 + i31) * 11 + i01)) d32 d02 +
    evalTriEntry p qden (ft.triEntry.get ((i31 * 11 + i30) * 11 + i10)) d32 d12 +
    evalTriEntry p qden (ft.triEntry.get ((i02 * 11 + i03) * 11 + i23)) d01 d21 +
    evalTriEntry p qden (ft.triEntry.get ((i03 * 11 + i02) * 11 + i32)) d01 d31 +
    evalTriEntry p qden (ft.triEntry.get ((i20 * 11 + i23) * 11 + i03)) d21 d01 +
    evalTriEntry p qden (ft.triEntry.get ((i23 * 11 + i20) * 11 + i30)) d21 d31 +
    evalTriEntry p qden (ft.triEntry.get ((i30 * 11 + i32) * 11 + i02)) d31 d01 +
    evalTriEntry p qden (ft.triEntry.get ((i32 * 11 + i30) * 11 + i20)) d31 d21 +
    evalTriEntry p qden (ft.triEntry.get ((i12 * 11 + i13) * 11 + i23)) d10 d20 +
    evalTriEntry p qden (ft.triEntry.get ((i13 * 11 + i12) * 11 + i32)) d10 d30 +
    evalTriEntry p qden (ft.triEntry.get ((i21 * 11 + i23) * 11 + i13)) d20 d10 +
    evalTriEntry p qden (ft.triEntry.get ((i23 * 11 + i21) * 11 + i31)) d20 d30 +
    evalTriEntry p qden (ft.triEntry.get ((i31 * 11 + i32) * 11 + i12)) d30 d10 +
    evalTriEntry p qden (ft.triEntry.get ((i32 * 11 + i31) * 11 + i21)) d30 d20
  s3 + s2 + st

lemma symVal4Fast_eq_symVal4 {p qden : ℕ} (cert : DistCert4 p qden) (ft : FastTables4)
    (hpsd : checkAllPsd cert = true) (hft : checkFastTables cert ft = true)
    {p01 p02 p03 p12 p13 p23 : ℕ × ℕ}
    (h01 : p01 ∈ validPairs4) (h02 : p02 ∈ validPairs4) (h03 : p03 ∈ validPairs4)
    (h12 : p12 ∈ validPairs4) (h13 : p13 ∈ validPairs4) (h23 : p23 ∈ validPairs4) :
    symVal4Fast cert ft (pairId4 p01) (pairId4 p02) (pairId4 p03)
      (pairId4 p12) (pairId4 p13) (pairId4 p23) =
    symVal4 cert p01 p02 p03 p12 p13 p23 := by
  have hpsd' := hpsd
  unfold checkAllPsd at hpsd'
  simp only [Bool.and_eq_true] at hpsd'
  rcases hpsd' with ⟨⟨⟨⟨_, hpsd14⟩, hpsd23⟩, hfm14⟩, hfm23⟩
  have hfm14_le : ∀ k, cert.flagMap14.get k ≤ cert.nf14 := fun k =>
    Nat.ble_eq.mp (BinTree.get_of_all cert.flagMap14 hfm14 k)
  have hfm23_le : ∀ k, cert.flagMap23.get k ≤ cert.nf23 := fun k =>
    Nat.ble_eq.mp (BinTree.get_of_all cert.flagMap23 hfm23 k)
  have hsym14 : ∀ a b, (cert.psdQ14.get (cert.flagMap14.get a)).get (cert.flagMap14.get b) =
      (cert.psdQ14.get (cert.flagMap14.get b)).get (cert.flagMap14.get a) := fun a b =>
    psdQ_symm_of_checkPsdBlock hpsd14 (hfm14_le a) (hfm14_le b)
  have hsym23 : ∀ a b, (cert.psdQ23.get (cert.flagMap23.get a)).get (cert.flagMap23.get b) =
      (cert.psdQ23.get (cert.flagMap23.get b)).get (cert.flagMap23.get a) := fun a b =>
    psdQ_symm_of_checkPsdBlock hpsd23 (hfm23_le a) (hfm23_le b)
  have hft' := hft
  unfold checkFastTables at hft'
  simp only [Bool.and_eq_true] at hft'
  rcases hft' with ⟨ht6, ht1⟩
  have htri6 : ∀ a b c : ℕ, a < 11 → b < 11 → c < 11 →
      ft.tri6Sum.get ((a * 11 + b) * 11 + c) =
        rawBase3 cert a b c + rawBase3 cert b a (revId4 c) +
        rawBase3 cert (revId4 a) c b + rawBase3 cert c (revId4 a) (revId4 b) +
        rawBase3 cert (revId4 b) (revId4 c) a + rawBase3 cert (revId4 c) (revId4 b) (revId4 a) := by
    intro a b c ha hb hc
    unfold checkTri6Sum at ht6; rw [List.all_eq_true] at ht6
    have r1 := ht6 a (List.mem_range.mpr ha)
    unfold checkTri6SumRow at r1; rw [List.all_eq_true] at r1
    have r2 := r1 b (List.mem_range.mpr hb)
    rw [List.all_eq_true] at r2
    exact beq_iff_eq.mp (r2 c (List.mem_range.mpr hc))
  have htri1 : ∀ pa pb pc pd pe : ℕ × ℕ,
      pa ∈ validPairs4 → pb ∈ validPairs4 → pc ∈ validPairs4 →
      evalTriEntry p qden (ft.triEntry.get ((pairId4 pa * 11 + pairId4 pb) * 11 + pairId4 pc)) pd.1 pe.1 =
        (cert.triOutY.get ((pairId4 pa * 11 + pairId4 pb) * 11 + pairId4 pc) : ℤ) *
          (if pd.1 == 1 then (qden : ℤ) - (p : ℤ) else -(p : ℤ)) +
        (cert.triCuts.get ((pairId4 pa * 11 + pairId4 pb) * 11 + pairId4 pc)).foldl
          (fun acc c => acc + triCutEval p qden pa pb pc pd pe c) 0 := by
    intro pa pb pc pd pe hpa hpb hpc
    unfold checkTriEntry at ht1; rw [List.all_eq_true] at ht1
    have r1 := ht1 (pairId4 pa) (List.mem_range.mpr (pairId4_lt_11 hpa))
    unfold checkTriEntryRow at r1; rw [List.all_eq_true] at r1
    have r2 := r1 (pairId4 pb) (List.mem_range.mpr (pairId4_lt_11 hpb))
    rw [List.all_eq_true] at r2
    have r3 := r2 (pairId4 pc) (List.mem_range.mpr (pairId4_lt_11 hpc))
    rw [idToPair4_pairId4 hpa, idToPair4_pairId4 hpb, idToPair4_pairId4 hpc] at r3
    exact evalTriEntry_eq p qden pa pb pc pd pe _ _ _ r3
  have ht2_sym : ∀ iab iac ibc iad ibd : ℕ,
      (if (iab == 1) = true then
        (cert.psdQ14.get (cert.flagMap14.get (iac * 11 + ibc))).get (cert.flagMap14.get (iad * 11 + ibd))
       else if (iab == 2) = true then
        (cert.psdQ23.get (cert.flagMap23.get (iac * 11 + ibc))).get (cert.flagMap23.get (iad * 11 + ibd))
       else 0) =
      (if Nat.beq iab 1 = true then
        (cert.psdQ14.get (cert.flagMap14.get (iad * 11 + ibd))).get (cert.flagMap14.get (iac * 11 + ibc))
       else if Nat.beq iab 2 = true then
        (cert.psdQ23.get (cert.flagMap23.get (iad * 11 + ibd))).get (cert.flagMap23.get (iac * 11 + ibc))
       else 0) := by
    intro iab iac ibc iad ibd
    have h1 : (iab == 1) = Nat.beq iab 1 := rfl
    have h2 : (iab == 2) = Nat.beq iab 2 := rfl
    rw [h1, h2]
    split_ifs
    · exact hsym14 _ _
    · exact hsym23 _ _
    · rfl
  have ht2_eq : ∀ iab iac ibc iad ibd : ℕ,
      (if (iab == 1) = true then
        (cert.psdQ14.get (cert.flagMap14.get (iac * 11 + ibc))).get (cert.flagMap14.get (iad * 11 + ibd))
       else if (iab == 2) = true then
        (cert.psdQ23.get (cert.flagMap23.get (iac * 11 + ibc))).get (cert.flagMap23.get (iad * 11 + ibd))
       else 0) =
      (if Nat.beq iab 1 = true then
        (cert.psdQ14.get (cert.flagMap14.get (iac * 11 + ibc))).get (cert.flagMap14.get (iad * 11 + ibd))
       else if Nat.beq iab 2 = true then
        (cert.psdQ23.get (cert.flagMap23.get (iac * 11 + ibc))).get (cert.flagMap23.get (iad * 11 + ibd))
       else 0) := fun _ _ _ _ _ => rfl
  have h10 := revPair_mem_validPairs4 h01
  have h20 := revPair_mem_validPairs4 h02
  have h30 := revPair_mem_validPairs4 h03
  have h21 := revPair_mem_validPairs4 h12
  have h31 := revPair_mem_validPairs4 h13
  have h32 := revPair_mem_validPairs4 h23
  have hb3 : ∀ pa pb pc : ℕ × ℕ, pa ∈ validPairs4 → pb ∈ validPairs4 → pc ∈ validPairs4 →
      rawBase3 cert (pairId4 pa) (pairId4 pb) (pairId4 pc) =
        (cert.psdQ1.get (pairId4 pa)).get (pairId4 pb) +
        (cert.pairOutY.get (pairId4 pa) : ℤ) * (if pb.1 == 1 then (qden : ℤ) - (p : ℤ) else -(p : ℤ)) +
        (cert.pairCuts.get (pairId4 pa)).foldl (fun acc c => acc + pairCutEval p qden pa pb pc c) 0 := by
    intro pa pb pc hpa hpb hpc
    unfold rawBase3
    rw [idToPair4_pairId4 hpa, idToPair4_pairId4 hpb, idToPair4_pairId4 hpc]
  unfold symVal4Fast symVal4 perms4List
  have hf0 : (0 : Fin 4).val = 0 := rfl
  have hf1 : (1 : Fin 4).val = 1 := rfl
  have hf2 : (2 : Fin 4).val = 2 := rfl
  have hf3 : (3 : Fin 4).val = 3 := rfl
  simp only [List.foldl_cons, List.foldl_nil, pairAt, hf0, hf1, hf2, hf3, t2EdgeTerm, rawVal4]
  rw [revId4_pairId4 h01, revId4_pairId4 h02, revId4_pairId4 h03,
      revId4_pairId4 h12, revId4_pairId4 h13, revId4_pairId4 h23,
      d1OfId4_pairId4 h01, d1OfId4_pairId4 h10, d1OfId4_pairId4 h02, d1OfId4_pairId4 h20,
      d1OfId4_pairId4 h03, d1OfId4_pairId4 h30, d1OfId4_pairId4 h12, d1OfId4_pairId4 h21,
      d1OfId4_pairId4 h13, d1OfId4_pairId4 h31, d1OfId4_pairId4 h23, d1OfId4_pairId4 h32]
  rw [htri6 _ _ _ (pairId4_lt_11 h01) (pairId4_lt_11 h02) (pairId4_lt_11 h12),
      htri6 _ _ _ (pairId4_lt_11 h01) (pairId4_lt_11 h03) (pairId4_lt_11 h13),
      htri6 _ _ _ (pairId4_lt_11 h02) (pairId4_lt_11 h03) (pairId4_lt_11 h23),
      htri6 _ _ _ (pairId4_lt_11 h12) (pairId4_lt_11 h13) (pairId4_lt_11 h23)]
  rw [revId4_pairId4 h01, revId4_pairId4 h02, revId4_pairId4 h03,
      revId4_pairId4 h12, revId4_pairId4 h13, revId4_pairId4 h23]
  rw [hb3 p01 p02 p12 h01 h02 h12, hb3 p02 p01 (revPair p12) h02 h01 h21,
      hb3 (revPair p01) p12 p02 h10 h12 h02, hb3 p12 (revPair p01) (revPair p02) h12 h10 h20,
      hb3 (revPair p02) (revPair p12) p01 h20 h21 h01, hb3 (revPair p12) (revPair p02) (revPair p01) h21 h20 h10,
      hb3 p01 p03 p13 h01 h03 h13, hb3 p03 p01 (revPair p13) h03 h01 h31,
      hb3 (revPair p01) p13 p03 h10 h13 h03, hb3 p13 (revPair p01) (revPair p03) h13 h10 h30,
      hb3 (revPair p03) (revPair p13) p01 h30 h31 h01, hb3 (revPair p13) (revPair p03) (revPair p01) h31 h30 h10,
      hb3 p02 p03 p23 h02 h03 h23, hb3 p03 p02 (revPair p23) h03 h02 h32,
      hb3 (revPair p02) p23 p03 h20 h23 h03, hb3 p23 (revPair p02) (revPair p03) h23 h20 h30,
      hb3 (revPair p03) (revPair p23) p02 h30 h32 h02, hb3 (revPair p23) (revPair p03) (revPair p02) h32 h30 h20,
      hb3 p12 p13 p23 h12 h13 h23, hb3 p13 p12 (revPair p23) h13 h12 h32,
      hb3 (revPair p12) p23 p13 h21 h23 h13, hb3 p23 (revPair p12) (revPair p13) h23 h21 h31,
      hb3 (revPair p13) (revPair p23) p12 h31 h32 h12, hb3 (revPair p23) (revPair p13) (revPair p12) h32 h31 h21]
  rw [htri1 p01 p02 p12 p03 p13 h01 h02 h12, htri1 p02 p01 (revPair p12) p03 p23 h02 h01 h21,
      htri1 (revPair p01) p12 p02 p13 p03 h10 h12 h02, htri1 p12 (revPair p01) (revPair p02) p13 p23 h12 h10 h20,
      htri1 (revPair p02) (revPair p12) p01 p23 p03 h20 h21 h01, htri1 (revPair p12) (revPair p02) (revPair p01) p23 p13 h21 h20 h10,
      htri1 p01 p03 p13 p02 p12 h01 h03 h13, htri1 p03 p01 (revPair p13) p02 (revPair p23) h03 h01 h31,
      htri1 (revPair p01) p13 p03 p12 p02 h10 h13 h03, htri1 p13 (revPair p01) (revPair p03) p12 (revPair p23) h13 h10 h30,
      htri1 (revPair p03) (revPair p13) p01 (revPair p23) p02 h30 h31 h01, htri1 (revPair p13) (revPair p03) (revPair p01) (revPair p23) p12 h31 h30 h10,
      htri1 p02 p03 p23 p01 (revPair p12) h02 h03 h23, htri1 p03 p02 (revPair p23) p01 (revPair p13) h03 h02 h32,
      htri1 (revPair p02) p23 p03 (revPair p12) p01 h20 h23 h03, htri1 p23 (revPair p02) (revPair p03) (revPair p12) (revPair p13) h23 h20 h30,
      htri1 (revPair p03) (revPair p23) p02 (revPair p13) p01 h30 h32 h02, htri1 (revPair p23) (revPair p03) (revPair p02) (revPair p13) (revPair p12) h32 h30 h20,
      htri1 p12 p13 p23 (revPair p01) (revPair p02) h12 h13 h23, htri1 p13 p12 (revPair p23) (revPair p01) (revPair p03) h13 h12 h32,
      htri1 (revPair p12) p23 p13 (revPair p02) (revPair p01) h21 h23 h13, htri1 p23 (revPair p12) (revPair p13) (revPair p02) (revPair p03) h23 h21 h31,
      htri1 (revPair p13) (revPair p23) p12 (revPair p03) (revPair p01) h31 h32 h12, htri1 (revPair p23) (revPair p13) (revPair p12) (revPair p03) (revPair p02) h32 h31 h21]
  rw [ht2_sym (pairId4 p01) (pairId4 p03) (pairId4 p13) (pairId4 p02) (pairId4 p12),
      ht2_sym (pairId4 (revPair p01)) (pairId4 p13) (pairId4 p03) (pairId4 p12) (pairId4 p02),
      ht2_sym (pairId4 p02) (pairId4 p03) (pairId4 p23) (pairId4 p01) (pairId4 (revPair p12)),
      ht2_sym (pairId4 (revPair p02)) (pairId4 p23) (pairId4 p03) (pairId4 (revPair p12)) (pairId4 p01),
      ht2_sym (pairId4 p03) (pairId4 p02) (pairId4 (revPair p23)) (pairId4 p01) (pairId4 (revPair p13)),
      ht2_sym (pairId4 (revPair p03)) (pairId4 (revPair p23)) (pairId4 p02) (pairId4 (revPair p13)) (pairId4 p01),
      ht2_sym (pairId4 p12) (pairId4 p13) (pairId4 p23) (pairId4 (revPair p01)) (pairId4 (revPair p02)),
      ht2_sym (pairId4 (revPair p12)) (pairId4 p23) (pairId4 p13) (pairId4 (revPair p02)) (pairId4 (revPair p01)),
      ht2_sym (pairId4 p13) (pairId4 p12) (pairId4 (revPair p23)) (pairId4 (revPair p01)) (pairId4 (revPair p03)),
      ht2_sym (pairId4 (revPair p13)) (pairId4 (revPair p23)) (pairId4 p12) (pairId4 (revPair p03)) (pairId4 (revPair p01)),
      ht2_sym (pairId4 p23) (pairId4 (revPair p12)) (pairId4 (revPair p13)) (pairId4 (revPair p02)) (pairId4 (revPair p03)),
      ht2_sym (pairId4 (revPair p23)) (pairId4 (revPair p13)) (pairId4 (revPair p12)) (pairId4 (revPair p03)) (pairId4 (revPair p02)),
      ht2_eq (pairId4 p01) (pairId4 p02) (pairId4 p12) (pairId4 p03) (pairId4 p13),
      ht2_eq (pairId4 (revPair p01)) (pairId4 p12) (pairId4 p02) (pairId4 p13) (pairId4 p03),
      ht2_eq (pairId4 p02) (pairId4 p01) (pairId4 (revPair p12)) (pairId4 p03) (pairId4 p23),
      ht2_eq (pairId4 (revPair p02)) (pairId4 (revPair p12)) (pairId4 p01) (pairId4 p23) (pairId4 p03),
      ht2_eq (pairId4 p03) (pairId4 p01) (pairId4 (revPair p13)) (pairId4 p02) (pairId4 (revPair p23)),
      ht2_eq (pairId4 (revPair p03)) (pairId4 (revPair p13)) (pairId4 p01) (pairId4 (revPair p23)) (pairId4 p02),
      ht2_eq (pairId4 p12) (pairId4 (revPair p01)) (pairId4 (revPair p02)) (pairId4 p13) (pairId4 p23),
      ht2_eq (pairId4 (revPair p12)) (pairId4 (revPair p02)) (pairId4 (revPair p01)) (pairId4 p23) (pairId4 p13),
      ht2_eq (pairId4 p13) (pairId4 (revPair p01)) (pairId4 (revPair p03)) (pairId4 p12) (pairId4 (revPair p23)),
      ht2_eq (pairId4 (revPair p13)) (pairId4 (revPair p03)) (pairId4 (revPair p01)) (pairId4 (revPair p23)) (pairId4 p12),
      ht2_eq (pairId4 p23) (pairId4 (revPair p02)) (pairId4 (revPair p03)) (pairId4 (revPair p12)) (pairId4 (revPair p13)),
      ht2_eq (pairId4 (revPair p23)) (pairId4 (revPair p03)) (pairId4 (revPair p02)) (pairId4 (revPair p13)) (pairId4 (revPair p12))]
  ring

/-- Fast slice checker using `symVal4Fast` (`S₄`-collapsed). -/
def checkFlagSliceFast {p qden : ℕ} (cert : DistCert4 p qden) (ft : FastTables4)
    (p01 p02 p12 : ℕ × ℕ) : Bool :=
  let c01 := pairCode4 p01
  if !(Nat.ble c01 (pairCode4 p02) && Nat.ble c01 (pairCode4 (revPair p02)) &&
       Nat.ble c01 (pairCode4 p12) && Nat.ble c01 (pairCode4 (revPair p12))) then true
  else
    let i01 := pairId4 p01; let i02 := pairId4 p02; let i12 := pairId4 p12
    let kL := i02 * 11 + i12
    (validFlagsFor p01).all fun ⟨p03, p13⟩ =>
      let i03 := pairId4 p03; let i13 := pairId4 p13
      if !(Nat.ble kL (i03 * 11 + i13) &&
           Nat.ble c01 (pairCode4 p03) && Nat.ble c01 (pairCode4 (revPair p03)) &&
           Nat.ble c01 (pairCode4 p13) && Nat.ble c01 (pairCode4 (revPair p13))) then true
      else
        validPairs4.all fun p23 =>
          if !(validTripleBool p02 p03 p23 && validTripleBool p12 p13 p23 &&
               Nat.ble c01 (pairCode4 p23) && Nat.ble c01 (pairCode4 (revPair p23))) then true
          else isNegInt (symVal4Fast cert ft i01 i02 i03 i12 i13 (pairId4 p23))

def checkAllQuads4Fast {p qden : ℕ} (cert : DistCert4 p qden) (ft : FastTables4) : Bool :=
  halfValidPairs4.all fun p01 =>
    (validFlagsFor p01).all fun ⟨p02, p12⟩ => checkFlagSliceFast cert ft p01 p02 p12

lemma checkAllQuads4_of_fast {p qden : ℕ} (cert : DistCert4 p qden) (ft : FastTables4)
    (hpsd : checkAllPsd cert = true) (hft : checkFastTables cert ft = true)
    (hfast : checkAllQuads4Fast cert ft = true) :
    checkAllQuads4 cert = true := by
  unfold checkAllQuads4Fast at hfast
  unfold checkAllQuads4
  rw [List.all_eq_true] at hfast ⊢
  intro p01 hp01
  have hp01v : p01 ∈ validPairs4 := by
    simp only [halfValidPairs4, List.mem_cons, List.not_mem_nil, or_false] at hp01
    rcases hp01 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h1 := hfast p01 hp01
  rw [List.all_eq_true] at h1 ⊢
  intro ⟨p02, p12⟩ hf1
  have hf1m : p02 ∈ validPairs4 ∧ p12 ∈ validPairs4 := by
    unfold validFlagsFor at hf1
    rw [List.mem_flatMap] at hf1
    rcases hf1 with ⟨a, ha, h2⟩
    rw [List.mem_map] at h2
    rcases h2 with ⟨b, hb, heq⟩
    injection heq with h1' h2'; subst h1'; subst h2'
    exact ⟨ha, (List.mem_filter.mp hb).1⟩
  have h2 := h1 (p02, p12) hf1
  dsimp only [checkFlagSliceFast, checkFlagSlice] at h2 ⊢
  by_cases hc1 : (!(Nat.ble (pairCode4 p01) (pairCode4 p02) && Nat.ble (pairCode4 p01) (pairCode4 (revPair p02)) &&
       Nat.ble (pairCode4 p01) (pairCode4 p12) && Nat.ble (pairCode4 p01) (pairCode4 (revPair p12)))) = true
  · simp only [hc1, ↓reduceIte]
  · simp only [hc1, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at h2 ⊢
    intro ⟨p03, p13⟩ hf2
    have hf2m : p03 ∈ validPairs4 ∧ p13 ∈ validPairs4 := by
      unfold validFlagsFor at hf2
      rw [List.mem_flatMap] at hf2
      rcases hf2 with ⟨a, ha, h3⟩
      rw [List.mem_map] at h3
      rcases h3 with ⟨b, hb, heq⟩
      injection heq with h1' h2'; subst h1'; subst h2'
      exact ⟨ha, (List.mem_filter.mp hb).1⟩
    have h3 := h2 (p03, p13) hf2
    dsimp only at h3 ⊢
    by_cases hc2 : (!(Nat.ble (pairId4 p02 * 11 + pairId4 p12) (pairId4 p03 * 11 + pairId4 p13) &&
           Nat.ble (pairCode4 p01) (pairCode4 p03) && Nat.ble (pairCode4 p01) (pairCode4 (revPair p03)) &&
           Nat.ble (pairCode4 p01) (pairCode4 p13) && Nat.ble (pairCode4 p01) (pairCode4 (revPair p13)))) = true
    · simp only [hc2, ↓reduceIte]
    · simp only [hc2, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at h3 ⊢
      intro p23 hp23
      have h4 := h3 p23 hp23
      by_cases hc3 : (!(validTripleBool p02 p03 p23 && validTripleBool p12 p13 p23 &&
               Nat.ble (pairCode4 p01) (pairCode4 p23) && Nat.ble (pairCode4 p01) (pairCode4 (revPair p23)))) = true
      · simp only [hc3, ↓reduceIte]
      · simp only [hc3, Bool.false_eq_true, ↓reduceIte] at h4 ⊢
        rw [symVal4Fast_eq_symVal4 cert ft hpsd hft hp01v hf1m.1 hf2m.1 hf1m.2 hf2m.2 hp23] at h4
        exact h4

end LeanCH.DistFlagN4
