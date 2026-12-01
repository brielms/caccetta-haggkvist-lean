import checkpoints.laws_external_20261130.results.ext_l1_exact_packets
import checkpoints.laws_external_20261130.results.ext_l1_long_spill

namespace LeanCH.BR.ExtL1PacketChain
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtL1Geometry

/-- Sinks of full forward packets can be used as waypoints, making each
intervening packet cost a single edge after the first one. -/
theorem full_chain {D : CH.Digraph} {V C S : Finset ℕ} {A : ℕ → Finset ℕ}
    {q r t g : ℕ} {F : ℕ → ℕ} (c : Circuit D V C q g F) (sc : S ⊆ C)
    (_r1 : 1 ≤ r) (clock : r+t+1 ≤ q) (many : t+1+(g-q) < S.card)
    (inside : ∀ i, i ≤ t → A i ⊆ V) (can : ∀ i, i ≤ t → (A i).Nonempty)
    (small : ∀ i, i ≤ t+1 → (A i).card ≤ r) (last : (A (t+1)).card < r)
    (start : ∀ x∈A 0, ∀ a∈S, D a x=true)
    (row : ∀ i, i ≤ t → ∀ x∈A i, r ≤ (outN D V x).card ∧
      ∀ y∈outN D V x, y∈C ∨ ∃ j, j ≤ i+1 ∧ y∈A j) : False := by
  classical
  let Access (i : ℕ) := (∀ x∈A i, ∀ a∈S, Walk D V a x (i+1)) ∧
    ∀ j : ℕ, j < i → ∀ w∈A j, ∀ x∈A i, ∃ n, n+j+1 ≤ (A j).card+i ∧ Walk D V w x n
  have forward (i : ℕ) (it : i ≤ t) (reach : Access i) (x : ℕ) (xm : x∈A i) :
      r ≤ (outN D V x).card ∧ outN D V x ⊆ A i ∪ A (i+1) := by
    obtain ⟨fromS,fromEarlier⟩ := reach
    have blind := c.blind sc (by omega : i+1+(g-q) < S.card) (by omega : i+1+1 ≤ q) (fromS x xm)
    obtain ⟨deg,place⟩ := row i it x xm
    refine ⟨deg,?_⟩
    intro y yo
    have edge := (mem_outN.mp yo).2
    obtain ⟨j,ji,yj⟩ := (place y yo).resolve_left (fun yc => blind y yc edge)
    by_cases old : j < i
    · obtain ⟨n,price,p⟩ := fromEarlier j old y yj x xm
      have width := small j (by omega)
      exact (c.free y _ (by omega) (by omega) (p.snoc (inside j (by omega) yj) edge)).elim
    rcases (show j=i ∨ j=i+1 by omega) with eq | eq
    · exact mem_union_left _ (eq ▸ yj)
    exact mem_union_right _ (eq ▸ yj)
  have access : ∀ i, i ≤ t → Access i := by
    intro i
    induction i with
    | zero =>
      intro it
      exact ⟨fun x xm a am => .step (inside 0 it xm) (start x xm a am) (.refl _),
        fun j ji => by omega⟩
    | succ i ih =>
      intro it
      have it' : i ≤ t := by omega
      have old := ih it'
      have fan := ExtL1ExactPackets.fan_sink c.free (inside i it') ((small i (by omega)).trans (by omega))
        (small (i+1) (by omega)) (forward i it' old)
      obtain ⟨v,vm⟩ := can i it'
      obtain ⟨s,sm,_,_,_,all⟩ := fan v vm
      refine ⟨?_,?_⟩
      · intro x xm a am
        exact (old.1 s sm a am).snoc (inside (i+1) it xm) (mem_outN.mp (all ▸ xm)).2
      intro j ji w wm x xm
      by_cases eq : j=i
      · subst j
        obtain ⟨u,_,l,price,go,fanAll⟩ := fan w wm
        exact ⟨l+1,by omega,go.snoc (inside (i+1) it xm) (mem_outN.mp (fanAll ▸ xm)).2⟩
      obtain ⟨l,price,go⟩ := old.2 j (by omega) w wm s sm
      exact ⟨l+1,by omega,go.snoc (inside (i+1) it xm) (mem_outN.mp (all ▸ xm)).2⟩
  have endRow := forward t le_rfl (access t le_rfl)
  obtain ⟨x,xm,dead⟩ := exists_sink (c.free.mono_set (inside t le_rfl)) (can t le_rfl)
    ((small t (by omega)).trans (by omega))
  have land : outN D V x ⊆ A (t+1) := by
    intro y yo
    exact (mem_union.mp ((endRow x xm).2 yo)).resolve_left (fun yt => dead y yt (mem_outN.mp yo).2)
  exact last.not_ge ((endRow x xm).1.trans (card_le_card land))

#print axioms full_chain
end LeanCH.BR.ExtL1PacketChain
