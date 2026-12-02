import checkpoints.compromise_generic_20261201.cg_MaximumExclusion

namespace CH.CompromiseGeneric.MaxRoot
open BudgetTable CH.CompromiseSeven

def Certificate (s : Shape) : Prop :=
  (∃ w, ∀ p : Fin 256, Four.checkPalette (term s w) (admit s) p.val=true) ∨
  (∃ (w : ℕ → Row) (f : ℕ → PairMoment.Factors), ∀ p : Fin 256, FullFour.checkPalette
      (PairMoment.netScore s w (fun i => PairMoment.dot (f i))) (admit s) p.val=true)

theorem excludes_certificate {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]
    (lo : ∀ u, ¬A u u) (di : ∀ u v, A u v → ¬A v u) (tri : ∀ u v w, A u v → A v w → ¬A w u)
    (d : ℕ) (reg : ∀ v, (outN A v).card=d) (small : SmallUpTo A d) (u : V)
    (largest : ∀ v, (inN A v).card≤(inN A u).card) (room : 5≤Fintype.card V)
    (split : Bool) {s : Shape} (shape : rootShape A u split=s) (cert : Certificate s) : False := by
  rcases cert with ⟨w,checked⟩ | ⟨w,f,checked⟩
  · apply excludes_root lo di tri d reg small u largest room split w
    rwa [shape]
  · apply excludes_root_squares lo di tri d reg small u largest room split w f
    rwa [shape]

end CH.CompromiseGeneric.MaxRoot
