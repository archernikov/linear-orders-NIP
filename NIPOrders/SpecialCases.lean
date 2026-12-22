module

public import NIPOrders.Compactness
public import NIPOrders.DefinableTraces

/-! An application that only requires the elementary nested-fiber argument. -/

namespace NIPOrders
public section

open FirstOrder FirstOrder.Language

universe u v w

/-- A definable bipartite relation with the order property and with no
induced matching of size two yields an interpreted infinite linear order.
The domain and column set can themselves be definable restrictions. -/
theorem interpretsInfiniteLinearOrder_of_no_matching_two
    {L : Language.{u,v}} {T : L.Theory} (M : T.ModelType.{u,v,w})
    {A : Finset M} {m n : ℕ} {R : (Fin m → M) → (Fin n → M) → Prop}
    {U : Set (Fin m → M)} {V : Set (Fin n → M)}
    (hR : (A : Set M).Definable L (RelationGraph R))
    (hU : (A : Set M).Definable L U) (hV : (A : Set M).Definable L V)
    (hnomat : ¬ HasInducedMatching (OnRectangle R U V) 2)
    (hOP : HasOrderProperty (OnRectangle R U V)) :
    InterpretsInfiniteLinearOrder.{u,v,w} T := by
  obtain ⟨s, hs, hlin, hchain⟩ := definable_quasiOrder_of_no_matching_two hR hV hnomat hOP
  exact interpretsInfiniteLinearOrder_of_finiteChains M hU hs hlin hchain

end
end NIPOrders
