module

public import NIPOrders.Incomparability
public import NIPOrders.Local.Orders
public import NIPOrders.Quotient

/-!
# Consequences of the interpretation

The quotient by mutual comparison is an infinite linear order. Keeping
the parameters as coordinates instead gives the parameter-free strict
partial order from the last paragraph of the manuscript.
-/

namespace NIPOrders
public section
open FirstOrder FirstOrder.Language

universe u v w
variable {L : Language.{u, v}} {T : L.Theory}

/-- The interpreted order as an actual linearly ordered type. Both
equality and comparison pull back to definable relations on the domain. -/
theorem InterpretsInfiniteLinearOrder.orderedQuotient
    (h : InterpretsInfiniteLinearOrder.{u, v, w} T) :
    ∃ (M : T.ModelType.{u, v, w}) (n : ℕ) (A : Finset M)
      (D : Set (Fin n → M)) (X : Type w) (_ : LinearOrder X) (q : ↥D → X),
      DefinablePresentation L (A : Set M) D q ∧ Infinite X ∧
      ∃ r : (Fin n → M) → (Fin n → M) → Prop,
        (A : Set M).Definable L (RelationGraph r) ∧
          ∀ x y : ↥D, q x ≤ q y ↔ r x.val y.val := by
  obtain ⟨M, n, A, D, r, hd, hr, ho, a, ha⟩ := h
  have hdef : (A : Set M).Definable L (RelationGraph r) := hr
  refine ⟨M, n, A, D, ho.OrderQuotient, ho.quotientOrder, Quotient.mk ho.toSetoid,
    ⟨fun _ => Quotient.exists_rep _, hd, ?_⟩, ho.infinite_quotient_of_chain a ha,
    r, hdef, ho.mk_le_mk⟩
  refine ⟨fun x y => r x y ∧ r y x, hdef.inter (definable_relationGraph_swap hdef),
    fun x y => ?_⟩
  exact ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- A parameter-free strict partial order with an infinite chain and
stable incomparability in every unstable NIP theory. -/
theorem unstable_nip_parameterFree (hn : NIP.{u, v, w} T) (hu : Unstable.{u, v, w} T) :
    HasParameterFreeOrderWithStableIncomparability.{u, v, w} T :=
  parameterFreeOrder_of_interpretsInfiniteLinearOrder (interpretation_of_instability hn hu)

end
end NIPOrders
