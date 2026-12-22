module

public import NIPOrders.Corollaries
public import NIPOrders.Local.FourDirections

/-!
# Infinite linear orders in unstable NIP theories

The local theorem constructs an order on the original definable set.
The theory-level assertion follows by applying it to the full object
tuple sort of a formula witnessing instability in an ultrapower. The
last theorem applies the direction and inclusion results to a given
relation in the original model.
-/

namespace NIPOrders
public section

open FirstOrder FirstOrder.Language

universe u v w
variable {L : Language.{u, v}}

/-- Every unstable complete NIP theory interprets an infinite linear order,
allowing parameters. This is the general interpretation assertion of
Theorem 1.1 of *Independent cuts and linear orders*. -/
theorem unstable_nip_interprets_order (T : L.Theory) (_hComplete : T.IsComplete)
    (_hNIP : NIP.{u,v,max u v} T) (_hUnstable : Unstable.{u,v,max u v} T) :
    InterpretsInfiniteLinearOrder.{u,v,max u v} T :=
  interpretation_of_instability _hNIP _hUnstable

/-- In a countably saturated model of an NIP theory, an unstable
A-definable set has a linear quasi-order with infinitely many classes,
definable over A and finitely many tuples from the set. This is the
local assertion of Theorem 1.1 of *Independent cuts and linear orders*. -/
theorem unstable_definable_set_has_order (T : L.Theory) (hn : NIP.{u,v,w} T)
    (M : T.ModelType.{u,v,w}) (hs : CountablySaturated L M)
    (k : ℕ) (A : Set M) (D : Set (Fin k → M))
    (hd : A.Definable L D) (hu : UnstableOn L D) :
    ∃ (F : Finset ↥D) (r : (Fin k → M) → (Fin k → M) → Prop),
      (A ∪ coordinates (F : Set ↥D)).Definable L (RelationGraph r) ∧
      LinearQuasiOrderOn D r ∧
      ∃ a : ℕ → ↥D, ∀ i j, i < j → StrictPart r (a i).val (a j).val :=
  Local.order_on_definable_set T hn M hs k A D hd hu

/-- The local assertion for a definable quotient. The only new parameters
are the entries of a finite tuple of points of the quotient itself. -/
theorem unstable_quotient_has_order (T : L.Theory) (hn : NIP.{u,v,w} T)
    (M : T.ModelType.{u,v,w}) (hs : CountablySaturated L M)
    (k : ℕ) (A : Set M) (D : Set (Fin k → M)) (X : Type w) (q : ↥D → X)
    (h : DefinablePresentation L A D q) (hu : UnstableQuotient L D q) :
    ∃ (n : ℕ) (p : Fin n → X) (R : (Fin n → X) → X → X → Prop),
      DefinableFamily L A D q R ∧ LinearQuasiOrderOn Set.univ (R p) ∧
      ∃ a : ℕ → X, ∀ i j, i < j → StrictPart (R p) (a i) (a j) :=
  Local.order_on_quotient T hn M hs k A D X q h hu

/-- The local assertion when the original parameters may themselves be
imaginaries. The same formula works for all their representatives. -/
theorem unstable_quotient_over_imaginaries (T : L.Theory) (hn : NIP.{u,v,w} T)
    (M : T.ModelType.{u,v,w}) (hs : CountablySaturated L M)
    (k l : ℕ) (A : Set M) (B : Set (Fin l → M)) (D : Set (Fin k → M))
    (X : Type w) (q : ↥D → X) (h : PresentationOver L A B D q) (hu : UnstableQuotient L D q) :
    ∃ (n : ℕ) (p : Fin n → X) (R : (Fin n → X) → X → X → Prop),
      FamilyOver L A B D q R ∧ LinearQuasiOrderOn Set.univ (R p) ∧
      ∃ a : ℕ → X, ∀ i j, i < j → StrictPart (R p) (a i) (a j) :=
  Local.order_on_quotient_over T hn M hs k l A B D X q h hu

/-- Explicit interpretation. The quotient is an infinite linearly ordered
type. Equality and comparison on that type both have definable pullbacks. -/
theorem unstable_nip_ordered_quotient (T : L.Theory)
    (hn : NIP.{u,v,w} T) (hu : Unstable.{u,v,w} T) :
    ∃ (M : T.ModelType.{u,v,w}) (n : ℕ) (A : Finset M)
      (D : Set (Fin n → M)) (X : Type w) (_ : LinearOrder X) (q : ↥D → X),
      DefinablePresentation L (A : Set M) D q ∧ Infinite X ∧
      ∃ r : (Fin n → M) → (Fin n → M) → Prop,
        (A : Set M).Definable L (RelationGraph r) ∧
          ∀ x y : ↥D, q x ≤ q y ↔ r x.val y.val :=
  (interpretation_of_instability hn hu).orderedQuotient

/-- Final paragraph of the manuscript. A single parameter-free formula
defines a strict partial order with stable incomparability in every model
and has an infinite increasing chain in some model. -/
theorem unstable_nip_parameter_free_order (T : L.Theory)
    (hn : NIP.{u,v,w} T) (hu : Unstable.{u,v,w} T) :
    ∃ (k : ℕ) (φ : L.Formula (Fin k ⊕ Fin k)),
      (∀ M : T.ModelType.{u,v,w}, IsStrictOrder (Fin k → M) (Holds (M := M) φ)) ∧
      (∀ M : T.ModelType.{u,v,w}, ¬ HasOrderProperty
        (fun x y : Fin k → M => ¬ Holds φ x y ∧ ¬ Holds φ y x)) ∧
      ∃ (M : T.ModelType.{u,v,w}) (a : ℕ → Fin k → M), ∀ i j, i < j → Holds φ (a i) (a j) :=
  unstable_nip_parameterFree hn hu

/-- If every pair admits all four directions, inclusion of column traces
on a definable rectangle is an unstable semi-equation. There are d + 1
independent cuts, and inclusion has d nested factors and breadth at most d. -/
theorem unstable_trace_inclusion (T : L.Theory) (hn : NIP.{u,v,w} T)
    (M : T.ModelType.{u,v,w}) (hs : CountablySaturated L M)
    (k : ℕ) (A : Set M) (D : Set (Fin k → M)) (R : (Fin k → M) → (Fin k → M) → Prop)
    (hd : A.Definable L D) (hr : A.Definable L (RelationGraph R))
    (hop : HasOrderProperty (fun x y : ↥D => R x.val y.val))
    (hall : AllPairsFull L D (fun x y => R x.val y.val)) :
    ∃ (d : ℕ) (F : Finset ↥D) (W U V : Set ↥D),
      let P := A ∪ coordinates (F : Set ↥D)
      let H := fun z : ↥U => fun v : ↥V => ∀ x ∈ W, R x.val v.val.val → R x.val z.val.val
      0 < d ∧ Shatters (fun x y : ↥D => R x.val y.val) (d + 1) ∧
      (∃ (c : Fin (d + 1) → ℚ → ↥D) (b : Fin (d + 1) → Bool),
        ∀ S : Fin (d + 1) → Set ℚ, (∀ i, IsLowerSet (S i)) →
          ∃ x : ↥D, ∀ i t, R x.val (c i t).val ↔ (t ∈ S i ↔ b i = false)) ∧
      P.Definable L (Subtype.val '' W) ∧ P.Definable L (Subtype.val '' U) ∧
      P.Definable L (Subtype.val '' V) ∧ HasOrderProperty H ∧
      (∃ G : Fin d → ↥U → ↥V → Prop, (∀ i z z', (∀ v, G i z v → G i z' v) ∨
        (∀ v, G i z' v → G i z v)) ∧ ∀ z v, H z v ↔ ∀ i, G i z v) ∧
      (∀ s : Finset ↥V, ∃ t : Finset ↥V, t ⊆ s ∧ t.card ≤ d ∧
        ∀ z, (∀ v ∈ s, H z v) ↔ ∀ v ∈ t, H z v) ∧
      ¬ ∃ (a : Fin (d + 1) → ↥U) (b : Fin (d + 1) → ↥V), ∀ i j, ¬ H (a i) (b j) ↔ i = j :=
  trace_inclusion_of_full_pairs T hn M hs k A D R hd hr hop hall

end
end NIPOrders
