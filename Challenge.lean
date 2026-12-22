module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.ModelTheory.Definability
public import Mathlib.ModelTheory.Satisfiability

/-!
# Infinite linear orders in unstable NIP theories

The order property and the independence property are expressed by finite
patterns in models of a first-order theory. An interpretation of an infinite
linear order is given by a definable domain and a definable total preorder.
Its quotient identifies two tuples if each precedes the other.

The local assertions concern a specified definable set or a definable
quotient in a sufficiently saturated model. The added parameters come
from that set or quotient. The last theorem concerns independent cuts
and inclusion of column traces for a fixed binary relation.
-/

namespace NIPOrders
@[expose] public section

open FirstOrder FirstOrder.Language

universe u v w w₁ w₂

variable {L : Language.{u, v}} {X : Type w₁} {Y : Type w₂}

/-- Evaluation on an object tuple and a parameter tuple. -/
def Holds {α β M : Type*} [L.Structure M] (φ : L.Formula (α ⊕ β))
    (x : α → M) (y : β → M) : Prop :=
  φ.Realize (Sum.elim x y)

/-- The relation has half-graphs of every finite length. -/
def HasOrderProperty (R : X → Y → Prop) : Prop :=
  ∀ n : ℕ, ∃ (a : Fin n → X) (b : Fin n → Y),
    ∀ i j, R (a i) (b j) ↔ i < j

/-- The relation realizes every assignment on a list of `n` columns. -/
def Shatters (R : X → Y → Prop) (n : ℕ) : Prop :=
  ∃ b : Fin n → Y, ∀ s : Set (Fin n), ∃ a : X, ∀ i, R a (b i) ↔ i ∈ s

/-- A theory is unstable when a first-order formula has the order property
in a model of the theory. -/
def Unstable (T : L.Theory) : Prop :=
  ∃ (M : T.ModelType.{u, v, w}) (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)),
    HasOrderProperty (Holds (M := M) φ)

/-- NIP means that no formula shatters arbitrarily long lists in a model of
the theory. The model is universally quantified. -/
def NIP (T : L.Theory) : Prop :=
  ∀ (M : T.ModelType.{u, v, w}) (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)),
    ∃ k, ¬ Shatters (Holds (M := M) φ) k

/-- The relation is a linear quasi-order on the specified domain. -/
structure LinearQuasiOrderOn (D : Set X) (r : X → X → Prop) : Prop where
  refl : ∀ ⦃x⦄, x ∈ D → r x x
  trans : ∀ ⦃x y z⦄, x ∈ D → y ∈ D → z ∈ D → r x y → r y z → r x z
  total : ∀ ⦃x y⦄, x ∈ D → y ∈ D → r x y ∨ r y x

/-- The strict part of a quasi-order. -/
def StrictPart (r : X → X → Prop) (x y : X) : Prop := r x y ∧ ¬ r y x

/-- A definable domain and a definable linear quasi-order with infinitely
many equivalence classes, expressed by an infinite chain of representatives. -/
def InterpretsInfiniteLinearOrder (T : L.Theory) : Prop :=
  ∃ (M : T.ModelType.{u, v, w}) (n : ℕ) (A : Finset M)
    (D : Set (Fin n → M)) (r : (Fin n → M) → (Fin n → M) → Prop),
    (A : Set M).Definable L D ∧
    (A : Set M).Definable L {t : (Fin n ⊕ Fin n) → M |
      r (t ∘ Sum.inl) (t ∘ Sum.inr)} ∧
    LinearQuasiOrderOn D r ∧
    ∃ a : ℕ → ↥D, ∀ i j, i < j → StrictPart r (a i).val (a j).val

/-- A binary relation on tuple powers as a set in the corresponding
joined tuple power. -/
def RelationGraph {ι κ M : Type*} (R : (ι → M) → (κ → M) → Prop) :
    Set ((ι ⊕ κ) → M) :=
  { p | R (p ∘ Sum.inl) (p ∘ Sum.inr) }

/-- Countably many finitely satisfiable definable conditions on a sequence
are jointly realized. Each condition may use parameters from the model. -/
def CountablySaturated (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∀ p : ℕ → Set (ℕ → M), (∀ i, (Set.univ : Set M).Definable L (p i)) →
    (∀ s : Finset ℕ, ∃ a, ∀ i ∈ s, a ∈ p i) → ∃ a, ∀ i, a ∈ p i

/-- A formula has the order property with its object tuples in the set.
Fixed parameters of the formula may be included in its column tuples. -/
def UnstableOn (L : Language.{u, v}) {M : Type w} [L.Structure M] {k : ℕ}
    (D : Set (Fin k → M)) : Prop :=
  ∃ (m : ℕ) (φ : L.Formula (Fin k ⊕ Fin m)),
    HasOrderProperty (fun a : ↥D => Holds φ a.val)

/-- The individual coordinates of a collection of tuples. -/
def coordinates {M : Type w} {k : ℕ} {D : Set (Fin k → M)} (S : Set ↥D) : Set M :=
  {a | ∃ x ∈ S, ∃ t, x.val t = a}

/-- A presentation of a definable quotient. The map to the quotient need
not have a definable section. Its kernel on the representatives is definable. -/
structure DefinablePresentation (L : Language.{u, v}) {M : Type w} [L.Structure M]
    (A : Set M) {k : ℕ} (D : Set (Fin k → M)) {X : Type w} (q : ↥D → X) : Prop where
  onto : Function.Surjective q
  dom : A.Definable L D
  kernel : ∃ E : (Fin k → M) → (Fin k → M) → Prop, A.Definable L (RelationGraph E) ∧
    ∀ x y : ↥D, q x = q y ↔ E x.val y.val

/-- The images in the quotient of the fibers of a formula have the order
property. Fixed parameters can be included in the column tuples. -/
def UnstableQuotient (L : Language.{u, v}) {M : Type w} [L.Structure M] {k : ℕ}
    (D : Set (Fin k → M)) {X : Type w} (q : ↥D → X) : Prop :=
  ∃ (m : ℕ) (φ : L.Formula (Fin k ⊕ Fin m)),
    HasOrderProperty (fun x : X => fun b => ∃ a : ↥D, q a = x ∧ Holds φ a.val b)

/-- Uniform definability of a family of binary relations on a quotient.
The parameter tuple and both arguments are points of the quotient. One
ambient formula works for every choice of all their representatives. -/
def DefinableFamily (L : Language.{u, v}) {M : Type w} [L.Structure M]
    (A : Set M) {k : ℕ} (D : Set (Fin k → M)) {X : Type w} (q : ↥D → X)
    {n : ℕ} (R : (Fin n → X) → X → X → Prop) : Prop :=
  ∃ U : Set (((Fin n × Fin k) ⊕ Fin k ⊕ Fin k) → M), A.Definable L U ∧
    ∀ (c : Fin n → ↥D) (x y : ↥D), R (q ∘ c) (q x) (q y) ↔
      Sum.elim (fun ij => (c ij.1).val ij.2) (Sum.elim x.val y.val) ∈ U

/-- Definability over A and an additional parameter whose possible codes
are the tuples in B. One formula over A gives the same set for every
code. In particular B can be the set of all representatives of a tuple
of imaginary parameters. -/
def DefinableOver (L : Language.{u, v}) {M : Type w} [L.Structure M]
    (A : Set M) {l : ℕ} (B : Set (Fin l → M)) {ι : Type*} (S : Set (ι → M)) : Prop :=
  ∃ V : Set ((Fin l ⊕ ι) → M), A.Definable L V ∧
    ∀ b ∈ B, ∀ x, x ∈ S ↔ Sum.elim b x ∈ V

/-- Both the domain and the kernel can use the same coded base. -/
structure PresentationOver (L : Language.{u, v}) {M : Type w} [L.Structure M]
    (A : Set M) {l : ℕ} (B : Set (Fin l → M)) {k : ℕ}
    (D : Set (Fin k → M)) {X : Type w} (q : ↥D → X) : Prop where
  codes : B.Nonempty
  onto : Function.Surjective q
  dom : DefinableOver L A B D
  kernel : ∃ E : (Fin k → M) → (Fin k → M) → Prop,
    DefinableOver L A B (RelationGraph E) ∧ ∀ x y : ↥D, q x = q y ↔ E x.val y.val

/-- A uniformly definable family over the same coded base. -/
def FamilyOver (L : Language.{u, v}) {M : Type w} [L.Structure M]
    (A : Set M) {l : ℕ} (B : Set (Fin l → M)) {k : ℕ}
    (D : Set (Fin k → M)) {X : Type w} (q : ↥D → X)
    {n : ℕ} (R : (Fin n → X) → X → X → Prop) : Prop :=
  ∃ U : Set (((Fin n × Fin k) ⊕ Fin k ⊕ Fin k) → M), DefinableOver L A B U ∧
    ∀ (c : Fin n → ↥D) (x y : ↥D), R (q ∘ c) (q x) (q y) ↔
      Sum.elim (fun ij => (c ij.1).val ij.2) (Sum.elim x.val y.val) ∈ U

/-- A countable intersection of definable subsets of the given domain. -/
def CountableLocus (L : Language.{u, v}) {M : Type w} [L.Structure M] {k : ℕ}
    (D : Set (Fin k → M)) (P : Set ↥D) : Prop :=
  ∃ F : Set (Set ↥D), F.Countable ∧
    (∀ U ∈ F, (Set.univ : Set M).Definable L (Subtype.val '' U)) ∧
    ∀ x, x ∈ P ↔ ∀ U ∈ F, x ∈ U

/-- Simultaneous half-graphs with common rows, one column list per entry,
and the indicated orientations off the diagonal. The rows must lie in
different classes for every equivalence in `E`. -/
def JointDirection {I : Type} (R : X → X → Prop) (U : Set X) (C : I → Set X)
    (E : Set (X → X → Prop)) (b : I → Bool) : Prop :=
  ∀ n : ℕ, ∃ (a : Fin n → X) (c : I → Fin n → X),
    Function.Injective a ∧ (∀ j, a j ∈ U) ∧ (∀ i j, c i j ∈ C i) ∧
    (∀ j l, j ≠ l → ∀ e ∈ E, ¬ e (a j) (a l)) ∧
    (∀ i j l, j < l → (R (a j) (c i l) ↔ b i = true)) ∧
    (∀ i j l, l < j → (R (a j) (c i l) ↔ b i = false))

/-- In every finite system of infinite length, the projection to any
two distinct entries contains all four words. Domains and row separation
may use countably many formulas with parameters. -/
def AllPairsFull (L : Language.{u, v}) {M : Type w} [L.Structure M] {k : ℕ}
    (D : Set (Fin k → M)) (R : ↥D → ↥D → Prop) : Prop :=
  ∀ {I : Type} [Finite I] (U : Set ↥D) (C : I → Set ↥D) (E : Set (↥D → ↥D → Prop)),
    CountableLocus L D U → (∀ i, CountableLocus L D (C i)) → E.Countable →
    (∀ e ∈ E, Equivalence e ∧ ∃ r : (Fin k → M) → (Fin k → M) → Prop,
      (Set.univ : Set M).Definable L (RelationGraph r) ∧ ∀ x y : ↥D, e x y ↔ r x.val y.val) →
    (∃ b, JointDirection R U C E b) →
    ∀ f : Fin 2 → I, Function.Injective f → ∀ w : Fin 2 → Bool,
      ∃ b, JointDirection R U C E b ∧ b ∘ f = w

/-- Every unstable complete NIP theory interprets an infinite linear order,
allowing parameters. This is the general interpretation assertion of
Theorem 1.1 of *Independent cuts and linear orders*. -/
theorem unstable_nip_interprets_order (T : L.Theory) (_hComplete : T.IsComplete)
    (_hNIP : NIP.{u,v,max u v} T) (_hUnstable : Unstable.{u,v,max u v} T) :
    InterpretsInfiniteLinearOrder.{u,v,max u v} T := by
  sorry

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
      ∃ a : ℕ → ↥D, ∀ i j, i < j → StrictPart r (a i).val (a j).val := by
  sorry

/-- The local assertion for a definable quotient. The only new parameters
are the entries of a finite tuple of points of the quotient itself. -/
theorem unstable_quotient_has_order (T : L.Theory) (hn : NIP.{u,v,w} T)
    (M : T.ModelType.{u,v,w}) (hs : CountablySaturated L M)
    (k : ℕ) (A : Set M) (D : Set (Fin k → M)) (X : Type w) (q : ↥D → X)
    (h : DefinablePresentation L A D q) (hu : UnstableQuotient L D q) :
    ∃ (n : ℕ) (p : Fin n → X) (R : (Fin n → X) → X → X → Prop),
      DefinableFamily L A D q R ∧ LinearQuasiOrderOn Set.univ (R p) ∧
      ∃ a : ℕ → X, ∀ i j, i < j → StrictPart (R p) (a i) (a j) := by
  sorry

/-- The local assertion when the original parameters may themselves be
imaginaries. The same formula works for all their representatives. -/
theorem unstable_quotient_over_imaginaries (T : L.Theory) (hn : NIP.{u,v,w} T)
    (M : T.ModelType.{u,v,w}) (hs : CountablySaturated L M)
    (k l : ℕ) (A : Set M) (B : Set (Fin l → M)) (D : Set (Fin k → M))
    (X : Type w) (q : ↥D → X) (h : PresentationOver L A B D q) (hu : UnstableQuotient L D q) :
    ∃ (n : ℕ) (p : Fin n → X) (R : (Fin n → X) → X → X → Prop),
      FamilyOver L A B D q R ∧ LinearQuasiOrderOn Set.univ (R p) ∧
      ∃ a : ℕ → X, ∀ i j, i < j → StrictPart (R p) (a i) (a j) := by
  sorry

/-- Explicit interpretation. The quotient is an infinite linearly ordered
type. Equality and comparison on that type both have definable pullbacks. -/
theorem unstable_nip_ordered_quotient (T : L.Theory)
    (hn : NIP.{u,v,w} T) (hu : Unstable.{u,v,w} T) :
    ∃ (M : T.ModelType.{u,v,w}) (n : ℕ) (A : Finset M)
      (D : Set (Fin n → M)) (X : Type w) (_ : LinearOrder X) (q : ↥D → X),
      DefinablePresentation L (A : Set M) D q ∧ Infinite X ∧
      ∃ r : (Fin n → M) → (Fin n → M) → Prop,
        (A : Set M).Definable L (RelationGraph r) ∧
          ∀ x y : ↥D, q x ≤ q y ↔ r x.val y.val := by
  sorry

/-- Final paragraph of the manuscript. A single parameter-free formula
defines a strict partial order with stable incomparability in every model
and has an infinite increasing chain in some model. -/
theorem unstable_nip_parameter_free_order (T : L.Theory)
    (hn : NIP.{u,v,w} T) (hu : Unstable.{u,v,w} T) :
    ∃ (k : ℕ) (φ : L.Formula (Fin k ⊕ Fin k)),
      (∀ M : T.ModelType.{u,v,w}, IsStrictOrder (Fin k → M) (Holds (M := M) φ)) ∧
      (∀ M : T.ModelType.{u,v,w}, ¬ HasOrderProperty
        (fun x y : Fin k → M => ¬ Holds φ x y ∧ ¬ Holds φ y x)) ∧
      ∃ (M : T.ModelType.{u,v,w}) (a : ℕ → Fin k → M), ∀ i j, i < j → Holds φ (a i) (a j) := by
  sorry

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
      ¬ ∃ (a : Fin (d + 1) → ↥U) (b : Fin (d + 1) → ↥V), ∀ i j, ¬ H (a i) (b j) ↔ i = j := by
  sorry

end
end NIPOrders
