module

public import NIPOrders.Comparisons

/-!
# Definable inclusion of traces

The inclusion relation is first-order definable over the parameters of
its row domain and incidence relation. When the fibers are nested, a
half-graph gives a chain in the resulting linear quasi-order.
-/

namespace NIPOrders

@[expose] public section

universe u v w

open FirstOrder FirstOrder.Language

/-- Inclusion of column traces on a specified row set. -/
def IncludesOn {X Y : Type*} (W : Set X) (R : X → Y → Prop) (z v : Y) : Prop :=
  ∀ x ∈ W, R x v → R x z

section Definability

variable {L : Language.{u,v}} {ι κ M : Type*} [L.Structure M] {A : Set M}

/-- Transposition of a definable relation is definable over the same set. -/
theorem definable_relationGraph_swap {R : (ι → M) → (κ → M) → Prop}
    (hR : A.Definable L (RelationGraph R)) :
    A.Definable L (RelationGraph (fun y x => R x y)) := by
  simpa [RelationGraph, Function.comp_def, Set.preimage] using
    hR.preimage_comp (Equiv.sumComm ι κ)

/-- Inclusion of column traces on a definable row set is definable over
the original parameters. Only the row arity needs to be finite. -/
theorem definable_includesOn [Finite ι]
    {W : Set (ι → M)} {R : (ι → M) → (κ → M) → Prop}
    (hW : A.Definable L W) (hR : A.Definable L (RelationGraph R)) :
    A.Definable L (RelationGraph (IncludesOn W R)) := by
  obtain ⟨w, hw⟩ := hW
  obtain ⟨r, hr⟩ := hR
  let object : ι → (κ ⊕ κ) ⊕ ι := Sum.inr
  let z : κ → (κ ⊕ κ) ⊕ ι := Sum.inl ∘ Sum.inl
  let v : κ → (κ ⊕ κ) ⊕ ι := Sum.inl ∘ Sum.inr
  let φ := (w.relabel object).imp ((r.relabel (Sum.elim object v)).imp
    (r.relabel (Sum.elim object z)))
  refine ⟨φ.iAlls ι, ?_⟩
  ext t
  change IncludesOn W R (t ∘ Sum.inl) (t ∘ Sum.inr) ↔ (φ.iAlls ι).Realize t
  simp only [φ, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_relabel]
  have hwEval (x : ι → M) : w.Realize x ↔ x ∈ W :=
    (Set.ext_iff.mp hw x).symm
  have hrEval (x : ι → M) (y : κ → M) : r.Realize (Sum.elim x y) ↔ R x y := by
    simpa [RelationGraph, Function.comp_def] using (Set.ext_iff.mp hr (Sum.elim x y)).symm
  have hvEval (x : ι → M) :
      Sum.elim t x ∘ Sum.elim object v = Sum.elim x (t ∘ Sum.inr) := by
    funext i
    cases i <;> rfl
  have hzEval (x : ι → M) :
      Sum.elim t x ∘ Sum.elim object z = Sum.elim x (t ∘ Sum.inl) := by
    funext i
    cases i <;> rfl
  simp only [hvEval, hzEval, hwEval, hrEval]
  rfl

end Definability

section Nested

variable {X Y : Type*} {R : X → Y → Prop}

/-- A bipartite relation with no induced matching of size two has
nested row fibers. -/
theorem nestedFibers_of_no_inducedMatching_two (h : ¬ HasInducedMatching R 2) :
    NestedFibers R := by
  classical
  intro a a'
  by_contra! hnot
  obtain ⟨⟨b, hab, ha'b⟩, ⟨b', ha'b', hab'⟩⟩ := hnot
  apply h
  refine ⟨![a,a'], ![b,b'], ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hab, ha'b, ha'b', hab']

/-- Reverse inclusion of row fibers on a column set `V`. -/
def CompareRows (R : X → Y → Prop) (V : Set Y) (x y : X) : Prop :=
  ∀ v ∈ V, R y v → R x v

/-- Nested row fibers induce a linear quasi-order by reverse inclusion. -/
theorem compareRows_linearQuasiOrderOn {U : Set X} {V : Set Y}
    (h_nested : NestedFibers (OnRectangle R U V)) :
    LinearQuasiOrderOn U (CompareRows R V) := by
  refine ⟨fun _ _ _ _ h => h, ?_, ?_⟩
  · intro x y z _ _ _ hxy hyz b hb hz
    exact hxy b hb (hyz b hb hz)
  · intro x y hx hy
    rcases h_nested ⟨x,hx⟩ ⟨y,hy⟩ with h | h
    · exact Or.inr fun b hb hxb => h ⟨b,hb⟩ hxb
    · exact Or.inl fun b hb hyb => h ⟨b,hb⟩ hyb

/-- A finite half-graph on a rectangle gives a strict chain in the reverse
inclusion order when the row fibers on the rectangle are nested. -/
theorem strictPart_compareRows_of_halfGraph
    {U : Set X} {V : Set Y} {J : Type*} [Preorder J]
    {a : J → U} {b : J → V}
    (h_nested : NestedFibers (OnRectangle R U V))
    (hab : ∀ i j, OnRectangle R U V (a i) (b j) ↔ i < j)
    {i j : J} (hij : i < j) :
    StrictPart (CompareRows R V) (a i).val (a j).val := by
  have hn : ¬ CompareRows R V (a j).val (a i).val := by
    intro hj
    exact lt_irrefl j ((hab j j).mp (hj (b j).val (b j).property ((hab i j).mpr hij)))
  have htotal := (compareRows_linearQuasiOrderOn h_nested).total (a i).property (a j).property
  exact ⟨htotal.resolve_right hn, hn⟩

end Nested

section Application

variable {L : Language.{u,v}} {M : Type w} [L.Structure M]
variable {A : Set M} {m n : ℕ}
variable {R : (Fin m → M) → (Fin n → M) → Prop}
variable {U : Set (Fin m → M)} {V : Set (Fin n → M)}

theorem definable_compareRows
    (hR : A.Definable L (RelationGraph R)) (hV : A.Definable L V) :
    A.Definable L (RelationGraph (CompareRows R V)) :=
  definable_includesOn hV (definable_relationGraph_swap hR)

/-- Definable nested fibers and a half-graph of every finite length give
a definable linear quasi-order with arbitrarily long chains. -/
theorem definable_quasiOrder_of_no_matching_two
    (hR : A.Definable L (RelationGraph R)) (hV : A.Definable L V)
    (hnomat : ¬ HasInducedMatching (OnRectangle R U V) 2)
    (hOP : HasOrderProperty (OnRectangle R U V)) :
    ∃ s, A.Definable L (RelationGraph s) ∧ LinearQuasiOrderOn U s ∧
      ∀ k : ℕ, ∃ a : Fin k → U, ∀ i j, i < j → StrictPart s (a i).val (a j).val := by
  have hnest := nestedFibers_of_no_inducedMatching_two hnomat
  refine ⟨CompareRows R V, definable_compareRows hR hV, compareRows_linearQuasiOrderOn hnest, ?_⟩
  intro k
  obtain ⟨a, b, hab⟩ := hOP k
  exact ⟨a, fun _ _ => strictPart_compareRows_of_halfGraph hnest hab⟩

end Application

/-- An infinite half-graph for a definable relation with no induced matching
of size two yields an interpreted infinite linear order. -/
theorem interpretsInfiniteLinearOrder_of_infinite_halfGraph_no_matching_two
    {L : Language.{u,v}} {T : L.Theory} (M : T.ModelType.{u,v,w})
    {A : Finset M} {m n : ℕ}
    {R : (Fin m → M) → (Fin n → M) → Prop}
    {U : Set (Fin m → M)} {V : Set (Fin n → M)}
    (hR : (A : Set M).Definable L (RelationGraph R))
    (hU : (A : Set M).Definable L U) (hV : (A : Set M).Definable L V)
    (hnomat : ¬ HasInducedMatching (OnRectangle R U V) 2)
    (a : ℕ → U) (b : ℕ → V)
    (hab : ∀ i j, OnRectangle R U V (a i) (b j) ↔ i < j) :
    InterpretsInfiniteLinearOrder.{u,v,w} T := by
  have hnest := nestedFibers_of_no_inducedMatching_two hnomat
  exact ⟨M, m, A, U, CompareRows R V, hU, definable_compareRows hR hV,
    compareRows_linearQuasiOrderOn hnest, a,
    fun _ _ => strictPart_compareRows_of_halfGraph hnest hab⟩

end
end NIPOrders
