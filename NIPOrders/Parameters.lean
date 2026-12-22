module
public import NIPOrders.DefinableTraces

/-! Finite parameters can be included among the formula's column variables. -/

namespace NIPOrders
public section
open FirstOrder FirstOrder.Language

universe u v w
variable {L : Language.{u,v}} {M : Type w} [L.Structure M] {m n : ℕ}

/-- Represent a definable bipartite relation by a parameter-free formula,
with the fixed parameters added to each column tuple. -/
theorem exists_parameterFree_formula_of_definable {A : Finset M}
    {R : (Fin m → M) → (Fin n → M) → Prop}
    (hR : (A : Set M).Definable L (RelationGraph R)) :
    ∃ (k : ℕ) (φ : L.Formula (Fin m ⊕ Fin k)) (inflate : (Fin n → M) → (Fin k → M)),
      ∀ a b, R a b ↔ Holds φ a (inflate b) := by
  classical
  obtain ⟨ψ, hψ⟩ := Set.definable_iff_exists_formula_sum.mp hR
  let P := ↥(A : Set M)
  let k := Fintype.card (P ⊕ Fin n)
  let e : P ⊕ Fin n ≃ Fin k := Fintype.equivFin _
  let translate : P ⊕ (Fin m ⊕ Fin n) → Fin m ⊕ Fin k :=
    Sum.elim (Sum.inr ∘ e ∘ Sum.inl)
      (Sum.elim Sum.inl (Sum.inr ∘ e ∘ Sum.inr))
  let inflate (b : Fin n → M) : Fin k → M := Sum.elim Subtype.val b ∘ e.symm
  refine ⟨k, ψ.relabel translate, inflate, ?_⟩
  intro a b
  have hr : R a b ↔ ψ.Realize (Sum.elim (Subtype.val : P → M) (Sum.elim a b)) := by
    simpa only [RelationGraph, Set.mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_comp_inr] using
      Set.ext_iff.mp hψ (Sum.elim a b)
  have heval : Sum.elim a (inflate b) ∘ translate =
      Sum.elim (Subtype.val : P → M) (Sum.elim a b) := by
    funext i
    rcases i with _ | (_ | _) <;> simp [translate, inflate, Function.comp_def]
  rw [hr, Holds, Formula.realize_relabel, heval]

/-- The NIP bound applies with parameters and on a specified definable
bipartite relation. -/
theorem NIP.not_shatters_definable {T : L.Theory} (h : NIP.{u,v,w} T)
    (M : T.ModelType.{u,v,w}) {A : Finset M}
    {R : (Fin m → M) → (Fin n → M) → Prop}
    (hR : (A : Set M).Definable L (RelationGraph R)) : ∃ k, ¬ Shatters R k := by
  obtain ⟨l, φ, inflate, hinflate⟩ := exists_parameterFree_formula_of_definable hR
  obtain ⟨k, hk⟩ := h M m l φ
  refine ⟨k, fun ⟨b, hb⟩ => hk ⟨inflate ∘ b, fun w => ?_⟩⟩
  obtain ⟨a, ha⟩ := hb w
  exact ⟨a, fun i => (hinflate a (b i)).symm.trans (ha i)⟩

/-- A parameter-definable relation with the order property witnesses
instability of the theory. -/
theorem unstable_of_orderProperty_definable {T : L.Theory} (M : T.ModelType.{u,v,w})
    {A : Finset M} {R : (Fin m → M) → (Fin n → M) → Prop}
    (hR : (A : Set M).Definable L (RelationGraph R)) (hOP : HasOrderProperty R) :
    Unstable.{u,v,w} T := by
  obtain ⟨l, φ, inflate, hinflate⟩ := exists_parameterFree_formula_of_definable hR
  refine ⟨M, m, l, φ, fun k => ?_⟩
  obtain ⟨a, b, hab⟩ := hOP k
  exact ⟨a, inflate ∘ b, fun i j => (hinflate (a i) (b j)).symm.trans (hab i j)⟩

end
end NIPOrders
