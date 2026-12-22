module

public import NIPOrders.Local.Saturation
public import NIPOrders.Parameters

/-!
# Definable conditions on tuples in the ambient language

We will restrict a binary relation to a definable set. Quantifiers in
its reduct range over tuples belonging to that set. The parameter set
is tracked throughout the translation.
-/

@[expose] public section
namespace NIPOrders
open FirstOrder FirstOrder.Language Set Function
universe u v w
variable {L : Language.{u, v}} {T : L.Theory} {M : Type w} [L.Structure M]
  {A B : Set M} {k m l n : ℕ} {D : Set (Fin k → M)}

namespace Local
variable {I J : Type*}

/-- Definability of a predicate on a possibly infinite tuple of variables. -/
def FormulaSet (L : Language.{u, v}) [L.Structure M] (A : Set M) (P : (I → M) → Prop) : Prop :=
  A.Definable L {x | P x}

namespace FormulaSet
variable {P Q : (I → M) → Prop}

theorem of_iff (h : FormulaSet L A P) (e : ∀ x, P x ↔ Q x) : FormulaSet L A Q :=
  (show P = Q from funext fun x => propext (e x)) ▸ h

theorem mono (h : FormulaSet L A P) (ha : A ⊆ B) : FormulaSet L B P :=
  Set.Definable.mono h ha

theorem all {K : Type*} [Finite K] {p : K → (I → M) → Prop}
    (h : ∀ i, FormulaSet L A (p i)) : FormulaSet L A (fun x => ∀ i, p i x) := by
  have he : {x | ∀ i, p i x} = ⋂ i, {x | p i x} := by ext; simp
  unfold FormulaSet
  rw [he]
  exact Set.definable_iInter_of_finite h

theorem and (h : FormulaSet L A P) (g : FormulaSet L A Q) :
    FormulaSet L A (fun x => P x ∧ Q x) :=
  Set.Definable.inter h g

theorem not (h : FormulaSet L A P) : FormulaSet L A (fun x => ¬ P x) :=
  Set.Definable.compl h

theorem iff_const (h : FormulaSet L A P) (p : Prop) :
    FormulaSet L A (fun x => P x ↔ p) := by
  by_cases hp : p
  · simpa only [hp, iff_true] using h
  · simpa only [hp, iff_false] using h.not

theorem membership (h : A.Definable L D) {f : Fin k → I} :
    FormulaSet L A (fun x => x ∘ f ∈ D) := h.preimage_comp _

theorem comp (h : FormulaSet L A P) (f : I → J) :
    FormulaSet L A (fun x => P (x ∘ f)) :=
  Set.Definable.preimage_comp f h

/-- Substitute coordinates or elements of the allowed parameter set. -/
theorem subst (h : FormulaSet L A P) {f : (J → M) → I → M}
    (hf : ∀ i, ∃ j : ↥A ⊕ J, ∀ x, f x i = Sum.elim Subtype.val x j) :
    FormulaSet L A (fun x => P (f x)) := by
  choose g hg using hf
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp h
  refine Set.definable_iff_exists_formula_sum.mpr
    ⟨φ.relabel (Sum.elim Sum.inl g), ?_⟩
  ext x
  have hx := Set.ext_iff.mp hφ (f x)
  simp only [mem_ofPred_eq, Formula.realize_relabel] at hx ⊢
  refine hx.trans (iff_of_eq (congrArg φ.Realize ?_))
  funext i
  cases i with
  | inl a => rfl
  | inr i => exact hg i x

theorem exists_tuple {p : (I → M) → (Fin n → M) → Prop}
    (h : FormulaSet L A (fun x : I ⊕ Fin n → M => p (x ∘ Sum.inl) (x ∘ Sum.inr))) :
    FormulaSet L A (fun x => ∃ y, p x y) := by
  have hs := Set.Definable.image_comp_sumInl_fin n h
  suffices he : {x | ∃ y, p x y} = (fun x => x ∘ Sum.inl) ''
      {x : I ⊕ Fin n → M | p (x ∘ Sum.inl) (x ∘ Sum.inr)} by
    unfold FormulaSet
    rwa [he]
  ext x
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨Sum.elim x y, hy, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, hz⟩

theorem atom (φ : L.Formula I) : FormulaSet L A (fun x => φ.Realize x) :=
  Set.Definable.mono (Set.empty_definable_iff.mpr ⟨φ, rfl⟩) (empty_subset _)

theorem eq_coord (i j : I) : FormulaSet L A (fun x => x i = x j) :=
  (atom ((Term.var i).equal (Term.var j))).of_iff (fun _ => by simp)

theorem truth (L : Language.{u, v}) [L.Structure M] (A : Set M) :
    FormulaSet L A (fun _ : I → M => True) := Set.definable_univ

end FormulaSet

end Local
end NIPOrders
