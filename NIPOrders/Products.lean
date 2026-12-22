module
public import NIPOrders.Heirs

/-! Reflection of finite product implications. -/

namespace NIPOrders
public section
open FirstOrder FirstOrder.Language

universe u v w
variable {L : Language.{u,v}} {M : Type w} [L.Structure M]
variable {r : ℕ} {arity : Fin r → ℕ}

/-- Variables of one tuple from every list. -/
abbrev ProductVariables (arity : Fin r → ℕ) := Σ i, Fin (arity i)

/-- A guard stating that the joint formula follows from separate restrictions
on the lists. -/
noncomputable def productImplication {k : ℕ}
    (θ : ∀ i, L.Formula (Fin (arity i) ⊕ Fin k))
    (ψ : L.Formula (ProductVariables arity)) : L.Formula (Fin k) :=
  Formula.iAlls (ProductVariables arity)
    ((Formula.iInf (fun i =>
      (θ i).relabel (Sum.elim (fun j => Sum.inr ⟨i,j⟩) Sum.inl))).imp (ψ.relabel Sum.inr))

theorem realize_productImplication {k : ℕ}
    (θ : ∀ i, L.Formula (Fin (arity i) ⊕ Fin k))
    (ψ : L.Formula (ProductVariables arity)) (b : Fin k → M) :
    (productImplication θ ψ).Realize b ↔
      ∀ c : ProductVariables arity → M,
        (∀ i, (θ i).Realize (Sum.elim (fun j => c ⟨i,j⟩) b)) → ψ.Realize c := by
  unfold productImplication
  simp only [Formula.realize_iAlls, Formula.realize_imp, Formula.realize_iInf,
    Formula.realize_relabel, Sum.elim_comp_inr]
  have hmap (c : ProductVariables arity → M) (i : Fin r) :
      Sum.elim b c ∘ Sum.elim (fun j => Sum.inr ⟨i,j⟩) Sum.inl =
        Sum.elim (fun j => c ⟨i,j⟩) b := by
    funext j
    cases j <;> rfl
  simp only [hmap]

/-- Once restrictions reflect into the base with their guard intact, a
finite implication on the narrowed product holds on the original product
provided every base restriction imposed by reflection belongs to that
list's type. -/
theorem productImplication_of_reflection {k : ℕ}
    (θ : ∀ i, L.Formula (Fin (arity i) ⊕ Fin k))
    (ψ : L.Formula (ProductVariables arity))
    {A : Set M} {P : ∀ i, Set (Fin (arity i) → M)}
    {compatible : (Fin k → M) → Prop}
    (hreflect : ∀ b, (productImplication θ ψ).Realize b → compatible b →
      ∃ b' : Fin k → M, (∀ j, b' j ∈ A) ∧ compatible b' ∧ (productImplication θ ψ).Realize b')
    (hbelongs : ∀ b, (∀ j, b j ∈ A) → compatible b →
      ∀ i c, c ∈ P i → (θ i).Realize (Sum.elim c b))
    (hnew : ∃ b, compatible b ∧ (productImplication θ ψ).Realize b) :
    ∀ c : ProductVariables arity → M, (∀ i, (fun j => c ⟨i,j⟩) ∈ P i) → ψ.Realize c := by
  obtain ⟨b, hb, hbc⟩ := hnew
  obtain ⟨b', hb', hcomp, hguard⟩ := hreflect b hbc hb
  exact fun c hc => (realize_productImplication θ ψ b').mp hguard c
    (fun i => hbelongs b' hb' hcomp i _ (hc i))

end
end NIPOrders
