module

public import NIPOrders.Local.Parameters

/-!
# Translation with parameters from a quotient

We translate a test in a varying binary relation on the quotient.
The extra variables name the parameters of that relation. Keeping
them free throughout the induction ensures that the final formula
is independent of all choices of representatives.
-/

@[expose] public section
namespace NIPOrders
open FirstOrder FirstOrder.Language Set Function
universe u v w
variable {L : Language.{u, v}} {T : L.Theory} {M : Type w} [L.Structure M]
  {A : Set M} {l k m n : ℕ} {B : Set (Fin l → M)} {D : Set (Fin k → M)} {X : Type w} {q : ↥D → X}

open Cuts

namespace Local
variable {I : Type w} {J : Type*}

abbrev evalWith (r : X → X → Prop) (a : Test I) (x : I → X) : Prop :=
  let _ : Graph X := ⟨r⟩
  a.eval x

/-- Pull a binary predicate back along two projections of a tuple. -/
theorem FormulaSet.relation {R : (Fin k → M) → (Fin m → M) → Prop}
    (hr : A.Definable L (RelationGraph R)) (f : Fin k → J) (g : Fin m → J) :
    FormulaSet L A (fun y => R (y ∘ f) (y ∘ g)) := by
  have hd : FormulaSet L A (fun x : Fin k ⊕ Fin m → M =>
    R (x ∘ Sum.inl) (x ∘ Sum.inr)) := hr
  exact hd.comp (Sum.elim f g)

theorem translate_family (h : PresentationOver L A B D q)
    {G : (Fin n → X) → X → X → Prop} (hr : FamilyOver L A B D q G)
    (a : Test I) (f : Fin n → Fin k → J) (g : I → Fin k → J) :
    ∃ P : (J → M) → Prop, ParamFormula L A B P ∧
      ∀ (c : Fin n → ↥D) (x : I → ↥D) (y : J → M),
        (∀ j, (c j).val = y ∘ f j) → (∀ i, (x i).val = y ∘ g i) →
        (evalWith (G (q ∘ c)) a (q ∘ x) ↔ P y) := by
  induction a generalizing J with
  | rel i j =>
    obtain ⟨U, hU, he⟩ := hr
    let F : (Fin n × Fin k) ⊕ Fin k ⊕ Fin k → J :=
      Sum.elim (fun t => f t.1 t.2) (Sum.elim (g i) (g j))
    refine ⟨_, ParamFormula.comp (P := fun x => x ∈ U) hU F, fun c x y ec ex => ?_⟩
    apply (he c (x i) (x j)).trans
    apply iff_of_eq
    apply congrArg (· ∈ U)
    funext t
    rcases t with ⟨l, t⟩ | t | t
    · exact congrFun (ec l) t
    · exact congrFun (ex i) t
    · exact congrFun (ex j) t
  | eq i j =>
    obtain ⟨E, hE, he⟩ := h.kernel
    refine ⟨_, ParamFormula.relation hE (g i) (g j), fun c x y _ ex => ?_⟩
    exact (he _ _).trans (by rw [ex i, ex j])
  | top => exact ⟨_, ParamFormula.truth L A B, fun _ _ _ _ _ => Iff.rfl⟩
  | neg _ ih =>
    obtain ⟨_, hd, he⟩ := ih f g
    exact ⟨_, hd.not, fun c x y e d => not_congr (he c x y e d)⟩
  | conj _ _ ih ih' =>
    obtain ⟨_, hd, he⟩ := ih f g
    obtain ⟨_, hd', he'⟩ := ih' f g
    exact ⟨_, hd.and hd', fun c x y e d =>
      and_congr (he c x y e d) (he' c x y e d)⟩
  | @ex I a ih =>
    let g' (i : Option I) : Fin k → J ⊕ Fin k := i.elim Sum.inr (fun j => Sum.inl ∘ g j)
    obtain ⟨Q, hQ, hq⟩ := ih (fun i => Sum.inl ∘ f i) g'
    let p (y : J → M) (z : Fin k → M) := z ∈ D ∧ Q (Sum.elim y z)
    have hp : ParamFormula L A B (fun y => ∃ z, p y z) :=
      ParamFormula.exists_tuple (p := p)
        ((ParamFormula.membership (f := Sum.inr) h.dom).and
          (hQ.of_iff (fun y => by rw [Sum.elim_comp_inl_inr])))
    refine ⟨_, hp, fun c x y ec ex => ?_⟩
    have eq (z : ↥D) :
        evalWith (G (q ∘ c)) a (fun i : Option I => i.elim (q z) (q ∘ x)) ↔
        Q (Sum.elim y z.val) := by
      have e : (fun i : Option I => i.elim (q z) (q ∘ x)) =
          q ∘ (fun i : Option I => i.elim z x) := by
        funext i
        cases i <;> rfl
      rw [e]
      apply hq
      · exact ec
      · rintro (_|i)
        · rfl
        · exact ex i
    constructor
    · rintro ⟨u, hu⟩
      obtain ⟨z, rfl⟩ := h.onto u
      exact ⟨_, z.property, (eq z).mp hu⟩
    · rintro ⟨z, hz, hq'⟩
      exact ⟨q ⟨z, hz⟩, (eq ⟨z, hz⟩).mpr hq'⟩

end Local
end NIPOrders
