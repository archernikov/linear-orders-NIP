module

public import NIPOrders.Local.Definability

/-!
# Original parameters given by interchangeable representatives

A base of parameters may include imaginary points. We work uniformly
over the set of all representatives of the relevant finite tuple.
This section checks that the usual operations on definable sets preserve
that uniformity. Ordinary parameters correspond to the empty code.
-/

@[expose] public section
namespace NIPOrders
open FirstOrder FirstOrder.Language Set Function
universe u v w
variable {L : Language.{u, v}} {T : L.Theory} {M : Type w} [L.Structure M]
  {A : Set M} {l k m n : ℕ} {B : Set (Fin l → M)} {D : Set (Fin k → M)}
  {X : Type w} {q : ↥D → X}
variable {I J : Type*} {S : Set (I → M)}

open Local

namespace DefinableOver

theorem of_definable (h : A.Definable L S) : DefinableOver L A B S :=
  ⟨_, h.preimage_comp Sum.inr, fun _ _ _ => Iff.rfl⟩

/-- We may name a representative when the parameters of a formula
do not matter, as in applying NIP or saturation in the ambient model. -/
theorem forget (h : DefinableOver L A B S) (hb : B.Nonempty) :
    (univ : Set M).Definable L S := by
  obtain ⟨V, hv, he⟩ := h
  obtain ⟨b, hb⟩ := hb
  have hd : FormulaSet L univ (fun y : I → M => Sum.elim b y ∈ V) := by
    apply FormulaSet.subst (P := fun t => t ∈ V) (hv.mono (subset_univ _))
      (f := fun y => Sum.elim b y)
    rintro (i|i)
    · exact ⟨.inl ⟨_, trivial⟩, fun _ => rfl⟩
    · exact ⟨.inr i, fun _ => rfl⟩
  exact hd.of_iff (Q := fun x => x ∈ S) (fun x => (he b hb x).symm)

theorem empty (h : DefinableOver L A (univ : Set (Fin 0 → M)) S) :
    A.Definable L S := by
  obtain ⟨V, hv, he⟩ := h
  let g : Fin 0 ⊕ I → I := Sum.elim Fin.elim0 id
  have hd : FormulaSet L A (fun y : I → M => y ∘ g ∈ V) := hv.preimage_comp g
  apply hd.of_iff (Q := fun x => x ∈ S)
  intro x
  have e : x ∘ g = Sum.elim Fin.elim0 x := by
    funext i
    rcases i with i|i
    · exact i.elim0
    · rfl
  rw [e]
  exact (he Fin.elim0 trivial x).symm

end DefinableOver

theorem DefinablePresentation.over_empty (h : DefinablePresentation L A D q) :
    PresentationOver L A (univ : Set (Fin 0 → M)) D q := by
  obtain ⟨E, hd, he⟩ := h.kernel
  exact ⟨⟨Fin.elim0, trivial⟩, h.onto, .of_definable h.dom, E, .of_definable hd, he⟩

theorem FamilyOver.empty {R : (Fin n → X) → X → X → Prop}
    (h : FamilyOver L A (univ : Set (Fin 0 → M)) D q R) : DefinableFamily L A D q R := by
  obtain ⟨U, hu, he⟩ := h
  exact ⟨U, hu.empty, he⟩

namespace Local

/-- Predicate notation for definability over the coded base. -/
def ParamFormula (L : Language.{u, v}) [L.Structure M] (A : Set M)
    (B : Set (Fin l → M)) (P : (I → M) → Prop) : Prop :=
  DefinableOver L A B {x | P x}

namespace ParamFormula
variable {P Q : (I → M) → Prop}

theorem of_iff (h : ParamFormula L A B P) (e : ∀ x, P x ↔ Q x) :
    ParamFormula L A B Q :=
  (show P = Q from funext fun x => propext (e x)) ▸ h

theorem forget (h : ParamFormula L A B P) (hb : B.Nonempty) : FormulaSet L univ P :=
  DefinableOver.forget h hb

theorem basic (h : FormulaSet L A P) : ParamFormula L A B P :=
  DefinableOver.of_definable h

theorem truth (L : Language.{u, v}) [L.Structure M] (A : Set M) (B : Set (Fin l → M)) :
    ParamFormula L A B (fun _ : I → M => True) := basic (FormulaSet.truth L A)

theorem not (h : ParamFormula L A B P) : ParamFormula L A B (fun x => ¬ P x) := by
  obtain ⟨V, hv, he⟩ := h
  exact ⟨Vᶜ, hv.compl, fun b hb x => not_congr (he b hb x)⟩

theorem and (h : ParamFormula L A B P) (k : ParamFormula L A B Q) :
    ParamFormula L A B (fun x => P x ∧ Q x) := by
  obtain ⟨V, hv, he⟩ := h
  obtain ⟨W, hw, hf⟩ := k
  exact ⟨V ∩ W, hv.inter hw, fun b hb x => and_congr (he b hb x) (hf b hb x)⟩

theorem all {K : Type*} [Finite K] {p : K → (I → M) → Prop}
    (h : ∀ i, ParamFormula L A B (p i)) : ParamFormula L A B (fun x => ∀ i, p i x) := by
  unfold ParamFormula DefinableOver at h
  choose V hv he using h
  refine ⟨⋂ i, V i, Set.definable_iInter_of_finite hv, fun b hb x => ?_⟩
  rw [Set.mem_iInter]
  exact forall_congr' fun i => he i b hb x

theorem iff_const (h : ParamFormula L A B P) (p : Prop) :
    ParamFormula L A B (fun x => P x ↔ p) := by
  by_cases hp : p
  · simpa only [hp, iff_true] using h
  · simpa only [hp, iff_false] using h.not

theorem comp (h : ParamFormula L A B P) (f : I → J) :
    ParamFormula L A B (fun x => P (x ∘ f)) := by
  obtain ⟨V, hv, he⟩ := h
  refine ⟨_, hv.preimage_comp (Sum.map id f), fun b hb x => ?_⟩
  apply (he b hb (x ∘ f)).trans
  change _ ↔ Sum.elim b x ∘ Sum.map id f ∈ V
  have e : Sum.elim b (x ∘ f) = Sum.elim b x ∘ Sum.map id f := by
    funext i
    cases i <;> rfl
  rw [e]

theorem membership (h : DefinableOver L A B D) {f : Fin k → I} :
    ParamFormula L A B (fun x => x ∘ f ∈ D) := comp (P := fun y => y ∈ D) h f

theorem exists_tuple {p : (I → M) → (Fin n → M) → Prop}
    (h : ParamFormula L A B (fun x : I ⊕ Fin n → M => p (x ∘ Sum.inl) (x ∘ Sum.inr))) :
    ParamFormula L A B (fun x => ∃ y, p x y) := by
  obtain ⟨V, hv, he⟩ := h
  let g := (Equiv.sumAssoc (Fin l) I (Fin n)).symm
  let F (x : Fin l ⊕ I → M) (y : Fin n → M) := Sum.elim x y ∘ g ∈ V
  have hd : FormulaSet L A (fun x => ∃ y, F x y) := by
    apply FormulaSet.exists_tuple (p := F)
    exact (FormulaSet.comp (P := fun x => x ∈ V) hv g).of_iff
      (fun x => by simp only [F, Sum.elim_comp_inl_inr])
  refine ⟨_, hd, fun b hb x => ?_⟩
  change (∃ y, p x y) ↔ ∃ y, F (Sum.elim b x) y
  apply exists_congr
  intro y
  have e : Sum.elim (Sum.elim b x) y ∘ g = Sum.elim b (Sum.elim x y) := by
    funext i
    rcases i with i|i|i <;> rfl
  unfold F
  rw [e]
  exact he b hb (Sum.elim x y)

theorem relation {R : (Fin k → M) → (Fin m → M) → Prop}
    (hr : DefinableOver L A B (RelationGraph R)) (f : Fin k → J) (g : Fin m → J) :
    ParamFormula L A B (fun y => R (y ∘ f) (y ∘ g)) := by
  have hd : ParamFormula L A B (fun x : Fin k ⊕ Fin m → M =>
    R (x ∘ Sum.inl) (x ∘ Sum.inr)) := hr
  exact hd.comp (Sum.elim f g)

end ParamFormula
end Local
end NIPOrders
