module

public import NIPOrders.Local.Presentation

/-! # The induced structure on a presented quotient -/

@[expose] public section
namespace NIPOrders
open FirstOrder FirstOrder.Language Set Function
universe u v w
variable {L : Language.{u, v}} {T : L.Theory} {M : Type w} [L.Structure M]
  {A : Set M} {l k m n : ℕ} {B : Set (Fin l → M)} {D : Set (Fin k → M)} {X : Type w} {q : ↥D → X}

open Cuts

namespace Local

/-- The relation on the quotient is a member of a definable family, at
a finite tuple of points represented in the given domain. -/
structure Induced (L : Language.{u, v}) [L.Structure M] (A : Set M)
    (B : Set (Fin l → M)) (D : Set (Fin k → M))
    {X : Type w} (q : ↥D → X) [Graph X] : Prop extends PresentationOver L A B D q where
  rel : ∃ (d : ℕ) (c : Fin d → ↥D) (G : (Fin d → X) → X → X → Prop),
    FamilyOver L A B D q G ∧ G (q ∘ c) = edge

namespace Induced
variable [Graph X] {I : Type w} {J : Type*}

/-- For checking saturation and NIP we may name representatives.
The order itself is translated by the uniform lemma instead. -/
theorem translate (h : Induced L A B D q) (a : Test I) (g : I → Fin k → J) :
    ∃ P : (J → M) → Prop, FormulaSet L univ P ∧
      ∀ (x : I → ↥D) (y : J → M), (∀ i, (x i).val = y ∘ g i) →
        (a.eval (q ∘ x) ↔ P y) := by
  obtain ⟨d, c, G, hG, eq⟩ := h.rel
  let K := (Fin d × Fin k) ⊕ J
  let f (i : Fin d) (t : Fin k) : K := .inl (i, t)
  let u (x : J → M) : K → M := Sum.elim (fun ij => (c ij.1).val ij.2) x
  obtain ⟨P, hp, he⟩ := translate_family h.toPresentationOver hG a f
    (fun i => Sum.inr ∘ g i)
  have hd : FormulaSet L univ (fun y => P (u y)) := by
    apply (hp.forget h.codes).subst
    rintro (⟨i, t⟩|j)
    · exact ⟨.inl ⟨_, trivial⟩, fun _ => rfl⟩
    · exact ⟨.inr j, fun _ => rfl⟩
  refine ⟨_, hd, fun x y e => ?_⟩
  have ht := he c x (u y) (fun _ => rfl) e
  rw [eq] at ht
  exact ht

variable {Y : Type w} [Block X Y] {C : Base X} {U : Y → Prop}

theorem lift (h : Induced L A B D q) (hu : Cuts.D C U) (g : Ix X Y → Fin k → J) :
    ∃ P : (J → M) → Prop, FormulaSet L univ P ∧
      ∀ (x : Y) (z : Ix X Y → ↥D) (y : J → M), (∀ i, vec x i = q (z i)) →
        (∀ i, (z i).val = y ∘ g i) → (U x ↔ P y) := by
  obtain ⟨a, ha⟩ := hu
  choose r hr using h.onto
  let K := (↥C × Fin k) ⊕ J
  let f : ↥C ⊕ Ix X Y → Fin k → K :=
    Sum.elim (fun i j => .inl (i, j)) (fun i => Sum.inr ∘ g i)
  let par (p : ↥C × Fin k) := (r p.1.val).val p.2
  obtain ⟨P, hP, he⟩ := h.translate a f
  have hd : FormulaSet L univ (fun y => P (Sum.elim par y)) := by
    apply hP.subst
    rintro (⟨i, j⟩|i)
    · exact ⟨.inl ⟨_, trivial⟩, fun _ => rfl⟩
    · exact ⟨.inr i, fun _ => rfl⟩
  refine ⟨_, hd, fun x z y eq e => ?_⟩
  have hx : assign C x = q ∘ Sum.elim (r ∘ Subtype.val) z := by
    funext i
    rcases i with i|i
    · exact (hr _).symm
    · exact eq i
  rw [ha, hx]
  apply he
  rintro (i|i)
  · rfl
  · exact e i

end Induced
end Local
end NIPOrders
