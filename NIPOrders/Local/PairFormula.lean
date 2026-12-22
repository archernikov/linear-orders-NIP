module

public import NIPOrders.Local.Swap
public import NIPOrders.Local.Presentation

/-!
# Expressing the adjacent interchange in the original language

Starting with a definable relation on the representatives, we write the
trace test with all its surrounding points as free variables. If the input
relation descends to a quotient, so does the entire family of tests.
-/

@[expose] public section
namespace NIPOrders
open FirstOrder FirstOrder.Language Set Function
universe u v w
variable {L : Language.{u, v}} {T : L.Theory} {M : Type w} [L.Structure M]
  {A : Set M} {l k m n : ℕ} {B : Set (Fin l → M)} {D : Set (Fin k → M)} {X : Type w} {q : ↥D → X}

namespace Local
variable {J : Type*} {d : ℕ} {W : (Fin k → M) → (Fin m → M) → Prop}

theorem traceAt_formula (hw : DefinableOver L A B (RelationGraph W))
    (f : Fin d → Fin k → J) (s : Finset (Fin d)) :
    ParamFormula L A B (fun y => traceAt W (fun i => y ∘ f i) s) := by
  refine ParamFormula.exists_tuple
    (p := fun y z => ∀ i, W (y ∘ f i) z ↔ i ∈ s) ?_
  exact ParamFormula.all fun i =>
    (ParamFormula.relation hw (Sum.inl ∘ f i) Sum.inr).iff_const _

theorem testPair_formula (hw : DefinableOver L A B (RelationGraph W))
    (s : Finset (Fin d)) (i j : Fin d) (f : Fin d → Fin k → J) (g h : Fin k → J) :
    ParamFormula L A B (fun y => testPair W s i j (fun t => y ∘ f t) (y ∘ g) (y ∘ h)) := by
  apply (traceAt_formula hw (replaceTwo i j f g h) (insert i (s.erase j))).of_iff
  intro y
  have e : (fun t => y ∘ replaceTwo i j f g h t) =
      replaceTwo i j (fun t => y ∘ f t) (y ∘ g) (y ∘ h) := by
    funext t
    unfold replaceTwo
    split_ifs <;> rfl
  rw [e]
  rfl

theorem testPair_restrict (s : Finset (Fin d)) (i j : Fin d) (c : Fin d → ↥D) (x y : ↥D)
    {R : X → (Fin m → M) → Prop} (he : ∀ a : ↥D, ∀ b, R (q a) b ↔ W a.val b) :
    testPair R s i j (q ∘ c) (q x) (q y) ↔
      testPair W s i j (fun t => (c t).val) x.val y.val := by
  apply exists_congr
  intro z
  apply forall_congr'
  intro t
  refine iff_congr ?_ Iff.rfl
  unfold replaceTwo
  split_ifs <;> exact he _ _

theorem testPair_family (hw : DefinableOver L A B (RelationGraph W))
    {R : X → (Fin m → M) → Prop} (he : ∀ a : ↥D, ∀ b, R (q a) b ↔ W a.val b)
    (s : Finset (Fin d)) (i j : Fin d) :
    FamilyOver L A B D q (testPair R s i j) := by
  let J := (Fin d × Fin k) ⊕ Fin k ⊕ Fin k
  let f (i : Fin d) (t : Fin k) : J := .inl (i, t)
  let g (t : Fin k) : J := .inr (.inl t)
  let h (t : Fin k) : J := .inr (.inr t)
  exact ⟨_, testPair_formula hw s i j f g h, fun c x y => testPair_restrict s i j c x y he⟩

end Local
end NIPOrders
