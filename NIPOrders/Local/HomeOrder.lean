module

public import NIPOrders.Cuts.Movement

/-! # Obtaining an order on the whole home sort -/

@[expose] public section
namespace NIPOrders.Cuts
open Set
universe u
variable {X : Type u} [Graph X] [Nonempty X] [Saturated X] {A : Base X}
  {r : X → X → Prop}

theorem strict_sequence (hr : D₂ A r)
    (hl : ∀ n, ∃ a : Fin n → X, ∀ i j, i < j → StrictPart r (a i) (a j)) :
    ∃ a : ℕ → X, ∀ i j, i < j → StrictPart r (a i) (a j) := by
  classical
  let P (n : ℕ) (a : ℕ → X) :=
    ∀ i j : Fin n, i < j → StrictPart r (a i.val) (a j.val)
  have hp (n) : TD A (P n) := TD.all fun i => TD.all fun j =>
    TD.guard (((D₂.strict hr).comp ((Sub.atIdx A i.val).pair (Sub.atIdx A j.val))).td) _
  obtain ⟨a, ha⟩ := TD.of_decreasing hp
    (fun n m h a hm i j hij => hm (Fin.castLE h i) (Fin.castLE h j) hij) (by
      intro n
      obtain ⟨a, ha⟩ := hl n
      let b (i : ℕ) := if hi : i < n then a ⟨i, hi⟩ else Classical.arbitrary X
      exact ⟨b, fun i j hij => by simpa [b] using ha i j hij⟩)
  exact ⟨a, fun i j hij => ha (j + 1) ⟨i, by omega⟩ ⟨j, by omega⟩ hij⟩

/-- The proof of the reduct theorem uses order comparisons only on
subsets of the original sort. All points off the subset can be placed
in a single bottom class. -/
theorem home_order [Tame X] (hop : HasOrderProperty (edge : X → X → Prop)) :
    ∃ (A : Base X) (r : X → X → Prop), D₂ A r ∧ LinearQuasiOrderOn univ r ∧
      ∃ a : ℕ → X, ∀ i j, i < j → StrictPart r (a i) (a j) := by
  by_contra hn
  have hshort : ShortOrders X := by
    constructor
    intro A U r hu hr ho hc
    let R (x y : X) := ¬ U x ∨ U y ∧ r x y
    have hd : D₂ A R :=
      (hu.comp (Sub.fst A)).not.or ((hu.comp (Sub.snd A)).and hr)
    have he (x y) (hx : U x) (hy : U y) : R x y ↔ r x y := by simp [R, hx, hy]
    apply hn
    refine ⟨A, R, hd, ⟨?_, ?_, ?_⟩, strict_sequence hd ?_⟩
    · intro x _
      by_cases h : U x
      · exact .inr ⟨h, ho.refl h⟩
      · exact .inl h
    · intro x y z _ _ _ h₁ h₂
      by_cases h : U x
      · obtain ⟨hy, hxy⟩ := Or.resolve_left h₁ (not_not.mpr h)
        obtain ⟨hz, hyz⟩ := Or.resolve_left h₂ (not_not.mpr hy)
        exact .inr ⟨hz, ho.trans h hy hz hxy hyz⟩
      · exact .inl h
    · intro x y _ _
      by_cases h : U x
      · by_cases k : U y
        · exact (ho.total h k).imp (he _ _ h k).mpr (he _ _ k h).mpr
        · exact .inr (.inl k)
      · exact .inl (.inl h)
    · intro n
      obtain ⟨a, ha, he'⟩ := hc n
      refine ⟨a, fun i j hij => ?_⟩
      rw [StrictPart, he _ _ (ha i) (ha j), he _ _ (ha j) (ha i)]
      exact he' i j hij
  exact reduct_theorem X hop

end NIPOrders.Cuts
