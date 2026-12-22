module

public import NIPOrders.Comparisons

/-!
# Nested fibers and breadth

If a relation is an intersection of `d` factors with nested fibers, every
finite intersection of its instances is given by at most `d` of them.
The factors need not themselves be definable.
-/

@[expose] public section
namespace NIPOrders
universe u v
variable {X : Type u} {Y : Type v} {R : X → Y → Prop} {d : ℕ}

/-- A bound on the size of a subfamily needed for a finite intersection. -/
def BreadthAtMost (R : X → Y → Prop) (d : ℕ) : Prop :=
  ∀ s : Finset Y, ∃ t : Finset Y, t ⊆ s ∧ t.card ≤ d ∧
    ∀ x, (∀ y ∈ s, R x y) ↔ ∀ y ∈ t, R x y

theorem NestedFibers.swap (h : NestedFibers R) : NestedFibers (fun y x => R x y) := by
  intro y z
  by_cases e : ∀ x, R x y → R x z
  · exact .inl e
  right
  push Not at e
  obtain ⟨a, ha, hn⟩ := e
  intro x hx
  rcases h a x with he|he
  · exact he y ha
  · exact (hn (he z hx)).elim

theorem NestedFibers.smallest (h : NestedFibers R) {s : Finset Y} (hs : s.Nonempty) :
    ∃ y ∈ s, ∀ x, R x y → ∀ z ∈ s, R x z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert y s _ ih =>
    by_cases he : s.Nonempty
    · obtain ⟨z, hz, hmin⟩ := ih he
      rcases h.swap y z with hy|hz'
      · refine ⟨y, Finset.mem_insert_self .., fun x hx t ht => ?_⟩
        rcases Finset.mem_insert.mp ht with rfl|ht
        · exact hx
        · exact hmin x (hy x hx) t ht
      · refine ⟨z, Finset.mem_insert_of_mem hz, fun x hx t ht => ?_⟩
        rcases Finset.mem_insert.mp ht with rfl|ht
        · exact hz' x hx
        · exact hmin x hx t ht
    · simp [Finset.not_nonempty_iff_eq_empty.mp he]

theorem breadth_of_nested_factors {F : Fin d → X → Y → Prop}
    (hn : ∀ i, NestedFibers (F i)) (hf : ∀ x y, R x y ↔ ∀ i, F i x y) :
    BreadthAtMost R d := by
  classical
  intro s
  by_cases hs : s.Nonempty
  · choose y hy hmin using fun i => (hn i).smallest hs
    let t := Finset.univ.image y
    have ht : t ⊆ s := by
      intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact hy i
    refine ⟨t, ht, Finset.card_image_le.trans (by simp), fun x =>
      ⟨fun h z hz => h z (ht hz), fun h z hz => (hf x z).mpr fun i => ?_⟩⟩
    exact hmin i x ((hf x _).mp (h _ (Finset.mem_image.mpr
      ⟨i, Finset.mem_univ _, rfl⟩)) i) z hz
  · exact ⟨s, Finset.Subset.refl s, by simp [Finset.not_nonempty_iff_eq_empty.mp hs],
      fun _ => Iff.rfl⟩

/-- A half-graph in the complement gives one in the relation itself
after reversing the two lists and shifting one of them. -/
theorem HasOrderProperty.negate (h : HasOrderProperty R) :
    HasOrderProperty (fun x y => ¬ R x y) := by
  intro n
  obtain ⟨a, b, he⟩ := h (n + 1)
  refine ⟨fun i => a i.rev.castSucc, fun j => b j.rev.succ, fun i j => ?_⟩
  change ¬ R _ _ ↔ _
  rw [he]
  simp only [Fin.lt_def, Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
  omega

end NIPOrders
