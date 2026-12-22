module

public import NIPOrders.Statement

/-! The induced-matching reduction in Corollary 3.4 of the manuscript. -/

namespace NIPOrders
@[expose] public section

universe u v
variable {X : Type u} {Y : Type v}

/-- A half-graph of any finite length on each of two column lists.
The lists use the same rows, and their orientations are specified. -/
def SimultaneousHalfGraphs (R : X → Y → Prop) (e f : Bool) : Prop :=
  ∀ n : ℕ, ∃ (a : Fin n → X) (b c : Fin n → Y),
    (∀ i j, i < j → (R (a i) (b j) ↔ e = true) ∧ (R (a i) (c j) ↔ f = true)) ∧
    (∀ i j, j < i → (R (a i) (b j) ↔ e = false) ∧ (R (a i) (c j) ↔ f = false))

/-- Infinite simultaneous half-graphs. In model-theoretic applications these
are obtained from the finite patterns by compactness and saturation. -/
def InfiniteSimultaneousHalfGraphs (R : X → Y → Prop) (e f : Bool) : Prop :=
  ∃ (a : ℕ → X) (b c : ℕ → Y),
    (∀ i j, i < j → (R (a i) (b j) ↔ e = true) ∧ (R (a i) (c j) ↔ f = true)) ∧
    (∀ i j, j < i → (R (a i) (b j) ↔ e = false) ∧ (R (a i) (c j) ↔ f = false))

/-- Restriction to a rectangle. -/
def OnRectangle (R : X → Y → Prop) (U : Set X) (V : Set Y) (x : U) (y : V) : Prop :=
  R x.val y.val

/-- An induced matching of a specified size. Distinctness of the rows and
columns for size at least two follows from the displayed pattern. -/
def HasInducedMatching (R : X → Y → Prop) (n : ℕ) : Prop :=
  ∃ (a : Fin n → X) (b : Fin n → Y), ∀ i j, R (a i) (b j) ↔ i = j

/-- The two opposite orientations let us remove the neighbors of an edge
while retaining the order property in the resulting rectangle. -/
theorem exists_edge_with_orderProperty_off_neighbors {R : X → Y → Prop}
    (h : InfiniteSimultaneousHalfGraphs R false true) :
    ∃ a b, R a b ∧
      HasOrderProperty (OnRectangle R {x | ¬ R x b} {y | ¬ R a y}) := by
  obtain ⟨a, b, c, h₀, h₁⟩ := h
  refine ⟨a 0, c 1, (h₀ 0 1 (by decide)).2.mpr rfl, ?_⟩
  intro n
  refine ⟨fun i => ⟨a (2 * (n - 1 - i.val) + 2), ?_⟩,
    fun j => ⟨b (2 * (n - 1 - j.val) + 3), ?_⟩, ?_⟩
  · exact fun hi => Bool.noConfusion ((h₁ _ _ (by omega)).2.mp hi)
  · exact fun hj => Bool.noConfusion ((h₀ _ _ (by omega)).1.mp hj)
  · intro i j
    change R (a (2 * (n - 1 - i.val) + 2)) (b (2 * (n - 1 - j.val) + 3)) ↔ i < j
    have hi := i.isLt
    have hj := j.isLt
    by_cases hlt : i < j
    · exact iff_of_true ((h₁ _ _ (by omega)).1.mpr rfl) hlt
    · exact iff_of_false (fun hij => Bool.noConfusion ((h₀ _ _ (by omega)).1.mp hij)) hlt

/-- If every rectangle with the order property permits the two opposite
orientations, then the original relation has induced matchings of all sizes. -/
theorem all_inducedMatching_of_opposite_orientations {R : X → Y → Prop}
    (hop : HasOrderProperty R)
    {admissible : Set X → Set Y → Prop}
    (huniv : admissible Set.univ Set.univ)
    (hrestrict : ∀ U V, admissible U V → ∀ x y,
      admissible {z ∈ U | ¬ R z y} {t ∈ V | ¬ R x t})
    (hopp : ∀ U V, admissible U V → HasOrderProperty (OnRectangle R U V) →
      InfiniteSimultaneousHalfGraphs (OnRectangle R U V) false true) :
    ∀ n, HasInducedMatching R n := by
  have add : ∀ (n : ℕ) (U : Set X) (V : Set Y),
      admissible U V → HasOrderProperty (OnRectangle R U V) →
        HasInducedMatching (OnRectangle R U V) n := by
    intro n
    induction n with
    | zero =>
      intro _ _ _ _
      exact ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i⟩
    | succ n ih =>
      intro U V had hUV
      obtain ⟨x, y, hxy, htail⟩ := exists_edge_with_orderProperty_off_neighbors
        (hopp U V had hUV)
      let U' := {z ∈ U | ¬ R z y.val}
      let V' := {t ∈ V | ¬ R x.val t}
      have htail' : HasOrderProperty (OnRectangle R U' V') := by
        intro k
        obtain ⟨a, b, hab⟩ := htail k
        exact ⟨fun i => ⟨(a i).val.val, (a i).val.property, (a i).property⟩,
          fun j => ⟨(b j).val.val, (b j).val.property, (b j).property⟩, hab⟩
      obtain ⟨a, b, hab⟩ := ih U' V' (hrestrict U V had x.val y.val) htail'
      refine ⟨Fin.cases x (fun i => ⟨(a i).val, (a i).property.1⟩),
        Fin.cases y (fun j => ⟨(b j).val, (b j).property.1⟩), ?_⟩
      intro i j
      refine Fin.cases ?_ (fun i => ?_) i
      · refine Fin.cases ?_ (fun j => ?_) j
        · simpa using hxy
        · exact iff_of_false (b j).property.2 (Ne.symm (Fin.succ_ne_zero j))
      · refine Fin.cases ?_ (fun j => ?_) j
        · exact iff_of_false (a i).property.2 (Fin.succ_ne_zero i)
        · simpa only [Fin.cases_succ, Fin.succ_inj, OnRectangle] using hab i j
  have univOP : HasOrderProperty (OnRectangle R Set.univ Set.univ) := by
    intro n
    obtain ⟨a, b, hab⟩ := hop n
    exact ⟨fun i => ⟨a i, Set.mem_univ _⟩, fun j => ⟨b j, Set.mem_univ _⟩, hab⟩
  intro n
  obtain ⟨a, b, hab⟩ := add n _ _ huniv univOP
  exact ⟨fun i => (a i).val, fun j => (b j).val, hab⟩

/-- A relation with the order property and bounded induced matchings has an
admissible rectangle retaining the order property where opposite orientations
are impossible. -/
theorem exists_rectangle_without_opposite_orientations {R : X → Y → Prop}
    (hop : HasOrderProperty R) (hbound : ∃ n, ¬ HasInducedMatching R n)
    {admissible : Set X → Set Y → Prop}
    (huniv : admissible Set.univ Set.univ)
    (hrestrict : ∀ U V, admissible U V → ∀ x y,
      admissible {z ∈ U | ¬ R z y} {t ∈ V | ¬ R x t}) :
    ∃ U V, admissible U V ∧ HasOrderProperty (OnRectangle R U V) ∧
      ¬ InfiniteSimultaneousHalfGraphs (OnRectangle R U V) false true := by
  classical
  by_contra! h
  obtain ⟨n, hn⟩ := hbound
  exact hn (all_inducedMatching_of_opposite_orientations hop huniv hrestrict h n)

end
end NIPOrders
