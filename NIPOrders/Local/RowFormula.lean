module

public import NIPOrders.Local.Presentation

/-! # An infinite half-graph with rows in a specified definable set -/

@[expose] public section
namespace NIPOrders
open FirstOrder FirstOrder.Language Set Function
universe u v w
variable {L : Language.{u, v}} {T : L.Theory} {M : Type w} [L.Structure M]
  {A B : Set M} {k m l n : ℕ} {D : Set (Fin k → M)}

open Local

theorem unstableOn_of_definable {R : (Fin k → M) → (Fin m → M) → Prop}
    (hr : A.Definable L (RelationGraph R))
    (ho : HasOrderProperty (fun a : ↥D => R a.val)) : UnstableOn L D := by
  obtain ⟨_, _, hd⟩ := Set.definable_iff_finitely_definable.mp hr
  obtain ⟨n, φ, f, hf⟩ := exists_parameterFree_formula_of_definable hd
  refine ⟨n, φ, fun l => ?_⟩
  obtain ⟨a, b, h⟩ := ho l
  exact ⟨a, f ∘ b, fun i j => (hf _ _).symm.trans (h i j)⟩

namespace Local

theorem realize_prefix [Nonempty M] (hs : CountablySaturated L M)
    {J : Type*} [Countable J] (p : ℕ → (J → M) → Prop)
    (hd : ∀ n, FormulaSet L univ (p n))
    (h : ∀ N, ∃ a, ∀ n ≤ N, p n a) : ∃ a, ∀ n, p n a := by
  refine hs.realize (fun n => {x | p n x}) hd ?_
  intro s
  obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range s
  obtain ⟨a, ha⟩ := h N
  exact ⟨a, fun n hn => ha n (Finset.mem_range.mp (hN hn)).le⟩

theorem half_graph [Nonempty M] (hs : CountablySaturated L M) (hd : A.Definable L D)
    {R : (Fin k → M) → (Fin m → M) → Prop} (hr : A.Definable L (RelationGraph R))
    (hop : HasOrderProperty (fun a : ↥D => R a.val)) :
    ∃ (a : ℕ → ↥D) (b : ℕ → Fin m → M), ∀ i j, R (a i).val (b j) ↔ i < j := by
  classical
  let J := ℕ × (Fin k ⊕ Fin m)
  let left (i : ℕ) (t : Fin k) : J := (i, .inl t)
  let right (i : ℕ) (t : Fin m) : J := (i, .inr t)
  let p (n : ℕ) (x : J → M) := ∀ i j : Fin n, x ∘ left i.val ∈ D ∧
    (R (x ∘ left i.val) (x ∘ right j.val) ↔ i < j)
  have ht (n) : FormulaSet L univ (p n) := by
    refine FormulaSet.all fun i => FormulaSet.all fun j =>
      (FormulaSet.membership (hd.mono (subset_univ _))).and ?_
    exact (FormulaSet.relation (hr.mono (subset_univ _)) (left i.val) (right j.val)).iff_const _
  obtain ⟨x, hx⟩ := realize_prefix hs p ht (by
    intro N
    obtain ⟨a, b, h⟩ := hop N
    let y (p : J) := if he : p.1 < N then Sum.elim (a ⟨p.1, he⟩).val (b ⟨p.1, he⟩) p.2
      else Classical.arbitrary M
    refine ⟨y, fun n hn i j => ?_⟩
    have h₁ : y ∘ left i.val = (a (Fin.castLE hn i)).val := by
      funext t; simp [y, left, i.isLt.trans_le hn]; rfl
    have h₂ : y ∘ right j.val = b (Fin.castLE hn j) := by
      funext t; simp [y, right, j.isLt.trans_le hn]; rfl
    rw [h₁, h₂]
    exact ⟨(a _).property, h _ _⟩)
  refine ⟨fun i => ⟨x ∘ left i, (hx (i + 1) (Fin.last i) (Fin.last i)).1⟩,
    fun j => x ∘ right j, fun i j => ?_⟩
  exact (hx (i + j + 1) ⟨i, by omega⟩ ⟨j, by omega⟩).2

end Local
end NIPOrders
