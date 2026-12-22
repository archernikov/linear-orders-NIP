module

public import NIPOrders.Statement
public import Mathlib.Data.Set.Card

/-! Comparing images of intervals in a partial order. -/

namespace NIPOrders
@[expose] public section

open Set

universe u v
variable {X : Type u} {Y : Type v}

/-- Compare two sets by the cardinalities of their two differences. -/
def CompareDifferences (A B : Set Y) : Prop :=
  (A \ B).encard ≤ (B \ A).encard

private theorem finite_sdiff_of_compare {A B : Set Y} (h : CompareDifferences A B)
    (hf : (A \ B).Finite ∨ (B \ A).Finite) : (A \ B).Finite :=
  hf.elim id (fun hB => hB.finite_of_encard_le h)

/-- The difference comparison is transitive if at least one of the two
differences of any pair is finite. -/
theorem compareDifferences_trans {A B C : Set Y}
    (hab : CompareDifferences A B) (hbc : CompareDifferences B C)
    (habf : (A \ B).Finite ∨ (B \ A).Finite)
    (hbcf : (B \ C).Finite ∨ (C \ B).Finite) :
    CompareDifferences A C := by
  classical
  have fAB := finite_sdiff_of_compare hab habf
  have fBC := finite_sdiff_of_compare hbc hbcf
  have fAC : (A \ C).Finite := (fAB.union fBC).subset (by
    intro x hx
    by_cases hB : x ∈ B
    · exact Or.inr ⟨hB, hx.2⟩
    · exact Or.inl ⟨hx.1, hB⟩)
  by_cases fCA : (C \ A).Finite
  · have fBA : (B \ A).Finite := (fBC.union fCA).subset (by
      intro x hx
      by_cases hC : x ∈ C
      · exact Or.inr ⟨hC, hx.2⟩
      · exact Or.inl ⟨hx.1, hC⟩)
    have fCB : (C \ B).Finite := (fCA.union fAB).subset (by
      intro x hx
      by_cases hA : x ∈ A
      · exact Or.inr ⟨hA, hx.2⟩
      · exact Or.inl ⟨hx.1, hA⟩)
    let s := (A \ B) ∪ (B \ A) ∪ (B \ C) ∪ (C \ B) ∪ (A \ C) ∪ (C \ A)
    have fs : s.Finite := ((((fAB.union fBA).union fBC).union fCB).union fAC).union fCA
    have hdiff {P Q : Set Y} (hsub : P \ Q ⊆ s) :
        (P ∩ s) \ (Q ∩ s) = P \ Q := by
      ext x
      constructor
      · intro hx
        exact ⟨hx.1.1, fun hxQ => hx.2 ⟨hxQ, hx.1.2⟩⟩
      · intro hx
        exact ⟨⟨hx.1, hsub hx⟩, fun hq => hx.2 hq.1⟩
    have heq {P Q : Set Y} (hp : P \ Q ⊆ s) (hq : Q \ P ⊆ s) :
        CompareDifferences P Q ↔ (P ∩ s).encard ≤ (Q ∩ s).encard := by
      unfold CompareDifferences
      have hc := encard_le_encard_iff_encard_sdiff_le_encard_sdiff
        (s := P ∩ s) (t := Q ∩ s) (fs.subset (fun _ hx => hx.1.2))
      rw [hdiff hp, hdiff hq] at hc
      exact hc.symm
    have h₁ : A \ B ⊆ s :=
      subset_union_left.trans (subset_union_left.trans (subset_union_left.trans
        (subset_union_left.trans subset_union_left)))
    have h₂ : B \ A ⊆ s :=
      subset_union_right.trans (subset_union_left.trans (subset_union_left.trans
        (subset_union_left.trans subset_union_left)))
    have h₃ : B \ C ⊆ s :=
      subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))
    have h₄ : C \ B ⊆ s :=
      subset_union_right.trans (subset_union_left.trans subset_union_left)
    have h₅ : A \ C ⊆ s := subset_union_right.trans subset_union_left
    have h₆ : C \ A ⊆ s := subset_union_right
    exact (heq h₅ h₆).mpr (((heq h₁ h₂).mp hab).trans ((heq h₃ h₄).mp hbc))
  · change (A \ C).encard ≤ (C \ A).encard
    rw [Set.Infinite.encard_eq fCA]
    exact le_top

/-- On families with a uniform bound on the smaller difference, truncation
does not change the result. This is the finite test used in the manuscript. -/
theorem compareDifferences_iff_truncated (A B : Set Y) (k : ℕ)
    (h : (A \ B).encard ≤ k ∨ (B \ A).encard ≤ k) :
    CompareDifferences A B ↔
      min (A \ B).encard (↑(k + 1) : ℕ∞) ≤ min (B \ A).encard (↑(k + 1) : ℕ∞) := by
  unfold CompareDifferences
  refine ⟨fun hle => min_le_min_right _ hle, ?_⟩
  intro htest
  have hlt : (k : ℕ∞) < (↑(k + 1) : ℕ∞) := by norm_cast; omega
  refine le_of_not_gt (fun hgt => ?_)
  have hsmall : (B \ A).encard ≤ k := h.elim (fun hk => hgt.le.trans hk) id
  have hsmall' := hsmall.trans_lt hlt
  rw [min_eq_left hsmall'.le] at htest
  exact (not_le_of_gt (lt_min hgt hsmall')) htest

/-- Bounded smaller differences therefore give a linear quasi-order on any
indexed family of sets. -/
theorem linearQuasiOrderOn_compareDifferences {S : X → Set Y} (k : ℕ)
    (h : ∀ a b, (S a \ S b).encard ≤ k ∨ (S b \ S a).encard ≤ k) :
    LinearQuasiOrderOn Set.univ (fun a b => CompareDifferences (S a) (S b)) := by
  have hfin (a b : X) : (S a \ S b).Finite ∨ (S b \ S a).Finite :=
    (h a b).imp Set.finite_of_encard_le_coe Set.finite_of_encard_le_coe
  constructor
  · intro a _
    exact le_rfl
  · intro a b c _ _ _ hab hbc
    exact compareDifferences_trans hab hbc (hfin a b) (hfin b c)
  · intro a b _ _
    exact le_total _ _

/-- The comparison is strict on proper inclusions. -/
theorem strictPart_compareDifferences_of_ssubset {A B : Set Y} (h : A ⊂ B) :
    StrictPart CompareDifferences A B := by
  have hAB : A \ B = ∅ := sdiff_eq_empty.mpr h.subset
  have hBA : (B \ A).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr (fun he => h.not_subset (sdiff_eq_empty.mp he))
  unfold StrictPart CompareDifferences
  rw [hAB, encard_empty]
  exact ⟨zero_le, not_le_of_gt (encard_pos.mpr hBA)⟩


section Incomparable

variable {r : X → X → Prop} [IsStrictOrder X r]

/-- Incomparability includes equality. -/
def Inc (r : X → X → Prop) (a b : X) : Prop :=
  ¬ r a b ∧ ¬ r b a

/-- When every pair from the two sets is comparable, the lower traces on the
first set, for parameters in the second, are nested. -/
theorem lowerTraces_nested_of_crossComparable {A B : Set X}
    (h : ∀ x ∈ A, ∀ y ∈ B, r x y ∨ r y x) :
    ∀ y ∈ B, ∀ z ∈ B, {x ∈ A | r x y} ⊆ {x ∈ A | r x z} ∨
      {x ∈ A | r x z} ⊆ {x ∈ A | r x y} := by
  classical
  intro y hy z hz
  by_contra! hn
  obtain ⟨x, hx, hxn⟩ := Set.not_subset.mp hn.1
  obtain ⟨t, ht, htn⟩ := Set.not_subset.mp hn.2
  have hzx := (h x hx.1 z hz).resolve_left fun hₓz => hxn ⟨hx.1, hₓz⟩
  have hyt := (h t ht.1 y hy).resolve_left fun hty => htn ⟨ht.1, hty⟩
  exact irrefl x (_root_.trans hx.2 (_root_.trans hyt (_root_.trans ht.2 hzx)))

private theorem inc_indices_antitone {a x y : X} {t : Fin n → X}
    (ht : ∀ i, Inc r a (t i)) (hax : r a x) (hxy : r x y) :
    ∀ i, Inc r y (t i) → Inc r x (t i) := by
  intro i hy
  exact ⟨fun hx => (ht i).1 (_root_.trans hax hx), fun hx => hy.2 (_root_.trans hx hxy)⟩

/-- The part above a point of the union of a finite family of incomparability
sets with centers incomparable with that point is covered by two such sets. -/
theorem upper_inc_union_two {a : X} {t : Fin n → X}
    (ht : ∀ i, Inc r a (t i))
    (h : ∃ x, r a x ∧ ∃ i, Inc r x (t i)) :
    ∃ u i, r a u ∧ Inc r u (t i) ∧
      ∀ x, r a x → (∃ j, Inc r x (t j)) → Inc r x u ∨ Inc r x (t i) := by
  classical
  let indices (x : X) : Finset (Fin n) := Finset.univ.filter (fun i => Inc r x (t i))
  have him (x : X) (i : Fin n) : i ∈ indices x ↔ Inc r x (t i) := by simp [indices]
  let good (m : ℕ) := ∃ x, r a x ∧ (indices x).Nonempty ∧ (indices x).card = m
  obtain ⟨v, hv, j, hj⟩ := h
  have hex : ∃ m, good m := ⟨(indices v).card, v, hv, ⟨j, (him _ _).mpr hj⟩, rfl⟩
  obtain ⟨u, hau, hu, hucard⟩ := Nat.find_spec hex
  obtain ⟨i, hi⟩ := hu
  refine ⟨u, i, hau, (him _ _).mp hi, ?_⟩
  intro x hax hx
  by_cases hxu : r x u
  · exact Or.inr (inc_indices_antitone ht hax hxu _ ((him _ _).mp hi))
  by_cases hux : r u x
  · obtain ⟨j, hj⟩ := hx
    have lower : (indices u).card ≤ (indices x).card := by
      rw [hucard]
      exact Nat.find_min' hex ⟨x, hax, ⟨j, (him _ _).mpr hj⟩, rfl⟩
    have hs : indices x ⊆ indices u := fun k hk =>
      (him _ _).mpr (inc_indices_antitone ht hau hux _ ((him _ _).mp hk))
    have heq := Finset.eq_of_subset_of_card_le hs lower
    exact Or.inr ((him _ _).mp (heq.symm ▸ hi))
  exact Or.inl ⟨hxu, hux⟩

/-- The union of any finite family of incomparability sets whose centers are
incomparable to a is covered by five incomparability sets. -/
theorem inc_union_covered_by_five (a : X) (t : Fin n → X)
    (ht : ∀ i, Inc r a (t i)) :
    ∃ cover : Fin 5 → X, ∀ x, (∃ i, Inc r x (t i)) → ∃ j, Inc r x (cover j) := by
  classical
  have upper : ∃ u v, ∀ x, r a x → (∃ j, Inc r x (t j)) → Inc r x u ∨ Inc r x v := by
    by_cases h : ∃ x, r a x ∧ ∃ i, Inc r x (t i)
    · obtain ⟨u, i, _, _, hu⟩ := upper_inc_union_two ht h
      exact ⟨u, t i, hu⟩
    · exact ⟨a, a, fun x hx hi => (h ⟨x, hx, hi⟩).elim⟩
  have lower : ∃ u v, ∀ x, r x a → (∃ j, Inc r x (t j)) → Inc r x u ∨ Inc r x v := by
    let s (x y : X) := r y x
    let : IsStrictOrder X s :=
      { irrefl := fun x => irrefl (r := r) x
        trans := fun _ _ _ hxy hyz => _root_.trans (r := r) hyz hxy }
    have hinc (x y : X) : Inc s x y ↔ Inc r x y := and_comm
    by_cases h : ∃ x, r x a ∧ ∃ i, Inc r x (t i)
    · have hs : ∃ x, s a x ∧ ∃ i, Inc s x (t i) := by simpa only [s, hinc] using h
      obtain ⟨u, i, _, _, hu⟩ := upper_inc_union_two (r := s)
        (fun i => (hinc _ _).mpr (ht i)) hs
      refine ⟨u, t i, ?_⟩
      simpa only [s, hinc] using hu
    · exact ⟨a, a, fun x hx hi => (h ⟨x, hx, hi⟩).elim⟩
  obtain ⟨u, v, huv⟩ := upper
  obtain ⟨w, z, hwz⟩ := lower
  let cover : Fin 5 → X := Fin.cons a (Fin.cons u (Fin.cons v (Fin.cons w (Fin.cons z Fin.elim0))))
  refine ⟨cover, fun x hx => ?_⟩
  by_cases hax : r a x
  · exact (huv x hax hx).elim (fun h => ⟨1, h⟩) (fun h => ⟨2, h⟩)
  by_cases hxa : r x a
  · exact (hwz x hxa hx).elim (fun h => ⟨3, h⟩) (fun h => ⟨4, h⟩)
  exact ⟨0, hxa, hax⟩

end Incomparable

end
end NIPOrders
