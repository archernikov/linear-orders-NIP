module

public import NIPOrders.Cuts.CutArrays

/-!
# The direction theorem

The conclusions of Theorem 4.1 are gathered here for any unstable
definable binary relation in the saturated NIP reduct. A nonempty list
of length `n + 1` has `n` possible places for a change of sign.
-/

@[expose] public section
namespace NIPOrders.Cuts
open BinaryWord Function Set
universe u
variable {X : Type u} [Graph X] {I J : Type} {R : X → X → Prop}
  {s : Stage I R} {t : Stage J R} {d n k : ℕ}

omit [Graph X] in
theorem shatters_shorter (h : Shatters R n) (hle : k ≤ n) : Shatters R k := by
  obtain ⟨a, ha⟩ := h
  let f := Fin.castLE hle
  refine ⟨a ∘ f, fun S => ?_⟩
  obtain ⟨x, hx⟩ := ha (f '' S)
  refine ⟨x, fun i => (hx (f i)).trans ⟨?_, fun hi => mem_image_of_mem f hi⟩⟩
  rintro ⟨j, hj, he⟩
  exact (Fin.strictMono_castLE hle).injective he ▸ hj

/-- The choice of threshold, including its relation to the VC dimension. -/
theorem Threshold.below_vc [Saturated X] [Nonempty X] [Tame X] (ht : Threshold R d)
    {A : Base X} (hr : D₂ A R) : ∃ q : ℕ, IsGreatest {n | Shatters R n} q ∧ d < q := by
  classical
  obtain ⟨N, hn⟩ := Tame.bound (r := R) hr
  have hbound {k} (h : Shatters R k) : k ≤ N :=
    le_of_not_gt fun hk => hn (shatters_shorter h hk.le)
  let q := Nat.findGreatest (fun i => Shatters R i) N
  have hq : Shatters R q := Nat.findGreatest_spec (hbound ht.shatters) ht.shatters
  have hm {k} (h : Shatters R k) : k ≤ q :=
    Nat.le_findGreatest (P := fun i => Shatters R i) (hbound h) h
  exact ⟨q, ⟨hq, fun _ h => hm h⟩, hm ht.shatters⟩

/-- The assertions about lists in Theorem 4.1, stated with the directions
of a regular long system at a stage of the refinement. -/
structure DirectionTheorem (R : X → X → Prop) (d : ℕ) : Prop where
  threshold : Threshold R d
  below_vc : ∃ q : ℕ, IsGreatest {n | Shatters R n} q ∧ d < q
  persistent : ∀ n, Robust R (smallWords d n)
  lower : ∀ {I : Type} [Finite I] (s : Stage I R) {n : ℕ} {a : Fin (n + 1) → I},
    Injective a → 2 * (∑ j ∈ Finset.range (d + 1), n.choose j) ≤ {w | s.sys.Proj R a w}.ncard
  sharp : ∀ {I : Type} [Finite I] (s : Stage I R) {n : ℕ} {a : Fin (n + 1) → I},
    Injective a → (∀ w, s.sys.Proj R a w → changes w ≤ d) →
      ∀ w, s.sys.Proj R a w ↔ changes w ≤ d
  short : ∀ {I : Type} [Finite I] (s : Stage I R) {k : ℕ} {a : Fin k → I},
    Injective a → k ≤ d + 1 → ∀ w, s.sys.Proj R a w
  orthogonal : ∀ {I : Type} [Finite I] (s : Stage I R) {k : ℕ} {a : Fin k → I},
    s.Reflecting → Injective a → k ≤ d + 1 → s.Orthogonal a
  independent : ∀ {I : Type} [Finite I] (s : Stage I R) (a : Fin (d + 1) → I),
    ∃ C : Fin (d + 1) → ℚ → X, Mutual s.base univ C ∧
      (∀ i z, s.sys.col (a i) (C i z)) ∧ IndependentCuts s.sys.row R C
  first_failure : ∃ (I : Type) (_ : Finite I) (s : Stage I R) (a : Fin (d + 2) → I),
    s.Reflecting ∧ Injective a ∧ (∃ w, ¬ s.sys.Proj R a w) ∧ ¬ s.Orthogonal a

/-- Theorem 4.1 for an arbitrary unstable definable binary relation. -/
theorem direction_theorem [Saturated X] [Nonempty X] [Tame X] {A : Base X}
    (hr : D₂ A R) (hop : HasOrderProperty R) : ∃ d, DirectionTheorem R d := by
  let S := rect (fun _ : X => True) (fun _ : X => True)
  have hl : S.Long R := by
    apply rect.long
    intro k
    obtain ⟨a, b, h⟩ := hop k
    exact ⟨fun i => ⟨a i, trivial⟩, fun i => ⟨b i, trivial⟩, h⟩
  let s : Stage Bool R := ⟨A, S, hr, rect.reg (D.truth _).td (D.truth _).td, hl⟩
  obtain ⟨d, ht⟩ := threshold_exists s true
  refine ⟨d, ⟨ht, ht.below_vc hr, ht.lists, ?_, ?_, ?_, ?_, ?_, ht.first_failure⟩⟩
  · intro I hI t k a ha
    exact ht.lower_bound t ha
  · intro I hI t k a ha
    exact ht.exact_if t ha
  · intro I hI t k a ha
    exact ht.all_short t ha
  · intro I hI t k a hs ha hk
    exact hs.orthogonal ht ha hk
  · intro I hI t a
    exact ht.independent t a

end NIPOrders.Cuts
