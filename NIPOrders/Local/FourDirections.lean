module

public import NIPOrders.Local.Traces

/-!
# The four directions hypothesis in the ambient language

The rows and each column domain of a stage are countable intersections
of definable sets. Separation amounts to avoiding a countable family of
definable equivalence relations. We transfer all of these data, including
auxiliary lists, before applying the four directions hypothesis.
-/

@[expose] public section
namespace NIPOrders
open FirstOrder FirstOrder.Language Set Function Cuts
universe u v w
variable {L : Language.{u, v}} {T : L.Theory} {M : Type w} [L.Structure M]
  {A : Set M} {k d : ℕ} {D : Set (Fin k → M)} {I : Type}
  {X : Type w} {R : X → X → Prop}

namespace Cuts.Sys

/-- The equivalences that the separation condition requires rows to avoid. -/
def avoided [Graph X] (S : Sys I X) (C : Base X) : Set (X → X → Prop) :=
  {e | D₂ C e ∧ Equivalence e ∧ ∀ x y, S.sep x y → ¬ e x y}

theorem countable_avoided [Graph X] (S : Sys I X) (C : Base X) :
    (S.avoided C).Countable := by
  apply ((Cuts.D.countable C (X × X)).image
    (fun p : X × X → Prop => fun x y => p (x, y))).mono
  intro e he
  exact ⟨fun t => e t.1 t.2, he.1, rfl⟩

/-- Passing to even positions ensures distinct rows, because an
intermediate column has opposite values at any two of them. -/
theorem joint_iff [Graph X] {S : Sys I X} {C : Base X} (hs : S.Regular C) (i : I)
    (b : I → Bool) :
    JointDirection R S.row S.col (S.avoided C) b ↔ S.Dir R b := by
  constructor
  · intro hj n
    obtain ⟨a, c, _, ha, hc, he, hl, hr⟩ := hj n
    refine ⟨⟨a, c, ha, hc, ?_, hl, hr⟩⟩
    intro j l hne
    by_contra hn
    obtain ⟨e, hd, eq, hsep, hab⟩ := hs.sep _ _ hn
    exact he j l hne e ⟨hd, eq, hsep⟩ hab
  · intro hb n
    obtain ⟨g⟩ := hb (2 * n)
    let f (j : Fin n) : Fin (2 * n) := ⟨2 * j.val, by omega⟩
    have hf : StrictMono f := by intro j l h; simp [f, h]
    let g' := g.reindex f hf
    have diff (j l : Fin n) (hjl : j < l) : g'.row j ≠ g'.row l := by
      let m : Fin (2 * n) := ⟨2 * j.val + 1, by omega⟩
      have h₁ := g.above i (f j) m (by simp [f, m])
      have h₂ := g.below i (f l) m (by simp [m, f]; omega)
      intro h
      change g.row (f j) = g.row (f l) at h
      rw [h] at h₁
      have : b i = true ↔ b i = false := h₁.symm.trans h₂
      cases hbi : b i <;> simp [hbi] at this
    refine ⟨g'.row, g'.col, ?_, g'.mem_rows, g'.mem_cols, ?_, g'.above, g'.below⟩
    · intro j l he
      exact le_antisymm (le_of_not_gt fun h => diff l j h he.symm)
        (le_of_not_gt fun h => diff j l h he)
    · intro j l h e he
      exact he.2.2 _ _ (g'.separated j l h)

end Cuts.Sys

namespace Local.Induced

variable [Graph ↥D]

theorem locus (h : Induced L A (univ : Set (Fin 0 → M)) D id) {C : Base ↥D}
    {P : Set ↥D} (hp : TD C P) : CountableLocus L D P := by
  let F : Set (Set ↥D) := {U | Cuts.D C U ∧ P ⊆ U}
  have hf : F.Countable := (Cuts.D.countable C ↥D).mono (fun _ h => h.1)
  refine ⟨F, hf, ?_, fun x => ⟨fun hx _ hu => hu.2 hx, fun hx =>
    hp x (fun q hq hsub => hx q ⟨hq, hsub⟩)⟩⟩
  intro U hu
  have hd : A.Definable L D := h.dom.empty
  have hd' : DefinedOnQuotient L A (univ : Set (Fin 0 → M)) D id (fun x _ => x ∈ U) :=
    h.family (r := fun x _ => x ∈ U) (hu.1.comp (Sub.fst C))
  obtain ⟨_, he⟩ := hd'.real_set hd
  exact he.mono (subset_univ _)

theorem pairs (h : Induced L A (univ : Set (Fin 0 → M)) D id)
    (hall : AllPairsFull L D edge) {J : Type} [Finite J]
    (s : Stage J (edge : ↥D → ↥D → Prop)) (f : Fin 2 → J) (hf : Injective f)
    (w : Fin 2 → Bool) : s.sys.Proj edge f w := by
  have he (e) (he : e ∈ s.sys.avoided s.base) :
      Equivalence e ∧ ∃ r : (Fin k → M) → (Fin k → M) → Prop,
      (univ : Set M).Definable L (RelationGraph r) ∧ ∀ x y : ↥D, e x y ↔ r x.val y.val := by
    obtain ⟨n, p, G, hG, heq⟩ := h.family (r := e) he.1
    obtain ⟨_, r, hr, eq⟩ := hG.empty.specialize p
    rw [heq] at eq
    exact ⟨he.2.1, r, hr.mono (subset_univ _), eq⟩
  have hj := Sys.joint_iff (R := edge) s.reg (f 0)
  obtain ⟨v, hv⟩ := s.long
  obtain ⟨b, hb, eb⟩ := hall s.sys.row s.sys.col (s.sys.avoided s.base)
    (h.locus s.reg.row) (fun i => h.locus (s.reg.col i)) (s.sys.countable_avoided _)
    he ⟨v, (hj _).mpr hv⟩ f hf w
  exact ⟨b, (hj _).mp hb, eb⟩

end Local.Induced

/-- All auxiliary entries are retained when passing to the binary reduct. -/
theorem AllPairsFull.to_reduct {R : (Fin k → M) → (Fin k → M) → Prop}
    (hall : AllPairsFull L D (fun x y => R x.val y.val))
    (hd : A.Definable L D) (hr : A.Definable L (RelationGraph R)) :
    FourDirections (fun x y : ↥D => R x.val y.val) := by
  let : Graph ↥D := ⟨fun x y => R x.val y.val⟩
  obtain ⟨n, p, G, hG, he⟩ := DefinedOnQuotient.of_real D hr
  have h : Local.Induced L A (univ : Set (Fin 0 → M)) D id :=
    ⟨(DefinablePresentation.identity hd).over_empty, n, p, G, hG, he⟩
  intro J hJ s f hf w
  exact h.pairs hall s f hf w

theorem BinaryDirections.cuts (h : BinaryDirections R d) (hop : HasOrderProperty R) :
    Shatters R (d + 1) ∧ ∃ (c : Fin (d + 1) → ℚ → X) (b : Fin (d + 1) → Bool),
      ∀ U : Fin (d + 1) → Set ℚ, (∀ i, IsLowerSet (U i)) →
        ∃ x : X, ∀ i t, R x (c i t) ↔ (t ∈ U i ↔ b i = false) := by
  let : Graph X := ⟨R⟩
  change DirectionTheorem R d at h
  obtain ⟨q, hq, hd⟩ := h.below_vc
  refine ⟨shatters_shorter hq.1 hd, ?_⟩
  let S := rect (fun _ : X => True) (fun _ : X => True)
  have hl : S.Long R := by
    apply rect.long
    intro n
    obtain ⟨a, b, hab⟩ := hop n
    exact ⟨fun i => ⟨a i, trivial⟩, fun i => ⟨b i, trivial⟩, hab⟩
  let s : Stage Bool R := ⟨⊥, S, Cuts.D.rel (Sub.fst _) (Sub.snd _),
    rect.reg (Cuts.D.truth _).td (Cuts.D.truth _).td, hl⟩
  obtain ⟨c, _, _, b, hb⟩ := h.independent s (fun _ => false)
  refine ⟨c, b, fun U hu => ?_⟩
  obtain ⟨x, _, hx⟩ := hb U hu
  exact ⟨x, hx⟩

/-- If every pair admits all four directions, inclusion of column traces
on a definable rectangle is an unstable semi-equation. There are d + 1
independent cuts, and inclusion has d nested factors and breadth at most d. -/
theorem trace_inclusion_of_full_pairs (T : L.Theory) (hn : NIP.{u,v,w} T)
    (M : T.ModelType.{u,v,w}) (hs : CountablySaturated L M)
    (k : ℕ) (A : Set M) (D : Set (Fin k → M)) (R : (Fin k → M) → (Fin k → M) → Prop)
    (hd : A.Definable L D) (hr : A.Definable L (RelationGraph R))
    (hop : HasOrderProperty (fun x y : ↥D => R x.val y.val))
    (hall : AllPairsFull L D (fun x y => R x.val y.val)) :
    ∃ (d : ℕ) (F : Finset ↥D) (W U V : Set ↥D),
      let P := A ∪ coordinates (F : Set ↥D)
      let H := fun z : ↥U => fun v : ↥V => ∀ x ∈ W, R x.val v.val.val → R x.val z.val.val
      0 < d ∧ Shatters (fun x y : ↥D => R x.val y.val) (d + 1) ∧
      (∃ (c : Fin (d + 1) → ℚ → ↥D) (b : Fin (d + 1) → Bool),
        ∀ S : Fin (d + 1) → Set ℚ, (∀ i, IsLowerSet (S i)) →
          ∃ x : ↥D, ∀ i t, R x.val (c i t).val ↔ (t ∈ S i ↔ b i = false)) ∧
      P.Definable L (Subtype.val '' W) ∧ P.Definable L (Subtype.val '' U) ∧
      P.Definable L (Subtype.val '' V) ∧ HasOrderProperty H ∧
      (∃ G : Fin d → ↥U → ↥V → Prop, (∀ i z z', (∀ v, G i z v → G i z' v) ∨
        (∀ v, G i z' v → G i z v)) ∧ ∀ z v, H z v ↔ ∀ i, G i z v) ∧
      (∀ s : Finset ↥V, ∃ t : Finset ↥V, t ⊆ s ∧ t.card ≤ d ∧
        ∀ z, (∀ v ∈ s, H z v) ↔ ∀ v ∈ t, H z v) ∧
      ¬ ∃ (a : Fin (d + 1) → ↥U) (b : Fin (d + 1) → ↥V), ∀ i j, ¬ H (a i) (b j) ↔ i = j := by
  obtain ⟨d, ht, hi⟩ := directions_on_definable_set M hn hs hd hr hop
  have hpos := ht.positive_iff.mpr (hall.to_reduct hd hr)
  obtain ⟨hsh, hcuts⟩ := ht.cuts hop
  obtain ⟨F, W, U, V, hW, hU, hV, _, _, h⟩ := hi hpos
  exact ⟨d, F, W, U, V, hpos, hsh, hcuts, hW, hU, hV, h.unstable, h.factors,
    h.breadth, h.matching⟩

end NIPOrders
