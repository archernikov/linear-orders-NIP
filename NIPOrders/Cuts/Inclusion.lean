module

public import NIPOrders.Cuts.ColorFormula
public import NIPOrders.Breadth
public import NIPOrders.DefinableTraces

/-!
# Inclusion of column traces as an unstable semi-equation

This chapter proves Theorem 6.2 in the binary reduct. The contradiction
in `reduct_theorem` needed only the matching bound on the two types. Here
we give the stronger factorization on a definable rectangle and deduce
the corresponding breadth bound. No short-order hypothesis is used.
-/

@[expose] public section
namespace NIPOrders.Cuts
open Function Set TraceComparison
universe u
variable {X : Type u} [Graph X] {A : Base X}
  {R : X → X → Prop} {I : Type} {n m : ℕ} {s : Stage I R}
  {c : Fin (n + 1) → X} {z v : X}

namespace Frame
variable (F : Frame s n m) (hc : F.Fixed c)

/-- The alternating section of the definable row set. -/
def W (c : Fin (n + 1) → X) : Set X := {a | F.L.dom a ∧ SectionAt R c a}

theorem section_d (c : Fin (n + 1) → X) : D (s.base.add c) (F.W c) :=
  ((F.L.rows.mono (s.base.le_add c))).and
    (D.atLeft (p := fun c : Fin (n + 1) → X => SectionAt R c) (sectionAt_d s.test n) c)

theorem inclusion_iff : IncludesOn (F.W c) R z v ↔ ¬ F.Edge c z v := by
  constructor
  · rintro h ⟨x, hx, hs, hn, hv⟩
    exact hn (h x ⟨hx, hs⟩ hv)
  · rintro h x ⟨hx, hs⟩ hv
    exact Classical.byContradiction fun hn => h ⟨x, hx, hs, hn, hv⟩

theorem local_at (hz : F.Good z) : (F.comparison hc).NoAlternationAt z := by
  intro a b hne f hf hall
  apply F.no_alt a.property b.property _ hf (fun j => (F.permits hc _ _ _ _).mp (hall j))
  intro h
  exact hne ((F.answer hc _ _ _).mpr
    ((hz (a.val, b.val) h).trans ((F.answer hc b z _).mp rfl)))

/-- Properties needed of a definable rectangle around the endpoint types. -/
structure Neighbourhood (hc : F.Fixed c) (U V : Set X) : Prop where
  left : ∀ z, F.Q (leftPosition n) z → z ∈ U
  right : ∀ v, F.Q (rightPosition n) v → v ∈ V
  insideLeft : ∀ z ∈ U, F.C (leftPosition n) z
  insideRight : ∀ v ∈ V, F.C (rightPosition n) v
  good : ∀ z ∈ U, F.Good z
  colors : ∀ z ∈ U, ∀ v ∈ V, F.Edge c z v → F.Colored hc z v

theorem neighbourhood [Finite I] [Nonempty X] [Saturated X] [Tame X] :
    ∃ U V : Set X, D (s.base.add c) U ∧ D (s.base.add c) V ∧ F.Neighbourhood hc U V := by
  have e := s.base.le_add c
  obtain ⟨P, Q, hp, hq, hP, hQ, he⟩ :=
    TD.rectangle (R := fun z v => F.Edge c z v → F.Colored hc z v)
      ((F.closed (leftPosition n)).mono e) ((F.closed (rightPosition n)).mono e)
      ((F.edge_d c).imp (F.colored_d hc)) (fun _ _ => F.color hc)
  let U := {z | P z ∧ F.C (leftPosition n) z ∧ F.Good z}
  let V := {v | Q v ∧ F.C (rightPosition n) v}
  exact ⟨U, V, hp.and (((F.defined _).mono e).and (F.good_d.mono e)),
    hq.and ((F.defined _).mono e), ⟨
      fun z hz => ⟨hP z hz, F.col _ hz, fun p eq => F.equal eq _ z hz⟩,
      fun v hv => ⟨hQ v hv, F.col _ hv⟩, fun _ h => h.2.1, fun _ h => h.2,
      fun _ h => h.2.2, fun z hz v hv => he z v hz.1 hv.1⟩⟩

variable {U V : Set X}

theorem factors (h : F.Neighbourhood hc U V) :
    ∃ G : Fin (n + 1) → ↥U → ↥V → Prop, (∀ i, NestedFibers (G i)) ∧
      ∀ z v, OnRectangle (IncludesOn (F.W c) R) U V z v ↔ ∀ i, G i z v := by
  let S := F.comparison hc
  let lower (i : Fin (n + 1)) (z : ↥U) (x : F.Row) :=
    ∃ v : ↥V, S.ColoredWitness sectionWord i z.val v.val x
  let upper (i : Fin (n + 1)) (v : ↥V) (x : F.Row) :=
    ∃ z : ↥U, S.ColoredWitness sectionWord i z.val v.val x
  have he (z : ↥U) (v : ↥V) : NIPOrders.Edge lower upper z v ↔ F.Edge c z.val v.val := by
    constructor
    · rintro ⟨i, x, ⟨v', hv'⟩, ⟨z', hz'⟩⟩
      exact (F.edge_iff hc).mpr ⟨x, hv'.1.1, hv'.1.2.1, hz'.1.2.2⟩
    · intro h'
      obtain ⟨i, x, hx⟩ := h.colors z.val z.property v.val v.property h'
      exact ⟨i, x, ⟨v, hx⟩, ⟨z, hx⟩⟩
  have sep {i z v x y} (hne : ¬ NIPOrders.Edge lower upper z v)
      (hl : lower i z x) (hr : upper i v y) : S.StrictTrace (middlePosition n) x y := by
    obtain ⟨v', hv'⟩ := hl
    obtain ⟨z', hz'⟩ := hr
    exact S.separation_of_colored_witnesses_at (F.local_at hc (h.good _ z.property))
      (h.insideLeft _ z.property) (h.insideRight _ v.property) hv' hz'
      (fun hw => hne ((he z v).mpr ((F.edge_iff hc).mpr hw)))
  obtain ⟨G, hn, hg⟩ := nested_factors_of_separated_witnesses sep
  exact ⟨G, hn, fun z v =>
    F.inclusion_iff.trans ((not_congr (he z v)).symm.trans (hg z v))⟩

theorem inclusion_order [Finite I] [Nonempty X] [Saturated X] (h : F.Neighbourhood hc U V) :
    HasOrderProperty (OnRectangle (IncludesOn (F.W c) R) U V) := by
  intro k
  obtain ⟨a, b, he⟩ := (F.edge_order hc).negate k
  exact ⟨fun i => ⟨(a i).val, h.left _ (a i).property⟩,
    fun j => ⟨(b j).val, h.right _ (b j).property⟩, fun i j => F.inclusion_iff.trans (he i j)⟩

end Frame

/-- Theorem 6.2. A positive alternation threshold gives a definable
rectangle on which trace inclusion has the order property and is an
intersection of `d` nested factors. It has breadth at most `d`, and its
negation has no induced matching of size `d + 1`. -/
theorem Threshold.inclusion [Nonempty X] [Saturated X] [Tame X] {d : ℕ}
    (ht : Threshold R d) (hd : 0 < d) :
    ∃ (A : Base X) (W U V : Set X), D A W ∧ D A U ∧ D A V ∧ D₂ A (IncludesOn W R) ∧
      HasOrderProperty (OnRectangle (IncludesOn W R) U V) ∧
      (∃ G : Fin d → ↥U → ↥V → Prop, (∀ i, NestedFibers (G i)) ∧
        ∀ z v, OnRectangle (IncludesOn W R) U V z v ↔ ∀ i, G i z v) ∧
      BreadthAtMost (OnRectangle (IncludesOn W R) U V) d ∧
      ¬ HasInducedMatching (fun z : ↥U => fun v : ↥V => ¬ IncludesOn W R z.val v.val) (d + 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨I, hI, s, m, ⟨F⟩⟩ := ht.frame
  obtain ⟨c, hc⟩ := F.exists_fixed
  obtain ⟨U, V, hu, hv, hh⟩ := F.neighbourhood hc
  obtain ⟨G, hn, hg⟩ := F.factors hc hh
  refine ⟨s.base.add c, F.W c, U, V, F.section_d c, hu, hv,
    (F.edge_d c).not.of_iff (fun _ => F.inclusion_iff.symm),
    F.inclusion_order hc hh, ⟨G, hn, hg⟩, breadth_of_nested_factors hn hg, ?_⟩
  rintro ⟨a, b, h⟩
  exact not_inducedMatching_of_nested_factors hn
    ⟨a, b, fun i j => (not_congr (hg (a i) (b j))).symm.trans (h i j)⟩

end NIPOrders.Cuts
