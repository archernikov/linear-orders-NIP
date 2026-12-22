module

public import NIPOrders.Local.Orders
public import NIPOrders.Cuts.DirectionTheorem
public import NIPOrders.Cuts.Inclusion

/-!
# Directions and trace inclusion on an ambient definable set

Apply the binary theory to a specified relation on a set or quotient.
The threshold is computed in the language of that relation. Definability
of the three sets in the inclusion theorem is then transferred back to
the original language, keeping track of the extra parameters.
-/

@[expose] public section
namespace NIPOrders
open FirstOrder FirstOrder.Language Set Function Cuts
universe u v w
variable {L : Language.{u, v}} {T : L.Theory} {M : Type w} [L.Structure M]
  {A : Set M} {l k d : ℕ} {B : Set (Fin l → M)} {D : Set (Fin k → M)}
  {X : Type w} {q : ↥D → X} {R : X → X → Prop}

/-- The direction theorem in the language with one predicate for `R`. -/
def BinaryDirections (R : X → X → Prop) (d : ℕ) : Prop :=
  let _ : Graph X := ⟨R⟩
  DirectionTheorem R d

/-- In every regular finite system of infinite length, the projection
onto two distinct entries has all four directions. -/
def FourDirections (R : X → X → Prop) : Prop :=
  let _ : Graph X := ⟨R⟩
  ∀ {I : Type} [Finite I] (s : Stage I R) (a : Fin 2 → I), Injective a →
    ∀ w, s.sys.Proj R a w

theorem BinaryDirections.positive_iff (h : BinaryDirections R d) :
    0 < d ↔ FourDirections R := by
  let : Graph X := ⟨R⟩
  change DirectionTheorem R d at h
  constructor
  · intro hd I hI s a ha
    exact h.short s ha (by omega)
  · intro hall
    by_contra! hd
    obtain rfl := Nat.eq_zero_of_le_zero hd
    obtain ⟨I, hI, s, a, _, ha, ⟨w, hw⟩, _⟩ := h.first_failure
    exact hw (hall s a ha w)

/-- The incidence conclusion of Theorem 6.2, including the bound on
induced matchings for non-inclusion. -/
structure TraceInclusion (R : X → X → Prop) (d : ℕ) (W U V : Set X) : Prop where
  unstable : HasOrderProperty (OnRectangle (IncludesOn W R) U V)
  factors : ∃ G : Fin d → ↥U → ↥V → Prop, (∀ i, NestedFibers (G i)) ∧
    ∀ z v, OnRectangle (IncludesOn W R) U V z v ↔ ∀ i, G i z v
  breadth : BreadthAtMost (OnRectangle (IncludesOn W R) U V) d
  matching : ¬ HasInducedMatching
    (fun z : ↥U => fun v : ↥V => ¬ IncludesOn W R z.val v.val) (d + 1)

/-- Definability on the quotient with finitely many extra points of it. -/
def DefinedOnQuotient (L : Language.{u, v}) [L.Structure M] (A : Set M)
    (B : Set (Fin l → M)) (D : Set (Fin k → M)) {X : Type w} (q : ↥D → X)
    (R : X → X → Prop) : Prop :=
  ∃ (n : ℕ) (p : Fin n → X) (G : (Fin n → X) → X → X → Prop),
    FamilyOver L A B D q G ∧ G p = R

/-- Transfer the threshold and inclusion results to a specified
definable quotient. A set is viewed as a predicate ignoring its second
argument so that the same uniform translation covers all four formulas. -/
theorem directions_on_quotient (M : T.ModelType.{u, v, w}) (hn : NIP.{u, v, w} T)
    (hs : CountablySaturated L M) {A : Set M} {B : Set (Fin l → M)} {D : Set (Fin k → M)}
    {X : Type w} {q : ↥D → X} (h : PresentationOver L A B D q)
    {R : X → X → Prop} (hr : DefinedOnQuotient L A B D q R) (hop : HasOrderProperty R) :
    ∃ d, BinaryDirections R d ∧ (0 < d → ∃ W U V : Set X,
      DefinedOnQuotient L A B D q (fun x _ => x ∈ W) ∧
      DefinedOnQuotient L A B D q (fun x _ => x ∈ U) ∧
      DefinedOnQuotient L A B D q (fun x _ => x ∈ V) ∧
      DefinedOnQuotient L A B D q (IncludesOn W R) ∧ TraceInclusion R d W U V) := by
  let : Nonempty X := ⟨(hop 1).choose 0⟩
  let : Graph X := ⟨R⟩
  obtain ⟨n, p, G, hG, he⟩ := hr
  choose c hc using fun i => h.onto (p i)
  have hp : q ∘ c = p := funext hc
  have hi : Local.Induced L A B D q := ⟨h, n, c, G, hG, hp.symm ▸ he⟩
  let : Saturated X := hi.saturated hs
  let : Tame X := hi.tame M hn
  have hR : D₂ ⊥ R := Cuts.D.rel (Sub.fst _) (Sub.snd _)
  obtain ⟨d, ht⟩ := direction_theorem hR hop
  refine ⟨d, ht, fun hd => ?_⟩
  obtain ⟨C, W, U, V, hW, hU, hV, hi', ho, hf, hb, hm⟩ := ht.threshold.inclusion hd
  have setdef (S : Set X) (hS : Cuts.D C S) :
      DefinedOnQuotient L A B D q (fun x _ => x ∈ S) :=
    hi.family (r := fun x _ => x ∈ S) (hS.comp (Sub.fst C))
  exact ⟨W, U, V, setdef W hW, setdef U hU, setdef V hV, hi.family hi', ho, hf, hb, hm⟩

theorem DefinedOnQuotient.of_real {R : (Fin k → M) → (Fin k → M) → Prop}
    (D : Set (Fin k → M)) (hr : A.Definable L (RelationGraph R)) :
    DefinedOnQuotient L A (univ : Set (Fin 0 → M)) D id (fun x y => R x.val y.val) :=
  ⟨0, Fin.elim0, fun _ x y => R x.val y.val, ⟨_, DefinableOver.of_definable
    (hr.preimage_comp (Sum.inr : Fin k ⊕ Fin k → (Fin 0 × Fin k) ⊕ Fin k ⊕ Fin k)),
    fun _ _ _ => Iff.rfl⟩, rfl⟩

theorem DefinedOnQuotient.real_set (hd : A.Definable L D) {S : Set ↥D}
    (h : DefinedOnQuotient L A (univ : Set (Fin 0 → M)) D id (fun x _ => x ∈ S)) :
    ∃ F : Finset ↥D, (A ∪ coordinates (F : Set ↥D)).Definable L (Subtype.val '' S) := by
  obtain ⟨n, p, G, hG, he⟩ := h
  obtain ⟨F, r, hr, eq⟩ := hG.empty.specialize p
  have heq (x : ↥D) : x ∈ S ↔ r x.val x.val := by
    have e := eq x x
    rw [he] at e
    exact e
  have hx : Subtype.val '' S = D ∩ {x | r x x} := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a.property, (heq a).mp ha⟩
    · rintro ⟨ha, hr'⟩
      exact ⟨⟨x, ha⟩, (heq _).mpr hr', rfl⟩
  refine ⟨F, hx.symm ▸ ?_⟩
  exact (hd.mono subset_union_left).inter (Local.FormulaSet.relation hr id id)

private theorem extend_real_set {F G : Finset ↥D} {S : Set ↥D} (hfg : F ⊆ G)
    (h : (A ∪ coordinates (F : Set ↥D)).Definable L (Subtype.val '' S)) :
    (A ∪ coordinates (G : Set ↥D)).Definable L (Subtype.val '' S) := by
  apply h.mono
  apply union_subset_union (Subset.refl A)
  rintro a ⟨x, hx, i, rfl⟩
  exact ⟨x, hfg hx, i, rfl⟩

/-- Theorems 4.1 and 6.2 for a relation on a specified definable set.
The direction statement concerns the reduct generated by the relation.
The sets and the formula for inclusion are definable in the ambient
language over the original base and a common finite set of points. -/
theorem directions_on_definable_set (M : T.ModelType.{u, v, w}) (hn : NIP.{u, v, w} T)
    (hs : CountablySaturated L M) {A : Set M} {D : Set (Fin k → M)}
    {R : (Fin k → M) → (Fin k → M) → Prop}
    (hd : A.Definable L D) (hr : A.Definable L (RelationGraph R))
    (hop : HasOrderProperty (fun x y : ↥D => R x.val y.val)) :
    ∃ d, BinaryDirections (fun x y : ↥D => R x.val y.val) d ∧
      (0 < d → ∃ (F : Finset ↥D) (W U V : Set ↥D),
        let P := A ∪ coordinates (F : Set ↥D)
        P.Definable L (Subtype.val '' W) ∧ P.Definable L (Subtype.val '' U) ∧
        P.Definable L (Subtype.val '' V) ∧
        P.Definable L (RelationGraph (IncludesOn (Subtype.val '' W) R)) ∧
        (∀ z v : ↥D, IncludesOn (Subtype.val '' W) R z.val v.val ↔
          IncludesOn W (fun x y : ↥D => R x.val y.val) z v) ∧
        TraceInclusion (fun x y : ↥D => R x.val y.val) d W U V) := by
  classical
  have hG := DefinedOnQuotient.of_real D hr
  obtain ⟨d, ht, hi⟩ := directions_on_quotient M hn hs
    (DefinablePresentation.identity hd).over_empty hG hop
  refine ⟨d, ht, fun hpos => ?_⟩
  obtain ⟨W, U, V, hw, hu, hv, _, hinc⟩ := hi hpos
  obtain ⟨F, hF⟩ := DefinedOnQuotient.real_set hd hw
  obtain ⟨J, hJ⟩ := DefinedOnQuotient.real_set hd hu
  obtain ⟨K, hK⟩ := DefinedOnQuotient.real_set hd hv
  let P := F ∪ J ∪ K
  have hw' := extend_real_set (G := P) (Finset.Subset.trans Finset.subset_union_left
    Finset.subset_union_left) hF
  have hu' := extend_real_set (G := P) (Finset.Subset.trans Finset.subset_union_right
    Finset.subset_union_left) hJ
  have hv' := extend_real_set (G := P) Finset.subset_union_right hK
  refine ⟨P, W, U, V, hw', hu', hv', definable_includesOn hw' (hr.mono subset_union_left),
    ?_, hinc⟩
  intro z v
  constructor
  · intro h x hx
    exact h x.val (mem_image_of_mem _ hx)
  · rintro h _ ⟨x, hx, rfl⟩
    exact h x hx

end NIPOrders
