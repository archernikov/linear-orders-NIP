module

public import NIPOrders.Local.Reduction
public import NIPOrders.Local.Transfer

/-!
# Linear quasi-orders on unstable definable sets and quotients

We first work over a definable presentation of a quotient. The identity
presentation gives the result for real tuples. An ultrapower then gives
the theory-level assertion without any hypothesis of saturation.
-/

@[expose] public section
namespace NIPOrders
open FirstOrder FirstOrder.Language Set Function
universe u v w
variable {L : Language.{u, v}} {T : L.Theory} {M : Type w} [L.Structure M]
  {A B : Set M} {k m l n : ℕ} {D : Set (Fin k → M)}

/-- The original parameters may also be imaginary. -/
theorem Local.order_on_quotient_over (T : L.Theory) (hn : NIP.{u, v, w} T)
    (M : T.ModelType.{u, v, w}) (hs : CountablySaturated L M)
    (k l : ℕ) (A : Set M) (B : Set (Fin l → M)) (D : Set (Fin k → M))
    (X : Type w) (q : ↥D → X)
    (h : PresentationOver L A B D q) (hu : UnstableQuotient L D q) :
    ∃ (n : ℕ) (p : Fin n → X) (R : (Fin n → X) → X → X → Prop),
      FamilyOver L A B D q R ∧ LinearQuasiOrderOn univ (R p) ∧
      ∃ a : ℕ → X, ∀ i j, i < j → StrictPart (R p) (a i) (a j) := by
  obtain ⟨d, c, G, hG, hop⟩ := Local.binary M hn hs h hu
  let : Nonempty X := ⟨(hop 1).choose 0⟩
  let : Cuts.Graph X := ⟨G (q ∘ c)⟩
  have induced : Local.Induced L A B D q := ⟨h, d, c, G, hG, rfl⟩
  exact induced.order M hn hs hop

/-- The quotient version of the local assertion. -/
theorem Local.order_on_quotient (T : L.Theory) (hn : NIP.{u, v, w} T)
    (M : T.ModelType.{u, v, w}) (hs : CountablySaturated L M)
    (k : ℕ) (A : Set M) (D : Set (Fin k → M)) (X : Type w) (q : ↥D → X)
    (h : DefinablePresentation L A D q) (hu : UnstableQuotient L D q) :
    ∃ (n : ℕ) (p : Fin n → X) (R : (Fin n → X) → X → X → Prop),
      DefinableFamily L A D q R ∧ LinearQuasiOrderOn univ (R p) ∧
      ∃ a : ℕ → X, ∀ i j, i < j → StrictPart (R p) (a i) (a j) := by
  obtain ⟨n, p, R, hR, ho, hc⟩ :=
    Local.order_on_quotient_over T hn M hs k 0 A univ D X q h.over_empty hu
  exact ⟨n, p, R, hR.empty, ho, hc⟩

theorem DefinablePresentation.identity (hd : A.Definable L D) :
    DefinablePresentation L A D id := by
  refine ⟨surjective_id, hd, Eq, ?_, fun x y => Subtype.ext_iff⟩
  have h : Local.FormulaSet L A (fun x : Fin k ⊕ Fin k → M =>
      ∀ i, x (.inl i) = x (.inr i)) :=
    Local.FormulaSet.all fun i => Local.FormulaSet.eq_coord _ _
  exact h.of_iff (Q := fun x => x ∘ Sum.inl = x ∘ Sum.inr) (fun _ => funext_iff.symm)

theorem UnstableOn.identity (hu : UnstableOn L D) : UnstableQuotient L D id := by
  obtain ⟨m, φ, hop⟩ := hu
  refine ⟨m, φ, fun n => ?_⟩
  obtain ⟨a, b, hab⟩ := hop n
  refine ⟨a, b, fun i j => ?_⟩
  simpa using hab i j

/-- Specializing a family at a tuple adds just the coordinates of its range. -/
theorem DefinableFamily.specialize {R : (Fin n → ↥D) → ↥D → ↥D → Prop}
    (h : DefinableFamily L A D id R) (p : Fin n → ↥D) :
    ∃ (F : Finset ↥D) (r : (Fin k → M) → (Fin k → M) → Prop),
      (A ∪ coordinates (F : Set ↥D)).Definable L (RelationGraph r) ∧
      ∀ x y : ↥D, R p x y ↔ r x.val y.val := by
  classical
  obtain ⟨U, hU, he⟩ := h
  let F := Finset.univ.image p
  let B := A ∪ coordinates (F : Set ↥D)
  let par (t : Fin n × Fin k) := (p t.1).val t.2
  let r (x y : Fin k → M) := Sum.elim par (Sum.elim x y) ∈ U
  refine ⟨F, r, ?_, fun x y => he p x y⟩
  have hp : Local.FormulaSet L B (fun x : Fin k ⊕ Fin k → M => Sum.elim par x ∈ U) := by
    apply Local.FormulaSet.subst (P := fun x => x ∈ U) (hU.mono subset_union_left)
      (f := fun x => Sum.elim par x)
    rintro (⟨i, j⟩|i)
    · have hi : p i ∈ F := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      exact ⟨.inl ⟨_, .inr ⟨p i, hi, j, rfl⟩⟩, fun _ => rfl⟩
    · exact ⟨.inr i, fun _ => rfl⟩
  exact hp.of_iff (Q := fun x => r (x ∘ Sum.inl) (x ∘ Sum.inr))
    (fun x => by simp [r, Sum.elim_comp_inl_inr])

/-- The local assertion of Theorem 1.1. -/
theorem Local.order_on_definable_set (T : L.Theory) (hn : NIP.{u, v, w} T)
    (M : T.ModelType.{u, v, w}) (hs : CountablySaturated L M)
    (k : ℕ) (A : Set M) (D : Set (Fin k → M))
    (hd : A.Definable L D) (hu : UnstableOn L D) :
    ∃ (F : Finset ↥D) (r : (Fin k → M) → (Fin k → M) → Prop),
      (A ∪ coordinates (F : Set ↥D)).Definable L (RelationGraph r) ∧
      LinearQuasiOrderOn D r ∧
      ∃ a : ℕ → ↥D, ∀ i j, i < j → StrictPart r (a i).val (a j).val := by
  obtain ⟨n, p, R, hR, ho, a, ha⟩ :=
    Local.order_on_quotient T hn M hs k A D ↥D id
      (DefinablePresentation.identity hd) hu.identity
  obtain ⟨F, r, hr, eq⟩ := hR.specialize p
  refine ⟨F, r, hr, ⟨?_, ?_, ?_⟩, a, fun i j hij => ?_⟩
  · intro x hx
    exact (eq ⟨x, hx⟩ ⟨x, hx⟩).mp (ho.refl trivial)
  · intro x y z hx hy hz hxy hyz
    exact (eq ⟨x, hx⟩ ⟨z, hz⟩).mp (ho.trans trivial trivial trivial
      ((eq ⟨x, hx⟩ ⟨y, hy⟩).mpr hxy) ((eq ⟨y, hy⟩ ⟨z, hz⟩).mpr hyz))
  · intro x y hx hy
    exact (ho.total trivial trivial).imp (eq ⟨x, hx⟩ ⟨y, hy⟩).mp (eq ⟨y, hy⟩ ⟨x, hx⟩).mp
  · exact ⟨(eq _ _).mp (ha i j hij).1, fun ht => (ha i j hij).2 ((eq _ _).mpr ht)⟩

/-- Use the object tuple sort of the original witness of instability.
Completeness is unnecessary because the ultrapower remains a model of
the same theory. -/
theorem interpretation_of_instability (hn : NIP.{u, v, w} T) (hu : Unstable.{u, v, w} T) :
    InterpretsInfiniteLinearOrder.{u, v, w} T := by
  obtain ⟨M, k, m, φ, hop⟩ := hu
  let : OmegaPower M ⊨ T := omegaPower_models T inferInstance
  let N : T.ModelType.{u, v, w} := Theory.ModelType.of T (OmegaPower M)
  let D : Set (Fin k → N) := univ
  have unstable : UnstableOn L D := by
    refine ⟨m, φ, fun n => ?_⟩
    obtain ⟨a, b, h⟩ := hop n
    refine ⟨fun i => ⟨fun t => ((fun _ : ℕ => a i t) : OmegaPower M), trivial⟩,
      fun i t => ((fun _ : ℕ => b i t) : OmegaPower M), fun i j => ?_⟩
    exact omega_holds_iff_of_eventually φ (fun _ => a i) (fun _ => b j) _
      (Filter.Eventually.of_forall fun _ => h i j)
  obtain ⟨F, r, hr, ho, hc⟩ := Local.order_on_definable_set T hn N
    (countablySaturated_omegaPower (M := M)) k ∅ D Set.definable_univ unstable
  obtain ⟨B, _, hb⟩ := Set.definable_iff_finitely_definable.mp hr
  exact ⟨N, k, B, D, r, Set.definable_univ, hb, ho, hc⟩

end NIPOrders
