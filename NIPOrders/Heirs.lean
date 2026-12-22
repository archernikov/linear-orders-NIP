module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Zorn
public import Mathlib.ModelTheory.Topology.Types
public import Mathlib.ModelTheory.ElementarySubstructures
public import Mathlib.ModelTheory.Encoding
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Reflection for restrictions of arrays

The space of types of an array is compact. A restriction to a partial type on one list is a
closed condition, obtained by imposing the same requirements at each position. We construct a
base closed under witnessing requests compatible with the final array.
-/

@[expose] public section

open Set

namespace NIPOrders

universe u v w

variable {X : Type u} [TopologicalSpace X] {M : Type v} {I : Type w}

/-- A request has finitely supported data, a family of allowed choices, and a closed
constraint on the array for each such choice. Its selected choice contributes finitely many
parameters to the base. -/
structure RestrictionRequests (X : Type u) (M : Type v) (I : Type w)
    [TopologicalSpace X] where
  Choice : I → Type*
  support : I → Finset M
  parameters : (i : I) → Choice i → Finset M
  allowed : (i : I) → Choice i → Prop
  condition : (i : I) → Choice i → Set X
  closed_condition : ∀ i b, IsClosed (condition i b)

namespace RestrictionRequests

variable (R : RestrictionRequests X M I)

/-- The set of arrays satisfying the selected constraints. -/
def restrict (K : Set X) (S : Set (Sigma R.Choice)) : Set X :=
  K ∩ ⋂ p ∈ S, R.condition p.1 p.2

theorem mem_restrict {K : Set X} {S : Set (Sigma R.Choice)} {x : X} :
    x ∈ R.restrict K S ↔ x ∈ K ∧ ∀ p ∈ S, x ∈ R.condition p.1 p.2 := by
  simp [restrict]

theorem restrict_subset {K : Set X} {S : Set (Sigma R.Choice)} :
    R.restrict K S ⊆ K :=
  inter_subset_left

theorem restrict_antitone {K : Set X} : Antitone (R.restrict K) := by
  intro S T hST x hx
  rw [R.mem_restrict] at hx ⊢
  exact ⟨hx.1, fun p hp ↦ hx.2 p (hST hp)⟩

theorem isClosed_restrict {K : Set X} (hK : IsClosed K) (S : Set (Sigma R.Choice)) :
    IsClosed (R.restrict K S) :=
  hK.inter (isClosed_iInter fun p ↦ isClosed_iInter fun _ ↦ R.closed_condition p.1 p.2)

theorem isCompact_restrict {K : Set X} (hK : IsCompact K) (S : Set (Sigma R.Choice)) :
    IsCompact (R.restrict K S) := by
  rw [restrict]
  exact hK.inter_right (isClosed_iInter fun p ↦ isClosed_iInter fun _ ↦ R.closed_condition p.1 p.2)

/-- A compatible partial assignment makes at most one choice per request. -/
def Compatible (K : Set X) (A : Set M) (S : Set (Sigma R.Choice)) : Prop :=
  (∀ p ∈ S, ↑(R.support p.1) ⊆ A ∧ R.allowed p.1 p.2) ∧
  (∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p = q) ∧
  (R.restrict K S).Nonempty

theorem compatible_empty {K : Set X} (hK : K.Nonempty) (A : Set M) :
    R.Compatible K A ∅ := by
  simpa [Compatible, restrict]

theorem compatible_sUnion {K : Set X} (hK : IsCompact K) (hKcl : IsClosed K) {A : Set M}
    {C : Set (Set (Sigma R.Choice))} (hC : C.Nonempty)
    (hchain : IsChain (· ⊆ ·) C)
    (hcompatible : ∀ S ∈ C, R.Compatible K A S) :
    R.Compatible K A (⋃₀ C) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro p ⟨S, hS, hp⟩
    exact (hcompatible S hS).1 p hp
  · rintro p ⟨S, hS, hp⟩ q ⟨T, hT, hq⟩ h
    rcases hchain.total hS hT with hST | hTS
    · exact (hcompatible T hT).2.1 p (hST hp) q hq h
    · exact (hcompatible S hS).2.1 p hp q (hTS hq) h
  let f : C → Set X := fun S ↦ R.restrict K S.1
  have : Nonempty C := hC.to_subtype
  have hdir : Directed (· ⊇ ·) f := by
    intro S T
    rcases hchain.total S.2 T.2 with hST | hTS
    · exact ⟨T, R.restrict_antitone hST, Subset.rfl⟩
    · exact ⟨S, Subset.rfl, R.restrict_antitone hTS⟩
  have heq : R.restrict K (⋃₀ C) = ⋂ S, f S := by
    ext x
    simp only [f, R.mem_restrict, mem_iInter]
    constructor
    · intro hx S
      exact ⟨hx.1, fun p hp ↦ hx.2 p ⟨S, S.2, hp⟩⟩
    · intro hx
      obtain ⟨S, hS⟩ := hC
      exact ⟨(hx ⟨S, hS⟩).1, fun p ⟨T, hT, hp⟩ ↦ (hx ⟨T, hT⟩).2 p hp⟩
  rw [heq]
  apply IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ hdir
  · exact fun S ↦ (hcompatible S.1 S.2).2.2
  · exact fun S ↦ R.isCompact_restrict hK _
  · exact fun S ↦ R.isClosed_restrict hKcl _

/-- One stage processes all requests whose parameters are in the current base. A surviving
request must be assigned a witness. -/
theorem exists_processed {K : Set X}
    (hKc : IsCompact K) (hKl : IsClosed K) (hKn : K.Nonempty) (A : Set M) :
    ∃ S : Set (Sigma R.Choice), R.Compatible K A S ∧
      ∀ (i : I) (b : R.Choice i), ↑(R.support i) ⊆ A → R.allowed i b →
        (R.restrict K S ∩ R.condition i b).Nonempty →
          ∃ b' : R.Choice i, (⟨i, b'⟩ : Sigma R.Choice) ∈ S := by
  obtain ⟨S, _, hS⟩ := zorn_subset_nonempty {S | R.Compatible K A S}
    (fun C hC hchain hnon ↦
      ⟨⋃₀ C, R.compatible_sUnion hKc hKl hnon hchain hC, fun _ h ↦ subset_sUnion_of_mem h⟩)
    ∅ (R.compatible_empty hKn A)
  refine ⟨S, hS.prop, ?_⟩
  intro i b hsup hall hx
  by_contra! hnone
  let p : Sigma R.Choice := ⟨i, b⟩
  have hincompat (q : Sigma R.Choice) (hq : q ∈ S) : q.1 ≠ i := by
    rcases q with ⟨j, b'⟩
    rintro rfl
    exact hnone b' hq
  have hin : R.Compatible K A (insert p S) := by
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      rcases mem_insert_iff.mp hq with rfl | hq
      · exact ⟨hsup, hall⟩
      · exact hS.prop.1 q hq
    · intro q hq r hr h
      rcases mem_insert_iff.mp hq with rfl | hq <;>
        rcases mem_insert_iff.mp hr with rfl | hr
      · rfl
      · exact (hincompat r hr h.symm).elim
      · exact (hincompat q hq h).elim
      · exact hS.prop.2.1 q hq r hr h
    · obtain ⟨x, hx, hxp⟩ := hx
      rw [R.mem_restrict] at hx
      refine ⟨x, R.mem_restrict.mpr ⟨hx.1, ?_⟩⟩
      intro q hq
      rcases mem_insert_iff.mp hq with rfl | hq
      · exact hxp
      · exact hx.2 q hq
  exact hnone b (hS.le_of_ge hin (subset_insert p S) (mem_insert p S))

/-- Enlarge the base by the parameters of all selected choices. -/
def addParameters (A : Set M) (S : Set (Sigma R.Choice)) : Set M :=
  A ∪ ⋃ p ∈ S, ↑(R.parameters p.1 p.2)

theorem subset_addParameters {A : Set M} {S : Set (Sigma R.Choice)} :
    A ⊆ R.addParameters A S :=
  subset_union_left

theorem parameters_subset_addParameters {A : Set M} {S : Set (Sigma R.Choice)}
    {p : Sigma R.Choice} (hp : p ∈ S) :
    ↑(R.parameters p.1 p.2) ⊆ R.addParameters A S := by
  intro m hm
  exact Or.inr <| mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨hp, hm⟩⟩

/-- Iteration of the construction. The final array satisfies one choice over the final base
for every request with finite support in the base whose constraint is compatible with it. -/
theorem exists_reflecting_restrictions {K : Set X}
    (hKc : IsCompact K) (hKl : IsClosed K) (hKn : K.Nonempty) (A₀ : Set M) :
    ∃ (A : Set M) (K' : Set X) (S : Set (Sigma R.Choice)),
      A₀ ⊆ A ∧ K' ⊆ K ∧ K' = R.restrict K S ∧ K'.Nonempty ∧ IsClosed K' ∧
      (∀ p ∈ S, ↑(R.support p.1) ⊆ A ∧ ↑(R.parameters p.1 p.2) ⊆ A) ∧
      ∀ (i : I) (b : R.Choice i), ↑(R.support i) ⊆ A → R.allowed i b →
        (K' ∩ R.condition i b).Nonempty →
          ∃ b' : R.Choice i, R.allowed i b' ∧ ↑(R.parameters i b') ⊆ A ∧
            K' ⊆ R.condition i b' := by
  classical
  let State := Set M × {K : Set X // IsCompact K ∧ IsClosed K ∧ K.Nonempty}
  let processed (s : State) := (R.exists_processed s.2.2.1 s.2.2.2.1 s.2.2.2.2 s.1).choose
  have hprocessed (s : State) :=
    (R.exists_processed s.2.2.1 s.2.2.2.1 s.2.2.2.2 s.1).choose_spec
  let next (s : State) : State :=
    ⟨R.addParameters s.1 (processed s),
      ⟨R.restrict s.2.1 (processed s), R.isCompact_restrict s.2.2.1 _,
        R.isClosed_restrict s.2.2.2.1 _, (hprocessed s).1.2.2⟩⟩
  let state : ℕ → State := Nat.rec ⟨A₀, ⟨K, hKc, hKl, hKn⟩⟩ fun _ s ↦ next s
  let A (n : ℕ) := (state n).1
  let C (n : ℕ) := (state n).2.1
  have hA : Monotone A := monotone_nat_of_le_succ fun n ↦
    R.subset_addParameters (S := processed (state n))
  have hC : Antitone C := antitone_nat_of_succ_le fun n ↦
    R.restrict_subset (S := processed (state n))
  refine ⟨⋃ n, A n, ⋂ n, C n, ⋃ n, processed (state n), subset_iUnion A 0,
    iInter_subset C 0, ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    rw [R.mem_restrict, mem_iInter]
    constructor
    · intro hx
      refine ⟨hx 0, ?_⟩
      intro p hp
      obtain ⟨n, hn⟩ := mem_iUnion.mp hp
      exact (R.mem_restrict.mp (hx (n + 1))).2 p hn
    · intro hx n
      induction n with
      | zero => exact hx.1
      | succ n ih =>
        exact R.mem_restrict.mpr ⟨ih, fun p hp ↦ hx.2 p (mem_iUnion.mpr ⟨n, hp⟩)⟩
  · exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
      (fun n ↦ hC (Nat.le_succ n)) (fun n ↦ (state n).2.2.2.2) hKc
      (fun n ↦ (state n).2.2.2.1)
  · exact isClosed_iInter (fun n ↦ (state n).2.2.2.1)
  · intro p hp
    obtain ⟨n, hn⟩ := mem_iUnion.mp hp
    exact ⟨(((hprocessed (state n)).1.1 p hn).1).trans (subset_iUnion A n),
      (R.parameters_subset_addParameters hn).trans (subset_iUnion A (n + 1))⟩
  · intro i b hsupport hball hbc
    have hfinite : ∃ n, ↑(R.support i) ⊆ A n := by
      have hs (m : (R.support i : Set M)) : ∃ n, (m : M) ∈ A n :=
        mem_iUnion.mp (hsupport m.2)
      choose a ha using hs
      let n := (R.support i).attach.sup a
      refine ⟨n, fun m hm ↦ ?_⟩
      have hmn : a ⟨m, hm⟩ ≤ n := Finset.le_sup (f := a) (Finset.mem_attach _ _)
      exact hA hmn (ha ⟨m, hm⟩)
    obtain ⟨n, hn⟩ := hfinite
    have hCn : (⋂ n, C n) ⊆ R.restrict (C n) (processed (state n)) :=
      iInter_subset C (n + 1)
    obtain ⟨b', hb'⟩ := (hprocessed (state n)).2 i b hn hball <|
      hbc.mono (inter_subset_inter hCn Subset.rfl)
    refine ⟨b', ((hprocessed (state n)).1.1 ⟨i, b'⟩ hb').2,
      (R.parameters_subset_addParameters hb').trans (subset_iUnion A (n + 1)), ?_⟩
    intro x hx
    exact (R.mem_restrict.mp (hCn hx)).2 ⟨i, b'⟩ hb'

end RestrictionRequests

open FirstOrder Language Theory

/-- Compactness of the Stone topology. The corresponding Mathlib instance is
module-private at the toolchain pin used here. -/
theorem compactSpace_completeType {L : Language} {T : L.Theory} {α : Type*} :
    CompactSpace (T.CompleteType α) := by
  constructor
  rw [isCompact_iff_ultrafilter_le_nhds]
  intros F _
  refine ⟨⟨{φ | T.typesWith φ ∈ F}, ?_, ?_⟩, ?_⟩
  · intro φ hφ
    exact F.mem_of_superset Filter.univ_mem (fun p _ ↦ p.subset hφ)
  · rw [Theory.IsMaximal, Theory.isSatisfiable_iff_isFinitelySatisfiable]
    refine ⟨?_, ?_⟩
    · intro x hx
      have hs : ∀ φ ∈ x, T.typesWith φ ∈ F.toFilter := fun φ hφ ↦ hx hφ
      rw [← Filter.biInter_finset_mem x] at hs
      obtain ⟨p, hp⟩ := F.neBot.nonempty_of_mem hs
      have hxp : (x : Set _) ⊆ p.toTheory := by rwa [Set.mem_iInter₂] at hp
      exact p.isMaximal.1.mono hxp
    · intro φ
      simp only [mem_ofPred_eq, CompleteType.typesWith_not]
      exact Ultrafilter.mem_or_compl_mem F (T.typesWith φ)
  · refine ⟨mem_univ _, ?_⟩
    rw [TopologicalSpace.nhds_generateFrom]
    apply le_iInf₂
    rintro _ ⟨hφ, φ, rfl⟩
    rwa [Filter.le_principal_iff]

attribute [local instance] compactSpace_completeType

universe u₁ u₂ u₃ u₄ u₅

variable {L : Language.{u₁, u₂}} {V : Type u₃} [L.Structure V]
variable {J : Type u₄} {Slots : Type u₅}

/-- Tuple types over the whole ambient model, with the given type of variables. -/
abbrev TypesOverModel (L : Language.{u₁, u₂}) (V : Type u₃) [L.Structure V] (α : Type*) :=
  (L[[V]].completeTheory V).CompleteType α

/-- The instance of a formula on a tuple of array variables and a tuple of named parameters. -/
def arrayInstance {α β : Type*} (φ : L.Formula (α ⊕ β))
    (x : α → Slots) (b : β → V) : L[[V]][[Slots]].Sentence :=
  Formula.equivSentence <|
    BoundedFormula.constantsVarsEquiv.symm (φ.relabel (Sum.elim (Sum.inr ∘ x) (Sum.inl ∘ b)))

/-- A finite family of restrictions, with a guard on the common parameter tuple. -/
structure ArrayRequest (L : Language.{u₁, u₂}) (V : Type u₃)
    {J : Type u₄} (arity : J → ℕ) where
  fixedArity : ℕ
  choiceArity : ℕ
  fixed : Fin fixedArity → V
  guard : L.Formula (Fin fixedArity ⊕ Fin choiceArity)
  restrictions : List
    (Σ i : J, L.Formula (Fin (arity i) ⊕ (Fin fixedArity ⊕ Fin choiceArity)))

namespace ArrayRequest

variable {arity : J → ℕ}
variable (terms : ∀ i : J, ℕ → Fin (arity i) → Slots)

/-- The condition of imposing the restrictions at every term of the designated lists. -/
def arrays (r : ArrayRequest L V arity) (b : Fin r.choiceArity → V) :
    Set (TypesOverModel L V Slots) :=
  ⋂ s ∈ r.restrictions, ⋂ t : ℕ,
    (L[[V]].completeTheory V).typesWith
      (arrayInstance s.2 (terms s.1 t) (Sum.elim r.fixed b))

theorem isClosed_arrays (r : ArrayRequest L V arity) (b : Fin r.choiceArity → V) :
    IsClosed (arrays terms r b) :=
  isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    CompleteType.isClosed_typesWith _

/-- View first-order restrictions on array types as requests in the compactness lemma. -/
noncomputable def requests :
    RestrictionRequests (TypesOverModel L V Slots) V (ArrayRequest L V arity) where
  Choice r := Fin r.choiceArity → V
  support r := (Set.finite_range r.fixed).toFinset
  parameters _ b := (Set.finite_range b).toFinset
  allowed r b := r.guard.Realize (Sum.elim r.fixed b)
  condition := arrays terms
  closed_condition := isClosed_arrays terms

/-- If every existential formula with parameters in a set has a witness in the set, the
set is the domain of an elementary substructure. -/
theorem exists_elementary_of_witnesses (A : Set V)
    (h : ∀ (n : ℕ) (a : Fin n → V) (φ : L.Formula (Fin n ⊕ Fin 1)) (b : V),
      (∀ i, a i ∈ A) → φ.Realize (Sum.elim a (fun _ ↦ b)) →
        ∃ b' ∈ A, φ.Realize (Sum.elim a (fun _ ↦ b'))) :
    ∃ S : L.ElementarySubstructure V, (S : Set V) = A := by
  let S : L.Substructure V :=
    ⟨A, fun {n} f x hx ↦ by
      let φ : L.Formula (Fin n ⊕ Fin 1) :=
        (Term.func f (Term.var ∘ Sum.inl)).equal (Term.var (Sum.inr 0))
      have hc (y : V) : φ.Realize (Sum.elim x (fun _ ↦ y)) ↔ Structure.funMap f x = y := by
        simp [φ, Term.realize]
      obtain ⟨b', hb', hr⟩ := h n x φ (Structure.funMap f x) hx ((hc _).mpr rfl)
      rwa [(hc _).mp hr]⟩
  refine ⟨S.toElementarySubstructure ?_, rfl⟩
  intro n φ a b hb
  let f : Empty ⊕ Fin (n + 1) → Fin n ⊕ Fin 1 :=
    Sum.elim Empty.elim (Fin.lastCases (Sum.inr 0) Sum.inl)
  let ψ := φ.toFormula.relabel f
  have hreal (y : V) :
      ψ.Realize (Sum.elim (Subtype.val ∘ a) (fun _ ↦ y)) ↔
        φ.Realize default (Fin.snoc (Subtype.val ∘ a) y) := by
    simp only [ψ, Formula.realize_relabel, BoundedFormula.realize_toFormula]
    have hdefault : ((Sum.elim (Subtype.val ∘ a) (fun _ : Fin 1 ↦ y)) ∘ f) ∘ Sum.inl =
        (default : Empty → V) := Subsingleton.elim _ _
    have ht : ((Sum.elim (Subtype.val ∘ a) (fun _ : Fin 1 ↦ y)) ∘ f) ∘ Sum.inr =
        Fin.snoc (Subtype.val ∘ a) y := by
      ext v
      cases v using Fin.lastCases <;> simp [f]
    rw [hdefault, ht]
  obtain ⟨b', hb', hφ⟩ := h n (Subtype.val ∘ a) ψ b (fun i ↦ (a i).2) ((hreal b).mpr hb)
  exact ⟨⟨b', hb'⟩, (hreal b').mp hφ⟩

/-- First-order version of the finite-family reflection conclusion in Lemma 3.1.
The output base is an elementary substructure. The refined array type space is
obtained by adding restrictions of the same syntactic form. -/
theorem exists_elementary_reflecting_array (A₀ : Set V) (K : Set (TypesOverModel L V Slots))
    (hKl : IsClosed K) (hKn : K.Nonempty) :
    ∃ (S : L.ElementarySubstructure V) (K' : Set (TypesOverModel L V Slots))
      (C : Set (Sigma (requests terms).Choice)),
      A₀ ⊆ (S : Set V) ∧ K' = (requests terms).restrict K C ∧ K'.Nonempty ∧ IsClosed K' ∧
      (∀ p ∈ C, (∀ i, p.1.fixed i ∈ S) ∧ ∀ i, p.2 i ∈ S) ∧
      ∀ (r : ArrayRequest L V arity) (b : Fin r.choiceArity → V),
        (∀ i, r.fixed i ∈ S) → r.guard.Realize (Sum.elim r.fixed b) →
        (K' ∩ arrays terms r b).Nonempty →
          ∃ b' : Fin r.choiceArity → V, (∀ i, b' i ∈ S) ∧
            r.guard.Realize (Sum.elim r.fixed b') ∧ K' ⊆ arrays terms r b' := by
  obtain ⟨A, K', C, hA, _, hEq, hN, hCl, hpar, href⟩ :=
    (requests terms).exists_reflecting_restrictions hKl.isCompact hKl hKn A₀
  have hsup (r : ArrayRequest L V arity) (hr : ∀ i, r.fixed i ∈ A) :
      ↑((requests terms).support r) ⊆ A := by
    simpa [requests, Set.range_subset_iff] using hr
  have hparam (r : ArrayRequest L V arity) (b : Fin r.choiceArity → V) :
      ↑((requests terms).parameters r b) ⊆ A ↔ ∀ i, b i ∈ A := by
    simp [requests, Set.range_subset_iff]
  obtain ⟨S, hS⟩ := exists_elementary_of_witnesses A (fun n a φ b ha hb ↦ by
    let r : ArrayRequest L V arity := ⟨n, 1, a, φ, []⟩
    have hnon : (K' ∩ arrays terms r (fun _ ↦ b)).Nonempty := by
      simpa [arrays, r] using hN
    obtain ⟨b', hb', hbase, _⟩ := href r (fun _ ↦ b) (hsup r ha) hb hnon
    have hr : Sum.elim a (fun _ : Fin 1 ↦ b' 0) = Sum.elim r.fixed b' := by
      funext i
      cases i with
      | inl i => rfl
      | inr i =>
        have : i = 0 := Subsingleton.elim _ _
        subst i
        rfl
    exact ⟨b' 0, (hparam r b').mp hbase 0, hr ▸ hb'⟩)
  refine ⟨S, K', C, hS ▸ hA, hEq, hN, hCl, ?_, ?_⟩
  · intro p hp
    obtain ⟨hp₁, hp₂⟩ := hpar p hp
    change (∀ i, p.1.fixed i ∈ (S : Set V)) ∧ ∀ i, p.2 i ∈ (S : Set V)
    rw [hS]
    exact ⟨by simpa [requests, Set.range_subset_iff] using hp₁, (hparam p.1 p.2).mp hp₂⟩
  intro r b ha hb hnon
  change ∀ i, r.fixed i ∈ (S : Set V) at ha
  rw [hS] at ha
  obtain ⟨b', hb', hb'm, hsub⟩ := href r b (hsup r ha) hb hnon
  exact ⟨b', fun i ↦ by change b' i ∈ (S : Set V); rw [hS]; exact (hparam r b').mp hb'm i,
    hb', hsub⟩

end ArrayRequest

private theorem realize_restrict_sum_empty {L : Language} {α W : Type*} [L.Structure W]
    [DecidableEq α] {φ : L.Formula α} (x : φ.freeVarFinset → W) (y : α → W)
    (heq : ∀ i : φ.freeVarFinset, x i = y i) :
    Formula.Realize
      (φ.restrictFreeVar (fun i ↦ Sum.inr i : φ.freeVarFinset → Empty ⊕ φ.freeVarFinset))
      (Sum.elim default x) ↔ φ.Realize y :=
  BoundedFormula.realize_restrictFreeVar y heq

/-- Any single formula in a complete array type over a model admits a realization in
that model. The whole type can require an elementary extension. -/
theorem exists_array_realization [Nonempty V] {φ : L[[V]].Formula Slots}
    {p : TypesOverModel L V Slots} (hp : Formula.equivSentence φ ∈ p) :
    ∃ v : Slots → V, φ.Realize v := by
  classical
  obtain ⟨N, v, hv⟩ := Theory.exists_modelType_is_realized_in _ p
  have hφ : φ.Realize v := Theory.CompleteType.formula_mem_typeOf.mp (hv ▸ hp)
  let S := φ.freeVarFinset
  let ψ : L[[V]].Formula (Empty ⊕ S) := φ.restrictFreeVar (fun i ↦ Sum.inr i)
  have hN : N ⊨ ψ.iExs :=
    Formula.realize_iExs.2 ⟨v ∘ Subtype.val, (realize_restrict_sum_empty (φ := φ) _ _ fun _ ↦ rfl).2 hφ⟩
  have hV : V ⊨ ψ.iExs :=
    (realize_iff_of_model_completeTheory (M := V) (N := N) _).mp hN
  obtain ⟨x, hx⟩ := Formula.realize_iExs.mp hV
  let y : Slots → V := fun i ↦ if hi : i ∈ S then x ⟨i, hi⟩ else Classical.choice ‹Nonempty V›
  exact ⟨y, (realize_restrict_sum_empty (φ := φ) x y (fun i ↦ by simp [y])).mp hx⟩


/-- Finite conjunctions from a complete array type are realized in the ambient model. -/
theorem realizes_finite_array_requirements [Nonempty V] {β : Type*} [Finite β]
    (f : β → L[[V]].Formula Slots) {p : TypesOverModel L V Slots}
    (hp : ∀ i, Formula.equivSentence (f i) ∈ p) :
    ∃ v : Slots → V, ∀ i, (f i).Realize v := by
  obtain ⟨N, v, hv⟩ := Theory.exists_modelType_is_realized_in _ p
  have hall i : (f i).Realize v :=
    Theory.CompleteType.formula_mem_typeOf.mp (hv ▸ hp i)
  have hmem : Formula.equivSentence (BoundedFormula.iInf f : L[[V]].Formula Slots) ∈ p := by
    rw [← hv]
    exact Theory.CompleteType.formula_mem_typeOf.mpr (Formula.realize_iInf.mpr hall)
  obtain ⟨w, hw⟩ := exists_array_realization hmem
  exact ⟨w, Formula.realize_iInf.mp hw⟩

namespace Formula

/-- Existentially quantifies the free variables on the right, using their finite support. -/
noncomputable def existsRight {α β : Type*} (φ : L.Formula (α ⊕ β)) : L.Formula α := by
  classical
  let S := φ.freeVarFinset.toRight
  let f : φ.freeVarFinset → α ⊕ S := fun i ↦
    Sum.casesOn i.1 (fun a _ ↦ Sum.inl a)
      (fun b hb ↦ Sum.inr ⟨b, Finset.mem_toRight.mpr hb⟩) i.2
  exact FirstOrder.Language.Formula.iExs S (φ.restrictFreeVar f)

theorem realize_existsRight [Nonempty V] {α β : Type*} (φ : L.Formula (α ⊕ β)) (a : α → V) :
    (existsRight φ).Realize a ↔ ∃ b : β → V, φ.Realize (Sum.elim a b) := by
  classical
  unfold existsRight
  rw [FirstOrder.Language.Formula.realize_iExs]
  constructor
  · rintro ⟨b, hb⟩
    let c : β → V := fun i ↦ if hi : i ∈ φ.freeVarFinset.toRight then b ⟨i, hi⟩ else
      Classical.choice ‹Nonempty V›
    use c
    refine (BoundedFormula.realize_restrictFreeVar (Sum.elim a c) ?_).mp hb
    rintro ⟨i | i, hi⟩
    · rfl
    · simp [c, hi]
  · rintro ⟨b, hb⟩
    use b ∘ Subtype.val
    refine (BoundedFormula.realize_restrictFreeVar (Sum.elim a b) ?_).mpr hb
    rintro ⟨i | i, hi⟩ <;> rfl

end Formula

variable {A : Set V}

/-- Relabel a formula with parameters in `A` as one with parameters in the ambient model. -/
def parameterMap (A : Set V) : L[[A]] →ᴸ L[[V]] :=
  L.lhomWithConstantsMap Subtype.val

instance parameterMap_isExpansionOn (A : Set V) :
    (parameterMap (L := L) A).IsExpansionOn V := by
  have : (LHom.constantsOnMap (Subtype.val : A → V)).IsExpansionOn V :=
    constantsOnMap_isExpansionOn (f := (Subtype.val : A → V))
      (fα := Subtype.val) (fβ := id) rfl
  exact LHom.sumMap_isExpansionOn _ _ _

@[simp] theorem realize_parameterMap_onFormula {α : Type*} (φ : L[[A]].Formula α) (v : α → V) :
    ((parameterMap A).onFormula φ).Realize v ↔ φ.Realize v :=
  LHom.realize_onFormula _ _

/-- Insert an ambient-model tuple for the left free variables of a formula over `A`. -/
def parameterInstance {α β : Type*} (φ : L[[A]].Formula (β ⊕ α))
    (b : β → V) : L[[V]].Formula α :=
  ((parameterMap A).onFormula φ).subst (Sum.elim (fun i ↦ (L.con (b i)).term) Term.var)

@[simp] theorem realize_parameterInstance {α β : Type*} (φ : L[[A]].Formula (β ⊕ α))
    (b : β → V) (x : α → V) :
    (parameterInstance φ b).Realize x ↔ φ.Realize (Sum.elim b x) := by
  unfold parameterInstance
  change BoundedFormula.Realize _ _ _ ↔ _
  rw [BoundedFormula.realize_subst, ← FirstOrder.Language.Formula.Realize,
    realize_parameterMap_onFormula]
  have heq : (fun a ↦ Term.realize x (Sum.elim (fun i ↦ (L.con (b i)).term) Term.var a)) =
      Sum.elim b x := by
    funext i
    cases i <;> rfl
  rw [heq]

/-- Array types satisfying a partial type expressed using only parameters from `A`. -/
def typeSpaceOver (S : Set (L[[A]].Formula Slots)) : Set (TypesOverModel L V Slots) :=
  ⋂ φ ∈ S, (L[[V]].completeTheory V).typesWith (Formula.equivSentence ((parameterMap A).onFormula φ))

/-- Inconsistency of an instance with a partial type over the base is witnessed by a
definable neighborhood over the base. -/
theorem inconsistent_typeSpaceOver_neighborhood [Nonempty V]
    (S : Set (L[[A]].Formula Slots)) {β : Type*} (φ : L[[A]].Formula (β ⊕ Slots))
    (b : β → V)
    (hb : Disjoint (typeSpaceOver S) ((L[[V]].completeTheory V).typesWith
      (Formula.equivSentence (parameterInstance φ b)))) :
    ∃ δ : L[[A]].Formula β, δ.Realize b ∧ ∀ c : β → V, δ.Realize c →
      Disjoint (typeSpaceOver S) ((L[[V]].completeTheory V).typesWith
        (Formula.equivSentence (parameterInstance φ c))) := by
  let T := L[[V]].completeTheory V
  let closedPart (ψ : S) := T.typesWith (Formula.equivSentence ((parameterMap A).onFormula ψ.1))
  have hSpace : typeSpaceOver S = ⋂ ψ : S, closedPart ψ := by
    ext p
    simp [typeSpaceOver, closedPart]
  have hφb := CompleteType.isClopen_typesWith (T := T) (Formula.equivSentence (parameterInstance φ b))
  obtain ⟨F, hF⟩ := hφb.1.isCompact.elim_finite_subfamily_closed closedPart
    (fun ψ ↦ CompleteType.isClosed_typesWith _) (by rwa [← hSpace, disjoint_comm])
  let ξ : L[[A]].Formula (β ⊕ Slots) :=
    φ ⊓ BoundedFormula.iInf (fun ψ : F ↦ (ψ.1.1).relabel Sum.inr)
  let δ := (Formula.existsRight ξ).not
  have hδ (c : β → V) :
      δ.Realize c ↔ ¬ ∃ x : Slots → V, φ.Realize (Sum.elim c x) ∧
        ∀ ψ : F, ψ.1.1.Realize x := by
    dsimp only [δ]
    rw [FirstOrder.Language.Formula.realize_not, Formula.realize_existsRight]
    apply not_congr
    apply exists_congr
    intro x
    dsimp only [ξ]
    rw [FirstOrder.Language.Formula.realize_inf]
    apply and_congr_right
    intro _
    exact (FirstOrder.Language.Formula.realize_iInf (f := fun ψ : F ↦
      ψ.1.1.relabel Sum.inr)).trans <| forall_congr' fun ψ ↦
        FirstOrder.Language.Formula.realize_relabel
  refine ⟨δ, (hδ b).mpr ?_, ?_⟩
  · rintro ⟨x, hx, hS⟩
    let p := T.typeOf x
    have hpφ : p ∈ T.typesWith (Formula.equivSentence (parameterInstance φ b)) :=
      Theory.CompleteType.formula_mem_typeOf.mpr ((realize_parameterInstance _ _ _).mpr hx)
    have hpx : p ∈ ⋂ ψ ∈ F, closedPart ψ := by
      simp only [mem_iInter]
      exact fun ψ hψ ↦ Theory.CompleteType.formula_mem_typeOf.mpr
        ((realize_parameterMap_onFormula _ _).mpr (hS ⟨ψ, hψ⟩))
    exact disjoint_left.mp hF hpφ hpx
  · intro c hc
    apply disjoint_left.mpr
    intro p hpF hpφ
    let f : Unit ⊕ F → L[[V]].Formula Slots := Sum.elim
      (fun _ ↦ parameterInstance φ c) (fun ψ ↦ (parameterMap A).onFormula ψ.1.1)
    have hmem (i : Unit ⊕ F) : Formula.equivSentence (f i) ∈ p := by
      cases i with
      | inl u => exact hpφ
      | inr ψ =>
        exact mem_iInter.mp (hSpace ▸ hpF) ψ.1
    obtain ⟨x, hx⟩ := realizes_finite_array_requirements f hmem
    exact (hδ c).mp hc ⟨x, (realize_parameterInstance _ _ _).mp (hx (Sum.inl ())),
      fun ψ ↦ (realize_parameterMap_onFormula _ _).mp (hx (Sum.inr ψ))⟩


/-- Formula membership in a complete type over a model depends only on the formula's
interpretation in the model. -/
theorem array_mem_iff_of_realize_iff [Nonempty V] {φ ψ : L[[V]].Formula Slots}
    (h : ∀ x : Slots → V, φ.Realize x ↔ ψ.Realize x) (p : TypesOverModel L V Slots) :
    Formula.equivSentence φ ∈ p ↔ Formula.equivSentence ψ ∈ p := by
  have oneWay (φ ψ : L[[V]].Formula Slots) (himp : ∀ x : Slots → V, φ.Realize x → ψ.Realize x)
      (hp : Formula.equivSentence φ ∈ p) : Formula.equivSentence ψ ∈ p := by
    classical
    by_contra hn
    let f : Bool → L[[V]].Formula Slots := Bool.rec φ ψ.not
    have hm (i : Bool) : Formula.equivSentence (f i) ∈ p := by
      cases i
      · exact hp
      · obtain ⟨N, v, hv⟩ := Theory.exists_modelType_is_realized_in _ p
        rw [← hv] at hn ⊢
        exact Theory.CompleteType.formula_mem_typeOf.mpr
          (FirstOrder.Language.Formula.realize_not.mpr
            (fun hx ↦ hn (Theory.CompleteType.formula_mem_typeOf.mpr hx)))
    obtain ⟨v, hv⟩ := realizes_finite_array_requirements f hm
    exact (FirstOrder.Language.Formula.realize_not.mp (hv true)) (himp v (hv false))
  exact ⟨oneWay φ ψ fun x ↦ (h x).mp, oneWay ψ φ fun x ↦ (h x).mpr⟩

/-- Uniform constraints on an array with a common tuple of parameters. -/
def familyInstances {β ι : Type*}
    (f : ι → L[[A]].Formula (β ⊕ Slots)) (b : β → V) : Set (TypesOverModel L V Slots) :=
  ⋂ i, (L[[V]].completeTheory V).typesWith (Formula.equivSentence (parameterInstance (f i) b))

/-- Inconsistency of a whole family of instances with a partial type is already
witnessed on a first-order neighborhood of the parameter tuple. -/
theorem inconsistent_familyInstances_neighborhood [Nonempty V]
    (S : Set (L[[A]].Formula Slots)) {β ι : Type*} (f : ι → L[[A]].Formula (β ⊕ Slots))
    (b : β → V) (hb : Disjoint (typeSpaceOver S) (familyInstances f b)) :
    ∃ δ : L[[A]].Formula β, δ.Realize b ∧ ∀ c : β → V, δ.Realize c →
      Disjoint (typeSpaceOver S) (familyInstances f c) := by
  let T := L[[V]].completeTheory V
  let E (i : ι) := T.typesWith (Formula.equivSentence (parameterInstance (f i) b))
  have hK : IsClosed (typeSpaceOver S) :=
    isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ CompleteType.isClosed_typesWith _
  obtain ⟨F, hF⟩ := hK.isCompact.elim_finite_subfamily_closed E
    (fun _ ↦ CompleteType.isClosed_typesWith _) hb
  let φ : L[[A]].Formula (β ⊕ Slots) := BoundedFormula.iInf (f ∘ (Subtype.val : F → ι))
  have heq c : T.typesWith (Formula.equivSentence (parameterInstance φ c)) =
      ⋂ i ∈ F, T.typesWith (Formula.equivSentence (parameterInstance (f i) c)) := by
    ext p
    have hreal (x : Slots → V) :
        (parameterInstance φ c).Realize x ↔ ∀ i : F, (parameterInstance (f i) c).Realize x := by
      rw [realize_parameterInstance]
      exact (FirstOrder.Language.Formula.realize_iInf (f := f ∘ (Subtype.val : F → ι))).trans
        (forall_congr' fun _ ↦ (realize_parameterInstance _ _ _).symm)
    let ψ : L[[V]].Formula Slots := BoundedFormula.iInf
      (fun i : F ↦ parameterInstance (f i) c)
    have hp := array_mem_iff_of_realize_iff (φ := parameterInstance φ c) (ψ := ψ)
      (fun x ↦ (hreal x).trans FirstOrder.Language.Formula.realize_iInf.symm) p
    change Formula.equivSentence (parameterInstance φ c) ∈ p ↔ _
    rw [hp]
    obtain ⟨N, v, hv⟩ := Theory.exists_modelType_is_realized_in _ p
    rw [← hv]
    simp only [mem_iInter, Theory.CompleteType.mem_typesWith_iff,
      Theory.CompleteType.formula_mem_typeOf, ψ]
    exact (FirstOrder.Language.Formula.realize_iInf (f := fun i : F ↦
      parameterInstance (f i) c)).trans Subtype.forall
  obtain ⟨δ, hδ, hδ'⟩ := inconsistent_typeSpaceOver_neighborhood S φ b (heq b ▸ hF)
  refine ⟨δ, hδ, fun c hc ↦ ?_⟩
  have hdis := hδ' c hc
  rw [heq] at hdis
  exact hdis.mono_right (fun p hp ↦ mem_iInter.mpr fun i ↦ mem_iInter.mpr fun _ ↦ mem_iInter.mp hp i)

/-- A compatibility criterion used for the heir equivalence. In a nonempty array type
space over the base, a parameter instance is compatible precisely when every definable
neighborhood has a compatible instance in the base, provided the space reflects its
compatible restrictions into the base. -/
theorem compatible_iff_heirCondition [Nonempty V]
    (S : Set (L[[A]].Formula Slots)) {β ι : Type*} (f : ι → L[[A]].Formula (β ⊕ Slots))
    (b : β → V) (hS : (typeSpaceOver S).Nonempty)
    (href : ∀ δ : L[[A]].Formula β, δ.Realize b →
      (typeSpaceOver S ∩ familyInstances f b).Nonempty →
      ∃ c : β → V, (∀ i, c i ∈ A) ∧ δ.Realize c ∧ typeSpaceOver S ⊆ familyInstances f c) :
    (typeSpaceOver S ∩ familyInstances f b).Nonempty ↔
      ∀ δ : L[[A]].Formula β, δ.Realize b →
        ∃ c : β → V, (∀ i, c i ∈ A) ∧ δ.Realize c ∧ typeSpaceOver S ⊆ familyInstances f c := by
  refine ⟨fun h δ hδ ↦ href δ hδ h, ?_⟩
  intro heir
  by_contra! hbad
  have hdis : Disjoint (typeSpaceOver S) (familyInstances f b) := by
    simpa [disjoint_iff_inter_eq_empty] using hbad
  obtain ⟨δ, hδ, hδ'⟩ := inconsistent_familyInstances_neighborhood S f b hdis
  obtain ⟨c, _, hc, hsub⟩ := heir δ hδ
  obtain ⟨p, hp⟩ := hS
  exact disjoint_left.mp (hδ' c hc) hp (hsub hp)


namespace ArrayRequest

variable {arity : J → ℕ}

/-- A list formula named over the base when all its parameters belong to the base. -/
def formulaOver (r : ArrayRequest L V arity) (b : Fin r.choiceArity → V)
    (ha : ∀ i, r.fixed i ∈ A) (hb : ∀ i, b i ∈ A)
    (s : Σ i : J, L.Formula (Fin (arity i) ⊕ (Fin r.fixedArity ⊕ Fin r.choiceArity)))
    (x : Fin (arity s.1) → Slots) : L[[A]].Formula Slots :=
  BoundedFormula.constantsVarsEquiv.symm <|
    s.2.relabel (Sum.elim (Sum.inr ∘ x)
      (Sum.inl ∘ Sum.elim (fun i ↦ ⟨r.fixed i, ha i⟩) (fun i ↦ ⟨b i, hb i⟩)))

theorem realizes_formulaOver (r : ArrayRequest L V arity) (b : Fin r.choiceArity → V)
    (ha : ∀ i, r.fixed i ∈ A) (hb : ∀ i, b i ∈ A)
    (s : Σ i : J, L.Formula (Fin (arity i) ⊕ (Fin r.fixedArity ⊕ Fin r.choiceArity)))
    (x : Fin (arity s.1) → Slots) (v : Slots → V) :
    (r.formulaOver b ha hb s x).Realize v ↔ s.2.Realize (Sum.elim (v ∘ x) (Sum.elim r.fixed b)) := by
  have h := BoundedFormula.realize_constantsVarsEquiv (φ := r.formulaOver b ha hb s x)
    (v := v) (xs := default)
  rw [formulaOver, Equiv.apply_symm_apply] at h
  refine h.symm.trans <| FirstOrder.Language.Formula.realize_relabel.trans ?_
  have heq : (Sum.elim (fun a : A ↦ (a : V)) v) ∘
        Sum.elim (Sum.inr ∘ x)
          (Sum.inl ∘ Sum.elim (fun i ↦ ⟨r.fixed i, ha i⟩) (fun i ↦ ⟨b i, hb i⟩)) =
        Sum.elim (v ∘ x) (Sum.elim r.fixed b) := by
    funext i
    rcases i with _ | (_ | _) <;> rfl
  exact heq ▸ Iff.rfl

theorem realize_arrayInstance_symm {α β : Type*} (φ : L.Formula (α ⊕ β)) (x : α → Slots)
    (b : β → V) (v : Slots → V) :
    (Formula.equivSentence.symm (arrayInstance φ x b)).Realize v ↔
      φ.Realize (Sum.elim (v ∘ x) b) := by
  rw [arrayInstance, Equiv.symm_apply_apply]
  have h := BoundedFormula.realize_constantsVarsEquiv
    (φ := BoundedFormula.constantsVarsEquiv.symm
      (φ.relabel (Sum.elim (Sum.inr ∘ x) (Sum.inl ∘ b))))
    (v := v) (xs := default)
  rw [Equiv.apply_symm_apply] at h
  refine h.symm.trans <| FirstOrder.Language.Formula.realize_relabel.trans ?_
  have heq : (Sum.elim (fun a : V ↦ (L.con a : V)) v) ∘
      Sum.elim (Sum.inr ∘ x) (Sum.inl ∘ b) = Sum.elim (v ∘ x) b := by
    funext i
    cases i <;> rfl
  exact heq ▸ Iff.rfl

theorem mem_formulaOver_iff [Nonempty V] (r : ArrayRequest L V arity) (b : Fin r.choiceArity → V)
    (ha : ∀ i, r.fixed i ∈ A) (hb : ∀ i, b i ∈ A)
    (s : Σ i : J, L.Formula (Fin (arity i) ⊕ (Fin r.fixedArity ⊕ Fin r.choiceArity)))
    (x : Fin (arity s.1) → Slots) (p : TypesOverModel L V Slots) :
    Formula.equivSentence ((parameterMap A).onFormula (r.formulaOver b ha hb s x)) ∈ p ↔
      arrayInstance s.2 x (Sum.elim r.fixed b) ∈ p := by
  have h := array_mem_iff_of_realize_iff
    (φ := (parameterMap A).onFormula (r.formulaOver b ha hb s x))
    (ψ := Formula.equivSentence.symm (arrayInstance s.2 x (Sum.elim r.fixed b)))
    (fun v ↦ (realize_parameterMap_onFormula _ _).trans <|
      (r.realizes_formulaOver b ha hb s x v).trans (realize_arrayInstance_symm _ _ _ _).symm) p
  rwa [Equiv.apply_symm_apply] at h

/-- A collection of selected restrictions whose parameters are in the base is itself
given by a partial type over the base. -/
theorem restrict_is_typeSpaceOver [Nonempty V] (terms : ∀ i : J, ℕ → Fin (arity i) → Slots)
    (K : Set (L[[A]].Formula Slots)) (C : Set (Sigma (requests (L := L) (V := V) terms).Choice))
    (hC : ∀ p ∈ C, (∀ i, p.1.fixed i ∈ A) ∧ ∀ i, p.2 i ∈ A) :
    ∃ K' : Set (L[[A]].Formula Slots),
      (requests terms).restrict (typeSpaceOver K) C = typeSpaceOver K' := by
  let f (p : C) (s : {s // s ∈ p.1.1.restrictions}) (t : ℕ) :=
    p.1.1.formulaOver p.1.2 (hC p.1 p.2).1 (hC p.1 p.2).2 s.1 (terms s.1.1 t)
  let F : Set (L[[A]].Formula Slots) := {φ | ∃ (p : C) (s : {s // s ∈ p.1.1.restrictions}) (t : ℕ),
    φ = f p s t}
  refine ⟨K ∪ F, ?_⟩
  ext p
  rw [(requests terms).mem_restrict]
  simp only [typeSpaceOver, mem_iInter, Theory.CompleteType.mem_typesWith_iff, mem_union]
  constructor
  · rintro ⟨hpK, hpC⟩ φ (hφ | hφ)
    · exact hpK φ hφ
    · rcases hφ with ⟨r, s, t, rfl⟩
      have hs : p ∈ arrays terms r.1.1 r.1.2 := hpC r.1 r.2
      simp only [arrays, mem_iInter, Theory.CompleteType.mem_typesWith_iff] at hs
      exact (r.1.1.mem_formulaOver_iff _ _ _ _ _ _).mpr (hs s.1 s.2 t)
  · intro hp
    refine ⟨fun φ hφ ↦ hp φ (Or.inl hφ), ?_⟩
    intro r hr
    change p ∈ arrays terms r.1 r.2
    simp only [arrays, mem_iInter, Theory.CompleteType.mem_typesWith_iff]
    intro s hs t
    exact (r.1.mem_formulaOver_iff _ (hC r hr).1 (hC r hr).2 _ _ _).mp
      (hp _ (Or.inr ⟨⟨r, hr⟩, ⟨s, hs⟩, t, rfl⟩))

end ArrayRequest

/-! ## Local type counts -/

namespace LocalTypes

variable {X : Type*} {Y : Type*} {P : Type*}

/-- The number of local types of a set of completions, in `ℕ∞`. -/
noncomputable def count (trace : X → Y) (K : Set X) : ℕ∞ :=
  (trace '' K).encard

theorem count_mono {trace : X → Y} :
    Monotone (count trace) := fun _ _ h ↦ encard_mono (image_mono h)

theorem count_union_le (trace : X → Y) (K S : Set X) :
    count trace (K ∪ S) ≤ count trace K + count trace S := by
  simp [count, image_union, encard_union_le]

/-- The possible positive answers of the completions. -/
def positiveAnswers (trace : X → P → Bool) (K : Set X) : Set P :=
  {c | ∃ x ∈ K, trace x c = true}

/-- For a finite local-type count, absence of a positive answer says that the
negative side already realizes the whole count. -/
theorem not_mem_positiveAnswers_iff_count (trace : X → P → Bool) {K : Set X}
    (hK : (trace '' K).Finite) (c : P) :
    c ∉ positiveAnswers trace K ↔ count trace {x ∈ K | trace x c = false} = count trace K := by
  constructor
  · intro hc
    congr 1
    ext x
    constructor
    · exact fun hx ↦ hx.1
    · intro hx
      refine ⟨hx, ?_⟩
      cases h : trace x c
      · rfl
      · exact (hc ⟨x, hx, h⟩).elim
  · intro hc
    have hsub : trace '' {x ∈ K | trace x c = false} ⊆ trace '' K :=
      image_mono (fun _ hx ↦ hx.1)
    have heq := hK.eq_of_subset_of_encard_le' hsub (le_of_eq hc.symm)
    rintro ⟨x, hx, hxc⟩
    have hx' : trace x ∈ trace '' {x ∈ K | trace x c = false} := by
      rw [heq]
      exact mem_image_of_mem _ hx
    obtain ⟨x', hx', hx'e⟩ := hx'
    have h := congr_fun hx'e c
    rw [hx'.2, hxc] at h
    contradiction

variable [TopologicalSpace X]

/-- Remove every test domain on which the local type count is finite. -/
def removeFinite (trace : X → Y) (U : Set (Set X)) (K : Set X) : Set X :=
  K ∩ (⋃₀ {B ∈ U | (trace '' (K ∩ B)).Finite})ᶜ

omit [TopologicalSpace X] in
theorem removeFinite_subset (trace : X → Y) (U : Set (Set X)) (K : Set X) :
    removeFinite trace U K ⊆ K :=
  inter_subset_left

theorem isClosed_removeFinite (trace : X → Y) (U : Set (Set X)) {K : Set X}
    (hU : ∀ B ∈ U, IsOpen B) (hK : IsClosed K) : IsClosed (removeFinite trace U K) :=
  hK.inter (isOpen_sUnion (fun B hB ↦ hU B hB.1)).isClosed_compl

/-- If a compact distinguished constraint has infinite local-type count, deleting all
test domains of finite count retains a completion satisfying that constraint. -/
theorem removeFinite_meets (trace : X → Y) (U : Set (Set X)) {K C : Set X}
    (hU : ∀ B ∈ U, IsOpen B) (hC : IsCompact (K ∩ C))
    (hinf : (trace '' (K ∩ C)).Infinite) :
    (removeFinite trace U K ∩ C).Nonempty := by
  classical
  let E := {B ∈ U | (trace '' (K ∩ B)).Finite}
  by_contra! hn
  have h_cov : K ∩ C ⊆ ⋃ B ∈ E, B := by
    intro x hx
    by_contra hxE
    have hxsubset : x ∈ (⋃₀ E)ᶜ := by simpa [sUnion_eq_biUnion] using hxE
    exact (not_nonempty_iff_eq_empty.mpr hn) ⟨x, ⟨hx.1, hxsubset⟩, hx.2⟩
  obtain ⟨F, hFE, hFf, hFC⟩ := hC.elim_finite_subcover_image (fun B hB ↦ hU B hB.1) h_cov
  have h_small : (⋃ B ∈ F, trace '' (K ∩ B)).Finite :=
    hFf.biUnion fun B hB ↦ (hFE hB).2
  have h_sub : trace '' (K ∩ C) ⊆ ⋃ B ∈ F, trace '' (K ∩ B) := by
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨B, hB⟩ := mem_iUnion.mp (hFC hx)
    obtain ⟨hBF, hxB⟩ := mem_iUnion.mp hB
    exact mem_iUnion.mpr ⟨B, mem_iUnion.mpr ⟨hBF, mem_image_of_mem _ ⟨hx.1, hxB⟩⟩⟩
  exact hinf (h_small.subset h_sub)

/-- The maximal partial type step. Once the constraints of finite count may be removed
without leaving the class of admissible partial types, minimality of its realization
space forces infinite count on each nonempty test. -/
theorem infinite_count_of_minimal (trace : X → Y) (U : Set (Set X))
    {K C : Set X} {Admissible : Set X → Prop}
    (hU : ∀ B ∈ U, IsOpen B) (hC : IsCompact (K ∩ C)) (hinf : (trace '' (K ∩ C)).Infinite)
    (hremove : Admissible (removeFinite trace U K))
    (hmin : ∀ K' ⊆ K, (K' ∩ C).Nonempty → Admissible K' → K' = K)
    (B : Set X) (hB : B ∈ U) (hBK : (K ∩ B).Nonempty) :
    (trace '' (K ∩ B)).Infinite := by
  have heq := hmin _ (removeFinite_subset _ _ _) (removeFinite_meets _ _ hU hC hinf) hremove
  intro hf
  obtain ⟨x, hx, hxB⟩ := hBK
  have hxK : x ∈ removeFinite trace U K := by rwa [heq]
  exact hxK.2 (mem_sUnion.mpr ⟨B, ⟨hB, hf⟩, hxB⟩)

/-- If every nonempty open set contains a split on named coordinates, no countable
family of possible definitions covers the space of local types. -/
theorem exists_avoiding_trace_definitions [BaireSpace X] [Nonempty X]
    {I : Type*} [Countable I] {Domain : I → Type*}
    (trace : (i : I) → X → Domain i → Bool) (g : (i : I) → Domain i → Bool)
    (hCl : ∀ i c e, IsClosed {x | trace i x c = e})
    (hSplit : ∀ i (B : Set X), IsOpen B → B.Nonempty →
      ∃ c x x', x ∈ B ∧ x' ∈ B ∧ trace i x c ≠ trace i x' c) :
    ∃ x : X, ∀ i, ∃ c, trace i x c ≠ g i c := by
  classical
  let E (i : I) := ⋂ c, {x | trace i x c = g i c}
  have hClosed (i : I) : IsClosed (E i) := isClosed_iInter fun c ↦ hCl i c _
  have hDense (i : I) : IsNowhereDense (E i) := by
    apply (hClosed i).isNowhereDense_iff.mpr
    by_contra! hne
    obtain ⟨c, x, x', hx, hx', hc⟩ := hSplit i _ isOpen_interior hne
    have hxEq : trace i x c = g i c := mem_iInter.mp (interior_subset hx : x ∈ E i) c
    have hx'Eq : trace i x' c = g i c := mem_iInter.mp (interior_subset hx' : x' ∈ E i) c
    exact hc (hxEq.trans hx'Eq.symm)
  have hUnion := interior_iUnion_of_isClosed hClosed hDense
  have hnot : (⋃ i, E i) ≠ Set.univ := by
    intro heq
    rw [heq, interior_univ] at hUnion
    exact univ_nonempty.ne_empty hUnion
  obtain ⟨x, hx⟩ := nonempty_compl.mpr hnot
  refine ⟨x, fun i ↦ ?_⟩
  by_contra! h
  exact hx (mem_iUnion.mpr ⟨i, mem_iInter.mpr h⟩)


omit [TopologicalSpace X] in
/-- Distinct local types on a finite list can be separated on a finite set of coordinates.
We use at most one coordinate for each ordered pair of distinct types. -/
theorem finite_separating_coordinates {n : ℕ} (f : Fin n → P → Bool) (hf : Function.Injective f) :
    ∃ F : Finset P, F.card ≤ n * n ∧ Function.Injective
      (fun i (c : F) ↦ f i c) := by
  classical
  let I := (Finset.univ : Finset (Fin n × Fin n)).filter (fun (i, j) ↦ i ≠ j)
  have h (p : I) : ∃ c, f p.1.1 c ≠ f p.1.2 c := by
    apply Function.ne_iff.mp
    exact fun hp ↦ (Finset.mem_filter.mp p.2).2 (hf hp)
  choose c hc using h
  let F : Finset P := I.attach.image c
  refine ⟨F, ((Finset.card_image_le).trans_eq Finset.card_attach).trans
    (by simpa [Fintype.card_prod] using Finset.card_filter_le (s := (Finset.univ :
      Finset (Fin n × Fin n))) (fun (i, j) ↦ i ≠ j)), ?_⟩
  intro i j hEq
  by_contra! hij
  let p : I := ⟨(i, j), by simp [I, hij]⟩
  have hp : c p ∈ F := Finset.mem_image_of_mem _ (Finset.mem_attach _ _)
  exact hc p (congr_fun hEq ⟨c p, hp⟩)

section Minimal

variable [CompactSpace X]

/-- Closed sets of parameters permitting a completion, the topological form of
Ind-definability used in the maximal partial type argument. -/
def ClosedAnswerSets {I : Type*} {Param : I → Type*} [∀ i, TopologicalSpace (Param i)]
    (test : ∀ i, Param i → Set X) (K : Set X) : Prop :=
  ∀ i, IsClosed {z | (K ∩ test i z).Nonempty}

private theorem meet_iInter_iff {ι : Type*} [Nonempty ι] (S : ι → Set X)
    (hS : ∀ i, IsClosed (S i)) (hdir : Directed (· ⊇ ·) S) {B : Set X} (hB : IsClosed B) :
    ((⋂ i, S i) ∩ B).Nonempty ↔ ∀ i, (S i ∩ B).Nonempty := by
  constructor
  · exact fun h i ↦ h.mono (inter_subset_inter_left _ (iInter_subset _ i))
  · intro h
    rw [iInter_inter]
    exact IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _
      (fun i j ↦ by
        obtain ⟨k, hki, hkj⟩ := hdir i j
        exact ⟨k, inter_subset_inter_left _ hki, inter_subset_inter_left _ hkj⟩)
      h (fun i ↦ ((hS i).inter hB).isCompact) (fun i ↦ (hS i).inter hB)

theorem closedAnswerSets_iInter {I : Type*} {Param : I → Type*}
    [∀ i, TopologicalSpace (Param i)] {test : ∀ i, Param i → Set X}
    (hTest : ∀ i z, IsClosed (test i z))
    {ι : Type*} [Nonempty ι] (S : ι → Set X) (hS : ∀ i, IsClosed (S i))
    (hdir : Directed (· ⊇ ·) S) (hA : ∀ i, ClosedAnswerSets test (S i)) :
    ClosedAnswerSets test (⋂ i, S i) := by
  intro i
  have heq : {z | ((⋂ j, S j) ∩ test i z).Nonempty} =
      ⋂ j, {z | (S j ∩ test i z).Nonempty} := by
    ext z
    simpa only [mem_ofPred, mem_iInter] using meet_iInter_iff S hS hdir (hTest i z)
  rw [heq]
  exact isClosed_iInter (fun j ↦ hA j i)

/-- A closed consistency class allowing a distinguished instance has a minimal such
closed subclass. In logical terminology this maximizes the partial type. -/
theorem exists_minimal_closedAnswerSets {I : Type*} {Param : I → Type*}
    [∀ i, TopologicalSpace (Param i)] (test : ∀ i, Param i → Set X)
    (hTest : ∀ i z, IsClosed (test i z)) {K C : Set X} (hK : IsClosed K) (hC : IsClosed C)
    (hA : ClosedAnswerSets test K) (hKC : (K ∩ C).Nonempty) :
    ∃ Z : Set X, Z ⊆ K ∧ IsClosed Z ∧ ClosedAnswerSets test Z ∧ (Z ∩ C).Nonempty ∧
      ∀ Z' ⊆ Z, IsClosed Z' → ClosedAnswerSets test Z' → (Z' ∩ C).Nonempty → Z' = Z := by
  let P := {Z : Set X | IsClosed Z ∧ ClosedAnswerSets test Z ∧ (Z ∩ C).Nonempty}
  have hpK : K ∈ P := ⟨hK, hA, hKC⟩
  have hChain (ℱ : Set (Set X)) (hℱ : ℱ ⊆ P) (hchain : IsChain (· ⊆ ·) ℱ)
      (hNon : ℱ.Nonempty) : ∃ ub ∈ P, ∀ Z ∈ ℱ, ub ⊆ Z := by
    have : Nonempty ℱ := hNon.to_subtype
    let S : ℱ → Set X := Subtype.val
    have hDir : Directed (· ⊇ ·) S := by
      intro i j
      rcases hchain.total i.2 j.2 with hij | hji
      · exact ⟨i, Subset.rfl, hij⟩
      · exact ⟨j, hji, Subset.rfl⟩
    have hClosed (i : ℱ) : IsClosed (S i) := (hℱ i.2).1
    have hCons (i : ℱ) : ClosedAnswerSets test (S i) := (hℱ i.2).2.1
    have hMeets (i : ℱ) : (S i ∩ C).Nonempty := (hℱ i.2).2.2
    refine ⟨⋂ i, S i, ⟨isClosed_iInter hClosed,
      closedAnswerSets_iInter hTest S hClosed hDir hCons,
      (meet_iInter_iff S hClosed hDir hC).mpr hMeets⟩, ?_⟩
    exact fun Z hZ ↦ iInter_subset S ⟨Z, hZ⟩
  obtain ⟨Z, hZK, hZ⟩ := zorn_superset_nonempty P hChain K hpK
  refine ⟨Z, hZK, hZ.prop.1, hZ.prop.2.1, hZ.prop.2.2, ?_⟩
  intro Z' hZ'Z hClosed hCons hMeet
  exact hZ'Z.antisymm (hZ.2 ⟨hClosed, hCons, hMeet⟩ hZ'Z)

end Minimal

section FiniteCover

private theorem ncard_fin_iUnion_le {n k : ℕ} (C : Fin n → Set Y)
    (hFin : ∀ i, (C i).Finite) (h : ∀ i, (C i).ncard ≤ k) :
    (⋃ i, C i).ncard ≤ n * k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iUnion_fin_add_one_eq_iUnion_succ, Nat.succ_mul]
    exact (Set.ncard_union_le _ _).trans <| (Nat.add_le_add (h 0)
      (ih (C ∘ Fin.succ) (fun i ↦ hFin i.succ) (fun i ↦ h i.succ))).trans_eq (Nat.add_comm ..)

omit [TopologicalSpace X] in
/-- A family of local-type sets covered by a fixed finite union gives only finitely
many distinct sets of positive answers. A cover of five domains gives the bound
`2 ^ (5 * k)` when each domain has at most `k` local types. -/
theorem positiveAnswers_ncard_le_of_cover {I : Type*} {n k : ℕ}
    (trace : X → P → Bool) (Z : I → Set X) (C : Fin n → Set X)
    (hCover : ∀ i, Z i ⊆ ⋃ j, C j)
    (hFin : ∀ j, (trace '' C j).Finite) (hN : ∀ j, (trace '' C j).ncard ≤ k) :
    (Set.range (fun i ↦ positiveAnswers trace (Z i))).Finite ∧
      (Set.range (fun i ↦ positiveAnswers trace (Z i))).ncard ≤ 2 ^ (n * k) := by
  let S := ⋃ j, trace '' C j
  let answer (D : Set (P → Bool)) := {c | ∃ g ∈ D, g c = true}
  have hSF : S.Finite := Set.finite_iUnion hFin
  have hU : Set.range (fun i ↦ positiveAnswers trace (Z i)) ⊆ answer '' 𝒫 S := by
    rintro _ ⟨i, rfl⟩
    refine ⟨trace '' Z i, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hCover i hx)
      exact mem_iUnion.mpr ⟨j, mem_image_of_mem _ hj⟩
    · ext c
      change (∃ g ∈ trace '' Z i, g c = true) ↔ _
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, hc⟩
        exact ⟨x, hx, hc⟩
      · rintro ⟨x, hx, hc⟩
        exact ⟨trace x, mem_image_of_mem _ hx, hc⟩
  have hC' := hSF.powerset.image answer
  refine ⟨hC'.subset hU, (Set.ncard_le_ncard hU hC').trans ?_⟩
  calc
    (answer '' 𝒫 S).ncard ≤ (𝒫 S).ncard := Set.ncard_image_le hSF.powerset
    _ = 2 ^ S.ncard := Set.ncard_powerset S hSF
    _ ≤ 2 ^ (n * k) := Nat.pow_le_pow_right (by decide) (ncard_fin_iUnion_le _ hFin hN)

end FiniteCover
end LocalTypes

/-! ## Ind-definable partial types -/

section IndDefinability

variable [Nonempty V]

/-- The clopen set of array types containing a formula instance. -/
def parameterCondition {β : Type*} (φ : L[[A]].Formula (β ⊕ Slots)) (b : β → V) :
    Set (TypesOverModel L V Slots) :=
  (L[[V]].completeTheory V).typesWith (Formula.equivSentence (parameterInstance φ b))

/-- The syntactic form of Ind-definability. An inconsistent instance remains inconsistent
on a neighborhood given by a formula over the base. -/
def IndDefinable (A : Set V) (K : Set (TypesOverModel L V Slots)) : Prop :=
  ∀ {β : Type} (φ : L[[A]].Formula (β ⊕ Slots)) (b : β → V),
    Disjoint K (parameterCondition φ b) →
      ∃ δ : L[[A]].Formula β, δ.Realize b ∧
        ∀ b', δ.Realize b' → Disjoint K (parameterCondition φ b')

theorem indDefinable_typeSpaceOver (S : Set (L[[A]].Formula Slots)) :
    IndDefinable A (typeSpaceOver S) :=
  fun φ b hp ↦ inconsistent_typeSpaceOver_neighborhood S φ b hp

/-- A family of generators has an open condition on parameters if each generator
belongs to the family throughout a first-order neighborhood over the base. -/
def OpenGeneratorFamily (A : Set V) (G : Set (L[[V]].Formula Slots)) : Prop :=
  ∀ g ∈ G, ∃ (n : ℕ) (φ : L[[A]].Formula (Fin n ⊕ Slots))
    (b : Fin n → V) (δ : L[[A]].Formula (Fin n)),
    g = parameterInstance φ b ∧ δ.Realize b ∧ ∀ b', δ.Realize b' → parameterInstance φ b' ∈ G

/-- Remove all completions that satisfy some forbidden instance. -/
def excludeGenerators (K : Set (TypesOverModel L V Slots)) (G : Set (L[[V]].Formula Slots)) :
    Set (TypesOverModel L V Slots) :=
  K ∩ ⋂ g ∈ G, ((L[[V]].completeTheory V).typesWith (Formula.equivSentence g))ᶜ

/-- Formation of a negated finite conjunction commutes with truth in the type. -/
private theorem mem_conjunction_with_negations {ι : Type*} [Finite ι]
    (φ : L[[V]].Formula Slots) (f : ι → L[[V]].Formula Slots)
    (χ : L[[V]].Formula Slots)
    (h : ∀ x : Slots → V, χ.Realize x ↔ φ.Realize x ∧ ∀ i, ¬(f i).Realize x)
    (p : TypesOverModel L V Slots) :
    Formula.equivSentence χ ∈ p ↔ Formula.equivSentence φ ∈ p ∧
      ∀ i, Formula.equivSentence (f i) ∉ p := by
  let ψ : L[[V]].Formula Slots := φ ⊓ BoundedFormula.iInf (fun i ↦ (f i).not)
  have hreal (x : Slots → V) : ψ.Realize x ↔ φ.Realize x ∧ ∀ i, ¬(f i).Realize x := by
    dsimp only [ψ]
    rw [FirstOrder.Language.Formula.realize_inf]
    exact and_congr_right fun _ ↦ (FirstOrder.Language.Formula.realize_iInf (f := fun i ↦
      (f i).not)).trans <| forall_congr' fun _ ↦ FirstOrder.Language.Formula.realize_not
  rw [array_mem_iff_of_realize_iff (fun x ↦ (h x).trans (hreal x).symm)]
  obtain ⟨N, v, hv⟩ := Theory.exists_modelType_is_realized_in _ p
  rw [← hv]
  simp only [Theory.CompleteType.formula_mem_typeOf]
  dsimp only [ψ]
  rw [FirstOrder.Language.Formula.realize_inf]
  exact and_congr_right fun _ ↦ (FirstOrder.Language.Formula.realize_iInf (f := fun i ↦
    (f i).not)).trans <| forall_congr' fun _ ↦ FirstOrder.Language.Formula.realize_not

/-- Adding exclusions with an open condition on their parameters preserves
Ind-definability. The proof uses one finite family of exclusions and existentially
quantifies the parameters witnessing its inconsistency. -/
theorem indDefinable_excludeGenerators {K : Set (TypesOverModel L V Slots)}
    (hKl : IsClosed K) (hK : IndDefinable A K)
    {G : Set (L[[V]].Formula Slots)} (hG : OpenGeneratorFamily A G) :
    IndDefinable A (excludeGenerators K G) := by
  classical
  intro β φ b hb
  let T := L[[V]].completeTheory V
  let U (g : G) := (T.typesWith (Formula.equivSentence g.1))ᶜ
  have hC : IsClosed (parameterCondition φ b) := CompleteType.isClosed_typesWith _
  have hKb : IsCompact (K ∩ parameterCondition φ b) := (hKl.inter hC).isCompact
  have hdis : Disjoint (K ∩ parameterCondition φ b) (⋂ g, U g) := by
    apply disjoint_left.mpr
    rintro p ⟨hpK, hpφ⟩ hpG
    exact disjoint_left.mp hb ⟨hpK, mem_iInter.mpr fun g ↦ mem_iInter.mpr fun hg ↦
      mem_iInter.mp hpG ⟨g, hg⟩⟩ hpφ
  obtain ⟨F, hF⟩ := hKb.elim_finite_subfamily_closed U
    (fun g ↦ (CompleteType.isOpen_typesWith _).isClosed_compl) hdis
  let m := Fintype.card F
  let e : Fin m ≃ F := (Fintype.equivFin F).symm
  have hGen (i : Fin m) := hG (e i).1.1 (e i).1.2
  choose n θ a δ heq hδ hOpen using hGen
  let γ := Σ i : Fin m, Fin (n i)
  let pair (i : Fin m) (j : Fin (n i)) : γ := ⟨i, j⟩
  let a₀ : γ → V := fun i ↦ a i.1 i.2
  let φ' : L[[A]].Formula ((β ⊕ γ) ⊕ Slots) :=
    φ.relabel (Sum.map Sum.inl id)
  let θ' (i : Fin m) : L[[A]].Formula ((β ⊕ γ) ⊕ Slots) :=
    (θ i).relabel (Sum.map (Sum.inr ∘ pair i) id)
  let χ : L[[A]].Formula ((β ⊕ γ) ⊕ Slots) :=
    φ' ⊓ BoundedFormula.iInf (fun i ↦ (θ' i).not)
  have hc (b₁ : β → V) (a₁ : γ → V) (p : TypesOverModel L V Slots) :
      p ∈ parameterCondition χ (Sum.elim b₁ a₁) ↔ p ∈ parameterCondition φ b₁ ∧
        ∀ i, p ∉ parameterCondition (θ i) (a₁ ∘ pair i) := by
    apply mem_conjunction_with_negations
    intro x
    rw [realize_parameterInstance]
    dsimp only [χ]
    rw [FirstOrder.Language.Formula.realize_inf]
    apply and_congr
    · dsimp only [φ']
      rw [FirstOrder.Language.Formula.realize_relabel, realize_parameterInstance]
      have hmap : Sum.elim (Sum.elim b₁ a₁) x ∘ Sum.map Sum.inl id = Sum.elim b₁ x := by
        funext j
        cases j <;> rfl
      rw [hmap]
    · exact (FirstOrder.Language.Formula.realize_iInf (f := fun i ↦
        (θ' i).not)).trans <| forall_congr' fun i ↦ by
          dsimp only [θ']
          rw [FirstOrder.Language.Formula.realize_not, FirstOrder.Language.Formula.realize_relabel,
            realize_parameterInstance]
          have hmap : Sum.elim (Sum.elim b₁ a₁) x ∘ Sum.map (Sum.inr ∘ pair i) id =
              Sum.elim (a₁ ∘ pair i) x := by
            funext j
            cases j <;> rfl
          rw [hmap]
  have hχ : Disjoint K (parameterCondition χ (Sum.elim b a₀)) := by
    apply disjoint_left.mpr
    intro p hpK hpχ
    obtain ⟨hpφ, hpθ⟩ := (hc b a₀ p).mp hpχ
    refine disjoint_left.mp hF ⟨hpK, hpφ⟩ <| mem_iInter.mpr fun g ↦
      mem_iInter.mpr fun hg ↦ ?_
    obtain ⟨i, hi⟩ := e.surjective ⟨g, hg⟩
    specialize hpθ i
    have hh : (e i).1.1 = g.1 := congrArg (fun v : F ↦ v.1.1) hi
    change p ∉ T.typesWith (Formula.equivSentence g.1)
    rwa [← hh, heq i]
  obtain ⟨η, hη, hηdis⟩ := hK χ (Sum.elim b a₀) hχ
  let η' : L[[A]].Formula (β ⊕ γ) := η ⊓ BoundedFormula.iInf (fun i : Fin m ↦
    (δ i).relabel (Sum.inr ∘ pair i))
  have hη' (b₁ : β → V) (a₁ : γ → V) :
      η'.Realize (Sum.elim b₁ a₁) ↔ η.Realize (Sum.elim b₁ a₁) ∧
        ∀ i, (δ i).Realize (a₁ ∘ pair i) := by
    dsimp only [η']
    rw [FirstOrder.Language.Formula.realize_inf]
    exact and_congr_right fun _ ↦ (FirstOrder.Language.Formula.realize_iInf
      (f := fun i : Fin m ↦ (δ i).relabel (Sum.inr ∘ pair i))).trans <|
      forall_congr' fun i ↦ FirstOrder.Language.Formula.realize_relabel
  refine ⟨Formula.existsRight η', (Formula.realize_existsRight η' b).mpr
    ⟨a₀, (hη' b a₀).mpr ⟨hη, hδ⟩⟩, ?_⟩
  intro b₁ h
  obtain ⟨a₁, ha₁⟩ := (Formula.realize_existsRight η' b₁).mp h
  obtain ⟨hη₁, hδ₁⟩ := (hη' b₁ a₁).mp ha₁
  apply disjoint_left.mpr
  rintro p ⟨hpK, hpG⟩ hpφ
  refine disjoint_left.mp (hηdis (Sum.elim b₁ a₁) hη₁) hpK ((hc b₁ a₁ p).mpr ⟨hpφ, ?_⟩)
  exact fun i ↦ mem_iInter.mp (mem_iInter.mp hpG _) (hOpen i _ (hδ₁ i))


/-- Finite satisfiability of a parameter tuple over a fixed row in the base. -/
def ParametersFinitelySatisfiable {α β : Type*} (A : Set V) (a : α → V) (b : β → V) : Prop :=
  ∀ ϑ : L[[A]].Formula (β ⊕ α), ϑ.Realize (Sum.elim b a) →
    ∃ b' : β → V, (∀ i, b' i ∈ A) ∧ ϑ.Realize (Sum.elim b' a)

/-- Combining two requirements as in (3.1). The first requirement holds at the row
(a) and the parameter tuple (b) is finitely satisfiable over (a) in the base.
The second requirement can be imposed alone. Ind-definability allows both requirements
to be imposed simultaneously. -/
theorem combine_heir_requirements {α β : Type} {K : Set (TypesOverModel L V α)}
    (hK : IndDefinable A K) (a : α → V) (b : β → V)
    (hFS : ParametersFinitelySatisfiable (L := L) A a b)
    (θ : L[[A]].Formula (β ⊕ α)) (ψ : L[[A]].Formula (α ⊕ α))
    (hθ : θ.Realize (Sum.elim b a))
    (hbase : ∀ b' : β → V, (∀ i, b' i ∈ A) → θ.Realize (Sum.elim b' a) →
      K ⊆ parameterCondition θ b')
    (hψ : (K ∩ parameterCondition ψ a).Nonempty) :
    (K ∩ parameterCondition θ b ∩ parameterCondition ψ a).Nonempty := by
  classical
  let χ : L[[A]].Formula ((β ⊕ α) ⊕ α) :=
    θ.relabel (Sum.map Sum.inl id) ⊓ ψ.relabel (Sum.map Sum.inr id)
  have hχ (b' : β → V) (p : TypesOverModel L V α) :
      p ∈ parameterCondition χ (Sum.elim b' a) ↔
        p ∈ parameterCondition θ b' ∧ p ∈ parameterCondition ψ a := by
    have hreal (v : α → V) :
        (parameterInstance χ (Sum.elim b' a)).Realize v ↔
          (parameterInstance θ b').Realize v ∧ (parameterInstance ψ a).Realize v := by
      dsimp only [χ]
      rw [realize_parameterInstance, FirstOrder.Language.Formula.realize_inf]
      apply and_congr <;> rw [FirstOrder.Language.Formula.realize_relabel, realize_parameterInstance]
      · have hmap : Sum.elim (Sum.elim b' a) v ∘ Sum.map Sum.inl id = Sum.elim b' v := by
          funext i
          cases i <;> rfl
        rw [hmap]
      · have hmap : Sum.elim (Sum.elim b' a) v ∘ Sum.map Sum.inr id = Sum.elim a v := by
          funext i
          cases i <;> rfl
        rw [hmap]
    rw [parameterCondition, Theory.CompleteType.mem_typesWith_iff]
    rw [array_mem_iff_of_realize_iff (ψ := parameterInstance θ b' ⊓ parameterInstance ψ a)
      (fun x ↦ (hreal x).trans FirstOrder.Language.Formula.realize_inf.symm)]
    obtain ⟨N, v, hv⟩ := Theory.exists_modelType_is_realized_in _ p
    rw [← hv]
    simp only [parameterCondition, Theory.CompleteType.mem_typesWith_iff,
      Theory.CompleteType.formula_mem_typeOf, FirstOrder.Language.Formula.realize_inf]
  by_contra! hf
  have hd : Disjoint K (parameterCondition χ (Sum.elim b a)) := by
    apply disjoint_left.mpr
    intro p hp hχp
    obtain ⟨hθp, hψp⟩ := (hχ b p).mp hχp
    exact (not_nonempty_iff_eq_empty.mpr hf) ⟨p, ⟨hp, hθp⟩, hψp⟩
  obtain ⟨δ, hδ, hδ'⟩ := hK χ (Sum.elim b a) hd
  obtain ⟨b', hb', hboth⟩ := hFS (δ ⊓ θ)
    (FirstOrder.Language.Formula.realize_inf.mpr ⟨hδ, hθ⟩)
  obtain ⟨hδb, hθb⟩ := FirstOrder.Language.Formula.realize_inf.mp hboth
  obtain ⟨p, hpK, hpψ⟩ := hψ
  exact disjoint_left.mp (hδ' (Sum.elim b' a) hδb) hpK <|
    (hχ b' p).mpr ⟨hbase b' hb' hθb hpK, hpψ⟩


/-- An existential request in the language naming the base is witnessed in the base
by elementarity. -/
theorem exists_named_formula_in_base (M : L.ElementarySubstructure V)
    {β : Type*} (φ : L[[(M : Set V)]].Formula β) (b : β → V) (h : φ.Realize b) :
    ∃ b' : β → V, (∀ i, b' i ∈ M) ∧ φ.Realize b' := by
  have : Nonempty M := inferInstance
  let ψ : L.Formula ((M : Set V) ⊕ β) := BoundedFormula.constantsVarsEquiv φ
  have hreal : ψ.Realize (Sum.elim (Subtype.val : M → V) b) :=
    (BoundedFormula.realize_constantsVarsEquiv (φ := φ) (xs := default)).mpr h
  have hV : (Formula.existsRight ψ).Realize (Subtype.val : M → V) :=
    (Formula.realize_existsRight ψ _).mpr ⟨b, hreal⟩
  have hM : (Formula.existsRight ψ).Realize (id : M → M) :=
    (M.subtype.map_formula _ _).mp hV
  obtain ⟨w, hw⟩ := (Formula.realize_existsRight ψ (id : M → M)).mp hM
  refine ⟨Subtype.val ∘ w, fun i ↦ (w i).2, ?_⟩
  have hwV := (M.subtype.map_formula ψ (Sum.elim (id : M → M) w)).mpr hw
  have heq : (M.subtype : M → V) ∘ Sum.elim id w =
      Sum.elim (Subtype.val : M → V) (Subtype.val ∘ w) := by
    funext i
    cases i <;> rfl
  rw [heq] at hwV
  exact (BoundedFormula.realize_constantsVarsEquiv (φ := φ)
    (v := Subtype.val ∘ w) (xs := default)).mp hwV

/-- If the two possible-answer predicates are both definable over the base and the
completions agree on every column tuple from the base, they give only one local type. -/
theorem unique_trace_of_definable_answers (M : L.ElementarySubstructure V)
    {X : Type*} {β : Type*}
    (trace : X → (β → V) → Bool) (K : Set X)
    (pos neg : L[[(M : Set V)]].Formula β)
    (hPos : ∀ c, pos.Realize c ↔ ∃ x ∈ K, trace x c = true)
    (hNeg : ∀ c, neg.Realize c ↔ ∃ x ∈ K, trace x c = false)
    (hBase : ∀ c : β → V, (∀ i, c i ∈ M) → ∀ x ∈ K, ∀ y ∈ K, trace x c = trace y c) :
    ∀ x ∈ K, ∀ y ∈ K, trace x = trace y := by
  intro x hx y hy
  funext c
  have hsep : ¬((pos ⊓ neg : L[[(M : Set V)]].Formula β).Realize c) := by
    intro hc
    obtain ⟨c', hBaseC, hC⟩ := exists_named_formula_in_base M _ _ hc
    obtain ⟨hP, hN⟩ := FirstOrder.Language.Formula.realize_inf.mp hC
    obtain ⟨v, hvK, hv⟩ := (hPos _).mp hP
    obtain ⟨w, hwK, hw⟩ := (hNeg _).mp hN
    have h := hBase c' hBaseC v hvK w hwK
    rw [hv, hw] at h
    contradiction
  cases hxC : trace x c <;> cases hyC : trace y c
  · rfl
  · exact (hsep (FirstOrder.Language.Formula.realize_inf.mpr
      ⟨(hPos _).mpr ⟨y, hy, hyC⟩, (hNeg _).mpr ⟨x, hx, hxC⟩⟩)).elim
  · exact (hsep (FirstOrder.Language.Formula.realize_inf.mpr
      ⟨(hPos _).mpr ⟨x, hx, hxC⟩, (hNeg _).mpr ⟨y, hy, hyC⟩⟩)).elim
  · rfl


omit [Nonempty V] in
/-- The syntactic Ind-definability condition is preserved by decreasing intersections
of nonempty chains of closed spaces of completions. -/
theorem indDefinable_iInter {ι : Type*} [Nonempty ι]
    (S : ι → Set (TypesOverModel L V Slots)) (hS : ∀ i, IsClosed (S i))
    (hdir : Directed (· ⊇ ·) S) (hInd : ∀ i, IndDefinable A (S i)) :
    IndDefinable A (⋂ i, S i) := by
  intro β φ b hdis
  have hc : IsClosed (parameterCondition φ b) := CompleteType.isClosed_typesWith _
  obtain ⟨i, hi⟩ := hc.isCompact.elim_directed_family_closed S hS hdis.symm hdir
  obtain ⟨δ, hδ, hd⟩ := hInd i φ b hi.symm
  exact ⟨δ, hδ, fun b' hb' ↦ (hd b' hb').mono_left (iInter_subset _ i)⟩

omit [Nonempty V] in
/-- An Ind-definable closed partial type extending initial data can be chosen maximal
subject to consistency with a fixed closed condition. -/
theorem exists_maximal_indDefinable {K C : Set (TypesOverModel L V Slots)}
    (hK : IsClosed K) (hC : IsClosed C) (hInd : IndDefinable A K) (hKC : (K ∩ C).Nonempty) :
    ∃ Z ⊆ K, IsClosed Z ∧ IndDefinable A Z ∧ (Z ∩ C).Nonempty ∧
      ∀ Z' ⊆ Z, IsClosed Z' → IndDefinable A Z' → (Z' ∩ C).Nonempty → Z' = Z := by
  let P := {Z : Set (TypesOverModel L V Slots) | IsClosed Z ∧ IndDefinable A Z ∧ (Z ∩ C).Nonempty}
  have hpK : K ∈ P := ⟨hK, hInd, hKC⟩
  have hChain (ℱ : Set (Set (TypesOverModel L V Slots))) (hℱ : ℱ ⊆ P)
      (hchain : IsChain (· ⊆ ·) ℱ) (hNon : ℱ.Nonempty) :
      ∃ ub ∈ P, ∀ Z ∈ ℱ, ub ⊆ Z := by
    have : Nonempty ℱ := hNon.to_subtype
    let S : ℱ → Set (TypesOverModel L V Slots) := Subtype.val
    have hDir : Directed (· ⊇ ·) S := by
      intro i j
      rcases hchain.total i.2 j.2 with hij | hji
      · exact ⟨i, Subset.rfl, hij⟩
      · exact ⟨j, hji, Subset.rfl⟩
    have hClosed (i : ℱ) : IsClosed (S i) := (hℱ i.2).1
    have hCons (i : ℱ) : IndDefinable A (S i) := (hℱ i.2).2.1
    have hMeets (i : ℱ) : (S i ∩ C).Nonempty := (hℱ i.2).2.2
    refine ⟨⋂ i, S i, ⟨isClosed_iInter hClosed, indDefinable_iInter S hClosed hDir hCons,
      (LocalTypes.meet_iInter_iff S hClosed hDir hC).mpr hMeets⟩, ?_⟩
    exact fun Z hZ ↦ iInter_subset S ⟨Z, hZ⟩
  obtain ⟨Z, hZK, hZ⟩ := zorn_superset_nonempty P hChain K hpK
  refine ⟨Z, hZK, hZ.prop.1, hZ.prop.2.1, hZ.prop.2.2, ?_⟩
  intro Z' hZ'Z hClosed hCons hMeet
  exact hZ'Z.antisymm (hZ.2 ⟨hClosed, hCons, hMeet⟩ hZ'Z)

/-- The forbidden positive instances in the largest Ind-definable heir type. -/
def heirGenerators (A : Set V) (a : Slots → V) : Set (L[[V]].Formula Slots) :=
  {g | ∃ (n : ℕ) (φ : L[[A]].Formula (Fin n ⊕ Slots)) (b : Fin n → V),
    g = parameterInstance φ b ∧
    ∀ b' : Fin n → V, (∀ i, b' i ∈ A) → ¬φ.Realize (Sum.elim b' a)}

/-- The space of global heirs of the type of a tuple over the base. -/
def globalHeirs (A : Set V) (a : Slots → V) : Set (TypesOverModel L V Slots) :=
  excludeGenerators Set.univ (heirGenerators A a)

omit [Nonempty V] in
theorem isClosed_globalHeirs (A : Set V) (a : Slots → V) :
    IsClosed (globalHeirs (L := L) A a) :=
  isClosed_univ.inter (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    (CompleteType.isOpen_typesWith _).isClosed_compl)

theorem indDefinable_globalHeirs (A : Set V) (a : Slots → V) :
    IndDefinable A (globalHeirs (L := L) A a) := by
  apply indDefinable_excludeGenerators isClosed_univ
  · intro β φ b h
    have hn : ¬(Formula.existsRight φ).Realize b := by
      intro hb
      obtain ⟨v, hv⟩ := (Formula.realize_existsRight φ b).mp hb
      exact disjoint_left.mp h (Set.mem_univ _) (Theory.CompleteType.formula_mem_typeOf.mpr
        ((realize_parameterInstance _ _ _).mpr hv))
    refine ⟨(Formula.existsRight φ).not, FirstOrder.Language.Formula.realize_not.mpr hn, ?_⟩
    intro b' hb'
    apply disjoint_left.mpr
    intro p _ hp
    obtain ⟨v, hv⟩ := exists_array_realization hp
    exact FirstOrder.Language.Formula.realize_not.mp hb'
      ((Formula.realize_existsRight φ b').mpr ⟨v, (realize_parameterInstance _ _ _).mp hv⟩)
  · rintro g ⟨n, φ, b, heq, h⟩
    exact ⟨n, φ, b, ⊤, heq, FirstOrder.Language.Formula.realize_top.mpr trivial, fun b' _ ↦
      ⟨n, φ, b', rfl, h⟩⟩

omit [Nonempty V] in
/-- A global heir is characterized by reflection of its positive instances to the base. -/
theorem mem_globalHeirs_iff (A : Set V) (a : Slots → V) (p : TypesOverModel L V Slots) :
    p ∈ globalHeirs (L := L) A a ↔
      ∀ (n : ℕ) (φ : L[[A]].Formula (Fin n ⊕ Slots)) (b : Fin n → V),
        p ∈ parameterCondition φ b →
          ∃ b' : Fin n → V, (∀ i, b' i ∈ A) ∧ φ.Realize (Sum.elim b' a) := by
  classical
  simp only [globalHeirs, excludeGenerators, mem_inter_iff, mem_univ, mem_iInter, true_and]
  constructor
  · intro hp n φ b hb
    by_contra! h
    exact hp _ ⟨n, φ, b, rfl, h⟩ hb
  · rintro h _ ⟨n, φ, b, rfl, hf⟩ hp
    obtain ⟨b', hb'A, hb'⟩ := h n φ b hp
    exact hf b' hb'A hb'


/-- The defining exclusions of the heir partial type are jointly consistent over an
elementary submodel. -/
theorem globalHeirs_nonempty (M : L.ElementarySubstructure V) (a : Slots → V) :
    (globalHeirs (L := L) (M : Set V) a).Nonempty := by
  classical
  let T := L[[V]].completeTheory V
  let G := heirGenerators (L := L) (M : Set V) a
  let U (g : G) := (T.typesWith (Formula.equivSentence g.1))ᶜ
  by_contra! bad
  have hdis : Disjoint Set.univ (⋂ g, U g) := by
    rw [disjoint_iff_inter_eq_empty]
    have hEq : (⋂ g, U g) = ⋂ g ∈ G, (T.typesWith (Formula.equivSentence g))ᶜ := by
      ext p
      simp [U]
    simpa [hEq, globalHeirs, excludeGenerators, G] using bad
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subfamily_closed U
    (fun _ ↦ (CompleteType.isOpen_typesWith _).isClosed_compl) hdis
  let m := Fintype.card F
  let e : Fin m ≃ F := (Fintype.equivFin F).symm
  have hG (i : Fin m) := (e i).1.2
  choose n φ b heq hforbid using hG
  let β := Σ i : Fin m, Fin (n i)
  let pair (i : Fin m) (j : Fin (n i)) : β := ⟨i, j⟩
  let b₀ : β → V := fun i ↦ b i.1 i.2
  let ψ (i : Fin m) : L[[(M : Set V)]].Formula (β ⊕ Slots) :=
    (φ i).relabel (Sum.map (pair i) id)
  let χ : L[[(M : Set V)]].Formula (β ⊕ Slots) :=
    BoundedFormula.iInf (fun i ↦ (ψ i).not)
  have hχ (b' : β → V) (x : Slots → V) :
      χ.Realize (Sum.elim b' x) ↔ ∀ i, ¬(φ i).Realize (Sum.elim (b' ∘ pair i) x) := by
    exact (FirstOrder.Language.Formula.realize_iInf (f := fun i ↦ (ψ i).not)).trans <|
      forall_congr' fun i ↦ by
        dsimp only [ψ]
        rw [FirstOrder.Language.Formula.realize_not, FirstOrder.Language.Formula.realize_relabel]
        have hmap : Sum.elim b' x ∘ Sum.map (pair i) id = Sum.elim (b' ∘ pair i) x := by
          funext j
          cases j <;> rfl
        rw [hmap]
  let δ := (Formula.existsRight χ).not
  have hδ : δ.Realize b₀ := by
    apply FirstOrder.Language.Formula.realize_not.mpr
    intro hw
    obtain ⟨x, hx⟩ := (Formula.realize_existsRight χ b₀).mp hw
    let p := T.typeOf x
    apply disjoint_left.mp hF (Set.mem_univ p)
    refine mem_iInter.mpr fun g ↦ mem_iInter.mpr fun hg ↦ ?_
    obtain ⟨i, hi⟩ := e.surjective ⟨g, hg⟩
    have hh : (e i).1.1 = g.1 := congrArg (fun u : F ↦ u.1.1) hi
    change Formula.equivSentence g.1 ∉ p
    rw [← hh, heq i]
    exact fun hn ↦ (hχ b₀ x).mp hx i
      ((realize_parameterInstance _ _ _).mp
        (Theory.CompleteType.formula_mem_typeOf.mp hn))
  obtain ⟨b', hb', hδ'⟩ := exists_named_formula_in_base M δ b₀ hδ
  have hx : χ.Realize (Sum.elim b' a) :=
    (hχ b' a).mpr fun i ↦ hforbid i (b' ∘ pair i) fun j ↦ hb' (pair i j)
  exact FirstOrder.Language.Formula.realize_not.mp hδ'
    ((Formula.realize_existsRight χ b').mpr ⟨a, hx⟩)


/-! ## Projection of type-definable conditions -/

/-- Every complete tuple type over the parameter set is realized in the ambient model. -/
def RealizesTypesOver (A : Set V) (ι : Type*) : Prop :=
  ∀ p : (L[[A]].completeTheory V).CompleteType ι,
    ∃ c : ι → V, (L[[A]].completeTheory V).typeOf c = p

/-- Substitute a tuple admitted as named parameters in a larger base. -/
def parameterInstanceIn {A B : Set V} {β γ : Type*} (hAB : A ⊆ B)
    (φ : L[[A]].Formula (β ⊕ γ)) (b : β → B) : L[[B]].Formula γ :=
  ((L.lhomWithConstantsMap (Set.inclusion hAB)).onFormula φ).subst
    (Sum.elim (fun i ↦ (L.con (b i)).term) Term.var)

omit [Nonempty V] in
@[simp] theorem realize_parameterInstanceIn {A B : Set V} {β γ : Type*} (hAB : A ⊆ B)
    (φ : L[[A]].Formula (β ⊕ γ)) (b : β → B) (x : γ → V) :
    (parameterInstanceIn hAB φ b).Realize x ↔ φ.Realize (Sum.elim (Subtype.val ∘ b) x) := by
  unfold parameterInstanceIn
  change BoundedFormula.Realize _ _ _ ↔ _
  rw [BoundedFormula.realize_subst, ← FirstOrder.Language.Formula.Realize, LHom.realize_onFormula]
  have heq :
      (fun a ↦ Term.realize x (Sum.elim (fun i ↦ (L.con (b i)).term) Term.var a)) =
        Sum.elim (Subtype.val ∘ b) x := by
    funext i
    cases i <;> rfl
  rw [heq]

/-- A cover by instances over a fixed tuple has a finite subcover when the
corresponding complete tuple types are all realized. -/
theorem finite_cover_of_realizesTypes {β γ : Type*} (b : β → V)
    (hSat : RealizesTypesOver (L := L) (A ∪ Set.range b) γ)
    (G : Set (L[[A]].Formula (β ⊕ γ)))
    (hCover : ∀ c : γ → V, ∃ δ ∈ G, δ.Realize (Sum.elim b c)) :
    ∃ F : Finset G, ∀ c : γ → V, ∃ δ : F, δ.1.1.Realize (Sum.elim b c) := by
  let B := A ∪ Set.range b
  let T := L[[B]].completeTheory V
  let bB : β → B := fun i ↦ ⟨b i, Or.inr (mem_range_self i)⟩
  let lift (δ : G) := parameterInstanceIn (B := B) subset_union_left δ.1 bB
  let U (δ : G) := T.typesWith (Formula.equivSentence (lift δ))
  have hCov : (Set.univ : Set (T.CompleteType γ)) ⊆ ⋃ δ, U δ := by
    intro p _
    obtain ⟨c, hc⟩ := hSat p
    obtain ⟨δ, hδG, hδ⟩ := hCover c
    refine mem_iUnion.mpr ⟨⟨δ, hδG⟩, ?_⟩
    rw [← hc]
    exact Theory.CompleteType.formula_mem_typeOf.mpr
      ((realize_parameterInstanceIn _ _ _ _).mpr hδ)
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover U
    (fun _ ↦ CompleteType.isOpen_typesWith _) hCov
  refine ⟨F, ?_⟩
  intro c
  obtain ⟨δ, hδ⟩ := mem_iUnion.mp (hF (Set.mem_univ (T.typeOf c)))
  obtain ⟨hδF, hc⟩ := mem_iUnion.mp hδ
  exact ⟨⟨δ, hδF⟩, (realize_parameterInstanceIn _ _ _ _).mp
    (Theory.CompleteType.formula_mem_typeOf.mp hc)⟩

/-- Failure of a joint pattern based on an extra tuple has an open condition on the
fixed parameters. This is the projection step for finite local-type counts. -/
theorem no_joint_pattern_neighborhood {β γ : Type} {I : Type*}
    {K : Set (TypesOverModel L V Slots)} (hInd : IndDefinable A K)
    (b : β → V) (hSat : RealizesTypesOver (L := L) (A ∪ Set.range b) γ)
    (pattern : I → L[[A]].Formula ((β ⊕ γ) ⊕ Slots))
    (hMissing : ∀ c : γ → V, ∃ i, Disjoint K (parameterCondition (pattern i) (Sum.elim b c))) :
    ∃ δ : L[[A]].Formula β, δ.Realize b ∧
      ∀ b', δ.Realize b' → ∀ c : γ → V,
        ∃ i, Disjoint K (parameterCondition (pattern i) (Sum.elim b' c)) := by
  classical
  let G : Set (L[[A]].Formula (β ⊕ γ)) :=
    {η | ∃ i : I, ∀ d : β ⊕ γ → V, η.Realize d → Disjoint K (parameterCondition (pattern i) d)}
  have hCover (c : γ → V) : ∃ η ∈ G, η.Realize (Sum.elim b c) := by
    obtain ⟨i, hi⟩ := hMissing c
    obtain ⟨η, hη, hηi⟩ := hInd (pattern i) (Sum.elim b c) hi
    exact ⟨η, ⟨i, hηi⟩, hη⟩
  obtain ⟨F, hF⟩ := finite_cover_of_realizesTypes b hSat G hCover
  let η : L[[A]].Formula (β ⊕ γ) := BoundedFormula.iInf (fun i : F ↦ (i.1.1).not)
  let δ := (Formula.existsRight η).not
  have hδ (b' : β → V) :
      δ.Realize b' ↔ ∀ c : γ → V, ∃ i : F, i.1.1.Realize (Sum.elim b' c) := by
    dsimp only [δ]
    rw [FirstOrder.Language.Formula.realize_not, Formula.realize_existsRight]
    push Not
    apply forall_congr'
    intro c
    have hη : η.Realize (Sum.elim b' c) ↔
        ∀ i : F, ¬i.1.1.Realize (Sum.elim b' c) :=
      (FirstOrder.Language.Formula.realize_iInf (f := fun i : F ↦ (i.1.1).not)).trans <|
        forall_congr' fun _ ↦ FirstOrder.Language.Formula.realize_not
    rw [hη]
    push Not
    rfl
  refine ⟨δ, (hδ b).mpr hF, ?_⟩
  intro b' hb' c
  obtain ⟨i, hi⟩ := (hδ b').mp hb' c
  obtain ⟨j, hj⟩ := i.1.2
  exact ⟨j, hj _ hi⟩


/-- The Boolean trace of a complete type with respect to a fixed formula. -/
noncomputable def formulaTrace {σ : Type*} (R : L[[A]].Formula (σ ⊕ Slots))
    (p : TypesOverModel L V Slots) (c : σ → V) : Bool :=
  @decide (p ∈ parameterCondition R c) (Classical.propDecidable _)

omit [Nonempty V] in
@[simp] theorem formulaTrace_eq_true {σ : Type*} (R : L[[A]].Formula (σ ⊕ Slots))
    (p : TypesOverModel L V Slots) (c : σ → V) :
    formulaTrace R p c = true ↔ p ∈ parameterCondition R c := by
  classical
  simp [formulaTrace]

omit [Nonempty V] in
@[simp] theorem formulaTrace_eq_false {σ : Type*} (R : L[[A]].Formula (σ ⊕ Slots))
    (p : TypesOverModel L V Slots) (c : σ → V) :
    formulaTrace R p c = false ↔ p ∉ parameterCondition R c := by
  classical
  simp [formulaTrace]

/-- Having fewer than a specified number of distinct local types is an open
condition on the parameters of a formula, in a sufficiently saturated model. -/
theorem finite_local_count_neighborhood {β σ : Type}
    {K : Set (TypesOverModel L V Slots)} (hInd : IndDefinable A K)
    (Z : L[[A]].Formula (β ⊕ Slots)) (R : L[[A]].Formula (σ ⊕ Slots))
    (n : ℕ) (b : β → V)
    (hSat : RealizesTypesOver (L := L) (A ∪ Set.range b) ((Fin n × Fin n) × σ))
    (h : (formulaTrace R '' (K ∩ parameterCondition Z b)).encard < n) :
    ∃ δ : L[[A]].Formula β, δ.Realize b ∧ ∀ c, δ.Realize c →
      (formulaTrace R '' (K ∩ parameterCondition Z c)).encard < n := by
  classical
  let pairs := Fin n × Fin n
  let γ := pairs × σ
  let Word := {w : Fin n → pairs → Bool // Function.Injective w}
  let ζ : L[[A]].Formula ((β ⊕ γ) ⊕ Slots) := Z.relabel (Sum.map Sum.inl id)
  let ψ (j : pairs) : L[[A]].Formula ((β ⊕ γ) ⊕ Slots) :=
    R.relabel (Sum.map (fun s ↦ Sum.inr (j, s)) id)
  let test (w : Word) (i : Fin n) (j : pairs) : L[[A]].Formula ((β ⊕ γ) ⊕ Slots) :=
    if w.1 i j then ψ j else (ψ j).not
  let pattern (w : Word) (i : Fin n) : L[[A]].Formula ((β ⊕ γ) ⊕ Slots) :=
    ζ ⊓ BoundedFormula.iInf (test w i)
  have hpat (w : Word) (i : Fin n) (c : β → V) (d : γ → V) (p : TypesOverModel L V Slots) :
      p ∈ parameterCondition (pattern w i) (Sum.elim c d) ↔
        p ∈ parameterCondition Z c ∧ ∀ j : pairs, formulaTrace R p (fun s ↦ d (j, s)) = w.1 i j := by
    let rb (j : pairs) := parameterInstance R (fun s ↦ d (j, s))
    let tb (j : pairs) : L[[V]].Formula Slots := if w.1 i j then rb j else (rb j).not
    let χ : L[[V]].Formula Slots := parameterInstance Z c ⊓ BoundedFormula.iInf tb
    have hZ (x : Slots → V) :
        ζ.Realize (Sum.elim (Sum.elim c d) x) ↔ (parameterInstance Z c).Realize x := by
      dsimp only [ζ]
      rw [FirstOrder.Language.Formula.realize_relabel, realize_parameterInstance]
      have heq : Sum.elim (Sum.elim c d) x ∘ Sum.map Sum.inl id = Sum.elim c x := by
        funext h
        cases h <;> rfl
      rw [heq]
    have hR (j : pairs) (x : Slots → V) :
        (ψ j).Realize (Sum.elim (Sum.elim c d) x) ↔ (rb j).Realize x := by
      dsimp only [ψ, rb]
      rw [FirstOrder.Language.Formula.realize_relabel, realize_parameterInstance]
      have heq : Sum.elim (Sum.elim c d) x ∘ Sum.map (fun s ↦ Sum.inr (j, s)) id =
          Sum.elim (fun s ↦ d (j, s)) x := by
        funext h
        cases h <;> rfl
      rw [heq]
    have htest (j : pairs) (x : Slots → V) :
        (test w i j).Realize (Sum.elim (Sum.elim c d) x) ↔ (tb j).Realize x := by
      cases he : w.1 i j <;> simp [test, tb, he, hR j x, FirstOrder.Language.Formula.realize_not]
    have hreal (x : Slots → V) :
        (parameterInstance (pattern w i) (Sum.elim c d)).Realize x ↔ χ.Realize x := by
      rw [realize_parameterInstance]
      dsimp only [pattern, χ]
      rw [FirstOrder.Language.Formula.realize_inf, FirstOrder.Language.Formula.realize_inf]
      exact and_congr (hZ x) <| (FirstOrder.Language.Formula.realize_iInf (f := test w i)).trans <|
        (forall_congr' fun j ↦ htest j x).trans FirstOrder.Language.Formula.realize_iInf.symm
    change Formula.equivSentence _ ∈ p ↔ _
    rw [array_mem_iff_of_realize_iff hreal p]
    have hχ : Formula.equivSentence χ ∈ p ↔ p ∈ parameterCondition Z c ∧
        ∀ j : pairs, Formula.equivSentence (tb j) ∈ p := by
      obtain ⟨N, v, hv⟩ := Theory.exists_modelType_is_realized_in _ p
      rw [← hv]
      simp only [parameterCondition, Theory.CompleteType.mem_typesWith_iff,
        Theory.CompleteType.formula_mem_typeOf, χ]
      rw [FirstOrder.Language.Formula.realize_inf]
      exact and_congr_right fun _ ↦ FirstOrder.Language.Formula.realize_iInf (f := tb)
    rw [hχ]
    apply and_congr_right
    intro _
    apply forall_congr'
    intro j
    have hn : Formula.equivSentence ((rb j).not) ∈ p ↔ Formula.equivSentence (rb j) ∉ p := by
      obtain ⟨N, v, hv⟩ := Theory.exists_modelType_is_realized_in _ p
      rw [← hv]
      simp only [Theory.CompleteType.formula_mem_typeOf, FirstOrder.Language.Formula.realize_not]
    cases he : w.1 i j <;> simp [tb, rb, he, parameterCondition, ← hn]
  have hchar (c : β → V) :
      (n : ℕ∞) ≤ (formulaTrace R '' (K ∩ parameterCondition Z c)).encard ↔
        ∃ (w : Word) (d : γ → V), ∀ i, (K ∩ parameterCondition (pattern w i) (Sum.elim c d)).Nonempty := by
    rw [Set.le_encard_iff_exists_fin_injective]
    constructor
    · rintro ⟨f, hfK, hf⟩
      choose p hp heq using hfK
      have hdiff (j : pairs) : ∃ u : σ → V, j.1 ≠ j.2 → f j.1 u ≠ f j.2 u := by
        by_cases hne : j.1 = j.2
        · exact ⟨fun _ ↦ Classical.choice ‹Nonempty V›, fun h ↦ (h hne).elim⟩
        · obtain ⟨u, hu⟩ := Function.ne_iff.mp (fun he ↦ hne (hf he))
          exact ⟨u, fun _ ↦ hu⟩
      choose u hu using hdiff
      let d : γ → V := fun j ↦ u j.1 j.2
      let w : Fin n → pairs → Bool := fun i j ↦ f i (u j)
      have hw : Function.Injective w := fun i i' he ↦ by
        by_contra! hne
        exact hu (i, i') hne (congr_fun he (i, i'))
      exact ⟨⟨w, hw⟩, d, fun i ↦ ⟨p i, (hp i).1, (hpat _ _ _ _ _).mpr ⟨(hp i).2,
        fun j ↦ congr_fun (heq i) (u j)⟩⟩⟩
    · rintro ⟨w, d, hd⟩
      choose p hp using hd
      refine ⟨fun i ↦ formulaTrace R (p i), ?_, ?_⟩
      · exact fun i ↦ mem_image_of_mem _ ⟨(hp i).1, ((hpat _ _ _ _ _).mp (hp i).2).1⟩
      · intro i i' he
        apply w.2
        funext j
        rw [← ((hpat _ _ _ _ _).mp (hp i).2).2 j, ← ((hpat _ _ _ _ _).mp (hp i').2).2 j]
        exact congr_fun he _
  have hMissing (w : Word) (d : γ → V) :
      ∃ i, Disjoint K (parameterCondition (pattern w i) (Sum.elim b d)) := by
    by_contra! hneg
    exact h.not_ge ((hchar b).mpr ⟨w, d, fun i ↦ (not_disjoint_iff_nonempty_inter.mp (hneg i))⟩)
  have hδ (w : Word) := no_joint_pattern_neighborhood hInd b hSat (pattern w) (hMissing w)
  choose δ hδb hδ' using hδ
  let η : L[[A]].Formula β := BoundedFormula.iInf δ
  refine ⟨η, FirstOrder.Language.Formula.realize_iInf.mpr hδb, ?_⟩
  intro c hc
  apply lt_of_not_ge
  intro hge
  obtain ⟨w, d, hd⟩ := (hchar c).mp hge
  have hδc : (δ w).Realize c := FirstOrder.Language.Formula.realize_iInf.mp hc w
  obtain ⟨i, hi⟩ := hδ' w c hδc d
  exact (not_disjoint_iff_nonempty_inter.mpr (hd i)) hi


/-- The instances with a finite number of local types for the formula `R`. -/
def finiteCountGenerators {σ : Type} (K : Set (TypesOverModel L V Slots))
    (R : L[[A]].Formula (σ ⊕ Slots)) : Set (L[[V]].Formula Slots) :=
  {g | ∃ (n : ℕ) (φ : L[[A]].Formula (Fin n ⊕ Slots)) (b : Fin n → V),
    g = parameterInstance φ b ∧ (formulaTrace R '' (K ∩ parameterCondition φ b)).Finite}

theorem openGeneratorFamily_finiteCount {σ : Type} {K : Set (TypesOverModel L V Slots)}
    (R : L[[A]].Formula (σ ⊕ Slots)) (hInd : IndDefinable A K)
    (hSat : ∀ (d n : ℕ) (b : Fin d → V),
      RealizesTypesOver (L := L) (A ∪ Set.range b) ((Fin n × Fin n) × σ)) :
    OpenGeneratorFamily A (finiteCountGenerators K R) := by
  rintro g ⟨d, φ, b, rfl, hF⟩
  obtain ⟨m, hm⟩ := hF.exists_encard_eq_coe
  have hlt : (formulaTrace R '' (K ∩ parameterCondition φ b)).encard < ((m + 1 : ℕ) : ℕ∞) := by
    rw [hm]
    exact_mod_cast Nat.lt_succ_self m
  obtain ⟨δ, hb, hδ⟩ := finite_local_count_neighborhood hInd φ R (m + 1) b (hSat d (m + 1) b) hlt
  exact ⟨d, φ, b, δ, rfl, hb, fun b' hb' ↦
    ⟨d, φ, b', rfl, Set.encard_lt_top_iff.mp ((hδ b' hb').trans_le le_top)⟩⟩

/-- The infinite-count part of the maximal Ind-definable partial type argument.
The saturation assumptions only concern the finite arrays of parameters used to
separate finitely many local types. -/
theorem infinite_count_of_maximal_indDefinable {σ : Type}
    {K C : Set (TypesOverModel L V Slots)} (R : L[[A]].Formula (σ ⊕ Slots))
    (hKl : IsClosed K) (hCl : IsClosed C) (hInd : IndDefinable A K)
    (hMax : ∀ Z ⊆ K, IsClosed Z → IndDefinable A Z → (Z ∩ C).Nonempty → Z = K)
    (hSat : ∀ (d n : ℕ) (b : Fin d → V),
      RealizesTypesOver (L := L) (A ∪ Set.range b) ((Fin n × Fin n) × σ))
    (hinf : (formulaTrace R '' (K ∩ C)).Infinite)
    {d : ℕ} (φ : L[[A]].Formula (Fin d ⊕ Slots)) (b : Fin d → V)
    (hCons : (K ∩ parameterCondition φ b).Nonempty) :
    (formulaTrace R '' (K ∩ parameterCondition φ b)).Infinite := by
  let U : Set (Set (TypesOverModel L V Slots)) :=
    {B | ∃ (d : ℕ) (ψ : L[[A]].Formula (Fin d ⊕ Slots)) (c : Fin d → V),
      B = parameterCondition ψ c}
  have hU : ∀ B ∈ U, IsOpen B := by
    rintro B ⟨d, ψ, c, rfl⟩
    exact CompleteType.isOpen_typesWith _
  have hEq : LocalTypes.removeFinite (formulaTrace R) U K =
      excludeGenerators K (finiteCountGenerators K R) := by
    ext p
    simp only [LocalTypes.removeFinite, excludeGenerators, mem_inter_iff, mem_compl_iff,
      mem_sUnion, mem_ofPred, mem_iInter]
    apply and_congr_right
    intro _
    constructor
    · intro h g hg hp
      rcases hg with ⟨n, ψ, c, rfl, hf⟩
      exact h ⟨parameterCondition ψ c, ⟨⟨n, ψ, c, rfl⟩, hf⟩, hp⟩
    · intro h
      rintro ⟨B, ⟨⟨n, ψ, c, rfl⟩, hf⟩, hp⟩
      exact h _ ⟨n, ψ, c, rfl, hf⟩ hp
  refine LocalTypes.infinite_count_of_minimal (formulaTrace R) U
    (Admissible := fun Z ↦ IsClosed Z ∧ IndDefinable A Z) hU (hKl.inter hCl).isCompact
    hinf ?_ (fun Z hZ hMeet hZ' ↦ hMax Z hZ hZ'.1 hZ'.2 hMeet)
    (parameterCondition φ b) ⟨d, φ, b, rfl⟩ hCons
  change IsClosed (LocalTypes.removeFinite (formulaTrace R) U K) ∧
    IndDefinable A (LocalTypes.removeFinite (formulaTrace R) U K)
  refine ⟨LocalTypes.isClosed_removeFinite _ _ hU hKl, ?_⟩
  rw [hEq]
  exact indDefinable_excludeGenerators hKl hInd (openGeneratorFamily_finiteCount R hInd hSat)

end IndDefinability
end NIPOrders
