module
public import NIPOrders.Heirs

/-! Coheirs as limits of realized types. -/

namespace NIPOrders
@[expose] public section

open Set FirstOrder FirstOrder.Language FirstOrder.Language.Theory

universe u v w s
variable {L : Language.{u,v}} {V : Type w} [L.Structure V] [Nonempty V] {α : Type s}

/-- The closure, in the space of types over the ambient model, of the types
of tuples from A. -/
def coheirs (A : Set V) : Set (TypesOverModel L V α) :=
  closure {p | ∃ a : α → V, (∀ i, a i ∈ A) ∧ p = (L[[V]].completeTheory V).typeOf a}

/-- Membership in the closure is exactly finite satisfiability in A.
Conjunctions are themselves formulas in the displayed criterion. -/
theorem mem_coheirs_iff {A : Set V} {p : TypesOverModel L V α} :
    p ∈ coheirs A ↔ ∀ φ : L[[V]].Formula α, Formula.equivSentence φ ∈ p →
      ∃ a : α → V, (∀ i, a i ∈ A) ∧ φ.Realize a := by
  let T := L[[V]].completeTheory V
  rw [coheirs, CompleteType.isTopologicalBasis_range_typesWith.mem_closure_iff]
  constructor
  · intro hp φ hφ
    obtain ⟨q, hq, a, ha, rfl⟩ := hp (T.typesWith (Formula.equivSentence φ))
      ⟨_, rfl⟩ hφ
    exact ⟨a, ha, CompleteType.formula_mem_typeOf.mp hq⟩
  · rintro hp U ⟨s, rfl⟩ hs
    obtain ⟨a, ha, har⟩ := hp (Formula.equivSentence.symm s) (by simpa using hs)
    exact ⟨T.typeOf a, CompleteType.mem_typeOf.mpr har, a, ha, rfl⟩

/-- A family of formulas over the ambient model whose every finite part
is realized in the base extends to a coheir. -/
theorem exists_coheir_of_finite_prescriptions (A : Set V) (S : Set (L[[V]].Formula α))
    (h : ∀ F : Finset S, ∃ a : α → V, (∀ i, a i ∈ A) ∧ ∀ φ ∈ F, φ.val.Realize a) :
    ∃ p ∈ coheirs (L := L) (α := α) A, ∀ φ ∈ S, Formula.equivSentence φ ∈ p := by
  classical
  let T := L[[V]].completeTheory V
  let : CompactSpace (T.CompleteType α) := compactSpace_completeType
  let K (F : Finset S) : Set (T.CompleteType α) :=
    coheirs A ∩ ⋂ f ∈ F, T.typesWith (Formula.equivSentence f.val)
  have hclosed (F : Finset S) : IsClosed (K F) :=
    isClosed_closure.inter (isClosed_iInter fun φ => isClosed_iInter fun _ =>
      CompleteType.isClosed_typesWith _)
  have hdir : Directed (· ⊇ ·) K := by
    intro F G
    refine ⟨F ∪ G, ?_, ?_⟩ <;> intro q hq
    · exact ⟨hq.1, mem_iInter₂.mpr fun φ hφ => mem_iInter₂.mp hq.2 φ (Finset.mem_union_left _ hφ)⟩
    · exact ⟨hq.1, mem_iInter₂.mpr fun φ hφ => mem_iInter₂.mp hq.2 φ (Finset.mem_union_right _ hφ)⟩
  have hnon (F : Finset S) : (K F).Nonempty := by
    obtain ⟨b, hb, hform⟩ := h F
    exact ⟨T.typeOf b, subset_closure ⟨b, hb, rfl⟩,
      mem_iInter₂.mpr fun f hf => CompleteType.formula_mem_typeOf.mpr (hform f hf)⟩
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    K hdir hnon (fun F => (hclosed F).isCompact) hclosed
  exact ⟨p, (mem_iInter.mp hp ∅).1, fun φ hφ =>
    mem_iInter₂.mp (mem_iInter.mp hp {⟨φ, hφ⟩}).2 ⟨φ, hφ⟩ (Finset.mem_singleton_self _)⟩


/-- Every type over an elementary submodel extends to a coheir over the
ambient model. The type over the base is specified by a tuple in the
ambient model. -/
theorem exists_coheir_agreeing_over_base (M : L.ElementarySubstructure V) (a : α → V) :
    ∃ p ∈ coheirs (L := L) (α := α) (M : Set V),
      ∀ φ : L[[(M : Set V)]].Formula α, φ.Realize a →
        Formula.equivSentence ((parameterMap (M : Set V)).onFormula φ) ∈ p := by
  classical
  let B := {φ : L[[(M : Set V)]].Formula α | φ.Realize a}
  let S := (fun f : B => (parameterMap (M : Set V)).onFormula f.val) '' Set.univ
  have hS (F : Finset S) :
      ∃ b : α → V, (∀ i, b i ∈ M) ∧ ∀ φ ∈ F, φ.val.Realize b := by
    have hpre (s : S) :
        ∃ f : B, (parameterMap (M : Set V)).onFormula f.val = s.val := by
      obtain ⟨f, _, hf⟩ := s.property
      exact ⟨f, hf⟩
    choose pre hpre using hpre
    let conjunction := Formula.iInf (fun f : F => (pre f.val).val)
    have ha : conjunction.Realize a :=
      Formula.realize_iInf.mpr fun f => (pre f.val).property
    obtain ⟨b, hb, hconj⟩ := exists_named_formula_in_base M conjunction a ha
    refine ⟨b, hb, fun f hf => ?_⟩
    rw [← hpre f]
    exact (realize_parameterMap_onFormula _ _).mpr (Formula.realize_iInf.mp hconj ⟨f, hf⟩)
  obtain ⟨p, hp, hall⟩ := exists_coheir_of_finite_prescriptions (M : Set V) S hS
  exact ⟨p, hp, fun φ hφ => hall _ ⟨⟨φ, hφ⟩, Set.mem_univ _, rfl⟩⟩

/-- A finitely satisfiable type cannot distinguish two parameter instances
that agree on every tuple from the base. In particular this applies when
the two parameter tuples have the same type over the base. -/
theorem coheir_same_answer_on_base_equivalent_instances {A : Set V}
    {p : TypesOverModel L V α} (hp : p ∈ coheirs A) {β : Type*}
    (φ : L[[A]].Formula (β ⊕ α)) (b c : β → V)
    (h : ∀ a : α → V, (∀ i, a i ∈ A) →
      (φ.Realize (Sum.elim b a) ↔ φ.Realize (Sum.elim c a))) :
    Formula.equivSentence (parameterInstance φ b) ∈ p ↔
      Formula.equivSentence (parameterInstance φ c) ∈ p := by
  have contradiction_of_opposite (b c : β → V)
      (hb : Formula.equivSentence (parameterInstance φ b) ∈ p)
      (hc : Formula.equivSentence (parameterInstance φ c) ∉ p)
      (he : ∀ a : α → V, (∀ i, a i ∈ A) →
        (φ.Realize (Sum.elim b a) ↔ φ.Realize (Sum.elim c a))) : False := by
    let T := L[[V]].completeTheory V
    obtain ⟨N, v, hv⟩ := Theory.exists_modelType_is_realized_in T p
    let ψ := parameterInstance φ b ⊓ (parameterInstance φ c).not
    have hm : Formula.equivSentence ψ ∈ p := by
      rw [← hv] at hb hc ⊢
      simp only [ψ, Theory.CompleteType.formula_mem_typeOf, Formula.realize_inf,
        Formula.realize_not] at hb hc ⊢
      exact ⟨hb, hc⟩
    obtain ⟨x, hx, hψ⟩ := (mem_coheirs_iff.mp hp) ψ hm
    obtain ⟨h₁, h₂⟩ := Formula.realize_inf.mp hψ
    exact (Formula.realize_not.mp h₂) ((realize_parameterInstance _ _ _).mpr
      ((he x hx).mp ((realize_parameterInstance _ _ _).mp h₁)))
  classical
  exact ⟨fun hb => by_contra fun hc => contradiction_of_opposite b c hb hc h,
    fun hc => by_contra fun hb => contradiction_of_opposite c b hc hb (fun a ha => (h a ha).symm)⟩


end
end NIPOrders
