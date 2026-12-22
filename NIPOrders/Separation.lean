module
public import NIPOrders.Coheirs

/-! Separating closed sets in a Stone space by a formula. -/

namespace NIPOrders
public section
open Set FirstOrder FirstOrder.Language FirstOrder.Language.Theory

universe u v w
variable {L : Language.{u,v}} {T : L.Theory} {α : Type w}

/-- A compact subset of a Stone space inside an open set is contained in one
basic clopen set inside that open set. -/
theorem exists_formula_neighborhood {K U : Set (T.CompleteType α)}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ φ : L.Formula α, K ⊆ T.typesWith (Formula.equivSentence φ) ∧
      T.typesWith (Formula.equivSentence φ) ⊆ U := by
  classical
  let F := {φ : L.Formula α | T.typesWith (Formula.equivSentence φ) ⊆ U}
  have hcover : K ⊆ ⋃ f ∈ F, T.typesWith (Formula.equivSentence f) := by
    intro p hp
    obtain ⟨V, ⟨s, rfl⟩, hpV, hVU⟩ :=
      CompleteType.isTopologicalBasis_range_typesWith.exists_subset_of_mem_open (hKU hp) hU
    rw [mem_iUnion₂]
    refine ⟨Formula.equivSentence.symm s, ?_, ?_⟩
    · simpa only [F, mem_ofPred_eq, Equiv.apply_symm_apply] using hVU
    · simpa only [Equiv.apply_symm_apply] using hpV
  obtain ⟨G, hGF, hfin, hKG⟩ := hK.elim_finite_subcover_image
    (fun f _ => CompleteType.isOpen_typesWith (Formula.equivSentence f)) hcover
  let : Finite G := hfin.to_subtype
  let φ : L.Formula α := Formula.iSup (fun f : G => f.val)
  have hφ : T.typesWith (Formula.equivSentence φ) =
      ⋃ f ∈ G, T.typesWith (Formula.equivSentence f) := by
    ext p
    obtain ⟨N, a, rfl⟩ := Theory.exists_modelType_is_realized_in T p
    simp only [φ, CompleteType.mem_typesWith_iff, CompleteType.formula_mem_typeOf,
      Formula.realize_iSup, mem_iUnion₂, Subtype.exists]
  exact ⟨φ, hφ.symm ▸ hKG, by
    rw [hφ]
    exact iUnion₂_subset (fun f hf => hGF hf)⟩

/-- A single formula separates two disjoint closed sets of complete types. -/
theorem exists_formula_separator {K J : Set (T.CompleteType α)}
    (hK : IsClosed K) (hJ : IsClosed J) (hdisj : Disjoint K J) :
    ∃ φ : L.Formula α, K ⊆ T.typesWith (Formula.equivSentence φ) ∧
      Disjoint (T.typesWith (Formula.equivSentence φ)) J := by
  let : CompactSpace (T.CompleteType α) := compactSpace_completeType
  obtain ⟨φ, h₁, h₂⟩ := exists_formula_neighborhood hK.isCompact hJ.isOpen_compl
    (disjoint_left.mp hdisj)
  exact ⟨φ, h₁, disjoint_left.mpr h₂⟩

/-- If no formula separates the two parts of a trace, their closures meet.
At a point of intersection each finite condition in the type is realized
with each answer. -/
theorem exists_type_in_both_closures_of_no_separator {positive negative : Set (T.CompleteType α)}
    (h : ∀ φ : L.Formula α,
      ¬ (positive ⊆ T.typesWith (Formula.equivSentence φ) ∧
        Disjoint (T.typesWith (Formula.equivSentence φ)) negative)) :
    ∃ p : T.CompleteType α, (∀ φ : L.Formula α, Formula.equivSentence φ ∈ p →
      (T.typesWith (Formula.equivSentence φ) ∩ positive).Nonempty ∧
      (T.typesWith (Formula.equivSentence φ) ∩ negative).Nonempty) := by
  have hmeet : (closure positive ∩ closure negative).Nonempty := by
    by_contra! hm
    obtain ⟨φ, hp, hn⟩ := exists_formula_separator isClosed_closure isClosed_closure
      (Set.disjoint_iff_inter_eq_empty.mpr hm)
    exact h φ ⟨subset_closure.trans hp, hn.mono_right subset_closure⟩
  obtain ⟨p, hp, hn⟩ := hmeet
  refine ⟨p, fun φ hφ => ?_⟩
  let U := T.typesWith (Formula.equivSentence φ)
  have hU : U ∈ Set.range (T.typesWith (α := α)) := ⟨_, rfl⟩
  exact ⟨(CompleteType.isTopologicalBasis_range_typesWith.mem_closure_iff.mp hp) U hU hφ,
    (CompleteType.isTopologicalBasis_range_typesWith.mem_closure_iff.mp hn) U hU hφ⟩


/-- A nondefinable trace on the base yields two coheirs with the same type
over the base and opposite answers at the fixed row. -/
theorem opposite_coheirs_of_nondefinable_trace
    {V : Type*} [L.Structure V] [Nonempty V]
    {β : Type*} (A : Set V) (R : L[[V]].Formula β)
    (h : ¬ ∃ θ : L[[A]].Formula β, ∀ b : β → V, (∀ i, b i ∈ A) →
      (θ.Realize b ↔ R.Realize b)) :
    ∃ (q : (L[[A]].completeTheory V).CompleteType β)
      (p₀ p₁ : TypesOverModel L V β), p₀ ∈ coheirs A ∧ p₁ ∈ coheirs A ∧
      Formula.equivSentence R.not ∈ p₀ ∧ Formula.equivSentence R ∈ p₁ ∧
      ∀ θ : L[[A]].Formula β, Formula.equivSentence θ ∈ q →
        Formula.equivSentence ((parameterMap A).onFormula θ) ∈ p₀ ∧
        Formula.equivSentence ((parameterMap A).onFormula θ) ∈ p₁ := by
  classical
  let T := L[[A]].completeTheory V
  let P := {q : T.CompleteType β | ∃ b : β → V,
    (∀ i, b i ∈ A) ∧ R.Realize b ∧ q = T.typeOf b}
  let N := {q : T.CompleteType β | ∃ b : β → V,
    (∀ i, b i ∈ A) ∧ ¬ R.Realize b ∧ q = T.typeOf b}
  have hsep (θ : L[[A]].Formula β) :
      ¬ (P ⊆ T.typesWith (Formula.equivSentence θ) ∧
        Disjoint (T.typesWith (Formula.equivSentence θ)) N) := by
    intro ⟨hp, hn⟩
    apply h
    refine ⟨θ, fun b hb => ⟨?_, ?_⟩⟩
    · intro hbθ
      by_contra hbR
      exact disjoint_left.mp hn (CompleteType.formula_mem_typeOf.mpr hbθ) ⟨b, hb, hbR, rfl⟩
    · intro hbR
      exact CompleteType.formula_mem_typeOf.mp (hp ⟨b, hb, hbR, rfl⟩)
  obtain ⟨q, hq⟩ := exists_type_in_both_closures_of_no_separator hsep
  let Q := {θ : L[[A]].Formula β | Formula.equivSentence θ ∈ q}
  let lift (θ : Q) := (parameterMap A).onFormula θ.val
  have make (e : Bool) :
      ∃ p ∈ coheirs (L := L) (α := β) A,
        Formula.equivSentence (if e then R else R.not) ∈ p ∧
        ∀ θ : Q, Formula.equivSentence (lift θ) ∈ p := by
    let sign := if e then R else R.not
    let S := insert sign (Set.range lift)
    have hfin (F : Finset S) :
        ∃ b : β → V, (∀ i, b i ∈ A) ∧ ∀ f ∈ F, f.val.Realize b := by
      have lifted (f : S) : f.val = sign ∨ ∃ θ : Q, lift θ = f.val := f.property
      let QF := {f : F // f.val.val ≠ sign}
      have chooseθ (f : QF) : ∃ θ : Q, lift θ = f.val.val.val :=
        (lifted f.val.val).resolve_left f.property
      choose origin horigin using chooseθ
      let conjunction := Formula.iInf (fun f : QF => (origin f).val)
      have hmem : Formula.equivSentence conjunction ∈ q := by
        obtain ⟨W, v, hv⟩ := Theory.exists_modelType_is_realized_in _ q
        rw [← hv]
        apply CompleteType.formula_mem_typeOf.mpr
        apply Formula.realize_iInf.mpr
        intro f
        have hf : Formula.equivSentence (origin f).val ∈ q := (origin f).property
        rw [← hv] at hf
        exact CompleteType.formula_mem_typeOf.mp hf
      have hb : ∃ b : β → V, (∀ i, b i ∈ A) ∧ sign.Realize b ∧ conjunction.Realize b := by
        cases e
        · obtain ⟨z, hz, b, hb, hr, rfl⟩ := (hq conjunction hmem).2
          exact ⟨b, hb, Formula.realize_not.mpr hr, CompleteType.formula_mem_typeOf.mp hz⟩
        · obtain ⟨z, hz, b, hb, hr, rfl⟩ := (hq conjunction hmem).1
          exact ⟨b, hb, hr, CompleteType.formula_mem_typeOf.mp hz⟩
      obtain ⟨b, hbA, hbSign, hbConj⟩ := hb
      refine ⟨b, hbA, fun f hf => ?_⟩
      by_cases hfs : f.val = sign
      · exact hfs ▸ hbSign
      · let g : QF := ⟨⟨f, hf⟩, hfs⟩
        have hv := (realize_parameterMap_onFormula _ _).mpr (Formula.realize_iInf.mp hbConj g)
        exact horigin g ▸ hv
    obtain ⟨p, hp, hpS⟩ := exists_coheir_of_finite_prescriptions A S hfin
    exact ⟨p, hp, hpS sign (mem_insert _ _), fun θ => hpS _ (mem_insert_of_mem _ ⟨θ, rfl⟩)⟩
  obtain ⟨p₀, h₀, hf₀, hq₀⟩ := make false
  obtain ⟨p₁, h₁, hf₁, hq₁⟩ := make true
  exact ⟨q, p₀, p₁, h₀, h₁, hf₀, hf₁, fun θ hθ => ⟨hq₀ ⟨θ, hθ⟩, hq₁ ⟨θ, hθ⟩⟩⟩

end
end NIPOrders
