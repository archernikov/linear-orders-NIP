module

public import NIPOrders.Heirs
public import NIPOrders.Indiscernibles
public import NIPOrders.Ramsey

/-! Compactness and Ramsey extraction for infinite arrays of tuples. -/

namespace NIPOrders
@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Language.Theory Set

universe u v w

/-- A family of formulas in any set of variables, every finite part of which
can be realized in a model, is realized in a model of the same theory. -/
theorem exists_model_realizing_requirements {L : Language.{u,v}} {T : L.Theory}
    (M : T.ModelType.{u,v,max u v w}) {α : Type w}
    (S : Set (L.Formula α))
    (hS : ∀ F : Finset S, ∃ a : α → M, ∀ φ ∈ F, φ.val.Realize a) :
    ∃ (N : T.ModelType.{u,v,max u v w}) (a : α → N), ∀ φ ∈ S, φ.Realize a := by
  let : CompactSpace (T.CompleteType α) := compactSpace_completeType
  let K (F : Finset S) : Set (T.CompleteType α) :=
    ⋂ φ ∈ F, T.typesWith (Formula.equivSentence φ.val)
  have hclosed (F : Finset S) : IsClosed (K F) :=
    isClosed_iInter fun φ => isClosed_iInter fun _ => CompleteType.isClosed_typesWith _
  have hdir : Directed (· ⊇ ·) K := by
    classical
    intro F G
    refine ⟨F ∪ G, ?_, ?_⟩ <;> intro q hq
    · exact mem_iInter₂.mpr fun φ hφ => mem_iInter₂.mp hq φ (Finset.mem_union_left _ hφ)
    · exact mem_iInter₂.mpr fun φ hφ => mem_iInter₂.mp hq φ (Finset.mem_union_right _ hφ)
  have hnon (F : Finset S) : (K F).Nonempty := by
    obtain ⟨a, ha⟩ := hS F
    exact ⟨T.typeOf a, mem_iInter₂.mpr fun φ hφ =>
      CompleteType.formula_mem_typeOf.mpr (ha φ hφ)⟩
  obtain ⟨q, hq⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    K hdir hnon (fun F => (hclosed F).isCompact) hclosed
  obtain ⟨N, a, ha⟩ := exists_modelType_is_realized_in _ q
  refine ⟨N, a, fun φ hφ => (CompleteType.formula_mem_typeOf (T := T) (v := a)).mp ?_⟩
  have hmem := mem_iInter₂.mp (mem_iInter.mp hq ({⟨φ, hφ⟩} : Finset S)) ⟨φ, hφ⟩
    (Finset.mem_singleton_self _)
  exact ha ▸ hmem


section IndiscernibleHalfGraph

variable {L : Language.{u,v}} {α β : Type}
variable (φ : L.Formula (α ⊕ β))

private structure IndiscernibilityRequest (L : Language.{u,v}) (γ : Type) where
  arity : ℕ
  left : Fin arity → ℕ
  right : Fin arity → ℕ
  left_mono : StrictMono left
  right_mono : StrictMono right
  formula : L.Formula (Fin arity × γ)

private abbrev Request (L : Language.{u,v}) (γ : Type) :=
  (ℕ × ℕ) ⊕ IndiscernibilityRequest L γ

private def reqFormula : Request L (α ⊕ β) → L.Formula (ℕ × (α ⊕ β))
  | .inl (i, j) =>
    let f := φ.relabel (Sum.elim (fun x => (i, Sum.inl x)) (fun y => (j, Sum.inr y)))
    if i < j then f else f.not
  | .inr p => (p.formula.relabel fun t => (p.left t.1, t.2)).iff
    (p.formula.relabel fun t => (p.right t.1, t.2))

private theorem satisfies_graph_request {M : Type w} [L.Structure M]
    (v : ℕ × (α ⊕ β) → M) (i j : ℕ) :
    (reqFormula φ (.inl (i, j))).Realize v ↔
      (Holds φ (fun x => v (i, Sum.inl x)) (fun y => v (j, Sum.inr y)) ↔ i < j) := by
  let f : α ⊕ β → ℕ × (α ⊕ β) :=
    Sum.elim (fun x => (i, Sum.inl x)) (fun y => (j, Sum.inr y))
  have hmap : v ∘ f = Sum.elim (fun x => v (i, Sum.inl x)) (fun y => v (j, Sum.inr y)) := by
    funext k
    cases k <;> rfl
  change (if i < j then φ.relabel f else (φ.relabel f).not).Realize v ↔ _
  by_cases hij : i < j
  · simp only [hij, ite_true, Formula.realize_relabel, hmap, Holds, iff_true]
  · simp only [hij, ite_false, Formula.realize_not, Formula.realize_relabel, hmap, Holds, iff_false]

private theorem satisfies_indisc_request {M : Type w} [L.Structure M]
    (v : ℕ × (α ⊕ β) → M) (p : IndiscernibilityRequest L (α ⊕ β)) :
    (reqFormula φ (.inr p)).Realize v ↔
      (p.formula.Realize (fun k => v (p.left k.1, k.2)) ↔
        p.formula.Realize (fun k => v (p.right k.1, k.2))) := by
  simp only [reqFormula, Formula.realize_iff, Formula.realize_relabel, Function.comp_def]

private def indices (r : Request L (α ⊕ β)) : Finset ℕ := match r with
  | .inl (i, j) => {i, j}
  | .inr p => (Finset.univ.image p.left) ∪ (Finset.univ.image p.right)


private theorem realize_finite_requests {M : Type w} [L.Structure M] [Nonempty M]
    (hop : HasOrderProperty (Holds (M := M) φ))
    (F : Finset (Request L (α ⊕ β))) :
    ∃ a : ℕ × (α ⊕ β) → M, ∀ p ∈ F, (reqFormula φ p).Realize a := by
  classical
  let cutoff : ℕ := (F.biUnion indices).sup id + 1
  have below {req : Request L (α ⊕ β)} (hr : req ∈ F) {i : ℕ} (hi : i ∈ indices req) :
      i < cutoff :=
    Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨req, hr, hi⟩))
  let J := {p : IndiscernibilityRequest L (α ⊕ β) // Sum.inr p ∈ F}
  have injJ : Function.Injective (fun p : J => (⟨Sum.inr p.val, p.property⟩ : F)) := by
    intro x y h
    exact Subtype.ext (Sum.inr.inj (congrArg Subtype.val h))
  let : Finite J := Finite.of_injective _ injJ
  obtain ⟨m, hm⟩ := simultaneousRamsey_increasing (J := J) (C := fun _ => Bool)
    (fun j => j.val.arity) cutoff
  obtain ⟨a, b, hab⟩ := hop m
  let color (j : J) (s : Fin j.val.arity → Fin m) : Bool :=
    decide (j.val.formula.Realize (fun p => Sum.elim (a (s p.1)) (b (s p.1)) p.2))
  obtain ⟨g, hg, hcolor⟩ := hm color
  let v (iz : ℕ × (α ⊕ β)) : M :=
    if h : iz.1 < cutoff then
      Sum.elim (a (g ⟨iz.1, h⟩)) (b (g ⟨iz.1, h⟩)) iz.2 else Classical.arbitrary M
  refine ⟨v, fun req hr => ?_⟩
  rcases req with ⟨i, j⟩ | p
  · apply (satisfies_graph_request φ v i j).mpr
    have hi : i < cutoff := below hr (by simp [indices])
    have hj : j < cutoff := below hr (by simp [indices])
    have hindex : g ⟨i, hi⟩ < g ⟨j, hj⟩ ↔ i < j := hg.lt_iff_lt
    simpa only [v, dite_eq_left hi, dite_eq_left hj, Sum.elim_inl, Sum.elim_inr] using
      (hab (g ⟨i, hi⟩) (g ⟨j, hj⟩)).trans hindex
  · apply (satisfies_indisc_request φ v p).mpr
    have hleft (i : Fin p.arity) : p.left i < cutoff := below hr (by simp [indices])
    have hright (i : Fin p.arity) : p.right i < cutoff := below hr (by simp [indices])
    let l (i : Fin p.arity) : Fin cutoff := ⟨p.left i, hleft i⟩
    let r (i : Fin p.arity) : Fin cutoff := ⟨p.right i, hright i⟩
    have hl : StrictMono l := fun x y h => p.left_mono h
    have hr' : StrictMono r := fun x y h => p.right_mono h
    have hc := hcolor ⟨p, hr⟩ l r hl hr'
    have hvl : (fun k : Fin p.arity × (α ⊕ β) => v (p.left k.1, k.2)) =
        fun k => Sum.elim (a (g (l k.1))) (b (g (l k.1))) k.2 := by
      funext k
      simp only [v, dite_eq_left (hleft k.1), l]
    have hvr : (fun k : Fin p.arity × (α ⊕ β) => v (p.right k.1, k.2)) =
        fun k => Sum.elim (a (g (r k.1))) (b (g (r k.1))) k.2 := by
      funext k
      simp only [v, dite_eq_left (hright k.1), r]
    rw [hvl, hvr]
    change decide (p.formula.Realize (fun k => Sum.elim (a (g (l k.1))) (b (g (l k.1))) k.2)) =
      decide (p.formula.Realize (fun k => Sum.elim (a (g (r k.1))) (b (g (r k.1))) k.2)) at hc
    exact Iff.of_eq ((decide_eq_true_eq.symm.trans (congrArg (· = true) hc)).trans
      decide_eq_true_eq)

/-- The order property is witnessed by an indiscernible sequence of pairs
in a model of the same theory. -/
theorem exists_indiscernible_halfGraph {T : L.Theory} (M : T.ModelType.{u,v,max u v})
    (hop : HasOrderProperty (Holds (M := M) φ)) :
    ∃ (N : T.ModelType.{u,v,max u v}) (a : ℕ → α → N) (b : ℕ → β → N),
      (∀ i j, Holds φ (a i) (b j) ↔ i < j) ∧
        IndiscernibleTuples (L := L) (fun i => Sum.elim (a i) (b i)) := by
  classical
  let S := Set.range (reqFormula φ)
  have finiteSat (F : Finset S) :
      ∃ v : ℕ × (α ⊕ β) → M, ∀ p ∈ F, p.val.Realize v := by
    let pre (p : S) : Request L (α ⊕ β) := p.property.choose
    obtain ⟨v, hv⟩ := realize_finite_requests φ hop (F.image pre)
    refine ⟨v, fun p hp => ?_⟩
    have h := hv (pre p) (Finset.mem_image_of_mem pre hp)
    rwa [p.property.choose_spec] at h
  obtain ⟨N, v, hv⟩ := exists_model_realizing_requirements M S finiteSat
  refine ⟨N, fun i x => v (i, Sum.inl x), fun j y => v (j, Sum.inr y), ?_, ?_⟩
  · intro i j
    exact (satisfies_graph_request φ v i j).mp (hv _ ⟨Sum.inl (i,j), rfl⟩)
  · intro n s t hs ht ψ
    let req : IndiscernibilityRequest L (α ⊕ β) := ⟨n, s, t, hs, ht, ψ⟩
    have h := (satisfies_indisc_request φ v req).mp (hv _ ⟨Sum.inr req, rfl⟩)
    have hsplit (i : ℕ) :
        Sum.elim (fun x : α => v (i, Sum.inl x)) (fun y : β => v (i, Sum.inr y)) =
          fun j => v (i,j) := by
      funext j
      cases j <;> rfl
    simpa only [req, hsplit] using h

end IndiscernibleHalfGraph

/-- The order property in an NIP theory gives an indiscernible half-graph
whose column sequence satisfies a uniform finite bound on disjoint
changes of any row. -/
theorem unstable_indiscernible_halfGraph_with_bound {L : Language.{u,v}} {T : L.Theory}
    (hNIP : NIP.{u,v,max u v} T) (hU : Unstable.{u,v,max u v} T) :
    ∃ (N : T.ModelType.{u,v,max u v}) (m n k : ℕ) (φ : L.Formula (Fin m ⊕ Fin n))
      (a : ℕ → Fin m → N) (b : ℕ → Fin n → N),
      (∀ i j, Holds φ (a i) (b j) ↔ i < j) ∧
      IndiscernibleTuples (L := L) b ∧
      ∀ (x : Fin m → N) (s t : Fin k → ℕ),
        (∀ i, s i < t i) → (∀ i j, i < j → t i < s j) →
        ¬ ∀ i, Holds φ x (b (s i)) ↔ ¬ Holds φ x (b (t i)) := by
  obtain ⟨M, m, n, φ, hφ⟩ := hU
  obtain ⟨N, a, b, hab, hind⟩ := exists_indiscernible_halfGraph φ M hφ
  have hb : IndiscernibleTuples (L := L) b := hind.project Sum.inr
  obtain ⟨k, hk⟩ := hNIP N m n φ
  exact ⟨N, m, n, k, φ, a, b, hab, hb, fun x s t hst hsep =>
    not_changes_on_pairs_of_not_shatters (hb.homogeneousTraces φ) hk s t hst hsep x⟩

end
end NIPOrders
