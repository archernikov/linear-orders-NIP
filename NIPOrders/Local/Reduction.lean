module

public import NIPOrders.Local.PairFormula
public import NIPOrders.Local.RowFormula

/-! # A binary relation with the order property on a definable quotient -/

@[expose] public section
namespace NIPOrders
open FirstOrder FirstOrder.Language Set Function
universe u v w
variable {L : Language.{u, v}} {T : L.Theory} {M : Type w} [L.Structure M]
  {A : Set M} {l k m n : ℕ} {B : Set (Fin l → M)} {D : Set (Fin k → M)} {X : Type w} {q : ↥D → X}

namespace Local
variable {d : ℕ} {W : (Fin k → M) → (Fin m → M) → Prop}

theorem uniform_test [Nonempty M] (hs : CountablySaturated L M) (hd : (univ : Set M).Definable L D)
    (hb : B.Nonempty) (hw : DefinableOver L A B (RelationGraph W))
    (s : Finset (Fin d)) (p q : Fin d)
    (h : ∀ N, ∃ (c : Fin d → ↥D) (z : Fin N → ↥D), ∀ i j,
      testPair (fun x : ↥D => W x.val) s p q c (z i) (z j) ↔ i < j) :
    ∃ c : Fin d → ↥D,
      HasOrderProperty (fun x y : ↥D =>
        testPair W s p q (fun t => (c t).val) x.val y.val) := by
  classical
  let J := (Fin d ⊕ ℕ) × Fin k
  let f (i : Fin d) (t : Fin k) : J := (.inl i, t)
  let g (i : ℕ) (t : Fin k) : J := (.inr i, t)
  let Q (n : ℕ) (y : J → M) := (∀ t, y ∘ f t ∈ D) ∧
    (∀ i : Fin n, y ∘ g i.val ∈ D) ∧ ∀ i j : Fin n,
      testPair W s p q (fun t => y ∘ f t) (y ∘ g i.val) (y ∘ g j.val) ↔ i < j
  have hD := hd
  have hQ (n) : FormulaSet L univ (Q n) :=
    (FormulaSet.all fun _ => FormulaSet.membership hD).and
      ((FormulaSet.all fun _ => FormulaSet.membership hD).and
        (FormulaSet.all fun i => FormulaSet.all fun j =>
          ((testPair_formula hw s p q f (g i.val) (g j.val)).forget hb).iff_const _))
  obtain ⟨y, hy⟩ := realize_prefix hs Q hQ (by
    intro N
    obtain ⟨c, z, hz⟩ := h N
    let v (i : ℕ) := if hi : i < N then (z ⟨i, hi⟩).val else Classical.arbitrary (Fin k → M)
    let y (i : J) := Sum.elim (fun t => (c t).val) v i.1 i.2
    have e {n} (hn : n ≤ N) (i : Fin n) : y ∘ g i.val = (z (Fin.castLE hn i)).val := by
      funext t
      simp [y, g, v, i.isLt.trans_le hn]
      rfl
    refine ⟨y, fun n hn => ⟨fun t => (c t).property, ?_, ?_⟩⟩
    · intro i
      rw [e hn]
      exact (z _).property
    · intro i j
      rw [e hn, e hn]
      exact (testPair_restrict (q := id) (W := W) (R := fun a : ↥D => W a.val)
        s p q c _ _ (fun _ _ => Iff.rfl)).symm.trans (hz _ _))
  refine ⟨fun i => ⟨y ∘ f i, (hy 0).1 i⟩, fun n => ?_⟩
  let z (i : Fin n) : ↥D := ⟨y ∘ g i.val, (hy n).2.1 i⟩
  exact ⟨z, z, (hy n).2.2⟩

theorem dual_bound (M : T.ModelType.{u, v, w}) {D : Set (Fin k → M)}
    {W : (Fin k → M) → (Fin m → M) → Prop} {A : Set M}
    (hn : NIP.{u, v, w} T) (hw : A.Definable L (RelationGraph W)) :
    ∃ d, ¬ Shatters (fun y (x : ↥D) => W x.val y) d := by
  obtain ⟨_, _, h⟩ := Set.definable_iff_finitely_definable.mp (definable_relationGraph_swap hw)
  obtain ⟨d, hd⟩ := hn.not_shatters_definable M h
  refine ⟨d, fun ⟨x, hx⟩ => hd ⟨fun i => (x i).val, fun s => ?_⟩⟩
  exact hx s

/-- The preimage of each projected fiber is obtained by existentially
quantifying another representative of the same class. -/
theorem projected_fibers (h : PresentationOver L A B D q)
    (φ : L.Formula (Fin k ⊕ Fin m)) :
    ∃ W : (Fin k → M) → (Fin m → M) → Prop, DefinableOver L A B (RelationGraph W) ∧
      ∀ x : ↥D, ∀ b, (∃ a : ↥D, q a = q x ∧ Holds φ a.val b) ↔ W x.val b := by
  obtain ⟨E, hE, he⟩ := h.kernel
  let W (x : Fin k → M) (b : Fin m → M) := ∃ a, a ∈ D ∧ E a x ∧ Holds φ a b
  refine ⟨W, ?_, fun x b => ?_⟩
  · let p (y : Fin k ⊕ Fin m → M) (a : Fin k → M) :=
      a ∈ D ∧ E a (y ∘ Sum.inl) ∧ Holds φ a (y ∘ Sum.inr)
    apply ParamFormula.exists_tuple (p := p)
    refine (ParamFormula.membership (f := Sum.inr) h.dom).and
      ((ParamFormula.relation hE Sum.inr (Sum.inl ∘ Sum.inl)).and ?_)
    apply ParamFormula.basic
    exact ((FormulaSet.atom φ).comp (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr))).of_iff
      (fun x => by simp [Holds, Sum.comp_elim, comp_assoc])
  · constructor
    · rintro ⟨a, eq, ha⟩
      exact ⟨a.val, a.property, (he a x).mp eq, ha⟩
    · rintro ⟨a, ha, eq, hb⟩
      exact ⟨⟨a, ha⟩, (he _ x).mpr eq, hb⟩

/-- The binary reduction takes place on the same quotient. Only points
of that quotient are used as extra parameters. -/
theorem binary (M : T.ModelType.{u, v, w}) (hn : NIP.{u, v, w} T)
    (hs : CountablySaturated L M) {A : Set M} {B : Set (Fin l → M)} {D : Set (Fin k → M)}
    {X : Type w} {q : ↥D → X} (h : PresentationOver L A B D q)
    (hu : UnstableQuotient L D q) :
    ∃ (d : ℕ) (c : Fin d → ↥D) (G : (Fin d → X) → X → X → Prop),
      FamilyOver L A B D q G ∧ HasOrderProperty (G (q ∘ c)) := by
  obtain ⟨m, φ, hop⟩ := hu
  let R (x : X) (b : Fin m → M) := ∃ a : ↥D, q a = x ∧ Holds φ a.val b
  obtain ⟨W, hw, he⟩ := projected_fibers h φ
  have hwop : HasOrderProperty (fun x : ↥D => W x.val) := by
    intro n
    obtain ⟨a, b, hab⟩ := hop n
    choose u hu using fun i => h.onto (a i)
    refine ⟨u, b, fun i j => ?_⟩
    change W (u i).val (b j) ↔ i < j
    rw [← he, hu]
    exact hab i j
  have hD := h.dom.forget h.codes
  have hW := hw.forget h.codes
  obtain ⟨a, b, hab⟩ := half_graph hs hD hW hwop
  obtain ⟨d, hn'⟩ := dual_bound (D := D) M hn hW
  obtain ⟨s, i, j, hh⟩ := finite_tests (R := fun x : ↥D => W x.val) hab hn'
  obtain ⟨c, hc⟩ := uniform_test hs hD h.codes hw s i j hh
  refine ⟨d, c, testPair R s i j, testPair_family (R := R) hw he s i j, fun n => ?_⟩
  obtain ⟨x, y, he'⟩ := hc n
  exact ⟨q ∘ x, q ∘ y, fun l t =>
    (testPair_restrict (R := R) s i j c (x l) (y t) he).trans (he' l t)⟩

end Local
end NIPOrders
