module

public import NIPOrders.Statement
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.FinCases

/-!
# Parameter-free orders with stable incomparability

A definable linear quasi-order, with parameters allowed, gives a
parameter-free strict partial order by including the parameters as part
of each tuple. Its incomparability relation omits half-graphs of length three.
-/

namespace NIPOrders

@[expose] public section

universe u v w

section Families

variable {C : Type u} {X : Type v}

variable (D : C → Set X) (r : C → X → X → Prop)

/-- Compare two pairs only at the same parameter tuple and only when the
corresponding parameters define a linear quasi-order on its domain. -/
def InFiber (x y : C × X) : Prop :=
  x.1 = y.1 ∧ LinearQuasiOrderOn (D x.1) (r x.1) ∧
    x.2 ∈ D x.1 ∧ y.2 ∈ D x.1 ∧ StrictPart (r x.1) x.2 y.2

instance inFiber_isStrictOrder : IsStrictOrder (C × X) (InFiber D r) where
  irrefl _ h := h.2.2.2.2.2 h.2.2.2.2.1
  trans := by
    rintro ⟨c, x⟩ ⟨d, y⟩ ⟨e, z⟩ ⟨hcd, hlin, hx, hy, hxy, hyx⟩ ⟨hde, _, _, hz, hyz, hzy⟩
    change c = d at hcd
    change d = e at hde
    subst d
    subst e
    refine ⟨rfl, hlin, hx, hz, hlin.trans hx hy hz hxy hyz, fun hzx => ?_⟩
    exact hyx (hlin.trans hy hz hx hyz hzx)

/-- Incomparability for a strict partial order, allowing equal arguments. -/
def Incomparable {Y : Type*} (lt : Y → Y → Prop) (x y : Y) : Prop :=
  ¬ lt x y ∧ ¬ lt y x

private theorem inFiber_of_comparable {x y : C × X}
    (h : ¬ Incomparable (InFiber D r) x y) :
    x.1 = y.1 ∧ LinearQuasiOrderOn (D x.1) (r x.1) ∧ x.2 ∈ D x.1 ∧ y.2 ∈ D x.1 := by
  have h' : InFiber D r x y ∨ InFiber D r y x := by
    classical
    by_contra! h'
    exact h h'
  rcases h' with h | ⟨heq, ht, hy, hx, _⟩
  · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  · exact ⟨heq.symm, heq ▸ ht, heq ▸ hx, heq ▸ hy⟩

private theorem mutual_of_incomparable {x y : C × X} (heq : x.1 = y.1)
    (ht : LinearQuasiOrderOn (D x.1) (r x.1)) (hx : x.2 ∈ D x.1) (hy : y.2 ∈ D x.1)
    (h : Incomparable (InFiber D r) x y) :
    r x.1 x.2 y.2 ∧ r x.1 y.2 x.2 := by
  have hxy : ¬ StrictPart (r x.1) x.2 y.2 :=
    fun hlt => h.1 ⟨heq, ht, hx, hy, hlt⟩
  have hyx : ¬ StrictPart (r x.1) y.2 x.2 :=
    fun hlt => h.2 ⟨heq.symm, heq ▸ ht, heq ▸ hy, heq ▸ hx, heq ▸ hlt⟩
  rcases ht.total hx hy with hf | hb
  · exact ⟨hf, Classical.not_not.mp (fun hn => hxy ⟨hf, hn⟩)⟩
  · exact ⟨Classical.not_not.mp (fun hn => hyx ⟨hb, hn⟩), hb⟩

/-- Incomparability in the disjoint union of strict parts of linear
quasi-orders omits half-graphs of length three. -/
theorem inFiber_no_halfGraph_three (a b : Fin 3 → C × X) :
    ¬ ∀ i j, Incomparable (InFiber D r) (a i) (b j) ↔ i < j := by
  intro hp
  have hcomp (i j : Fin 3) (hij : j ≤ i) :=
    inFiber_of_comparable D r (fun h => (not_lt_of_ge hij) ((hp i j).mp h))
  have eqA (i : Fin 3) := (hcomp i 0 (Fin.zero_le i)).1
  have eqB (j : Fin 3) := (hcomp 2 j (Fin.le_last j)).1
  have hpairs (i j : Fin 3) : (a i).1 = (b j).1 :=
    (eqA i).trans ((eqA 2).symm.trans (eqB j))
  have ha (i : Fin 3) : (a i).2 ∈ D (a i).1 := (hcomp i 0 (Fin.zero_le i)).2.2.1
  have hb (i j : Fin 3) : (b j).2 ∈ D (a i).1 := by
    rw [hpairs i j, ← eqB j]
    exact (hcomp 2 j (Fin.le_last j)).2.2.2
  have ht (i : Fin 3) : LinearQuasiOrderOn (D (a i).1) (r (a i).1) :=
    (hcomp i 0 (Fin.zero_le i)).2.1
  have ha01 := mutual_of_incomparable D r (hpairs 0 1) (ht 0) (ha 0) (hb 0 1)
    ((hp 0 1).mpr (by decide))
  have ha02 := mutual_of_incomparable D r (hpairs 0 2) (ht 0) (ha 0) (hb 0 2)
    ((hp 0 2).mpr (by decide))
  have ha12 := mutual_of_incomparable D r (hpairs 1 2) (ht 1) (ha 1) (hb 1 2)
    ((hp 1 2).mpr (by decide))
  have heq : (a 1).1 = (a 0).1 := (eqA 1).trans (eqA 0).symm
  have hx : (a 1).2 ∈ D (a 0).1 := heq ▸ ha 1
  have hy := ha 0
  have hz := hb 0 1
  have hw := hb 0 2
  have hforward : r (a 0).1 (a 1).2 (b 1).2 := (ht 0).trans hx hw hz
    (heq ▸ ha12.1) ((ht 0).trans hw hy hz ha02.2 ha01.1)
  have hbackward : r (a 0).1 (b 1).2 (a 1).2 := (ht 0).trans hz hy hx
    ha01.2 ((ht 0).trans hy hw hx ha02.1 (heq ▸ ha12.2))
  have hinc : Incomparable (InFiber D r) (a 1) (b 1) := by
    constructor
    · intro h
      exact h.2.2.2.2.2 (heq.symm ▸ hbackward)
    · intro h
      have hcb : (b 1).1 = (a 0).1 := (hpairs 0 1).symm
      exact h.2.2.2.2.2 (hcb.symm ▸ hforward)
  exact (not_lt_of_ge (le_refl (1 : Fin 3))) ((hp 1 1).mp hinc)

end Families

section Syntax

open FirstOrder FirstOrder.Language

variable {L : Language.{u,v}} {P I M : Type*} [L.Structure M]

/-- Formulas for a domain and a binary relation, each with the parameters
represented by free variables. -/
structure FiberFormulas (L : Language) (P I : Type*) where
  domain : L.Formula (P ⊕ I)
  relation : L.Formula (P ⊕ (I ⊕ I))

namespace FiberFormulas

variable (f : FiberFormulas L P I)

/-- The domain defined by a parameter tuple. -/
def domainAt (p : P → M) : Set (I → M) := fun x => Holds f.domain p x

/-- The binary relation defined by a parameter tuple. -/
def relationAt (p : P → M) (x y : I → M) : Prop :=
  Holds f.relation p (Sum.elim x y)

/-- Relabel the parameter and object coordinates of the domain formula. -/
def domainOn {Γ : Type*} (p : P → Γ) (x : I → Γ) : L.Formula Γ :=
  f.domain.relabel (Sum.elim p x)

/-- Relabel the three tuples of coordinates of the binary relation formula. -/
def relationOn {Γ : Type*} (p : P → Γ) (x y : I → Γ) : L.Formula Γ :=
  f.relation.relabel (Sum.elim p (Sum.elim x y))

private theorem realize_domainOn {Γ : Type*} (t : Γ → M) (p : P → Γ) (x : I → Γ) :
    (f.domainOn p x).Realize t ↔ (t ∘ x) ∈ f.domainAt (t ∘ p) := by
  rw [domainOn, Formula.realize_relabel]
  change f.domain.Realize (t ∘ _) ↔ f.domain.Realize _
  have h : t ∘ Sum.elim p x = Sum.elim (t ∘ p) (t ∘ x) := by
    funext a
    cases a <;> rfl
  rw [h]

private theorem realize_relationOn {Γ : Type*} (t : Γ → M) (p : P → Γ) (x y : I → Γ) :
    (f.relationOn p x y).Realize t ↔ f.relationAt (t ∘ p) (t ∘ x) (t ∘ y) := by
  rw [relationOn, Formula.realize_relabel]
  change f.relation.Realize (t ∘ _) ↔ f.relation.Realize _
  have h : t ∘ Sum.elim p (Sum.elim x y) = Sum.elim (t ∘ p) (Sum.elim (t ∘ x) (t ∘ y)) := by
    funext a
    rcases a with _ | (_ | _) <;> rfl
  rw [h]

variable [Finite I]

/-- The parameter tuples at which the domain and relation define a linear
quasi-order are themselves definable without parameters. -/
noncomputable def goodParameters : L.Formula P :=
  let p : P → P ⊕ (Fin 3 × I) := Sum.inl
  let x : I → P ⊕ (Fin 3 × I) := fun i => Sum.inr (0, i)
  let y : I → P ⊕ (Fin 3 × I) := fun i => Sum.inr (1, i)
  let z : I → P ⊕ (Fin 3 × I) := fun i => Sum.inr (2, i)
  ( (f.domainOn p x).imp (f.relationOn p x x) ⊓
    ((f.domainOn p x ⊓ f.domainOn p y ⊓ f.domainOn p z ⊓
      f.relationOn p x y ⊓ f.relationOn p y z).imp (f.relationOn p x z) ⊓
    (f.domainOn p x ⊓ f.domainOn p y).imp
      (f.relationOn p x y ⊔ f.relationOn p y x)) ).iAlls (Fin 3 × I)

theorem realize_goodParameters (p : P → M) :
    f.goodParameters.Realize p ↔ LinearQuasiOrderOn (f.domainAt p) (f.relationAt p) := by
  classical
  simp only [goodParameters, Formula.realize_iAlls, Formula.realize_inf, Formula.realize_imp,
    Formula.realize_sup, realize_domainOn, realize_relationOn, Function.comp_def, Sum.elim_inl,
    Sum.elim_inr]
  constructor
  · intro h
    let assign (x y z : I → M) (p : Fin 3 × I) :=
      if p.1 = 0 then x p.2 else if p.1 = 1 then y p.2 else z p.2
    have h0 (x y z : I → M) : (fun i => assign x y z (0, i)) = x := by
      funext i
      simp [assign]
    have h1 (x y z : I → M) : (fun i => assign x y z (1, i)) = y := by
      funext i
      have hne : (1 : Fin 3) ≠ 0 := by decide
      simp [assign, hne]
    have h2 (x y z : I → M) : (fun i => assign x y z (2, i)) = z := by
      funext i
      have hne : (2 : Fin 3) ≠ 0 := by decide
      have hne' : (2 : Fin 3) ≠ 1 := by decide
      simp [assign, hne, hne']
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      have hh := (h (assign x x x)).1
      rw [h0] at hh
      exact hh hx
    · intro x y z hx hy hz hxy hyz
      have hh := (h (assign x y z)).2.1
      rw [h0, h1, h2] at hh
      exact hh ⟨⟨⟨⟨hx, hy⟩, hz⟩, hxy⟩, hyz⟩
    · intro x y hx hy
      have hh := (h (assign x y x)).2.2
      rw [h0, h1] at hh
      exact hh ⟨hx, hy⟩
  · intro h t
    refine ⟨fun hx => h.refl hx, ?_, ?_⟩
    · rintro ⟨⟨⟨⟨hx, hy⟩, hz⟩, hxy⟩, hyz⟩
      exact h.trans hx hy hz hxy hyz
    · rintro ⟨hx, hy⟩
      exact h.total hx hy

variable [Finite P]

/-- The formula comparing tuples in a common parameter fiber. -/
noncomputable def strictOrderFormula : L.Formula ((P ⊕ I) ⊕ (P ⊕ I)) :=
  let p : P → (P ⊕ I) ⊕ (P ⊕ I) := Sum.inl ∘ Sum.inl
  let q : P → (P ⊕ I) ⊕ (P ⊕ I) := Sum.inr ∘ Sum.inl
  let x : I → (P ⊕ I) ⊕ (P ⊕ I) := Sum.inl ∘ Sum.inr
  let y : I → (P ⊕ I) ⊕ (P ⊕ I) := Sum.inr ∘ Sum.inr
  Formula.iInf (fun i => (Term.var (p i)).equal (Term.var (q i))) ⊓
    (f.goodParameters.relabel p ⊓
      (f.domainOn p x ⊓ (f.domainOn p y ⊓
        (f.relationOn p x y ⊓ (f.relationOn p y x).not))))

theorem realize_strictOrderFormula (x y : P ⊕ I → M) :
    Holds f.strictOrderFormula x y ↔
      InFiber f.domainAt f.relationAt
        (x ∘ Sum.inl, x ∘ Sum.inr) (y ∘ Sum.inl, y ∘ Sum.inr) := by
  simp only [Holds, strictOrderFormula, Formula.realize_inf, Formula.realize_iInf,
    Formula.realize_equal, Term.realize_var, Sum.elim_inl, Sum.elim_inr, Formula.realize_not,
    realize_domainOn, realize_relationOn, Formula.realize_relabel, realize_goodParameters,
    Function.comp_def, InFiber, StrictPart]
  exact and_congr_left' funext_iff.symm

end FiberFormulas

/-- A parameter-free formula defines a strict partial order with stable
incomparability in every model. A chain exists in a model of `T`. -/
def HasParameterFreeOrderWithStableIncomparability (T : L.Theory) : Prop :=
  ∃ (k : ℕ) (φ : L.Formula (Fin k ⊕ Fin k)),
    (∀ M : T.ModelType.{u,v,w}, IsStrictOrder (Fin k → M) (Holds (M := M) φ)) ∧
    (∀ M : T.ModelType.{u,v,w}, ¬ HasOrderProperty (Incomparable (Holds (M := M) φ))) ∧
    ∃ (M : T.ModelType.{u,v,w}) (a : ℕ → Fin k → M), ∀ i j, i < j → Holds φ (a i) (a j)

/-- The last paragraph of the manuscript. Including the parameters as
coordinates gives a parameter-free order with stable incomparability. -/
theorem parameterFreeOrder_of_interpretsInfiniteLinearOrder
    {T : L.Theory} (h : InterpretsInfiniteLinearOrder.{u,v,w} T) :
    HasParameterFreeOrderWithStableIncomparability.{u,v,w} T := by
  classical
  obtain ⟨M, n, A, D, r, hD, hr, hlin, a, ha⟩ := h
  obtain ⟨dFormula, hd⟩ := (Set.definable_iff_exists_formula_sum.mp hD)
  obtain ⟨rFormula, hr'⟩ := (Set.definable_iff_exists_formula_sum.mp hr)
  let P := ↥(A : Set M)
  let f : FiberFormulas L P (Fin n) := ⟨dFormula, rFormula⟩
  let c : P → M := Subtype.val
  let e : (P ⊕ Fin n) ≃ Fin (Fintype.card (P ⊕ Fin n)) := Fintype.equivFin _
  let φ := f.strictOrderFormula.relabel (Equiv.sumCongr e e)
  have hdom : f.domainAt c = D := by
    exact hd.symm
  have hrel : f.relationAt c = r := by
    funext x y
    have hmem := Set.ext_iff.mp hr' (Sum.elim x y)
    exact propext (by simpa [FiberFormulas.relationAt, Holds, f, c] using hmem.symm)
  let split {Q : Type w} (x : Fin (Fintype.card (P ⊕ Fin n)) → Q) :=
    (x ∘ e ∘ Sum.inl, x ∘ e ∘ Sum.inr)
  have hf {Q : Type w} [L.Structure Q] (x y) :
      Holds (M := Q) φ x y ↔ InFiber f.domainAt f.relationAt (split x) (split y) := by
    change (f.strictOrderFormula.relabel (Equiv.sumCongr e e)).Realize (Sum.elim x y) ↔ _
    rw [Formula.realize_relabel]
    have hcomp : Sum.elim x y ∘ Equiv.sumCongr e e = Sum.elim (x ∘ e) (y ∘ e) := by
      funext i
      cases i <;> rfl
    rw [hcomp]
    exact f.realize_strictOrderFormula (x ∘ e) (y ∘ e)
  refine ⟨_, φ, ?_, ?_, M, ?_⟩
  · intro Q
    exact {
      irrefl := fun x hxx => irrefl (split x) ((hf x x).mp hxx)
      trans := fun x y z hxy hyz =>
        (hf x z).mpr (_root_.trans ((hf x y).mp hxy) ((hf y z).mp hyz)) }
  · intro Q hOP
    obtain ⟨a, b, hab⟩ := hOP 3
    apply inFiber_no_halfGraph_three f.domainAt f.relationAt (split ∘ a) (split ∘ b)
    intro i j
    simp only [Function.comp_apply, Incomparable, ← hf]
    exact hab i j
  · let a' (i : ℕ) := Sum.elim c (a i).val ∘ e.symm
    have hsplit (i : ℕ) : split (a' i) = (c, (a i).val) := by
      ext i <;> simp [split, a']
    refine ⟨a', fun i j hij => (hf _ _).mpr ?_⟩
    rw [hsplit, hsplit]
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> simp only [hdom, hrel]
    exacts [hlin, (a i).property, (a j).property, ha i j hij]

end Syntax

end
end NIPOrders
