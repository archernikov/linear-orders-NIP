module
public import NIPOrders.Matchings
public import Mathlib.ModelTheory.Ultraproducts
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-! Countable arrays of formula instances in an ultrapower. -/

namespace NIPOrders
public section

open FirstOrder FirstOrder.Language Filter

universe u v w
variable {L : Language.{u,v}} {M : Type w} [L.Structure M]

/-- An ultrapower indexed by the natural numbers and a nonprincipal
ultrafilter extending the cofinite filter. -/
abbrev OmegaPower (M : Type w) := (hyperfilter ℕ).toFilter.Product (fun _ => M)

/-- The inclusion as constant sequences is elementary. -/
noncomputable def diagonalEmbedding (L : Language.{u,v}) (M : Type w)
    [L.Structure M] [Nonempty M] : M ↪ₑ[L] OmegaPower M where
  toFun x := ((fun _ : ℕ => x) : OmegaPower M)
  map_formula' := @fun _ φ x =>
    (Ultraproduct.realize_formula_cast (M := fun _ => M) (u := hyperfilter ℕ) φ
      (fun i _ => x i)).trans (eventually_const (p := φ.Realize x)
        (f := (hyperfilter ℕ).toFilter))

/-- The ultrapower is a model of the same first-order theory. -/
theorem omegaPower_models (T : L.Theory) [Nonempty M] (h : M ⊨ T) :
    OmegaPower M ⊨ T :=
  ((diagonalEmbedding L M).theory_model_iff T).mp h

set_option backward.isDefEq.respectTransparency false in
/-- Łoś's theorem in the object and parameter variables of a formula. -/
theorem omega_holds [Nonempty M] {α β : Type*} (φ : L.Formula (α ⊕ β))
    (a : ℕ → α → M) (b : ℕ → β → M) :
    Holds (M := OmegaPower M) φ (fun j => ((fun i => a i j) : OmegaPower M))
      (fun j => ((fun i => b i j) : OmegaPower M)) ↔
      ∀ᶠ i in (hyperfilter ℕ).toFilter, Holds φ (a i) (b i) := by
  unfold Holds
  let reps : α ⊕ β → ℕ → M := Sum.elim (fun j i => a i j) (fun j i => b i j)
  have hcoerce : Sum.elim (γ := OmegaPower M) (fun j => ((fun i => a i j) : OmegaPower M))
      (fun j => ((fun i => b i j) : OmegaPower M)) = fun j => (reps j : OmegaPower M) := by
    funext j
    cases j <;> rfl
  have hrealize (i : ℕ) : (fun j => reps j i) = Sum.elim (a i) (b i) := by
    funext j
    cases j <;> rfl
  rw [hcoerce]
  have h := Ultraproduct.realize_formula_cast (M := fun _ => M)
    (u := hyperfilter ℕ) φ reps
  simpa only [hrealize] using h

/-- Eventually accurate tests on representatives give the same answer in the
ultrapower. -/
theorem omega_holds_iff_of_eventually [Nonempty M] {α β : Type*}
    (φ : L.Formula (α ⊕ β)) (a : ℕ → α → M) (b : ℕ → β → M) (P : Prop)
    (h : ∀ᶠ k in (hyperfilter ℕ).toFilter, Holds φ (a k) (b k) ↔ P) :
    Holds (M := OmegaPower M) φ (fun j => ((fun i => a i j) : OmegaPower M))
      (fun j => ((fun i => b i j) : OmegaPower M)) ↔ P := by
  rw [omega_holds]
  exact (Filter.eventually_congr h).trans eventually_const

/-- Arbitrarily long simultaneous half-graphs for a formula give a single
infinite simultaneous half-graph in an elementary extension. -/
theorem omega_infinite_simultaneous_halfGraphs [Nonempty M] {α β : Type*}
    {φ : L.Formula (α ⊕ β)} {e f : Bool}
    (h : SimultaneousHalfGraphs (Holds (M := M) φ) e f) :
    InfiniteSimultaneousHalfGraphs (Holds (M := OmegaPower M) φ) e f := by
  choose a b c hab hac using fun k : ℕ => h (k + 1)
  let j (i k : ℕ) : Fin (k + 1) := ⟨min i k, by omega⟩
  let ra (i k : ℕ) := a k (j i k)
  let rb (i k : ℕ) := b k (j i k)
  let rc (i k : ℕ) := c k (j i k)
  have ev (i l : ℕ) : ∀ᶠ k in (hyperfilter ℕ).toFilter, max i l ≤ k :=
    (eventually_ge_atTop (max i l)).filter_mono Nat.hyperfilter_le_atTop
  have ordered (i l k : ℕ) (hk : max i l ≤ k) (hil : i < l) : j i k < j l k := by
    change min i k < min l k
    rwa [min_eq_left (le_trans (le_max_left _ _) hk),
      min_eq_left (le_trans (le_max_right _ _) hk)]
  refine ⟨fun i t => ((fun k => ra i k t) : OmegaPower M),
    fun i t => ((fun k => rb i k t) : OmegaPower M),
    fun i t => ((fun k => rc i k t) : OmegaPower M), ?_, ?_⟩
  · intro i l hil
    exact ⟨omega_holds_iff_of_eventually φ (ra i) (rb l) _ ((ev i l).mono fun k hk =>
      (hab k _ _ (ordered i l k hk hil)).1),
      omega_holds_iff_of_eventually φ (ra i) (rc l) _ ((ev i l).mono fun k hk =>
      (hab k _ _ (ordered i l k hk hil)).2)⟩
  · intro i l hli
    exact ⟨omega_holds_iff_of_eventually φ (ra i) (rb l) _ ((ev l i).mono fun k hk =>
      (hac k _ _ (ordered l i k hk hli)).1),
      omega_holds_iff_of_eventually φ (ra i) (rc l) _ ((ev l i).mono fun k hk =>
      (hac k _ _ (ordered l i k hk hli)).2)⟩


section FiniteChains

variable {A I : Type*} [Nonempty M]

/-- Interpret parameters as constant sequences. -/
noncomputable def liftParameters (p : A → M) (i : A) : OmegaPower M :=
  ((fun _ : ℕ => p i) : OmegaPower M)

omit [Nonempty M] in
private theorem exists_representatives (a : I → OmegaPower M) :
    ∃ v : ℕ → I → M, (fun i => ((fun k => v k i) : OmegaPower M)) = a := by
  choose v hv using fun i => Quotient.exists_rep
    (s := (hyperfilter ℕ).toFilter.productSetoid (fun _ => M)) (a i)
  exact ⟨fun k i => v i k, funext hv⟩

/-- Truth in the ultrapower with a fixed parameter tuple. -/
theorem omega_holds_fixed {J : Type*}
    (φ : L.Formula (A ⊕ J)) (p : A → M) (v : ℕ → J → M) :
    Holds φ (liftParameters p) (fun i => ((fun k => v k i) : OmegaPower M)) ↔
      ∀ᶠ k in (hyperfilter ℕ).toFilter, Holds φ p (v k) :=
  omega_holds φ (fun _ => p) v

/-- A definable total quasi-order with arbitrarily long finite strict chains
in a model has an infinite strict chain in an elementary extension. -/
theorem omega_quasiOrder_of_finiteChains (p : A → M)
    (dom : L.Formula (A ⊕ I)) (rel : L.Formula (A ⊕ (I ⊕ I)))
    (hord : LinearQuasiOrderOn {x | Holds dom p x}
      (fun x y => Holds rel p (Sum.elim x y)))
    (hchain : ∀ n, ∃ a : Fin n → {x | Holds dom p x},
      ∀ i j, i < j → StrictPart (fun x y => Holds rel p (Sum.elim x y)) (a i).val (a j).val) :
    let D := {x | Holds dom (liftParameters p) x}
    let r := fun x y => Holds rel (liftParameters p) (Sum.elim x y)
    LinearQuasiOrderOn D r ∧ ∃ a : ℕ → ↥D, ∀ i j, i < j → StrictPart r (a i).val (a j).val := by
  let lift (a : ℕ → I → M) (i : I) : OmegaPower M := (fun k => a k i)
  let d (x : I → M) := Holds dom p x
  let s (x y : I → M) := Holds rel p (Sum.elim x y)
  let D : Set (I → OmegaPower M) := {x | Holds dom (liftParameters p) x}
  let r (x y : I → OmegaPower M) := Holds rel (liftParameters p) (Sum.elim x y)
  change LinearQuasiOrderOn D r ∧ _
  have hd (a : ℕ → I → M) :
      lift a ∈ D ↔ ∀ᶠ k in (hyperfilter ℕ).toFilter, d (a k) :=
    omega_holds_fixed dom p a
  have hr (a b : ℕ → I → M) :
      r (lift a) (lift b) ↔ ∀ᶠ k in (hyperfilter ℕ).toFilter, s (a k) (b k) := by
    have hjoin : Sum.elim (lift a) (lift b) =
        fun i => ((fun k => Sum.elim (a k) (b k) i) : OmegaPower M) := by
      funext i
      cases i <;> rfl
    unfold r
    rw [hjoin]
    exact omega_holds_fixed rel p _
  constructor
  · constructor
    · intro x hx
      obtain ⟨a, rfl⟩ := exists_representatives x
      exact (hr a a).mpr (((hd a).mp hx).mono fun _ hk => hord.refl hk)
    · intro x y z hx hy hz hxy hyz
      obtain ⟨a, rfl⟩ := exists_representatives x
      obtain ⟨b, rfl⟩ := exists_representatives y
      obtain ⟨c, rfl⟩ := exists_representatives z
      apply (hr a c).mpr
      filter_upwards [(hd a).mp hx, (hd b).mp hy, (hd c).mp hz,
        (hr a b).mp hxy, (hr b c).mp hyz] with k h₁ h₂ h₃ h₄ h₅ using
        hord.trans h₁ h₂ h₃ h₄ h₅
    · intro x y hx hy
      obtain ⟨a, rfl⟩ := exists_representatives x
      obtain ⟨b, rfl⟩ := exists_representatives y
      rw [hr, hr, ← Ultrafilter.eventually_or]
      filter_upwards [(hd a).mp hx, (hd b).mp hy] with k h₁ h₂ using hord.total h₁ h₂
  · choose a ha using fun k : ℕ => hchain (k + 1)
    let j (i k : ℕ) : Fin (k + 1) := ⟨min i k, by omega⟩
    let v (i k : ℕ) : I → M := (a k (j i k)).val
    refine ⟨fun i => ⟨lift (v i), (hd _).mpr (Eventually.of_forall fun k => (a k _).property)⟩,
      ?_⟩
    intro i l hil
    have hlarge : ∀ᶠ k in (hyperfilter ℕ).toFilter, l ≤ k :=
      (eventually_ge_atTop l).filter_mono Nat.hyperfilter_le_atTop
    have hordered (k : ℕ) (hk : l ≤ k) : j i k < j l k := by
      change min i k < min l k
      simpa only [min_eq_left hk, min_eq_left (hil.le.trans hk)] using hil
    change r (lift (v i)) (lift (v l)) ∧ ¬ r (lift (v l)) (lift (v i))
    refine ⟨(hr _ _).mpr (hlarge.mono fun k hk => (ha k _ _ (hordered k hk)).1),
      fun hback => ?_⟩
    obtain ⟨k, hk, hback'⟩ := (hlarge.and ((hr _ _).mp hback)).exists
    exact (ha k _ _ (hordered k hk)).2 hback'

end FiniteChains

set_option backward.isDefEq.respectTransparency false in
/-- If a definable linear quasi-order has strict finite chains of unbounded
length in one model, it interprets an infinite linear order in the theory. -/
theorem interpretsInfiniteLinearOrder_of_finiteChains {T : L.Theory}
    (M : T.ModelType.{u,v,w}) {A : Finset M} {n : ℕ} {D : Set (Fin n → M)}
    {r : (Fin n → M) → (Fin n → M) → Prop}
    (hD : (A : Set M).Definable L D)
    (hr : (A : Set M).Definable L {t : (Fin n ⊕ Fin n) → M |
      r (t ∘ Sum.inl) (t ∘ Sum.inr)})
    (hord : LinearQuasiOrderOn D r)
    (hc : ∀ n, ∃ a : Fin n → ↥D, ∀ i j, i < j → StrictPart r (a i).val (a j).val) :
    InterpretsInfiniteLinearOrder.{u,v,w} T := by
  classical
  let P := ↥(A : Set M)
  let p : P → M := Subtype.val
  obtain ⟨dom, hdom⟩ := Set.definable_iff_exists_formula_sum.mp hD
  obtain ⟨rel, hrel⟩ := Set.definable_iff_exists_formula_sum.mp hr
  have hd : {x | Holds dom p x} = D := hdom.symm
  have hs : (fun x y => Holds rel p (Sum.elim x y)) = r := by
    funext x y
    have hh := Set.ext_iff.mp hrel (Sum.elim x y)
    exact propext hh.symm
  obtain ⟨hordered, hchain⟩ := omega_quasiOrder_of_finiteChains p dom rel
    (by rw [hd, hs]; exact hord) (by rw [hd, hs]; exact hc)
  let : OmegaPower M ⊨ T := omegaPower_models T inferInstance
  let N : T.ModelType.{u,v,w} := Theory.ModelType.of T (OmegaPower M)
  let parameters : Finset N := A.image (diagonalEmbedding L M)
  have hcontains (a : P) : liftParameters p a ∈ parameters := by
    exact Finset.mem_image.mpr ⟨a.val, a.property, rfl⟩
  let incl (a : P) : ↥(parameters : Set N) := ⟨liftParameters p a, hcontains a⟩
  let D' : Set (Fin n → N) := {t | Holds dom (liftParameters p) t}
  let r' (x y : Fin n → N) := Holds rel (liftParameters p) (Sum.elim x y)
  have aux {J : Type} (φ : L.Formula (P ⊕ J)) :
      (parameters : Set N).Definable L {t | Holds φ (liftParameters p) t} := by
    apply Set.definable_iff_exists_formula_sum.mpr
    refine ⟨φ.relabel (Sum.map incl id), ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, Formula.realize_relabel]
    have hcomp : Sum.elim (↑) x ∘ Sum.map incl id = Sum.elim (liftParameters p) x := by
      funext i
      cases i <;> rfl
    rw [hcomp]
    rfl
  refine ⟨N, n, parameters, D', r', aux dom, ?_, hordered, hchain⟩
  have hrGraph :
      {t : (Fin n ⊕ Fin n) → N | r' (t ∘ Sum.inl) (t ∘ Sum.inr)} =
      {t | Holds rel (liftParameters p) t} := by
    ext t
    have hsum : Sum.elim (t ∘ Sum.inl) (t ∘ Sum.inr) = t := by
      funext i
      cases i <;> rfl
    change Holds rel (liftParameters p) (Sum.elim (t ∘ Sum.inl) (t ∘ Sum.inr)) ↔
      Holds rel (liftParameters p) t
    rw [hsum]
  rw [hrGraph]
  exact aux rel


end
end NIPOrders
