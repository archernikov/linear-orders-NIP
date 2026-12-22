module

public import NIPOrders.Matchings
public import NIPOrders.Incomparability
public import Mathlib.Data.Finset.Basic
public import Mathlib.Order.Filter.Finite

/-!
# Interleaving row and column choices

The finite extension properties used in Proposition 3.2 are separated
from their type-theoretic source. Rows preserve their prescribed answers
on earlier columns and columns preserve the opposite answers on earlier
rows. The resulting array gives the off-diagonal simultaneous half-graphs.
-/

namespace NIPOrders

@[expose] public section

universe u v w w'

section Interleaving

variable {I : Type u} {X : Type v} {Z : I → Type w} {K : Type w'}
variable (R : ∀ i, X → Z i → Prop)

/-- Realizing a column with a fixed bit on any finitely many earlier rows. -/
def ColumnExtension (i : I) (e : Bool) : Prop :=
  ∀ A : Finset X, ∃ c : Z i, ∀ x ∈ A, R i x c ↔ e = true

/-- Realizing a row with fixed bits on earlier columns, avoiding the listed
equivalences with earlier rows. The equivalences need no axioms here. -/
def RowExtension (E : K → X → X → Prop) (word : I → Bool) : Prop :=
  ∀ (A : Finset X) (B : ∀ i, Finset (Z i)), ∃ x : X,
    (∀ y ∈ A, ∀ j, ¬ E j x y) ∧ ∀ i, ∀ c ∈ B i, R i x c ↔ word i = true

/-- A finitely satisfiable family of column conditions gives the column
extension rule. A proper filter on the column domain records this finite
satisfiability. -/
theorem columnExtension_of_filter {i : I} {e : Bool} (F : Filter (Z i)) [F.NeBot]
    (h : ∀ x, {c | R i x c ↔ e = true} ∈ F) :
    ColumnExtension R i e := by
  intro A
  have hm : (⋂ x ∈ A, {c | R i x c ↔ e = true}) ∈ F :=
    (Filter.biInter_finset_mem A).mpr (fun x _ => h x)
  obtain ⟨c, hc⟩ := Filter.nonempty_of_mem hm
  exact ⟨c, by simpa using hc⟩

/-- For finitely many entries and equivalences, the row extension rule
follows from finite satisfiability of the desired signs and inequivalences.
The filter here is on the specified row domain. -/
theorem rowExtension_of_filter [Finite I] [Finite K]
    {E : K → X → X → Prop} {word : I → Bool} (F : Filter X) [F.NeBot]
    (hR : ∀ i c, {x | R i x c ↔ word i = true} ∈ F)
    (hE : ∀ y j, {x | ¬ E j x y} ∈ F) :
    RowExtension R E word := by
  intro A B
  have hrows : (⋂ y ∈ A, ⋂ j, {x | ¬ E j x y}) ∈ F := (Filter.biInter_finset_mem A).mpr
    (fun y _ => Filter.iInter_mem.mpr (fun j => hE y j))
  have hcols : (⋂ i, ⋂ c ∈ B i, {x | R i x c ↔ word i = true}) ∈ F :=
    Filter.iInter_mem.mpr
      (fun i => (Filter.biInter_finset_mem (B i)).mpr (fun c _ => hR i c))
  obtain ⟨x, hx⟩ := Filter.nonempty_of_mem (Filter.inter_mem hrows hcols)
  refine ⟨x, ?_, ?_⟩
  · simpa using hx.1
  · simpa using hx.2

/-- A simultaneous array with specified signs off the diagonal. -/
def IsHalfGraphArray {J : Type*} [LT J] (E : K → X → X → Prop)
    (word : I → Bool) (row : J → X) (col : ∀ i, J → Z i) : Prop :=
  (∀ ⦃j k⦄, j < k → ∀ i, R i (row j) (col i k) ↔ word i = true) ∧
    (∀ ⦃j k⦄, k < j → ∀ i, R i (row j) (col i k) ↔ word i = false) ∧
    (∀ ⦃j k⦄, j < k → ∀ e, ¬ E e (row k) (row j))

variable {R}

/-- The interleaving of Proposition 3.2. In the construction the later row
makes the prescribed row choice, and the later column makes the complementary
choice. Choosing each column after the row of its own index also gives
the early-row sign on the diagonal. -/
theorem interleave_rows_columns
    {E : K → X → X → Prop} {word : I → Bool}
    (hrow : RowExtension R E word)
    (hcol : ∀ i, ColumnExtension R i (!word i)) :
    ∃ (a : ℕ → X) (b : ∀ i, ℕ → Z i),
      IsHalfGraphArray R E (fun i => !word i) a b ∧
      ∀ i k, R i (a k) (b i k) ↔ word i = false := by
  classical
  let State := Finset X × (∀ i, Finset (Z i))
  let nextRow (s : State) : X := (hrow s.1 s.2).choose
  have rowspec (s : State) :=
    (hrow s.1 s.2).choose_spec
  let nextCol (s : State) (i : I) : Z i := (hcol i (insert (nextRow s) s.1)).choose
  have colspec (s : State) (i : I) :=
    (hcol i (insert (nextRow s) s.1)).choose_spec
  let extend (s : State) : State := (insert (nextRow s) s.1, fun i => insert (nextCol s i) (s.2 i))
  let state : ℕ → State := Nat.rec (∅, fun _ => ∅) (fun _ s => extend s)
  let a (j : ℕ) : X := nextRow (state j)
  let b (i : I) (j : ℕ) : Z i := nextCol (state j) i
  have ha_step (j : ℕ) : a j ∈ (state (j + 1)).1 := Finset.mem_insert_self ..
  have hb_step (i : I) (j : ℕ) : b i j ∈ (state (j + 1)).2 i := Finset.mem_insert_self ..
  have ha_mono : Monotone (fun j => (state j).1) :=
    monotone_nat_of_le_succ (fun j => Finset.subset_insert _ _)
  have hb_mono (i : I) : Monotone (fun j => (state j).2 i) :=
    monotone_nat_of_le_succ (fun j => Finset.subset_insert _ _)
  have ha_mem {j k : ℕ} (hjk : j < k) : a j ∈ (state k).1 :=
    ha_mono (Nat.succ_le_of_lt hjk) (ha_step j)
  have hb_mem (i : I) {j k : ℕ} (hjk : j < k) : b i j ∈ (state k).2 i :=
    hb_mono i (Nat.succ_le_of_lt hjk) (hb_step i j)
  refine ⟨a, b, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro j k hjk i
    exact colspec (state k) i (a j) (Finset.mem_insert_of_mem (ha_mem hjk))
  · intro j k hkj i
    simpa using (rowspec (state j)).2 i (b i k) (hb_mem i hkj)
  · intro j k hjk e
    exact (rowspec (state k)).1 (a j) (ha_mem hjk) e
  · intro i k
    have he := colspec (state k) i (nextRow (state k)) (Finset.mem_insert_self ..)
    change (R i (a k) (b i k) ↔ !word i = true) at he
    simpa using he

/-- Reading the order backwards on finite sublists gives the row signs as
early-row signs. For each length the inequivalences are read in the original
chronological direction. -/
theorem finite_halfGraphs_with_row_signs
    {E : K → X → X → Prop} {word : I → Bool}
    (hrow : RowExtension R E word)
    (hcol : ∀ i, ColumnExtension R i (!word i)) (n : ℕ) :
    ∃ (a : Fin n → X) (b : ∀ i, Fin n → Z i),
      IsHalfGraphArray R (fun e x y => E e y x) word a b := by
  obtain ⟨a, b, ⟨hleft, hright, hE⟩, _⟩ := interleave_rows_columns hrow hcol
  let back (i : Fin n) := i.rev.val
  have hreverses {i j : Fin n} (h : i < j) : back j < back i := Fin.rev_lt_rev.mpr h
  refine ⟨a ∘ back, fun i => b i ∘ back, ?_, ?_, ?_⟩
  · intro j k h i
    simpa using hright (hreverses h) i
  · intro j k h i
    simpa using hleft (hreverses h) i
  · intro j k h i
    exact hE (hreverses h) i

/-- An independent next row making bit `e` at all tested columns allows
an actual difference in that direction against a given earlier row,
provided that the earlier row admits the opposite column bit. -/
theorem exists_actual_difference_of_extensions {E : K → X → X → Prop}
    {word : I → Bool} (hrow : RowExtension R E word)
    (hcol : ∀ i, ColumnExtension R i (!word i)) (y : X) :
    ∃ x, (∀ e, ¬ E e x y) ∧
      ∀ i, ∃ c : Z i, (R i x c ↔ word i = true) ∧ (R i y c ↔ word i = false) := by
  classical
  choose c hc using (fun i => hcol i {y})
  obtain ⟨x, hE, hR⟩ := hrow {y} (fun i => {c i})
  refine ⟨x, hE y (Finset.mem_singleton_self _), fun i => ⟨c i, ?_, ?_⟩⟩
  · exact hR i _ (Finset.mem_singleton_self _)
  · simpa using hc i y (Finset.mem_singleton_self _)

/-- Each column family of the interleaved array has the order property.
Skipping alternate indices gives strict half-graphs in either orientation. -/
theorem orderProperty_of_interleaving
    {E : K → X → X → Prop} {word : I → Bool}
    (hrow : RowExtension R E word)
    (hcol : ∀ i, ColumnExtension R i (!word i)) (i : I) :
    HasOrderProperty (R i) := by
  obtain ⟨a, b, ⟨hbefore, hafter, _⟩, _⟩ := interleave_rows_columns hrow hcol
  intro n
  cases hw : word i
  · refine ⟨fun j => a (2 * j.val + 1), fun k => b i (2 * k.val), ?_⟩
    intro j k
    by_cases hjk : j < k
    · have h := hbefore (show 2 * j.val + 1 < 2 * k.val by omega) i
      simpa [hw, hjk] using h
    · have h := hafter (show 2 * k.val < 2 * j.val + 1 by omega) i
      simpa [hw, hjk] using h
  · refine ⟨fun j => a (2 * j.rev.val), fun k => b i (2 * k.rev.val + 1), ?_⟩
    intro j k
    by_cases hjk : j < k
    · have hl : k.rev < j.rev := Fin.rev_lt_rev.mpr hjk
      have h := hafter (show 2 * k.rev.val + 1 < 2 * j.rev.val by omega) i
      simpa [hw, hjk] using h
    · have hl : j.rev ≤ k.rev := Fin.rev_le_rev.mpr (le_of_not_gt hjk)
      have h := hbefore (show 2 * j.rev.val < 2 * k.rev.val + 1 by omega) i
      simpa [hw, hjk] using h

end Interleaving

section DirectionCriterion

variable {X Z₀ Z₁ : Type*}

/-- An actual difference in sign `e` on a column domain. -/
def ActualBit (R : X → Z₀ → Prop) (x y : X) (e : Bool) : Prop :=
  ∃ c, (R x c ↔ e = true) ∧ (R y c ↔ e = false)

/-- Strict inclusion of the positive traces on a column domain. -/
def StrictTraceInclusion (R : X → Z₀ → Prop) (x y : X) : Prop :=
  (∀ c, R x c → R y c) ∧ ¬ ∀ c, R y c → R x c

instance strictTraceInclusion_isStrictOrder (R : X → Z₀ → Prop) :
    IsStrictOrder X (StrictTraceInclusion R) where
  irrefl _ h := h.2 h.1
  trans _ _ _ hxy hyz :=
    ⟨fun c hx => hyz.1 c (hxy.1 c hx),
      fun h => hxy.2 (fun c hy => h c (hyz.1 c hy))⟩

theorem both_actual_of_incomparable {R : X → Z₀ → Prop} {x y : X}
    (hdiff : ∃ e, ActualBit R x y e)
    (hinc : Incomparable (StrictTraceInclusion R) x y) :
    ActualBit R x y false ∧ ActualBit R x y true := by
  classical
  constructor
  · by_contra hfalse
    apply hinc.2
    have hxy : ∀ c, R y c → R x c := by
      intro c hy
      by_contra hx
      apply hfalse
      exact ⟨c, by simp [hx], by simp [hy]⟩
    refine ⟨hxy, fun hrev => ?_⟩
    obtain ⟨e, c, hx, hy⟩ := hdiff
    cases e
    · exact hfalse ⟨c, hx, hy⟩
    · exact Bool.noConfusion (hy.mp (hrev c (hx.mpr rfl)))
  · by_contra htrue
    apply hinc.1
    have hyx : ∀ c, R x c → R y c := by
      intro c hx
      by_contra hy
      apply htrue
      exact ⟨c, by simp [hx], by simp [hy]⟩
    refine ⟨hyx, fun hrev => ?_⟩
    obtain ⟨e, c, hx, hy⟩ := hdiff
    cases e
    · exact Bool.noConfusion (hx.mp (hrev c (hy.mpr rfl)))
    · exact htrue ⟨c, hx, hy⟩

/-- The actual-word transfer holds if independent rows differ at both
entries and every simultaneous choice of actual bits is a direction. -/
structure PairWordTransfer (R₀ : X → Z₀ → Prop) (R₁ : X → Z₁ → Prop)
    (independent : X → X → Prop) (directions : Bool → Bool → Prop) : Prop where
  differs₀ : ∀ ⦃x y⦄, independent x y → ∃ e, ActualBit R₀ x y e
  differs₁ : ∀ ⦃x y⦄, independent x y → ∃ e, ActualBit R₁ x y e
  transfer : ∀ ⦃x y e₀ e₁⦄, independent x y →
    ActualBit R₀ x y e₀ → ActualBit R₁ x y e₁ → directions e₀ e₁

/-- If a direction's second bit determines its first bit, independent rows
have strictly comparable traces on the first domain. -/
theorem comparable_of_directions_determined
    {R₀ : X → Z₀ → Prop} {R₁ : X → Z₁ → Prop}
    {independent : X → X → Prop} {directions : Bool → Bool → Prop}
    (htransfer : PairWordTransfer R₀ R₁ independent directions)
    (hdet : ∀ ⦃e e' f⦄, directions e f → directions e' f → e = e')
    {x y} (hind : independent x y) :
    StrictTraceInclusion R₀ x y ∨ StrictTraceInclusion R₀ y x := by
  classical
  by_contra! hinc
  obtain ⟨h₀, h₁⟩ := both_actual_of_incomparable (htransfer.differs₀ hind) hinc
  obtain ⟨e, he⟩ := htransfer.differs₁ hind
  exact Bool.noConfusion (hdet (htransfer.transfer hind h₀ he) (htransfer.transfer hind h₁ he))

/-- The first reduction of Corollary 3.4. Here `conclusion` is the existence
of the interpretable infinite linear order. The two theory-specific inputs
are the actual-word transfer and the existence of an incomparable independent
pair under the negation of the conclusion. -/
theorem conclusion_of_two_directions
    {conclusion : Prop} {R₀ : X → Z₀ → Prop} {R₁ : X → Z₁ → Prop}
    {independent : X → X → Prop} {directions : Bool → Bool → Prop}
    (htransfer : PairWordTransfer R₀ R₁ independent directions)
    {orientation : Bool} (htwo : ∀ ⦃e f⦄, directions e f → e = (f ^^ orientation))
    (hpair : ¬conclusion → ∃ x y, independent x y ∧
      Incomparable (StrictTraceInclusion R₀) x y) :
    conclusion := by
  classical
  by_contra h
  obtain ⟨x, y, hind, hinc⟩ := hpair h
  rcases comparable_of_directions_determined htransfer
      (fun {_ _ _} he he' => (htwo he).trans (htwo he').symm) hind with hxy | hyx
  · exact hinc.1 hxy
  · exact hinc.2 hyx

end DirectionCriterion

end
end NIPOrders
