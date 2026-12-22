module

public import NIPOrders.Cuts.Upper
public import NIPOrders.Comparisons

/-!
# The alternating section and its endpoint relation

Choose the fixed columns of an alternating section and reserve a middle
column between the two endpoints. A witness in the section distinguishes
the endpoints. Completeness and extension of endpoint assignments yield
arbitrarily long half-graphs for this definable relation.
-/

@[expose] public section
namespace NIPOrders.Cuts

/-! ## The selected columns and the definable row domain -/

section Frame
open Function BinaryWord
universe u
variable {X : Type u} [Graph X] {R : X → X → Prop} {I : Type}
  {n m : ℕ} {s : Stage I R}

/-- For d = n + 1 the final comparison uses d fixed columns followed by
the two endpoints and a middle position. -/
structure Frame (s : Stage I R) (n m : ℕ) where
  L : Control s.base R (n + 1) m
  pos : Fin (m + 1) → I
  idx : Fin (n + 4) → Fin (m + 1)
  threshold : Threshold R (n + 1)
  reflect : s.Reflecting
  covers : L.Covers s.sys pos
  inj : Injective pos
  wide : Wide (n + 1) idx
  full : ∀ (a : Fin (n + 2) → Fin (n + 4)), Injective a → ∀ w,
    s.sys.Proj R (pos ∘ idx ∘ a) w

theorem Threshold.frame [Nonempty X] [Saturated X] [Tame X] (ht : Threshold R (n + 1)) :
    ∃ (I : Type) (_ : Finite I) (s : Stage I R) (m : ℕ), Nonempty (Frame s n m) := by
  obtain ⟨m, e, hlen, he⟩ := wide_list (n + 1) (n + 4)
  obtain ⟨k, g, hg, hroom⟩ := sparse_list (n + 1) m
  obtain ⟨I, hI, s, l, hl⟩ := ht.tight k
  obtain ⟨L, hL⟩ := hl.control ht (Nat.succ_pos _) hg hroom hlen
  refine ⟨I, hI, s, m, ⟨⟨L, l ∘ g, e, ht, hl.reflect, hL, hl.inj.comp hg.injective, he, ?_⟩⟩⟩
  intro a ha w
  obtain ⟨v, hv, hvw⟩ := force_on (hg.injective.comp (he.mono.injective.comp ha))
    (hroom.comp (e ∘ a)) le_rfl w
  have h := ((hl.exact v).mpr hv.1).sub (g ∘ e ∘ a)
  rw [show v ∘ (g ∘ e ∘ a) = w from hvw] at h
  exact h

namespace Frame
variable (F : Frame s n m)

def axis : Fin (n + 4) → I := F.pos ∘ F.idx
def Q (i) := s.sys.col (F.axis i)
def C (i) := F.L.col (F.idx i)

theorem injective : Injective F.axis := F.inj.comp F.wide.mono.injective
theorem col (i) {z} (h : F.Q i z) : F.C i z := F.covers.col _ h
theorem equal {x y} (h : F.L.eqv x y) (i) : Agree R (F.Q i) x y :=
  F.covers.equal h _
theorem closed (i) : TD s.base (F.Q i) := s.reg.col _
theorem defined (i) : D s.base (F.C i) := F.L.cols _
theorem row {x} (h : s.sys.row x) : F.L.dom x := F.covers.row h
theorem no_alt {x y} (hx : F.L.dom x) (hy : F.L.dom y) (hne : ¬ F.L.eqv x y)
    {e : Fin (n + 3) → Fin (n + 4)} (he : StrictMono e)
    (hall : ∀ j, Allowed R (F.C (e j)) x y (alternatingBit j)) : False := by
  have ha : alternating (alternatingBit (n := n)) := by
    intro i
    simp [alternatingBit]
    omega
  exact (F.L.limit hx hy hne).no_alt (F.wide.mono.comp he) ha hall

def Fixed (c : Fin (n + 1) → X) := ∀ i, F.Q (fixedPosition i) (c i)

theorem exists_fixed [Finite I] [Nonempty X] : ∃ c, F.Fixed c :=
  Classical.axiomOfChoice fun i => (F.reflect.col (F.axis (fixedPosition i))).exists_mem

theorem fixed_same {c c' : Fin (n + 1) → X} (h : F.Fixed c) (he : Same s.base c c') : F.Fixed c' :=
  fun i => ((he.atIdx i).td (F.closed _)).mp (h i)

end Frame

end Frame

/-! ## The edge formula and the opposed section -/

section EdgeFormula
open Function TraceComparison
universe u
variable {X : Type u} [Graph X] {R : X → X → Prop} {I : Type}
  {n m : ℕ} {s : Stage I R} {c : Fin (n + 1) → X} {z v x y : X} {B : Base X}

def SectionAt (R : X → X → Prop) (c : Fin (n + 1) → X) (x : X) :=
  Pins R c sectionWord false x

theorem sectionAt_d {A : Base X} (hr : D₂ A R) (n : ℕ) :
    D₂ A (fun c : Fin (n + 1) → X => SectionAt R c) :=
  Pins.definable hr _ _

def Ends (R : X → X → Prop) (z v x : X) := ¬ R x z ∧ R x v

namespace Frame
variable (F : Frame s n m)

abbrev Row := {x : X // F.L.dom x}

noncomputable def comparison (hc : F.Fixed c) : TraceComparison n F.Row X where
  test x z := @decide (R x.val z) (Classical.propDecidable _)
  domains i := {z | F.C i z}
  fixed := c
  fixed_mem i := F.col _ (hc i)
  equivalent := Eq
  test_eq_of_equivalent := by rintro _ _ rfl _ _ _; rfl

def Edge (c : Fin (n + 1) → X) (z v : X) :=
  ∃ x, F.L.dom x ∧ SectionAt R c x ∧ Ends R z v x

def Opposite (c : Fin (n + 1) → X) (z v : X) :=
  ∃ x, F.L.dom x ∧ Pins R c sectionWord true x ∧ R x z ∧ ¬ R x v

theorem edge_d [Nonempty X] (c : Fin (n + 1) → X) :
    D₂ (s.base.add c) (F.Edge c) := by
  let A := s.base.add c
  have t : Sub A (fun p : (X × X) × X => p) := Sub.refl _
  have hr := s.test.mono (s.base.le_add c)
  refine D.ex (F := fun (p : X × X) x =>
    F.L.dom x ∧ SectionAt R c x ∧ Ends R p.1 p.2 x) ?_
  exact ((F.L.rows.mono (s.base.le_add c)).comp t.second).and
    (((sectionAt_d hr n).comp ((Sub.const (s.base.contains_add c)).pair t.second)).and
      ((hr.comp (t.second.pair t.first.first)).not.and
        (hr.comp (t.second.pair t.first.second))))

variable (hc : F.Fixed c)

theorem answer (a : F.Row) (z : X) (e : Bool) :
    (F.comparison hc).test a z = e ↔ (R a.val z ↔ e = true) := by
  cases e <;> simp [comparison]

theorem retains (g : Fin (n + 4)) (e : Bool) (a b : F.Row) :
    (F.comparison hc).Retains g e a b ↔ Retain R (F.C g) e a.val b.val := by
  simp only [Retains, Retain, F.answer hc]
  rfl

theorem permits (g : Fin (n + 4)) (e : Bool) (a b : F.Row) :
    (F.comparison hc).Allows g e a b ↔ Allowed R (F.C g) a.val b.val e := by
  cases e
  · change (¬ (F.comparison hc).StrictTrace g b a) ↔ _
    simp only [StrictTrace, F.retains hc, Allowed, StrictPart]
    rw [show false = !true from rfl, Retain.opp, Retain.opp]
  · change (¬ (F.comparison hc).StrictTrace g a b) ↔ _
    simp only [StrictTrace, F.retains hc, Allowed, StrictPart]

theorem local_bound (hz : F.Q (leftPosition n) z) :
    (F.comparison hc).NoAlternationAt z := by
  intro a b hne f hf hall
  apply F.no_alt a.property b.property _ hf (fun j => (F.permits hc _ _ _ _).mp (hall j))
  intro h
  apply hne
  exact (F.answer hc _ _ _).mpr ((F.equal h _ _ hz).trans
    ((F.answer hc b z _).mp rfl))

theorem witness (a : F.Row) :
    (F.comparison hc).Witness sectionWord z v a ↔ SectionAt R c a.val ∧ Ends R z v a.val := by
  change (∀ i, (F.comparison hc).test a (c i) = sectionWord i) ∧ _ ↔ _
  simp only [HasEndpoints, F.answer hc, Bool.false_eq_true, iff_false, iff_true]
  rfl

theorem edge_iff :
    F.Edge c z v ↔ ∃ a, (F.comparison hc).Witness sectionWord z v a := by
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨⟨x, hx⟩, (F.witness hc _).mpr h⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, a.property, (F.witness hc _).mp ha⟩

include hc in
theorem disjoint (hz : F.Q (leftPosition n) z) (hv : F.Q (rightPosition n) v)
    (h : F.Edge c z v) (k : F.Opposite c z v) : False := by
  obtain ⟨a, ha⟩ := (F.edge_iff hc).mp h
  obtain ⟨x, hx, hw, hz', hv'⟩ := k
  let b : F.Row := ⟨x, hx⟩
  apply (F.comparison hc).opposed_witnesses_disjoint_at (y := b)
    (F.local_bound hc hz) (F.col _ hz) (F.col _ hv) ha
  exact ⟨fun i => (F.answer hc b _ _).mpr (hw i),
    (F.answer hc b _ _).mpr (by simp [b, hz']),
    (F.answer hc b _ _).mpr (by simp [b, hv'])⟩

end Frame

end EdgeFormula

/-! ## Completing the answers by varying one column -/

section LastColumn
open Function TraceComparison
universe u
variable {X : Type u} [Graph X] {R : X → X → Prop} {I : Type} [Finite I]
  {n m : ℕ} {s : Stage I R} {c : Fin (n + 1) → X} {z v x y : X} {B : Base X}

def withEnds {Y : Type*} (a : Fin (n + 1) → Y) (z v : Y) : Fin (n + 3) → Y :=
  putLast (putLast a z) v

def slot (j : Fin (n + 1)) : Fin (n + 3) := j.castSucc.castSucc
def firstEnd (n : ℕ) : Fin (n + 3) := (Fin.last (n + 1)).castSucc
def lastEnd (n : ℕ) : Fin (n + 3) := Fin.last (n + 2)

@[simp] theorem withEnds_slot {Y : Type*} (a : Fin (n + 1) → Y) (z v : Y) (j) :
    withEnds a z v (slot j) = a j := by simp [withEnds, slot]
@[simp] theorem withEnds_first {Y : Type*} (a : Fin (n + 1) → Y) (z v : Y) :
    withEnds a z v (firstEnd n) = z := by simp [withEnds, firstEnd]
@[simp] theorem withEnds_last {Y : Type*} (a : Fin (n + 1) → Y) (z v : Y) :
    withEnds a z v (lastEnd n) = v := by simp [withEnds, lastEnd]

theorem forall_slots {P : Fin (n + 3) → Prop} :
    (∀ i, P i) ↔ (∀ j, P (slot j)) ∧ P (firstEnd n) ∧ P (lastEnd n) := by
  refine ⟨fun h => ⟨fun j => h _, h _, h _⟩, ?_⟩
  rintro ⟨h, h₁, h₂⟩ i
  cases i using Fin.lastCases with
  | last => exact h₂
  | cast i =>
    cases i using Fin.lastCases with
    | last => exact h₁
    | cast j => exact h j

def positions (n : ℕ) : Fin (n + 3) → Fin (n + 4) := (middlePosition n).succAbove

@[simp] theorem positions_slot (j : Fin (n + 1)) :
    positions n (slot j) = fixedPosition j := by
  unfold positions
  rw [Fin.succAbove_of_castSucc_lt]
  · rfl
  · change j.val < n + 2
    omega

@[simp] theorem positions_first (n : ℕ) :
    positions n (firstEnd n) = leftPosition n := by
  unfold positions
  rw [Fin.succAbove_of_castSucc_lt _ _ (show n + 1 < n + 2 by omega)]
  rfl

@[simp] theorem positions_last (n : ℕ) :
    positions n (lastEnd n) = rightPosition n := by
  unfold positions
  rw [Fin.succAbove_of_le_castSucc _ _ (show n + 2 ≤ n + 2 by omega)]
  rfl

namespace Frame
variable (F : Frame s n m)
def Product (t : Fin (n + 3) → X) := ∀ i, F.Q (positions n i) (t i)

omit [Finite I] in
theorem product (hc : F.Fixed c) (hz : F.Q (leftPosition n) z)
    (hv : F.Q (rightPosition n) v) : F.Product (withEnds c z v) := by
  simp only [Product, forall_slots, positions_slot, withEnds_slot, positions_first, withEnds_first,
    positions_last, withEnds_last]
  exact ⟨hc, hz, hv⟩

variable [Nonempty X] [Saturated X]

/-- First answer on the other columns. Take the chosen column over this
row as well, and transfer the resulting pair back over the fixed columns. -/
theorem complete {t : Fin (n + 3) → X} (ht : F.Product t)
    (w : Fin (n + 3) → Bool) (j : Fin (n + 3)) (hab : s.base ≤ B)
    (hm : ∀ i, i ≠ j → B.Contains (t i))
    {G : Ultrafilter X} (hg : Follows G B (t j))
    (he : Sign (fun z x => R x z) G s.sys.row (w j)) :
    ∃ x, F.L.dom x ∧ ∀ i, R x (t i) ↔ w i = true := by
  let a := positions n ∘ j.succAbove
  have ha : Injective a := Injective.comp Fin.succAbove_right_injective
    Fin.succAbove_right_injective
  obtain ⟨x, hx, hans, _⟩ := F.reflect.project_heir (F.full a ha (w ∘ j.succAbove))
    (z := t ∘ j.succAbove) (fun i => ht _)
  obtain ⟨v, hv⟩ := Follows.realize G (B.add x)
  have hr := s.test.mono hab
  have hh := he.at_param (D₂.swap (hr.mono (B.le_add x))) hx (B.contains_add x) hv
  obtain ⟨y, hy⟩ := ((hv.mono (B.le_add x)).same hg).extend x
  refine ⟨y, F.row ((hy.right.td (s.reg.row.mono hab)).mp hx), fun i => ?_⟩
  by_cases h : i = j
  · subst i
    exact (hy.swap.apply hr).symm.trans hh
  · have hxy := hy.right.apply (hr.comp ((Sub.refl B).pair (Sub.const (hm i h))))
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
    exact hxy.symm.trans (hans k)

end Frame

end LastColumn

/-! ## Realizing the alternating word and its complement -/

section EndAssignments
open Function TraceComparison
universe u
variable {X : Type u} [Graph X] {R : X → X → Prop} {I : Type} [Finite I]
  {n m : ℕ} {s : Stage I R} {c : Fin (n + 1) → X} {z v x y : X} {B : Base X}

namespace Frame
variable [Nonempty X] [Saturated X] (F : Frame s n m)
  {G : Ultrafilter X}

theorem edge_of_left (hc : F.Fixed c) (hz : F.Q (leftPosition n) z)
    (hv : F.Q (rightPosition n) v) (hab : s.base ≤ B)
    (hm : B.Contains c) (hv' : B.Contains v)
    (hg : Follows G B z) (he : Sign (fun z x => R x z) G s.sys.row false) :
    F.Edge c z v := by
  have hmem : ∀ i, i ≠ firstEnd n → B.Contains (withEnds c z v i) := by
    rw [forall_slots]
    simp only [withEnds_slot, withEnds_last]
    exact ⟨fun i _ => (Base.contains_array _ _).mp hm i, fun h => (h rfl).elim, fun _ => hv'⟩
  obtain ⟨x, hx, h⟩ := F.complete (F.product hc hz hv) (withEnds sectionWord false true)
    (firstEnd n) hab hmem (by simpa using hg) (by simpa using he)
  simp only [forall_slots, withEnds_slot, withEnds_first, withEnds_last, Bool.false_eq_true,
    iff_false, iff_true] at h
  exact ⟨x, hx, h⟩

def opposedWord (n : ℕ) := withEnds (fun i : Fin (n + 1) => !sectionWord i) true false

theorem opposite_of_column (hc : F.Fixed c) (hz : F.Q (leftPosition n) z)
    (hv : F.Q (rightPosition n) v) (j : Fin (n + 3)) (hab : s.base ≤ B)
    (hm : ∀ i, i ≠ j → B.Contains (withEnds c z v i))
    (hg : Follows G B (withEnds c z v j))
    (he : Sign (fun z x => R x z) G s.sys.row (opposedWord n j)) :
    F.Opposite c z v := by
  obtain ⟨x, hx, h⟩ := F.complete (F.product hc hz hv) (opposedWord n) j hab hm hg he
  simp only [opposedWord, forall_slots, withEnds_slot, withEnds_first, withEnds_last,
    Bool.false_eq_true, iff_false, iff_true] at h
  exact ⟨x, hx, h⟩

theorem opposite_of_right (hc : F.Fixed c) (hz : F.Q (leftPosition n) z)
    (hv : F.Q (rightPosition n) v) (hab : s.base ≤ B)
    (hm : B.Contains c) (hz' : B.Contains z)
    (hg : Follows G B v) (he : Sign (fun z x => R x z) G s.sys.row false) :
    F.Opposite c z v := by
  apply F.opposite_of_column (G := G) hc hz hv (lastEnd n) hab
  · rw [forall_slots]
    simp only [withEnds_slot, withEnds_first]
    exact ⟨fun i _ => (Base.contains_array _ _).mp hm i, fun _ => hz', fun h => (h rfl).elim⟩
  · simpa using hg
  · simpa [opposedWord] using he

/-- Changing just one fixed column to a suitable coheir forces the
opposite assignment. Consequently the old witness changes its answer. -/
theorem change_answer (hc : F.Fixed c) (hz : F.Q (leftPosition n) z)
    (hv : F.Q (rightPosition n) v) (hab : s.base ≤ B) (hm : B.Contains c)
    (hz' : B.Contains z) (hv' : B.Contains v)
    (j : Fin (n + 1)) {a : X} (ha : F.Q (fixedPosition j) a)
    (hg : Follows G B a) (he : Sign (fun z x => R x z) G s.sys.row (!sectionWord j))
    (hx : F.L.dom x) (hw : SectionAt R c x) (hend : Ends R z v x) :
    ¬ (R x a ↔ sectionWord j = true) := by
  let c' := update c j a
  have hc' : F.Fixed c' := by
    intro i
    by_cases h : i = j
    · subst i; simpa [c'] using ha
    · simpa [c', h] using hc i
  have ho : F.Opposite c' z v := by
    apply F.opposite_of_column (G := G) hc' hz hv (slot j) hab
    · rw [forall_slots]
      simp only [withEnds_slot, withEnds_first, withEnds_last]
      refine ⟨fun i hi => ?_, fun _ => hz', fun _ => hv'⟩
      have h : i ≠ j := fun e => hi (congrArg slot e)
      simpa only [c', update_of_ne h] using (Base.contains_array _ _).mp hm i
    · simpa [c'] using hg
    · simpa [opposedWord] using he
  intro h
  apply F.disjoint hc' hz hv _ ho
  refine ⟨x, hx, fun i => ?_, hend⟩
  by_cases e : i = j
  · subst i; simpa [c'] using h
  · simpa [c', e] using hw i

end Frame

end EndAssignments

/-! ## Arbitrarily long half-graphs on the two endpoint types -/

section EdgeOrder
open Function TraceComparison
universe u
variable {X : Type u} [Graph X] {R : X → X → Prop} {I : Type} [Finite I]
  {n m : ℕ} {s : Stage I R} {c : Fin (n + 1) → X} {z v x y : X} {B : Base X}

theorem order_property_of_extensions {Y Z : Type*} {E : Y → Z → Prop}
    (hl : ∀ k (b : Fin k → Z), ∃ a, ∀ j, E a (b j))
    (hr : ∀ k (a : Fin k → Y), ∃ b, ∀ i, ¬ E (a i) b) : HasOrderProperty E := by
  intro k
  induction k with
  | zero => exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨a, b, h⟩ := ih
    obtain ⟨u, hu⟩ := hl k b
    obtain ⟨v, hv⟩ := hr (k + 1) (Fin.cons u a)
    refine ⟨Fin.cons u a, Fin.cons v b, fun i j => ?_⟩
    cases j using Fin.cases with
    | zero => simp [hv i]
    | succ j =>
      cases i using Fin.cases with
      | zero => simp [hu j]
      | succ i => simp [h i j]

namespace Frame
variable [Nonempty X] [Saturated X] (F : Frame s n m)

def relation (c : Fin (n + 1) → X) :=
  OnRectangle (F.Edge c) {z | F.Q (leftPosition n) z} {v | F.Q (rightPosition n) v}

theorem edge_order (hc : F.Fixed c) : HasOrderProperty (F.relation c) := by
  apply order_property_of_extensions
  · intro k b
    let p := (c, fun i => (b i).val)
    let B := s.base.add p
    obtain ⟨hm, hm'⟩ := (Base.contains_pair _ _ _).mp (s.base.contains_add p)
    obtain ⟨G, hG, he⟩ := F.reflect.column (F.axis (leftPosition n)) false
    obtain ⟨z, hz⟩ := Follows.realize G B
    have hz' := hG.mem (F.reflect.col _) (s.base.le_add p) hz
    exact ⟨⟨z, hz'⟩, fun j => F.edge_of_left hc hz' (b j).property (s.base.le_add p) hm
      ((Base.contains_array _ _).mp hm' j) hz he⟩
  · intro k a
    let p := (c, fun i => (a i).val)
    let B := s.base.add p
    obtain ⟨hm, hm'⟩ := (Base.contains_pair _ _ _).mp (s.base.contains_add p)
    obtain ⟨G, hG, he⟩ := F.reflect.column (F.axis (rightPosition n)) false
    obtain ⟨v, hv⟩ := Follows.realize G B
    have hv' := hG.mem (F.reflect.col _) (s.base.le_add p) hv
    refine ⟨⟨v, hv'⟩, fun i h => F.disjoint hc (a i).property hv' h ?_⟩
    exact F.opposite_of_right hc (a i).property hv' (s.base.le_add p) hm
      ((Base.contains_array _ _).mp hm' i) hv he

theorem matching [ShortOrders X] (hc : F.Fixed c) (k : ℕ) :
    HasInducedMatching (F.relation c) k :=
  unbounded_matching (F.edge_d c) ((F.closed _).mono (s.base.le_add c))
    ((F.closed _).mono (s.base.le_add c)) (F.edge_order hc) k

end Frame

end EdgeOrder

end NIPOrders.Cuts
