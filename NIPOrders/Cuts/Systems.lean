module

public import NIPOrders.Cuts.Types
public import NIPOrders.DirectionSystems
public import NIPOrders.Ramsey
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Option

/-!
# Simultaneous half-graphs and reflecting systems

A system has one set of rows, an indexed family of sets of columns and
a separation condition on rows. A direction prescribes the orientations
of the simultaneous half-graphs. The construction of a reflecting stage
in `Stage.exists_reflecting` resolves countably many demands at each step
and passes to a limit while preserving arbitrary finite lengths.
-/

@[expose] public section
namespace NIPOrders.Cuts

/-!
## Systems of simultaneous half-graphs for one formula

Each system has finitely many lists. Its row restrictions and separation
requirements may be infinite conjunctions. Extra lists are allowed when
passing to a refinement.
-/

section System
open DirectionSystems Set Filter
universe u
variable {X : Type u} {I J K : Type}

structure Sys (I : Type) (X : Type u) where
  row : X → Prop
  col : I → X → Prop
  sep : X → X → Prop

namespace Sys

variable {S T : Sys I X} {U : Sys J X} {R : X → X → Prop} {w : I → Bool}

def diagram (S : Sys I X) (R : X → X → Prop) : DirectionSystems.System I X X :=
  ⟨S.row, S.col, fun _ => R, S.sep⟩

abbrev Draw (S : Sys I X) (R : X → X → Prop) (w : I → Bool) (n : ℕ) :=
  HalfGraph (S.diagram R) n w

def Dir (S : Sys I X) (R : X → X → Prop) (w : I → Bool) : Prop :=
  Direction (S.diagram R) w

def Long (S : Sys I X) (R : X → X → Prop) : Prop := ∃ w, S.Dir R w

theorem Dir.flip (h : S.Dir R w) : S.Dir R (fun i => !w i) :=
  Direction.complement h

theorem Dir.long (h : S.Dir R w) : S.Long R := ⟨w, h⟩

theorem long_of_all [Finite I] (h : ∀ n, ∃ w, Nonempty (S.Draw R w n)) :
    S.Long R := by
  let := Fintype.ofFinite I
  exact exists_direction_of_infiniteLength h

theorem Long.draw (h : S.Long R) (n : ℕ) : ∃ w, Nonempty (S.Draw R w n) :=
  h.elim fun w hw => ⟨w, hw n⟩

/-- Restrict three sorts of data at once. -/
def cut (S : Sys I X) (p : X → Prop) (q : I → X → Prop) (d : X → X → Prop) : Sys I X :=
  ⟨fun x => S.row x ∧ p x, fun i z => S.col i z ∧ q i z, fun x y => S.sep x y ∧ d x y⟩

def rows (S : Sys I X) (p : X → Prop) : Sys I X :=
  { S with row := fun x => S.row x ∧ p x }

def cols (S : Sys I X) (q : I → X → Prop) : Sys I X :=
  { S with col := fun i z => S.col i z ∧ q i z }

def apart (S : Sys I X) (d : X → X → Prop) : Sys I X :=
  { S with sep := fun x y => S.sep x y ∧ d x y }

def copy (S : Sys I X) (f : J → I) : Sys J X := ⟨S.row, S.col ∘ f, S.sep⟩

theorem Dir.copy (h : S.Dir R w) (f : J → I) : (S.copy f).Dir R (w ∘ f) :=
  Direction.copy h f

theorem Long.copy (h : S.Long R) (f : J → I) : (S.copy f).Long R :=
  h.elim fun _ hw => (hw.copy f).long

structure Below (T S : Sys I X) : Prop where
  row : ∀ ⦃x⦄, T.row x → S.row x
  col : ∀ i ⦃x⦄, T.col i x → S.col i x
  sep : ∀ ⦃x y⦄, T.sep x y → S.sep x y

instance : LE (Sys I X) := ⟨Below⟩
instance : PartialOrder (Sys I X) where
  le_refl _ := ⟨fun _ => id, fun _ _ => id, fun _ _ => id⟩
  le_trans _ _ _ h k :=
    ⟨fun _ e => k.row (h.row e), fun i _ e => k.col i (h.col i e), fun _ _ e => k.sep (h.sep e)⟩
  le_antisymm := by
    rintro ⟨p, q, d⟩ ⟨p', q', d'⟩ h k
    have he : p = p' := funext fun _ => propext ⟨fun e => h.row e, fun e => k.row e⟩
    have hf : q = q' := funext fun i => funext fun _ => propext ⟨fun e => h.col i e, fun e => k.col i e⟩
    have hg : d = d' := funext fun _ => funext fun _ => propext ⟨fun e => h.sep e, fun e => k.sep e⟩
    rw [he, hf, hg]

theorem row_of_le (h : T ≤ S) {x : X} (hx : T.row x) : S.row x := Below.row h hx
theorem col_of_le (h : T ≤ S) (i : I) {x : X} (hx : T.col i x) : S.col i x := Below.col h i hx
theorem sep_of_le (h : T ≤ S) {x y : X} (hx : T.sep x y) : S.sep x y := Below.sep h hx

theorem cut_le (S : Sys I X) (p q d) : S.cut p q d ≤ S :=
  ⟨fun _ h => h.1, fun _ _ h => h.1, fun _ _ h => h.1⟩
theorem rows_le (S : Sys I X) (p) : S.rows p ≤ S :=
  ⟨fun _ h => h.1, fun _ _ => id, fun _ _ => id⟩
theorem cols_le (S : Sys I X) (q) : S.cols q ≤ S :=
  ⟨fun _ => id, fun _ _ h => h.1, fun _ _ => id⟩
theorem apart_le (S : Sys I X) (d) : S.apart d ≤ S :=
  ⟨fun _ => id, fun _ _ => id, fun _ _ h => h.1⟩

theorem copy_le (h : T ≤ S) (f : J → I) : T.copy f ≤ S.copy f :=
  ⟨fun _ => row_of_le h, fun i _ => col_of_le h (f i), fun _ _ => sep_of_le h⟩

theorem Dir.mono (h : T.Dir R w) (hle : T ≤ S) : S.Dir R w :=
  Direction.forget (f := id) (S := S.diagram R) (T := T.diagram R) h
    ⟨fun _ => row_of_le hle, fun i _ => col_of_le hle i,
      fun _ _ _ => Iff.rfl, fun _ _ => sep_of_le hle⟩

theorem Long.mono (h : T.Long R) (hle : T ≤ S) : S.Long R :=
  h.elim fun _ hw => (hw.mono hle).long

/-- A finite pattern, now written as a predicate on tuple variables. -/
abbrev Grid (I : Type) (X : Type u) (n : ℕ) := (Fin n → X) × (I → Fin n → X)

def Pattern (S : Sys I X) (R : X → X → Prop) (w : I → Bool) {n : ℕ} (g : Grid I X n) :=
  (∀ a, S.row (g.1 a)) ∧
  (∀ i a, S.col i (g.2 i a)) ∧
  (∀ a b, a ≠ b → S.sep (g.1 a) (g.1 b)) ∧
  (∀ i a b, a < b → (R (g.1 a) (g.2 i b) ↔ w i = true)) ∧
  (∀ i a b, b < a → (R (g.1 a) (g.2 i b) ↔ w i = false))

theorem exists_pattern_iff {n : ℕ} : (∃ g : Grid I X n, S.Pattern R w g) ↔ Nonempty (S.Draw R w n) := by
  constructor
  · rintro ⟨⟨a, b⟩, h₁, h₂, h₃, h₄, h₅⟩
    exact ⟨⟨a, b, h₁, h₂, h₃, h₄, h₅⟩⟩
  · rintro ⟨g⟩
    exact ⟨(g.row, g.col), g.mem_rows, g.mem_cols, g.separated, g.above, g.below⟩

/-- Resolving a binary partition of any one list by taking a sublist. -/
theorem Dir.partition (h : S.Dir R w) (p : X → Prop) (choice : Option I) :
    ∃ e : Bool, (S.cut (fun x => choice = none → (p x ↔ e = true))
      (fun i z => choice = some i → (p z ↔ e = true)) (fun _ _ => True)).Dir R w := by
  classical
  let bit (x : X) := decide (p x)
  let only (e : Bool) := S.cut (fun x => choice = none → (p x ↔ e = true))
      (fun i z => choice = some i → (p z ↔ e = true)) (fun _ _ => True)
  by_contra! hn
  have bad (e : Bool) : ∃ n, ¬ Nonempty ((only e).Draw R w n) :=
    not_forall.mp (hn e)
  choose n hbad using bad
  let k := max (n true) (n false)
  obtain ⟨m, hm⟩ := finiteRamsey_increasing (C := Bool) 1 k
  obtain ⟨g⟩ := h m
  let a (j : Fin m) := choice.elim (g.row j) (fun i => g.col i j)
  obtain ⟨f, e, hf, hc⟩ := hm (fun s => bit (a (s 0)))
  have H (j : Fin k) : p (a (f j)) ↔ e = true := by
    have ht : bit (a (f j)) = e := hc (fun _ => j) (by
      intro i j h; omega)
    simp [← ht, bit]
  have he : n e ≤ k := by cases e; exact le_max_right ..; exact le_max_left ..
  let t := f ∘ Fin.castLE he
  let r := g.reindex t (hf.comp (Fin.strictMono_castLE he))
  apply hbad e
  refine ⟨⟨r.row, r.col, fun j => ⟨r.mem_rows j, ?_⟩, fun i j => ⟨r.mem_cols i j, ?_⟩,
    fun i j h => ⟨r.separated i j h, trivial⟩, r.above, r.below⟩⟩
  · intro h
    subst choice
    exact H _
  · intro h
    subst choice
    exact H _

end Sys

end System

/-! ## Definability of finite systems and closedness of infinite length -/

section Families
open Set
universe u
variable {X Y Z W : Type u} [Graph X] [Block X Y] [Block X Z] [Block X W]
  {A B : Base X} {I J : Type}

abbrev D₂ (A : Base X) (p : Y → Z → Prop) := D A (fun t : Y × Z => p t.1 t.2)
abbrev TD₂ (A : Base X) (p : Y → Z → Prop) := TD A (fun t : Y × Z => p t.1 t.2)

omit [Graph X] in
theorem Sub.first {f : Y → Z × W} (h : Sub A f) : Sub A (fun y => (f y).1) :=
  (Sub.fst A).comp h
omit [Graph X] in
theorem Sub.second {f : Y → Z × W} (h : Sub A f) : Sub A (fun y => (f y).2) :=
  (Sub.snd A).comp h
omit [Graph X] in
theorem Sub.idx [Countable I] {f : Y → I → Z} (h : Sub A f) (i : I) :
    Sub A (fun y => f y i) := (Sub.atIdx A i).comp h
theorem TD.guard {p : Y → Prop} (h : TD A p) (b : Prop) : TD A (fun y => b → p y) :=
  ((D.const A (¬b)).td.or h).of_iff fun _ => by tauto
theorem D.guard {p : Y → Prop} (h : D A p) (b : Prop) : D A (fun y => b → p y) :=
  (D.const A b).imp h

/-- Separation means avoiding any number of definable equivalences. -/
def Separated (A : Base X) (d : X → X → Prop) : Prop :=
  ∀ x y, ¬ d x y → ∃ E : X → X → Prop, D₂ A E ∧ Equivalence E ∧
    (∀ u v, d u v → ¬ E u v) ∧ E x y

namespace Separated
variable {d e : X → X → Prop}

theorem mono (h : Separated A d) (hle : A ≤ B) : Separated B d := by
  intro x y hxy
  obtain ⟨E, hE, ht, hs, he⟩ := h x y hxy
  exact ⟨E, hE.mono hle, ht, hs, he⟩

theorem symm (h : Separated A d) {x y} (hxy : d x y) : d y x := by
  by_contra hn
  obtain ⟨_, _, hE, hs, he⟩ := h y x hn
  exact hs x y hxy (hE.symm he)

theorem td (h : Separated A d) : TD₂ A d := by
  rintro ⟨x, y⟩ ht
  by_contra hn
  obtain ⟨E, hE, _, hs, he⟩ := h x y hn
  exact ht _ hE.not (fun p hp => hs _ _ hp) he

theorem of_equiv (hd : D₂ A d) (he : Equivalence d) :
    Separated A (fun x y => ¬ d x y) :=
  fun _ _ h => ⟨d, hd, he, fun _ _ => id, Classical.not_not.mp h⟩

theorem trivial (A : Base X) : Separated A (fun _ _ => True) :=
  fun _ _ h => (h True.intro).elim

theorem and (hd : Separated A d) (he : Separated A e) :
    Separated A (fun x y => d x y ∧ e x y) := by
  intro x y h
  by_cases h₁ : d x y
  · obtain ⟨E, hE, heq, hs, hxy⟩ := he _ _ (fun ht => h ⟨h₁, ht⟩)
    exact ⟨E, hE, heq, fun u v huv => hs u v huv.2, hxy⟩
  · obtain ⟨E, hE, heq, hs, hxy⟩ := hd _ _ h₁
    exact ⟨E, hE, heq, fun u v huv => hs u v huv.1, hxy⟩

theorem all {J : Sort*} {f : J → X → X → Prop} (h : ∀ j, Separated A (f j)) :
    Separated A (fun x y => ∀ j, f j x y) := by
  intro x y hn
  obtain ⟨j, hj⟩ := not_forall.mp hn
  obtain ⟨E, hE, heq, hs, hxy⟩ := h j _ _ hj
  exact ⟨E, hE, heq, fun u v huv => hs u v (huv j), hxy⟩

end Separated

namespace Sys
variable {S : Sys I X} {R : X → X → Prop} {w : I → Bool}

structure Regular (A : Base X) (S : Sys I X) : Prop where
  row : TD A S.row
  col : ∀ i, TD A (S.col i)
  sep : Separated A S.sep

theorem Regular.mono (h : Regular A S) (hab : A ≤ B) : Regular B S :=
  ⟨h.row.mono hab, fun i => (h.col i).mono hab, h.sep.mono hab⟩

theorem Regular.copy (h : Regular A S) (f : J → I) : Regular A (S.copy f) :=
  ⟨h.row, fun i => h.col (f i), h.sep⟩

theorem Regular.cut (h : Regular A S) {p q d}
    (hp : TD A p) (hq : ∀ i, TD A (q i)) (hd : Separated A d) :
    Regular A (S.cut p q d) :=
  ⟨h.row.and hp, fun i => (h.col i).and (hq i), h.sep.and hd⟩
theorem Regular.rows (h : Regular A S) {p} (hp : TD A p) : Regular A (S.rows p) :=
  ⟨h.row.and hp, h.col, h.sep⟩
theorem Regular.cols (h : Regular A S) {q : I → X → Prop} (hq : ∀ i, TD A (q i)) :
    Regular A (S.cols q) := ⟨h.row, fun i => (h.col i).and (hq i), h.sep⟩
theorem Regular.apart (h : Regular A S) {d} (hd : Separated A d) : Regular A (S.apart d) :=
  ⟨h.row, h.col, h.sep.and hd⟩

structure Family (A : Base X) (f : Y → Sys I X) : Prop where
  row : TD A (fun t : Y × X => (f t.1).row t.2)
  col : ∀ i, TD A (fun t : Y × X => (f t.1).col i t.2)
  sep : TD A (fun t : Y × X × X => (f t.1).sep t.2.1 t.2.2)

theorem Regular.family (h : Regular A S) : Family A (fun _ : Y => S) :=
  ⟨h.row.comp (Sub.snd A), fun i => (h.col i).comp (Sub.snd A), h.sep.td.comp (Sub.snd A)⟩

theorem Regular.family_rows (h : Regular A S) {p : Y → X → Prop} (hp : TD₂ A p) :
    Family A (fun y => S.rows (p y)) :=
  ⟨(h.family.row.and hp), h.family.col, h.family.sep⟩

theorem Regular.family_cols (h : Regular A S) {q : Y → I → X → Prop}
    (hq : ∀ i, TD₂ A (fun y => q y i)) : Family A (fun y => S.cols (q y)) :=
  ⟨h.family.row, fun i => (h.family.col i).and (hq i), h.family.sep⟩

variable [Finite I] {f : Y → Sys I X}

theorem Family.pattern (hf : Family A f) (hR : D₂ A R) (w : I → Bool) (n : ℕ) :
    TD A (fun t : Y × Grid I X n => (f t.1).Pattern R w t.2) := by
  let G := Y × Grid I X n
  have arg : Sub A (fun t : G => t.1) := Sub.fst A
  have cfg : Sub A (fun t : G => t.2) := Sub.snd A
  have row (a : Fin n) : Sub A (fun t : G => t.2.1 a) := cfg.first.idx a
  have col (i : I) (a : Fin n) : Sub A (fun t : G => t.2.2 i a) := (cfg.second.idx i).idx a
  have rel (i : I) (a b : Fin n) := hR.comp ((row a).pair (col i b))
  unfold Pattern
  exact (TD.all fun a => hf.row.comp (arg.pair (row a))).and
    ((TD.all fun i => TD.all fun a => (hf.col i).comp (arg.pair (col i a))).and
      ((TD.all fun a => TD.all fun b =>
        (hf.sep.comp (arg.pair ((row a).pair (row b)))).guard (a ≠ b)).and
        ((TD.all fun i => TD.all fun a => TD.all fun b =>
          ((rel i a b).iff (D.const A (w i = true))).td.guard (a < b)).and
          (TD.all fun i => TD.all fun a => TD.all fun b =>
          ((rel i a b).iff (D.const A (w i = false))).td.guard (b < a)))))

theorem Family.dir [Nonempty X] [Saturated X] (hf : Family A f) (hR : D₂ A R) (w : I → Bool) :
    TD A (fun y => (f y).Dir R w) :=
  (TD.all (F := fun n y => ∃ g : Grid I X n, (f y).Pattern R w g)
    fun n => TD.ex (F := fun y g => (f y).Pattern R w g) (hf.pattern hR w n)).of_iff
      fun _ => forall_congr' (fun _ => exists_pattern_iff)

theorem Family.long [Nonempty X] [Saturated X] (hf : Family A f) (hR : D₂ A R) :
    TD A (fun y => (f y).Long R) := by
  let := Fintype.ofFinite I
  exact TD.any (F := fun w y => (f y).Dir R w) (hf.dir hR)

end Sys

end Families

/-! ## Passing to the intersection of a sequence of restrictions -/

section Limits
open Set Filter DirectionSystems
universe u
variable {X Y : Type u} [Graph X] [Saturated X] [Block X Y] {A : Base X}

theorem TD.of_directed {J : Type*} [Nonempty J] {p : J → Y → Prop}
    (hd : ∀ i, TD A (p i)) (hm : ∀ i j, ∃ k, ∀ y, p k y → p i y ∧ p j y)
    (hn : ∀ i, ∃ y, p i y) : ∃ y, ∀ i, p i y := by
  classical
  apply TD.realize hd
  intro s
  have sub : ∃ k, ∀ y, p k y → ∀ i ∈ s, p i y := by
    induction s using Finset.induction_on with
    | empty => exact ⟨Classical.arbitrary _, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨j, hj⟩ := ih
      obtain ⟨k, hk⟩ := hm i j
      refine ⟨k, fun y hy => ?_⟩
      simp only [Finset.forall_mem_insert]
      exact ⟨(hk y hy).1, hj y (hk y hy).2⟩
  obtain ⟨k, hk⟩ := sub
  obtain ⟨y, hy⟩ := hn k
  exact ⟨y, hk y hy⟩

theorem TD.of_decreasing {p : ℕ → Y → Prop}
    (hd : ∀ n, TD A (p n)) (hm : ∀ ⦃n m⦄, n ≤ m → ∀ y, p m y → p n y)
    (hn : ∀ n, ∃ y, p n y) : ∃ y, ∀ n, p n y :=
  TD.of_directed hd (fun i j => ⟨max i j, fun y h =>
    ⟨hm (le_max_left ..) y h, hm (le_max_right ..) y h⟩⟩) hn

namespace Sys
variable {I : Type} [Finite I] {R : X → X → Prop} {S T : Sys I X} {w : I → Bool}

omit [Graph X] [Saturated X] [Finite I] in
theorem draw_le {n m : ℕ} (hle : T ≤ S)
    (ht : Nonempty (T.Draw R w m)) (hnm : n ≤ m) : Nonempty (S.Draw R w n) := by
  obtain ⟨g⟩ := ht
  let g' := g.reindex (Fin.castLE hnm) (Fin.strictMono_castLE hnm)
  exact ⟨⟨g'.row, g'.col, fun a => row_of_le hle (g'.mem_rows a),
    fun i a => col_of_le hle i (g'.mem_cols i a),
    fun a b h => sep_of_le hle (g'.separated a b h), g'.above, g'.below⟩⟩

omit [Graph X] [Saturated X] [Finite I] in
theorem draw_restrict {n m : ℕ} (h : Nonempty (S.Draw R w m)) (hnm : n ≤ m) :
    Nonempty (S.Draw R w n) := h.map fun g => g.reindex (Fin.castLE hnm) (Fin.strictMono_castLE hnm)

omit [Saturated X] in
theorem Regular.pattern (h : Regular A S) (hr : D₂ A R) (w : I → Bool) (n : ℕ) :
    TD A (fun g : Grid I X n => S.Pattern R w g) := by
  exact (h.family.pattern (Y := Grid I X n) hr w n).comp ((Sub.refl _).pair (Sub.refl _))

variable {J : Type*} {s : J → Sys I X}

def meet (s : J → Sys I X) : Sys I X :=
  ⟨fun x => ∀ j, (s j).row x, fun i z => ∀ j, (s j).col i z, fun x y => ∀ j, (s j).sep x y⟩

omit [Graph X] [Saturated X] [Finite I] in
theorem meet_le (s : J → Sys I X) (j : J) : meet s ≤ s j :=
  ⟨fun _ h => h j, fun _ _ h => h j, fun _ _ h => h j⟩

omit [Graph X] [Saturated X] [Finite I] in
theorem le_meet (h : ∀ j, S ≤ s j) : S ≤ meet s :=
  ⟨fun _ hx j => row_of_le (h j) hx, fun i _ hx j => col_of_le (h j) i hx,
    fun _ _ hx j => sep_of_le (h j) hx⟩

omit [Saturated X] [Finite I] in
theorem Regular.meet (h : ∀ j, Regular A (s j)) : Regular A (Sys.meet s) :=
  ⟨TD.all fun j => (h j).row, fun i => TD.all fun j => (h j).col i,
    Separated.all fun j => (h j).sep⟩

theorem meet_dir [Nonempty J] (hr : D₂ A R) (hs : ∀ j, Regular A (s j))
    (hm : ∀ i j, ∃ k, s k ≤ s i ∧ s k ≤ s j) (hd : ∀ j, (s j).Dir R w) :
    (meet s).Dir R w := by
  intro n
  have down {i k} (h : s k ≤ s i) (g : Grid I X n) (hg : (s k).Pattern R w g) :
      (s i).Pattern R w g :=
    ⟨fun a => row_of_le h (hg.1 a), fun j a => col_of_le h j (hg.2.1 j a),
      fun a b e => sep_of_le h (hg.2.2.1 a b e), hg.2.2.2⟩
  obtain ⟨g, hg⟩ := TD.of_directed (p := fun j g => (s j).Pattern (n := n) R w g)
    (fun j => (hs j).pattern hr w n)
    (fun i j => by
      obtain ⟨k, hk, hl⟩ := hm i j
      exact ⟨k, fun g h => ⟨down hk g h, down hl g h⟩⟩)
    (fun j => exists_pattern_iff.mpr (hd j n))
  exact exists_pattern_iff.mp ⟨g, fun a j => (hg j).1 a,
    fun i a j => (hg j).2.1 i a, fun a b e j => (hg j).2.2.1 a b e,
    (hg (Classical.arbitrary J)).2.2.2⟩

theorem meet_long {s : ℕ → Sys I X} (hr : D₂ A R) (hs : ∀ j, Regular A (s j))
    (hm : Antitone s) (hd : ∀ j, (s j).Long R) : (meet s).Long R := by
  classical
  let := Fintype.ofFinite I
  have hw : ∃ w, ∀ᶠ i in (hyperfilter ℕ).toFilter, (s i).Dir R w :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall hd)
  obtain ⟨w, hw⟩ := hw
  refine ⟨w, meet_dir hr hs (fun i j => ⟨max i j, hm (le_max_left ..), hm (le_max_right ..)⟩)
    (fun j => ?_)⟩
  obtain ⟨k, hk, hle⟩ :=
    (hw.and ((eventually_ge_atTop j).filter_mono Nat.hyperfilter_le_atTop)).exists
  exact hk.mono (hm hle)

variable [Nonempty X] {f : Y → Sys I X}

theorem Family.draw (hf : Family A f) (hr : D₂ A R) (w : I → Bool) (n : ℕ) :
    TD A (fun y => Nonempty ((f y).Draw R w n)) :=
  (TD.ex (F := fun y (g : Grid I X n) => (f y).Pattern R w g) (hf.pattern hr w n)).of_iff
    fun _ => exists_pattern_iff

theorem Family.exists_dir {p : Y → Prop} (hf : Family A f) (hr : D₂ A R)
    (hp : TD A p) (h : ∀ n, ∃ y, p y ∧ Nonempty ((f y).Draw R w n)) :
    ∃ y, p y ∧ (f y).Dir R w := by
  obtain ⟨y, hy⟩ := TD.of_decreasing (p := fun n y => p y ∧ Nonempty ((f y).Draw R w n))
    (fun n => hp.and (hf.draw hr w n)) (fun _ _ e _ hy => ⟨hy.1, draw_restrict hy.2 e⟩) h
  exact ⟨y, (hy 0).1, fun n => (hy n).2⟩

/-- Each column list has a column splitting the row domain into two
large parts. Each original direction works on both parts. -/
theorem Dir.split (h : S.Dir R w) (hs : Regular A S) (hr : D₂ A R) (i : I) :
    ∃ c, S.col i c ∧ ∀ e : Bool, (S.rows (fun x => R x c ↔ e = true)).Dir R w := by
  let f (e : Bool) (c : X) := S.rows (fun x => R x c ↔ e = true)
  have hd (e : Bool) : Family A (f e) :=
    hs.family_rows (p := fun c x => R x c ↔ e = true)
      ((hr.comp ((Sub.snd _).pair (Sub.fst _))).iff (D.const A _)).td
  let cond (n : ℕ) (c : X) := S.col i c ∧ ∀ e, Nonempty ((f e c).Draw R w n)
  have htd (n : ℕ) : TD A (cond n) :=
    (hs.col i).and (TD.all fun e => (hd e).draw hr w n)
  have hex (n : ℕ) : ∃ c, cond n c := by
    obtain ⟨g⟩ := h (2 * n + 1)
    let mid : Fin (2 * n + 1) := ⟨n, by omega⟩
    refine ⟨g.col i mid, g.mem_cols i mid, fun e => ?_⟩
    by_cases he : e = w i
    · let a (j : Fin n) : Fin (2 * n + 1) := ⟨j, by omega⟩
      let r := g.reindex a (fun _ _ h => h)
      exact ⟨⟨r.row, r.col, fun j => ⟨r.mem_rows j, by
        rw [he]; exact g.above i (a j) mid j.isLt⟩,
        r.mem_cols, r.separated, r.above, r.below⟩⟩
    · let a (j : Fin n) : Fin (2 * n + 1) := ⟨n + 1 + j.val, by omega⟩
      let r := g.reindex a (fun _ _ h => Nat.add_lt_add_left h _)
      have hh : w i = false ↔ e = true := by revert he; cases e <;> cases w i <;> decide
      exact ⟨⟨r.row, r.col, fun j => ⟨r.mem_rows j,
        (g.below i (a j) mid (show n < n + 1 + j.val by omega)).trans hh⟩,
        r.mem_cols, r.separated, r.above, r.below⟩⟩
  obtain ⟨c, hc⟩ := TD.of_decreasing htd
    (fun _ _ e _ h => ⟨h.1, fun b => draw_restrict (h.2 b) e⟩) hex
  exact ⟨c, (hc 0).1, fun b n => (hc n).2 b⟩

end Sys

end Limits

/-! ## Refinement over increasing countable bases -/

section Stages
open Set
universe u

/-- A countable family of upward-closed dense requirements has a common
solution in any preorder admitting upper bounds for increasing sequences. -/
theorem process_countable {α : Type*} [Preorder α]
    (lim : ∀ s : ℕ → α, Monotone s → ∃ b, ∀ n, s n ≤ b)
    {I : Type*} [Countable I] {p : I → α → Prop}
    (dense : ∀ i a, ∃ b, a ≤ b ∧ p i b)
    (up : ∀ i a b, a ≤ b → p i a → p i b) (a : α) : ∃ b, a ≤ b ∧ ∀ i, p i b := by
  classical
  cases isEmpty_or_nonempty I with
  | inl _ => exact ⟨a, le_rfl, fun i => isEmptyElim i⟩
  | inr _ =>
    obtain ⟨f, hf⟩ := (countable_univ (α := I)).exists_eq_range univ_nonempty
    choose next hle hp using dense
    let s : ℕ → α := Nat.rec a (fun n v => next (f n) v)
    obtain ⟨b, hb⟩ := lim s (monotone_nat_of_le_succ (fun n => hle _ _))
    refine ⟨b, hb 0, fun i => ?_⟩
    obtain ⟨n, rfl⟩ := (show i ∈ range f by rw [← hf]; trivial)
    exact up _ _ _ (hb (n + 1)) (hp _ _)

variable {X : Type u} [Graph X] {I : Type} {R : X → X → Prop}

/-- Parameter growth and narrowing the domains go in opposite directions. -/
structure Stage (I : Type) {X : Type u} [Graph X] (R : X → X → Prop) where
  base : Base X
  sys : Sys I X
  test : D₂ base R
  reg : Sys.Regular base sys
  long : sys.Long R

namespace Stage

instance : LE (Stage I R) := ⟨fun a b => a.base ≤ b.base ∧ b.sys ≤ a.sys⟩
instance : PartialOrder (Stage I R) where
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨le_trans h.1 k.1, le_trans k.2 h.2⟩
  le_antisymm := by
    rintro ⟨a, s, _, _, _⟩ ⟨b, t, _, _, _⟩ h k
    obtain rfl : a = b := le_antisymm h.1 k.1
    obtain rfl : t = s := le_antisymm h.2 k.2
    rfl

theorem base_mono : Monotone (base (I := I) (R := R)) := fun _ _ h => h.1
theorem sys_anti : Antitone (sys (I := I) (R := R)) := fun _ _ h => h.2

variable [Finite I] [Saturated X]

theorem chain_limit (s : ℕ → Stage I R) (hm : Monotone s) :
    ∃ b : Stage I R, b.base = Base.join (fun n => (s n).base) ∧ ∀ n, s n ≤ b := by
  let B := Base.join (fun n => (s n).base)
  have he (n : ℕ) : (s n).base ≤ B := Base.le_join (fun n => (s n).base) n
  have hR := (s 0).test.mono (he 0)
  have hs (n : ℕ) := (s n).reg.mono (he n)
  have hl := Sys.meet_long hR hs (sys_anti.comp_monotone hm) (fun n => (s n).long)
  exact ⟨⟨B, _, hR, Sys.Regular.meet hs, hl⟩, rfl, fun n => ⟨he n, Sys.meet_le _ n⟩⟩

theorem ub (s : ℕ → Stage I R) (hm : Monotone s) : ∃ b, ∀ n, s n ≤ b := by
  obtain ⟨b, _, hb⟩ := chain_limit s hm
  exact ⟨b, hb⟩

end Stage

/-- All restrictions below use one tuple of parameters. The last condition
can require the rows to have distinct traces on several new domains. -/
structure Demand (I : Type) (X : Type u) (n : ℕ) where
  guard : (Fin n → X) → Prop
  row : (Fin n → X) → X → Prop
  col : I → (Fin n → X) → X → Prop
  sep : (Fin n → X) → X → X → Prop

namespace Demand

variable {n : ℕ} {A B : Base X} {r : Demand I X n} {s t : Stage I R}

structure Over (A : Base X) (r : Demand I X n) : Prop where
  guard : D A r.guard
  row : D₂ A r.row
  col : ∀ i, D₂ A (r.col i)
  sep : D₂ A (fun b (xy : X × X) => r.sep b xy.1 xy.2)

theorem Over.mono (h : Over A r) (hle : A ≤ B) : Over B r :=
  ⟨h.guard.mono hle, h.row.mono hle, fun i => (h.col i).mono hle, h.sep.mono hle⟩

theorem Over.stage [Finite I] [Nonempty X] {b : ℕ → Base X} (hm : Monotone b)
    (h : Over (Base.join b) r) : ∃ k, Over (b k) r := by
  classical
  obtain ⟨i, hi⟩ := D.atStage hm h.guard
  obtain ⟨j, hj⟩ := D.atStage hm h.row
  obtain ⟨l, hl⟩ := D.atStage hm h.sep
  choose f hf using fun x => D.atStage hm (h.col x)
  let := Fintype.ofFinite I
  let k := i + j + l + Finset.univ.sup f
  refine ⟨k, hi.mono (hm (by unfold k; omega)), hj.mono (hm (by unfold k; omega)),
    fun x => (hf x).mono (hm ?_), hl.mono (hm (by unfold k; omega))⟩
  have : f x ≤ Finset.univ.sup f := Finset.le_sup (Finset.mem_univ _)
  unfold k
  omega

private abbrev Tests (A : Base X) (Y : Type u) [Block X Y] := {p : Y → Prop // D A p}

private instance (A : Base X) (Y : Type u) [Block X Y] : Countable (Tests A Y) :=
  (D.countable A Y).to_subtype

instance [Finite I] (A : Base X) : Countable {r : Demand I X n // Over A r} := by
  let T := Fin n → X
  let enc (d : {r : Demand I X n // Over A r}) :
      Tests A T × Tests A (T × X) × (I → Tests A (T × X)) × Tests A (T × X × X) :=
    (⟨_, d.property.guard⟩, ⟨_, d.property.row⟩, fun i => ⟨_, d.property.col i⟩, ⟨_, d.property.sep⟩)
  apply Function.Injective.countable (f := enc)
  rintro ⟨⟨g, p, q, e⟩, h⟩ ⟨⟨g', p', q', e'⟩, h'⟩ he
  have hg : g = g' := congrArg (fun z => z.1.val) he
  have hp : p = p' := funext fun b => funext fun x =>
    congrArg (fun z => z.2.1.val (b, x)) he
  have hq : q = q' := funext fun i => funext fun b => funext fun x =>
    congrArg (fun z => (z.2.2.1 i).val (b, x)) he
  have he' : e = e' := funext fun b => funext fun x => funext fun y =>
    congrArg (fun z => z.2.2.2.val (b, x, y)) he
  subst_vars
  rfl

def impose (r : Demand I X n) (b : Fin n → X) (S : Sys I X) :=
  S.cut (r.row b) (fun i => r.col i b) (r.sep b)

def Possible (r : Demand I X n) (s : Stage I R) : Prop :=
  ∃ b, r.guard b ∧ (∃ C : Base X, Separated C (r.sep b)) ∧ (r.impose b s.sys).Long R

def Fulfilled (r : Demand I X n) (s : Stage I R) : Prop :=
  ∃ b, s.base.Contains b ∧ r.guard b ∧
    (∀ x, s.sys.row x → r.row b x) ∧
    (∀ i z, s.sys.col i z → r.col i b z) ∧
    ∀ x y, s.sys.sep x y → r.sep b x y

def Resolved (r : Demand I X n) (s : Stage I R) := r.Possible s → r.Fulfilled s

theorem Resolved.up (h : Resolved r s) (hst : s ≤ t) : Resolved r t := by
  rintro ⟨b, hg, hc, hl⟩
  have he : r.impose b t.sys ≤ r.impose b s.sys :=
    ⟨fun _ h => ⟨Sys.row_of_le hst.2 h.1, h.2⟩, fun i _ h => ⟨Sys.col_of_le hst.2 i h.1, h.2⟩,
      fun _ _ h => ⟨Sys.sep_of_le hst.2 h.1, h.2⟩⟩
  obtain ⟨a, ha, hg', hp, hq, hd⟩ := h ⟨b, hg, hc, hl.mono he⟩
  exact ⟨a, ha.mono hst.1, hg', fun x hx => hp x (Sys.row_of_le hst.2 hx),
    fun i z hz => hq i z (Sys.col_of_le hst.2 i hz), fun x y he => hd x y (Sys.sep_of_le hst.2 he)⟩

theorem resolve (hr : Over A r) (s : Stage I R) :
    ∃ t, s ≤ t ∧ r.Resolved t := by
  classical
  by_cases h : r.Possible s
  · obtain ⟨b, hg, ⟨C, hc⟩, hl⟩ := h
    let B := s.base ⊔ A.add b ⊔ C
    have h₁ : s.base ≤ B := le_sup_left.trans le_sup_left
    have h₂ : A.add b ≤ B := le_sup_right.trans le_sup_left
    have ht : Sys.Regular B (r.impose b s.sys) :=
      (s.reg.mono h₁).cut ((D.atLeft (p := r.row) hr.row b).mono h₂).td
        (fun i => ((D.atLeft (p := r.col i) (hr.col i) b).mono h₂).td) (hc.mono le_sup_right)
    exact ⟨⟨B, _, s.test.mono h₁, ht, hl⟩, ⟨h₁, Sys.cut_le ..⟩, fun _ =>
      ⟨b, (A.contains_add b).mono h₂, hg, fun _ h => h.2, fun _ _ h => h.2, fun _ _ h => h.2⟩⟩
  · exact ⟨s, le_rfl, fun hp => (h hp).elim⟩

end Demand

end Stages

/-! ## Reflection of compatible instances (Lemma 3.1) -/

section Reflection
open Set
universe u
variable {X Y Z W : Type u} [Graph X] [Block X Y] [Block X Z] [Block X W]
  {I : Type} {A : Base X} {R : X → X → Prop}

/-- Unused coordinates of the parameter block do not affect a formula. -/
theorem D₂.support {p : Y → Z → Prop} (h : D₂ A p) :
    ∃ s : Finset (Ix X Y), ∀ y y' : Y, (∀ i ∈ s, vec y i = vec y' i) →
      ∀ z, p y z ↔ p y' z := by
  classical
  obtain ⟨a, ha⟩ := h
  let f : Ix X Y → (↥A ⊕ Ix X (Y × Z)) := fun i => .inr (.inl i)
  have hs : (f ⁻¹' a.support).Finite :=
    a.finite_support.preimage (fun _ _ _ _ e => Sum.inl.inj (Sum.inr.inj e))
  refine ⟨hs.toFinset, fun y y' h z => (ha (y, z)).trans (Iff.trans ?_ (ha (y', z)).symm)⟩
  apply a.eval_congr
  rintro (i|i|i) hi
  · rfl
  · exact h i (hs.mem_toFinset.mpr hi)
  · rfl

omit [Graph X] in
theorem Sub.contains {f : Y → Z} (h : Sub A f) {y : Y} (hy : A.Contains y) :
    A.Contains (f y) := by
  intro i
  obtain ⟨j|j, hj⟩ := h i
  · rw [hj]; exact j.property
  · rw [hj]; exact hy j

omit [Graph X] in
theorem Sub.capture [Nonempty X] (A : Base X) (s : Finset (Ix X Y)) (y : Y) :
    ∃ (n : ℕ) (f : (Fin n → X) → Y) (b : Fin n → X), Sub A f ∧
      ∀ i ∈ s, vec (f b) i = vec y i := by
  classical
  let n := Fintype.card (Option s)
  let e : Option s ≃ Fin n := Fintype.equivFin _
  let ix (i : Ix X Y) := e (if h : i ∈ s then some ⟨i, h⟩ else none)
  let f (a : Fin n → X) : Y := Block.unpack.symm (fun i => a (ix i))
  let b (j : Fin n) : X := (e.symm j).elim (Classical.arbitrary X) (fun i => vec y i.val)
  have he (a : Fin n → X) (i : Ix X Y) : vec (f a) i = a (ix i) := by
    unfold vec f; rw [Equiv.apply_symm_apply]
  refine ⟨n, f, b, fun i => ⟨.inr (ix i, PUnit.unit), fun a => he _ _⟩, fun i hi => ?_⟩
  rw [he]
  simp [ix, hi, b]

namespace Stage
variable [Finite I] [Saturated X] [Nonempty X]

def Reflecting (s : Stage I R) : Prop :=
  ∀ ⦃n⦄ (r : Demand I X n), Demand.Over s.base r → r.Resolved s

omit [Nonempty X] in
theorem step (s : Stage I R) : ∃ t, s ≤ t ∧
    ∀ n (r : Demand I X n), Demand.Over s.base r → r.Resolved t := by
  let J := Σ n, {r : Demand I X n // Demand.Over s.base r}
  let p (j : J) (t : Stage I R) := j.2.val.Resolved t
  obtain ⟨t, hst, ht⟩ := process_countable ub (p := p)
    (fun j a => Demand.resolve j.2.property a)
    (fun _ _ _ h h' => Demand.Resolved.up h' h) s
  exact ⟨t, hst, fun n r hr => ht ⟨n, ⟨r, hr⟩⟩⟩

theorem exists_reflecting (s : Stage I R) : ∃ t, s ≤ t ∧ t.Reflecting := by
  choose next hle hp using step (I := I) (R := R)
  let seq : ℕ → Stage I R := Nat.rec s (fun _ => next)
  have hm : Monotone seq := monotone_nat_of_le_succ (fun i => hle (seq i))
  obtain ⟨t, ht, hu⟩ := chain_limit seq hm
  refine ⟨t, hu 0, fun n r hr => ?_⟩
  rw [ht] at hr
  obtain ⟨i, hi⟩ := hr.stage (base_mono.comp hm)
  exact (hp (seq i) n r hi).up (hu (i + 1))

variable {s : Stage I R}

omit [Saturated X] in
/-- A guard and simultaneous restrictions may use any countable parameter
block. We compress all coordinates used by the tests to one finite tuple. -/
theorem Reflecting.reflect (hs : s.Reflecting)
    {g : Y → Prop} {p : Y → X → Prop} {q : I → Y → X → Prop} {d : Y → X → X → Prop}
    (hg : D s.base g) (hp : D₂ s.base p) (hq : ∀ i, D₂ s.base (q i))
    (hd : D₂ s.base (fun y (t : X × X) => d y t.1 t.2))
    {y : Y} (hy : g y) (hsep : ∃ C : Base X, Separated C (d y))
    (hl : (s.sys.cut (p y) (fun i => q i y) (d y)).Long R) :
    ∃ z, s.base.Contains z ∧ g z ∧ (∀ a, s.sys.row a → p z a) ∧
      (∀ i c, s.sys.col i c → q i z c) ∧ ∀ a b, s.sys.sep a b → d z a b := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨sg, hg'⟩ := D₂.support (p := fun y (_ : X) => g y) (hg.comp (Sub.fst _))
  obtain ⟨sp, hp'⟩ := D₂.support hp
  choose sq hq' using fun i => D₂.support (hq i)
  obtain ⟨sd, hd'⟩ := D₂.support hd
  let F := sg ∪ sp ∪ sd ∪ Finset.univ.biUnion sq
  obtain ⟨n, f, b, hf, hb⟩ := Sub.capture s.base F y
  let r : Demand I X n := ⟨g ∘ f, p ∘ f, fun i => q i ∘ f, d ∘ f⟩
  have hr : Demand.Over s.base r :=
    ⟨hg.comp hf, hp.comp ((hf.comp (Sub.fst _)).pair (Sub.snd _)),
      fun i => (hq i).comp ((hf.comp (Sub.fst _)).pair (Sub.snd _)),
      hd.comp ((hf.comp (Sub.fst _)).pair (Sub.snd _))⟩
  have h₁ : g (f b) := (hg' _ _ (fun i h => hb i (by simp [F, h])) (Classical.arbitrary X)).mpr hy
  have h₂ : p (f b) = p y := funext fun x =>
    propext (hp' _ _ (fun i h => hb i (by simp [F, h])) x)
  have h₃ : (fun i => q i (f b)) = (fun i => q i y) := funext fun i => funext fun x =>
    propext (hq' i _ _ (fun j h => hb j (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, h⟩))) x)
  have h₄ : d (f b) = d y := funext fun x => funext fun z =>
    propext (hd' _ _ (fun i h => hb i (by simp [F, h])) (x, z))
  have hpos : r.Possible s := by
    refine ⟨b, h₁, ?_, ?_⟩
    · change ∃ C : Base X, Separated C (d (f b))
      rwa [h₄]
    · change (s.sys.cut (p (f b)) (fun i => q i (f b)) (d (f b))).Long R
      rwa [h₂, h₃, h₄]
  obtain ⟨c, hc, hg'', hp'', hq'', hd''⟩ := hs r hr hpos
  exact ⟨f c, hf.contains hc, hg'', hp'', hq'', hd''⟩

end Stage

end Reflection

end NIPOrders.Cuts
