module

public import NIPOrders.Cuts.Systems

/-!
# Realized types, coheirs and directions

Reflection makes each individual row or column set a complete type over
the base. At this stage `large_iff` describes when a restriction preserves
arbitrary lengths. The results `co` and `weave` pass between coheir choices
and simultaneous half-graphs, allowing directions to be reversed.
-/

@[expose] public section
namespace NIPOrders.Cuts

/-! ## The complete types at a reflecting stage -/

section Loci
open Set
universe u
variable {X Y : Type u} [Graph X] [Block X Y]
  {A B : Base X} {I : Type} {R : X → X → Prop}
  {S T : Sys I X} {j : Option I} {p : X → Prop}

namespace Sys

/-- The distinguished list is the row list if the index is absent. -/
def axis (S : Sys I X) (j : Option I) : X → Prop := j.elim S.row S.col

def onList (S : Sys I X) (j : Option I) (p : X → Prop) :=
  S.cut (fun x => j = none → p x) (fun i z => j = some i → p z) (fun _ _ => True)

omit [Graph X] in
theorem axis_of_le (h : T ≤ S) (j : Option I) {x} (hx : T.axis j x) : S.axis j x := by
  cases j with
  | none => exact row_of_le h hx
  | some i => exact col_of_le h i hx

omit [Graph X] in
theorem le_onList (h : T ≤ S) (hp : ∀ x, T.axis j x → p x) : T ≤ S.onList j p :=
  ⟨fun x hx => ⟨row_of_le h hx, fun e => hp x (e.symm ▸ hx : T.axis j x)⟩,
   fun i z hz => ⟨col_of_le h i hz, fun e => hp z (e.symm ▸ hz : T.axis j z)⟩,
   fun _ _ hxy => ⟨sep_of_le h hxy, trivial⟩⟩

omit [Graph X] in
theorem onList_le (S : Sys I X) (j p) : S.onList j p ≤ S := S.cut_le ..

omit [Graph X] in
theorem onList_mem {x : X} (h : (S.onList j p).axis j x) : p x := by
  cases j with
  | none => exact h.2 rfl
  | some i => exact h.2 rfl

omit [Graph X] in
theorem onList_none (S : Sys I X) (p) : S.onList none p = S.rows p :=
  le_antisymm (show S.onList none p ≤ S.rows p from
    ⟨fun _ h => ⟨h.1, h.2 rfl⟩, fun _ _ h => h.1, fun _ _ h => h.1⟩)
    (le_onList (S.rows_le p) (fun _ h => h.2))

omit [Graph X] in
theorem Long.axis (h : S.Long R) (j : Option I) : ∃ x, S.axis j x := by
  obtain ⟨_, ⟨g⟩⟩ := h.draw 1
  cases j with
  | none => exact ⟨_, g.mem_rows 0⟩
  | some i => exact ⟨_, g.mem_cols i 0⟩

theorem Regular.axis (h : Regular A S) (j : Option I) : TD A (S.axis j) := by
  cases j with
  | none => exact h.row
  | some i => exact h.col i

theorem Regular.onList (h : Regular A S) (j : Option I) (hp : TD A p) :
    Regular A (S.onList j p) :=
  h.cut (hp.guard _) (fun _ => hp.guard _) (Separated.trivial _)

theorem Regular.family_list (h : Regular A S) (j : Option I)
    {p : Y → X → Prop} (hp : TD₂ A p) : Family A (fun y => S.onList j (p y)) :=
  ⟨h.family.row.and (hp.guard _), fun i => (h.family.col i).and (hp.guard _),
    h.family.sep.and (D.truth _).td⟩

end Sys

namespace Stage
variable [Finite I] [Nonempty X] {s : Stage I R}
namespace Reflecting

theorem reflect_lists (hs : s.Reflecting)
    {g : Y → Prop} {p : Y → X → Prop} {q : I → Y → X → Prop}
    (hg : D s.base g) (hp : D₂ s.base p) (hq : ∀ i, D₂ s.base (q i))
    {y : Y} (hy : g y)
    (hl : (s.sys.cut (p y) (fun i => q i y) (fun _ _ => True)).Long R) :
    ∃ z, s.base.Contains z ∧ g z ∧ (∀ a, s.sys.row a → p z a) ∧
      ∀ i c, s.sys.col i c → q i z c := by
  obtain ⟨z, hz, hg', hp', hq', _⟩ := hs.reflect (d := fun _ _ _ => True)
    hg hp hq (D.truth _) hy ⟨_, Separated.trivial s.base⟩ hl
  exact ⟨z, hz, hg', hp', hq'⟩

theorem reflect_one (hs : s.Reflecting) (j : Option I)
    {g : Y → Prop} {p : Y → X → Prop} (hg : D s.base g) (hp : D₂ s.base p)
    {y : Y} (hy : g y) (hl : (s.sys.onList j (p y)).Long R) :
    ∃ z, s.base.Contains z ∧ g z ∧ ∀ a, s.sys.axis j a → p z a := by
  obtain ⟨z, hz, hg', hp', hq'⟩ := hs.reflect_lists
    (p := fun z a => j = none → p z a) (q := fun i z c => j = some i → p z c)
    hg (hp.guard _) (fun _ => hp.guard _) hy hl
  refine ⟨z, hz, hg', fun a ha => ?_⟩
  cases j with
  | none => exact hp' a ha rfl
  | some i => exact hq' i a ha rfl

theorem elementary (hs : s.Reflecting)
    {g : Y → Prop} (hg : D s.base g) {y : Y} (hy : g y) :
    ∃ z, s.base.Contains z ∧ g z := by
  obtain ⟨z, hz, hg', _⟩ := hs.reflect_one none (p := fun _ _ => True)
    hg (D.truth _) hy (s.long.mono (Sys.le_onList le_rfl (fun _ _ => trivial)))
  exact ⟨z, hz, hg'⟩

theorem decides (hs : s.Reflecting) (j : Option I) (hp : D s.base p) :
    ∃ e : Bool, ∀ x, s.sys.axis j x → (p x ↔ e = true) := by
  obtain ⟨w, hw⟩ := s.long
  obtain ⟨e, he⟩ := hw.partition p j
  obtain ⟨_, _, _, h⟩ := hs.reflect_one j (p := fun (_ : X) x => p x ↔ e = true)
    (g := fun _ => True) (y := Classical.arbitrary X)
    (D.truth _) ((hp.comp (Sub.snd _)).iff (D.const _ _)) trivial he.long
  exact ⟨e, h⟩

theorem locus (hs : s.Reflecting) (j : Option I) : Locus s.base (s.sys.axis j) := by
  refine ⟨s.reg.axis j, s.long.axis j, fun x y hx hy p hp => ?_⟩
  obtain ⟨_, he⟩ := hs.decides j hp
  exact (he x hx).trans (he y hy).symm

theorem row (hs : s.Reflecting) : Locus s.base s.sys.row := hs.locus none
theorem col (hs : s.Reflecting) (i : I) : Locus s.base (s.sys.col i) := hs.locus (some i)

end Reflecting
end Stage

end Loci

/-! ## Single-list largeness is the heir condition (Proposition 3.2) -/

section Heirs
universe u
variable {X Y Z : Type u} [Graph X] [Block X Y] [Block X Z]
  {A B : Base X} {I : Type} {R : X → X → Prop}
  {S T : Sys I X} {j : Option I} {p : X → Prop} {b : Y} {x : X}

theorem FS.closed {t : Z} (h : FS A b t) {P Q : Y → Prop}
    (hp : TD (A.add t) P) (hq : D (A.add t) Q) (hb : Q b)
    (hs : ∀ y, A.Contains y → Q y → P y) : P b := by
  apply hp
  intro d hd he
  by_contra hn
  obtain ⟨y, hy, hq', hn'⟩ := h _ (hq.and hd.not) ⟨hb, hn⟩
  exact hn' (he _ (hs y hy hq'))

theorem FS.test {t : Z} (h : FS A b t) {p : Y → Z → Prop}
    (hp : D₂ A p) (hb : p b t) : ∃ y, A.Contains y ∧ p y t :=
  h _ (D.atRight (p := p) hp t) hb

variable [Finite I] [Nonempty X] [Saturated X]

theorem Sys.Dir.restrict_heir {w : I → Bool} (hw : S.Dir R w)
    (hs : Sys.Regular A S) (hr : D₂ A R) (hl : Locus A (S.axis j))
    (hx : S.axis j x) (hb : FS A b x)
    (hp : D (A.add b) p) (ht : p x) : (S.onList j p).Dir R w := by
  obtain ⟨q, hq, e⟩ := hp.pull
  let f (y : Y) := S.onList j (fun t => q t y)
  have hf : Sys.Family A f :=
    hs.family_list j (p := fun y t => q t y) (hq.comp ((Sub.snd _).pair (Sub.fst _))).td
  have h : (f b).Dir R w := by
    apply hb.closed ((hf.dir hr w).mono (A.le_add x))
      (D.atLeft (p := q) hq x) ((e x).mp ht)
    intro y hy hxy
    exact hw.mono (Sys.le_onList le_rfl fun t h =>
      hl.not_both (hq.comp ((Sub.refl A).pair (Sub.const hy))) hx h hxy)
  have he : p = fun t => q t b := funext fun t => propext (e t)
  rw [he]
  exact h

theorem Sys.Dir.heir {w : I → Bool} (hw : S.Dir R w)
    (hs : Sys.Regular A S) (hr : D₂ A R) (hl : Locus A (S.axis j))
    (hx : S.axis j x) (hb : FS A b x) :
    (S.onList j (Same (A.add b) x)).Dir R w := by
  let B := A.add b
  let J := {p : X → Prop // D B p ∧ p x}
  let f (k : J) := S.onList j k.val
  let top : J := ⟨_, D.truth _, trivial⟩
  have : Nonempty J := ⟨top⟩
  have hd (k : J) : (f k).Dir R w := hw.restrict_heir hs hr hl hx hb k.property.1 k.property.2
  have hf (k : J) : Sys.Regular B (f k) :=
    (hs.mono (A.le_add b)).onList j k.property.1.td
  have hm (a c : J) : ∃ k, f k ≤ f a ∧ f k ≤ f c := by
    let k : J := ⟨_, a.property.1.and c.property.1, a.property.2, c.property.2⟩
    have hk : f k ≤ S := S.onList_le _ _
    exact ⟨k, Sys.le_onList hk fun _ h => (Sys.onList_mem h).1,
      Sys.le_onList hk fun _ h => (Sys.onList_mem h).2⟩
  apply (Sys.meet_dir (hr.mono (A.le_add b)) hf hm hd).mono
  apply Sys.le_onList ((Sys.meet_le f top).trans (S.onList_le _ _))
  intro t ht
  exact Same.all_imp fun p hp hpx => Sys.onList_mem
    (Sys.axis_of_le (Sys.meet_le f (⟨p, hp, hpx⟩ : J)) j ht)

namespace Stage.Reflecting
variable {s : Stage I R}

omit [Saturated X] in
theorem fs_of_large (hs : s.Reflecting) (j : Option I) (hx : s.sys.axis j x)
    (hl : (s.sys.onList j (Same (s.base.add b) x)).Long R) : FS s.base b x := by
  intro p hp hb
  obtain ⟨q, hq, e⟩ := hp.pull
  have hq' : D (s.base.add b) (q b) := D.atLeft (p := q) hq b
  have h : (s.sys.onList j (q b)).Long R :=
    hl.mono (Sys.le_onList (s.sys.onList_le _ _)
      fun _ ht => ((Sys.onList_mem ht).apply hq').mp ((e b).mp hb))
  obtain ⟨z, hz, _, he⟩ := hs.reflect_one j (g := fun _ => True) (p := q)
    (D.truth _) hq trivial h
  exact ⟨z, hz, (e z).mpr (he x hx)⟩

theorem large_iff (hs : s.Reflecting) (j : Option I) (hx : s.sys.axis j x) :
    (s.sys.onList j (Same (s.base.add b) x)).Long R ↔ FS s.base b x := by
  refine ⟨hs.fs_of_large j hx, fun h => ?_⟩
  obtain ⟨_, hw⟩ := s.long
  exact (hw.heir s.reg s.test (hs.locus j) hx h).long

/-- Even after refining all lists at once, each individual list has an
element whose type over the new parameters is an heir. -/
theorem pick (hs : s.Reflecting) (j : Option I) (hle : T ≤ s.sys)
    (hab : s.base ≤ B) (hB : B.Contains b) (ht : Sys.Regular B T) (hl : T.Long R) :
    ∃ x, T.axis j x ∧ FS s.base b x := by
  let t : Stage I R := ⟨B, T, s.test.mono hab, ht, hl⟩
  obtain ⟨v, hv, hr⟩ := t.exists_reflecting
  obtain ⟨x, hx⟩ := v.long.axis j
  have hx' : T.axis j x := Sys.axis_of_le hv.2 j hx
  refine ⟨x, hx', hs.fs_of_large j (Sys.axis_of_le hle j hx') ?_⟩
  have he : s.base.add b ≤ v.base := (Base.add_le hab hB).trans hv.1
  exact v.long.mono (Sys.le_onList (hv.2.trans hle) fun y hy =>
    ((hr.locus j).same hx hy).mono he)

theorem pick_row (hs : s.Reflecting) (hle : T ≤ s.sys)
    (hab : s.base ≤ B) (hB : B.Contains b) (ht : Sys.Regular B T) (hl : T.Long R) :
    ∃ x, T.row x ∧ FS s.base b x := hs.pick none hle hab hB ht hl

theorem pick_col (hs : s.Reflecting) (i : I) (hle : T ≤ s.sys)
    (hab : s.base ≤ B) (hB : B.Contains b) (ht : Sys.Regular B T) (hl : T.Long R) :
    ∃ x, T.col i x ∧ FS s.base b x := hs.pick (some i) hle hab hB ht hl

theorem row_large (hs : s.Reflecting) (hx : s.sys.row x) :
    (s.sys.rows (Same (s.base.add b) x)).Long R ↔ FS s.base b x := by
  rw [← Sys.onList_none]
  exact hs.large_iff none hx

end Stage.Reflecting

end Heirs

/-! ## Coheirs giving prescribed answers -/

section Signs
open Filter
universe u
variable {X Y : Type u} [Graph X] [Block X Y]
  {A B : Base X} {I : Type} {R : X → X → Prop}
  {S T : Sys I X} {P Q : X → Prop} {F : Ultrafilter X}
  {a x z : X} {e : Bool} {w : I → Bool}

/-- A global coheir of a complete locus. -/
structure Co (A : Base X) (P : X → Prop) (F : Ultrafilter X) : Prop where
  based : Based A F
  follows : ∀ ⦃t⦄, P t → Follows F A t

def Sign (R : X → X → Prop) (F : Ultrafilter X) (Q : X → Prop) (e : Bool) : Prop :=
  ∀ ⦃z⦄, Q z → ∀ᶠ x in F, (R x z ↔ e = true)

def Sys.Word (S : Sys I X) (R : X → X → Prop) (F : Ultrafilter X) (w : I → Bool) :=
  ∀ i, Sign R F (S.col i) (w i)

theorem Co.of_point (hb : Based A F) (hp : Locus A P) (hx : P x) (hf : Follows F A x) :
    Co A P F := ⟨hb, fun _ hy => hf.congr (hp.same hx hy)⟩

theorem Co.mem (h : Co A P F) (hp : Locus A P)
    (hab : A ≤ B) (hx : Follows F B x) : P x := by
  obtain ⟨a, ha⟩ := hp.exists_mem
  exact (hp.iff_same ha).mpr ((h.follows ha).same (hx.mono hab))

theorem Co.event (h : Co A P F) (hd : D A Q) (hx : P x) (hq : Q x) : ∀ᶠ u in F, Q u :=
  (h.follows hx _ hd).mp hq

theorem Sign.of_point (hf : Based A F) (hr : D₂ A R) (hq : Locus A Q) (hz : Q z)
    (ht : ∀ᶠ t in F, (R t z ↔ e = true)) : Sign R F Q e := by
  intro y hy
  exact (hf.invariant (q := fun t c => R t c ↔ e = true)
    (hq.same hz hy) (hr.iff (D.const _ _))).mp ht

theorem Sign.at_param (h : Sign R F Q e) (hr : D₂ B R) (hz : Q z)
    (hB : B.Contains z) (hx : Follows F B x) : R x z ↔ e = true :=
  (hx _ ((hr.comp ((Sub.refl B).pair (Sub.const hB))).iff (D.const B _))).mpr (h hz)

theorem Based.word (hf : Based A F) (hr : D₂ A R) (hq : ∀ i, Locus A (S.col i)) :
    ∃ w, S.Word R F w := by
  classical
  choose c hc using fun i => (hq i).exists_mem
  let w (i : I) := decide (∀ᶠ x in F, R x (c i))
  refine ⟨w, fun i => Sign.of_point hf hr (hq i) (hc i) ?_⟩
  by_cases h : ∀ᶠ x in F, R x (c i)
  · simp [w, h]
  · simpa [w, h] using Ultrafilter.eventually_not.mpr h

theorem D₂.swap (hr : D₂ A R) : D₂ A (fun x y => R y x) :=
  hr.comp ((Sub.snd _).pair (Sub.fst _))

variable [Finite I] [Nonempty X] [Saturated X]

/-- Keep a row before a tail witnessing the direction. -/
theorem Sys.Dir.tail (hw : S.Dir R w) (hs : Sys.Regular A S) (hr : D₂ A R) :
    ∃ x, S.row x ∧ (S.cols (fun i z => R x z ↔ w i = true)).Dir R w := by
  apply Sys.Family.exists_dir (f := fun x => S.cols (fun i z => R x z ↔ w i = true))
    (hs.family_cols (q := fun x i z => R x z ↔ w i = true)
      (fun _ => (hr.iff (D.const _ _)).td)) hr hs.row
  intro n
  obtain ⟨g⟩ := hw (n + 1)
  let r := g.reindex Fin.succ (fun _ _ h => Fin.succ_lt_succ_iff.mpr h)
  exact ⟨g.row 0, g.mem_rows 0, ⟨⟨r.row, r.col, r.mem_rows,
    fun i j => ⟨r.mem_cols i j, g.above i 0 j.succ (Fin.succ_pos _)⟩,
    r.separated, r.above, r.below⟩⟩⟩

namespace Stage.Reflecting
variable {s : Stage I R}

theorem column (hs : s.Reflecting) (i : I) (e : Bool) :
    ∃ F, Co s.base (s.sys.col i) F ∧ Sign (fun z x => R x z) F s.sys.row e := by
  obtain ⟨_, hw⟩ := s.long
  obtain ⟨z, hz, he⟩ := hw.split s.reg s.test i
  have hd := (D.atRight (p := R) s.test z).iff (D.const _ (e = true))
  obtain ⟨x, ⟨hx, hxz⟩, hf⟩ := hs.pick_row (s.sys.rows_le _) (s.base.le_add z)
    (s.base.contains_add z) ((s.reg.mono (s.base.le_add z)).rows hd.td) (he e).long
  obtain ⟨F, hb, hf⟩ := hf.ultra
  refine ⟨F, Co.of_point hb (hs.col i) hz (hf.mono (s.base.le_add _)),
    Sign.of_point hb (D₂.swap s.test) hs.row hx ?_⟩
  exact (hf _ ((D.atLeft (p := R) s.test x).iff (D.const _ _))).mp hxz

omit [Saturated X] in
theorem co_of_cols (hs : s.Reflecting) (hx : s.sys.row x)
    (hl : (s.sys.cols (fun i z => R x z ↔ w i = true)).Long R) :
    ∃ F, Co s.base s.sys.row F ∧ s.sys.Word R F w := by
  let J := {p : X → Prop // D s.base p ∧ p x}
  let p (j : J) (y : X) := s.base.Contains y ∧ j.val y ∧
    ∀ i z, s.sys.col i z → (R y z ↔ w i = true)
  have h : FIP p := by
    intro t
    have hr : (s.sys.cut (fun _ => True) (fun i z => R x z ↔ w i = true)
        (fun _ _ => True)).Long R :=
      hl.mono ⟨fun _ h => ⟨h, trivial⟩, fun _ _ => id, fun _ _ h => ⟨h, trivial⟩⟩
    obtain ⟨z, hz, hg, _, hq⟩ := hs.reflect_lists
      (p := fun _ _ => True) (q := fun i y c => R y c ↔ w i = true)
      (D.allFinset t (F := fun j => j.val) (fun j _ => j.property.1))
      (D.truth _) (fun i => s.test.iff (D.const _ _))
      (y := x) (fun j _ => j.property.2) hr
    exact ⟨z, fun j hj => ⟨hz, hg j hj, hq⟩⟩
  obtain ⟨F, hF⟩ := h.ultra
  have ht := hF ⟨_, D.truth _, trivial⟩
  exact ⟨F, Co.of_point (ht.mono fun _ h => h.1) hs.row hx
    (Follows.of_imp fun d hd hdx => (hF ⟨d, hd, hdx⟩).mono fun _ h => h.2.1),
    fun i _ hz => ht.mono fun _ h => h.2.2 i _ hz⟩

theorem co (hs : s.Reflecting) (hw : s.sys.Dir R w) :
    ∃ F, Co s.base s.sys.row F ∧ s.sys.Word R F w := by
  obtain ⟨x, hx, h⟩ := hw.tail s.reg s.test
  exact hs.co_of_cols hx h.long

end Stage.Reflecting

end Signs

/-! ## Interleaving over an arbitrary countable parameter set -/

section Weave
open Filter
universe u
variable {X Y : Type u} [Graph X] [Block X Y] {A B : Base X} {I : Type}
  {R : X → X → Prop} {S T : Sys I X} {P Q : X → Prop} {F : Ultrafilter X}
  {a x z : X} {e : Bool} {w : I → Bool}

namespace Sys
/-- The choice rules are imposed at all larger countable bases. -/
def RowStep (S : Sys I X) (A : Base X) (R : X → X → Prop) (w : I → Bool) : Prop :=
  ∀ B : Base X, A ≤ B → ∃ x, S.row x ∧
    (∀ y, S.row y → B.Contains y → S.sep x y) ∧
    ∀ i z, S.col i z → B.Contains z → (R x z ↔ w i = true)

def ColStep (S : Sys I X) (A : Base X) (R : X → X → Prop) (w : I → Bool) : Prop :=
  ∀ (i : I) (B : Base X), A ≤ B → ∃ z, S.col i z ∧
    ∀ y, S.row y → B.Contains y → (R y z ↔ w i = false)

omit [Graph X] in
theorem by_extension (hs : ∀ ⦃x y⦄, S.sep x y → S.sep y x)
    (ext : ∀ n (g : S.Draw R w n),
      (∃ x, S.row x ∧ (∀ a, S.sep x (g.row a)) ∧
        ∀ i a, R x (g.col i a) ↔ w i = true) ∧
      ∀ i, ∃ z, S.col i z ∧ ∀ a, R (g.row a) z ↔ w i = false) : S.Dir R w := by
  intro n
  induction n with
  | zero =>
    exact ⟨⟨Fin.elim0, fun _ => Fin.elim0, fun a => a.elim0, fun _ a => a.elim0,
      fun a => a.elim0, fun _ a => a.elim0, fun _ a => a.elim0⟩⟩
  | succ n ih =>
    obtain ⟨g⟩ := ih
    obtain ⟨⟨x, hrow, hsep, hbit⟩, hc⟩ := ext n g
    choose c hcol hsign using hc
    let r : Fin (n + 1) → X := Fin.cons x g.row
    let d (i : I) : Fin (n + 1) → X := Fin.cons (c i) (g.col i)
    refine ⟨⟨r, d, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro a
      cases a using Fin.cases with
      | zero => exact hrow
      | succ a => simpa [r] using g.mem_rows a
    · intro i a
      cases a using Fin.cases with
      | zero => exact hcol i
      | succ a => simpa [d] using g.mem_cols i a
    · intro a b h
      cases a using Fin.cases <;> cases b using Fin.cases
      · exact (h rfl).elim
      · rename_i b
        simpa [diagram, r] using hsep b
      · rename_i a
        simpa [diagram, r] using hs (hsep a)
      · rename_i a b
        simpa [r] using g.separated a b (fun e => h (congrArg Fin.succ e))
    · intro i a b h
      cases b using Fin.cases with
      | zero => exact (Fin.not_lt_zero a h).elim
      | succ b =>
        cases a using Fin.cases with
        | zero => simpa [diagram, r, d] using hbit i b
        | succ a => simpa [r, d] using g.above i a b (Fin.succ_lt_succ_iff.mp h)
    · intro i a b h
      cases a using Fin.cases with
      | zero => exact (Fin.not_lt_zero b h).elim
      | succ a =>
        cases b using Fin.cases with
        | zero => simpa [diagram, r, d] using hsign i a
        | succ b => simpa [r, d] using g.below i a b (Fin.succ_lt_succ_iff.mp h)

omit [Graph X] in
theorem interleave [Finite I] (hs : ∀ ⦃x y⦄, S.sep x y → S.sep y x)
    (hx : S.RowStep A R w) (hz : S.ColStep A R w) : S.Dir R w := by
  apply by_extension hs
  intro n g
  let B := A.add (g.row, g.col)
  have hle : A ≤ B := A.le_add _
  have hm : B.Contains (g.row, g.col) := A.contains_add _
  simp only [Base.contains_pair, Base.contains_array] at hm
  obtain ⟨x, hrow, hsep, hbit⟩ := hx B hle
  refine ⟨⟨x, hrow, fun a => hsep _ (g.mem_rows a) (hm.1 a),
    fun i a => hbit i _ (g.mem_cols i a) (hm.2 i a)⟩, fun i => ?_⟩
  obtain ⟨z, hcol, hsign⟩ := hz i B hle
  exact ⟨z, hcol, fun a => hsign _ (g.mem_rows a) (hm.1 a)⟩

/-- No row can be equivalent to an element of the base under a
separation requirement. Otherwise all rows are in that class. -/
theorem sep_base (hl : S.Long R) (hp : Locus A S.row) (hs : Separated A S.sep)
    (ha : A.Contains a) (hx : S.row x) : S.sep a x := by
  by_contra hn
  obtain ⟨E, hd, he, havoid, hax⟩ := hs a x hn
  have h (y : X) (hy : S.row y) : E a y :=
    hp.not_both (hd.comp ((Sub.const ha).pair (Sub.refl _))) hx hy hax
  obtain ⟨_, ⟨g⟩⟩ := hl.draw 2
  exact havoid _ _ (g.separated 0 1 (by decide))
    (he.trans (he.symm (h _ (g.mem_rows 0))) (h _ (g.mem_rows 1)))

theorem sep_fs (hl : S.Long R) (hp : Locus A S.row) (hs : Separated A S.sep)
    (ha : FS A a x) (hx : S.row x) : S.sep a x := by
  by_contra hn
  obtain ⟨E, hd, he, havoid, hax⟩ := hs a x hn
  obtain ⟨m, hm, hE⟩ := ha.test (p := E) hd hax
  exact havoid _ _ (sep_base hl hp hs hm hx) hE

end Sys

theorem Follows.fs_of_mem (h : Follows F B x) (hf : Based A F)
    (hab : A ≤ B) {y : Y} (hy : B.Contains y) : FS A x y :=
  (h.mono (Base.add_le hab hy)).fs hf

variable [Finite I] [Nonempty X] [Saturated X] {s : Stage I R}

namespace Stage.Reflecting

omit [Saturated X] in
theorem sep (hs : s.Reflecting) (hx : s.sys.row x) (ha : FS s.base a x) :
    s.sys.sep a x := Sys.sep_fs s.long hs.row s.reg.sep ha hx

theorem cols_step (hs : s.Reflecting) (hle : ∀ x, T.row x → s.sys.row x)
    (hc : ∀ i, ∀ z, s.sys.col i z → T.col i z) (hab : s.base ≤ B) :
    T.ColStep B R w := by
  intro i C hC
  obtain ⟨F, hF, he⟩ := hs.column i (!w i)
  have h := hab.trans hC
  obtain ⟨z, hz⟩ := Follows.realize F C
  refine ⟨z, hc i z (hF.mem (hs.col i) h hz), fun y hy hyC => ?_⟩
  simpa using he.at_param ((D₂.swap s.test).mono h) (hle y hy) hyC hz

theorem weave (hs : s.Reflecting) (hf : Co s.base s.sys.row F) (hw : s.sys.Word R F w)
    (hab : s.base ≤ B) :
    (s.sys.rows (Follows F B)).Dir R w := by
  refine Sys.interleave (S := s.sys.rows (Follows F B)) (w := w) (A := B) (fun _ _ h => s.reg.sep.symm h) ?_
    (hs.cols_step (fun _ h => h.1) (fun _ _ => id) hab)
  intro C hc
  obtain ⟨y, hy⟩ := Follows.realize F C
  have h := hab.trans hc
  exact ⟨y, ⟨hf.mem hs.row h hy, hy.mono hc⟩,
    fun _ hx h' => hs.sep hx.1 (hy.fs_of_mem hf.based h h'),
    fun i _ hz h' => (hw i).at_param (s.test.mono h) hz h' hy⟩

theorem dir (hs : s.Reflecting) (hf : Co s.base s.sys.row F) (hw : s.sys.Word R F w) :
    s.sys.Dir R w :=
  (hs.weave hf hw le_rfl).mono (s.sys.rows_le _)

theorem dir_of_cols (hs : s.Reflecting) (hx : s.sys.row x)
    (hl : (s.sys.cols (fun i z => R x z ↔ w i = true)).Long R) : s.sys.Dir R w := by
  obtain ⟨_, hf, hw⟩ := hs.co_of_cols hx hl
  exact hs.dir hf hw

theorem reverse (hs : s.Reflecting) {y : Y} (hx : s.sys.row x)
    (hxy : FS s.base x y) : FS s.base y x := by
  obtain ⟨F, hb, hf⟩ := hxy.ultra
  obtain ⟨w, hw⟩ := hb.word s.test hs.col
  have h := hs.weave (Co.of_point hb hs.row hx (hf.mono (s.base.le_add y))) hw
    (s.base.le_add y)
  exact (hs.row_large hx).mp (h.long.mono
    ⟨fun _ ht => ⟨ht.1, hf.same ht.2⟩, fun _ _ => id, fun _ _ => id⟩)

end Stage.Reflecting

end Weave

/-! ## Definable approximations and the two iterated limits -/

section Neighborhoods
open Filter
universe u
variable {X Y : Type u} [Graph X] [Block X Y] {A B : Base X} {I : Type}
  {R : X → X → Prop} {S T : Sys I X} {F : Ultrafilter X}
  {x : X} {w : I → Bool}

namespace Sys

structure Def (A : Base X) (S : Sys I X) : Prop where
  row : D A S.row
  col : ∀ i, D A (S.col i)
  sep : D₂ A S.sep
  avoid : Separated A S.sep

theorem Def.reg (h : Def A S) : Regular A S :=
  ⟨h.row.td, fun i => (h.col i).td, h.avoid⟩

abbrev Approx (A : Base X) (S : Sys I X) := {T : Sys I X // S ≤ T ∧ Def A T}

def full (I X) : Sys I X := ⟨fun _ => True, fun _ _ => True, fun _ _ => True⟩

instance : Nonempty (Approx A S) :=
  ⟨⟨full I X, ⟨fun _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial⟩,
    D.truth _, fun _ => D.truth _, D.truth _, Separated.trivial _⟩⟩

theorem Approx.directed (a b : Approx A S) :
    ∃ c : Approx A S, c.val ≤ a.val ∧ c.val ≤ b.val := by
  have ha := a.property.2
  have hb := b.property.2
  refine ⟨⟨a.val.cut b.val.row b.val.col b.val.sep,
    ⟨fun _ h => ⟨row_of_le a.property.1 h, row_of_le b.property.1 h⟩,
    fun i _ h => ⟨col_of_le a.property.1 i h, col_of_le b.property.1 i h⟩,
    fun _ _ h => ⟨sep_of_le a.property.1 h, sep_of_le b.property.1 h⟩⟩,
    ha.row.and hb.row, fun i => (ha.col i).and (hb.col i), ha.sep.and hb.sep,
    ha.avoid.and hb.avoid⟩, a.val.cut_le .., ?_⟩
  exact ⟨fun _ h => h.2, fun _ _ h => h.2, fun _ _ h => h.2⟩

theorem Regular.of_approx (hs : Regular A S) :
    Sys.meet (fun j : Approx A S => j.val) ≤ S := by
  refine ⟨fun x hx => hs.row x fun p hp h => ?_, fun i z hz => hs.col i z fun q hq h => ?_, ?_⟩
  · exact hx ⟨⟨p, fun _ _ => True, fun _ _ => True⟩,
      ⟨h, fun _ _ _ => trivial, fun _ _ _ => trivial⟩,
      hp, fun _ => D.truth _, D.truth _, Separated.trivial _⟩
  · exact hz ⟨⟨fun _ => True, fun j t => j = i → q t, fun _ _ => True⟩,
      ⟨fun _ _ => trivial, fun j t ht e => h t (e ▸ ht), fun _ _ _ => trivial⟩,
      D.truth _, fun j => hq.guard _, D.truth _, Separated.trivial _⟩ rfl
  · intro x y h
    by_contra hn
    obtain ⟨E, hd, he, hsep, heq⟩ := hs.sep x y hn
    exact h ⟨⟨fun _ => True, fun _ _ => True, fun x y => ¬ E x y⟩,
      ⟨fun _ _ => trivial, fun _ _ _ => trivial, hsep⟩, D.truth _, fun _ => D.truth _,
      hd.not, Separated.of_equiv hd he⟩ heq

variable [Finite I] [Saturated X]

theorem dir_of_approx (hs : Regular A S) (hr : D₂ A R) (hab : A ≤ B)
    {q : I → X → Prop} (hq : ∀ i, TD B (q i))
    (h : ∀ T, S ≤ T → Def A T → (T.cols q).Dir R w) : (S.cols q).Dir R w := by
  let f (j : Approx A S) := j.val.cols q
  have hd (j : Approx A S) : Regular B (f j) := (j.property.2.reg.mono hab).cols hq
  have hm {a b : Approx A S} (h : a.val ≤ b.val) : f a ≤ f b :=
    ⟨fun _ => row_of_le h, fun i _ ht => ⟨col_of_le h i ht.1, ht.2⟩, fun _ _ => sep_of_le h⟩
  have ht : meet f ≤ meet (fun a : Approx A S => a.val) :=
    le_meet fun a => (meet_le f a).trans (a.val.cols_le _)
  have he := ht.trans hs.of_approx
  have hd' : (meet f).Dir R w := meet_dir (hr.mono hab) hd (by
    intro a b
    obtain ⟨c, hc, hc'⟩ := Approx.directed a b
    exact ⟨c, hm hc, hm hc'⟩) (fun j => h _ j.property.1 j.property.2)
  exact hd'.mono ⟨fun _ => row_of_le he,
    fun i _ hz => ⟨col_of_le he i hz, (hz (Classical.arbitrary (Approx A S))).2⟩,
    fun _ _ => sep_of_le he⟩

omit [Graph X] [Saturated X] in
/-- Opposite answers in the two orders of taking limits suffice. -/
theorem by_filters {G : I → Ultrafilter X}
    (hs : ∀ ⦃x y⦄, S.sep x y → S.sep y x)
    (hp : ∀ᶠ x in F, S.row x) (hq : ∀ i, ∀ᶠ z in G i, S.col i z)
    (hd : ∀ᶠ x in F, ∀ᶠ y in F, S.sep y x)
    (h₁ : ∀ i, ∀ᶠ z in G i, ∀ᶠ x in F, (R x z ↔ w i = true))
    (h₂ : ∀ i, ∀ᶠ x in F, ∀ᶠ z in G i, (R x z ↔ w i = false)) :
    S.Dir R w := by
  let p (x : X) := (∀ᶠ y in F, S.sep y x) ∧
    ∀ i, ∀ᶠ z in G i, (R x z ↔ w i = false)
  let q (i : I) (z : X) := ∀ᶠ x in F, (R x z ↔ w i = true)
  let T := S.cut p q (fun _ _ => True)
  have ht : ∀ᶠ x in F, T.row x := hp.and (hd.and (eventually_all.mpr h₂))
  have hc (i : I) : ∀ᶠ z in G i, T.col i z := (hq i).and (h₁ i)
  suffices T.Dir R w from this.mono (S.cut_le ..)
  apply by_extension (S := T) (fun _ _ h => ⟨hs h.1, trivial⟩)
  intro n g
  constructor
  · have ha : ∀ᶠ y in F, ∀ a, S.sep y (g.row a) :=
      eventually_all.mpr fun a => (g.mem_rows a).2.1
    have hb : ∀ᶠ y in F, ∀ i a, R y (g.col i a) ↔ w i = true :=
      eventually_all.mpr fun i => eventually_all.mpr fun a => (g.mem_cols i a).2
    obtain ⟨y, hy, hy', hy''⟩ := (ht.and (ha.and hb)).exists
    exact ⟨y, hy, fun a => ⟨hy' a, trivial⟩, hy''⟩
  · intro i
    have ha : ∀ᶠ z in G i, ∀ a, R (g.row a) z ↔ w i = false :=
      eventually_all.mpr fun a => (g.mem_rows a).2.2 i
    exact ((hc i).and ha).exists

end Sys

end Neighborhoods

end NIPOrders.Cuts
