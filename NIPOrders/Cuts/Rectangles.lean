module

public import NIPOrders.Cuts.Incomparable
public import NIPOrders.Matchings

/-!
# Opposite directions and unbounded induced matchings

Under the short-order hypothesis, any two distinct entries of a reflecting
system admit all four directions. Applying this to copies of an unstable
rectangle gives `unbounded_matching`. This is the form of the two-entry
corollary needed at the end of the proof.
-/

@[expose] public section
namespace NIPOrders.Cuts

/-! ## Trace comparisons and the two-entry corollary -/

section TraceOrder
open Set
universe u
variable {X : Type u} [Graph X] {A : Base X} {I : Type} {S : Sys I X}
  {C : X → Prop} {R : X → X → Prop} {x y z : X} {e : Bool}

def Retain (R : X → X → Prop) (C : X → Prop) (e : Bool) (x y : X) :=
  ∀ z, C z → (R x z ↔ e = true) → (R y z ↔ e = true)

abbrev Less (R : X → X → Prop) (C : X → Prop) := StrictPart (Retain R C true)

def Allowed (R : X → X → Prop) (C : X → Prop) (x y : X) (e : Bool) :=
  ¬ StrictPart (Retain R C e) x y

theorem Retain.d [Nonempty X] (hr : D₂ A R) (hc : D A C) (e : Bool) :
    D₂ A (Retain R C e) := by
  have t : Sub A (fun t : (X × X) × X => t) := Sub.refl _
  exact D.allBlock (F := fun (t : X × X) z => C z → (R t.1 z ↔ e = true) →
    (R t.2 z ↔ e = true))
    ((hc.comp t.second).imp (((hr.comp (t.first.first.pair t.second)).iff (D.const _ _)).imp
      ((hr.comp (t.first.second.pair t.second)).iff (D.const _ _))))

theorem Allowed.d [Nonempty X] (hr : D₂ A R) (hc : D A C) (e : Bool) :
    D₂ A (fun x y => Allowed R C x y e) := (D₂.strict (Retain.d hr hc e)).not

omit [Graph X] in
theorem Retain.trans (h : Retain R C e x y) (h' : Retain R C e y z) : Retain R C e x z :=
  fun z hz hbit => h' z hz (h z hz hbit)

omit [Graph X] in
theorem Retain.opp : Retain R C (!e) x y ↔ Retain R C e y x := by
  cases e <;> simp only [Retain, Bool.not_false, Bool.not_true, Bool.false_eq_true, iff_false,
    iff_true] <;> exact forall_congr' fun z => forall_congr' fun _ => by tauto

instance (R : X → X → Prop) (C : X → Prop) (e : Bool) :
    IsStrictOrder X (StrictPart (Retain R C e)) where
  irrefl _ h := h.2 h.1
  trans _ _ _ h k := ⟨h.1.trans k.1, fun e => h.2 (k.1.trans e)⟩

omit [Graph X] in
theorem not_retain : ¬ Retain R C e x y ↔ Actual R C x y e := by
  simp only [Retain, not_forall, Actual]
  cases e <;> simp [and_left_comm, and_comm]

omit [Graph X] in
theorem strict_iff : StrictPart (Retain R C e) y x ↔
    Actual R C x y e ∧ ¬ Actual R C x y (!e) := by
  rw [← not_retain, ← not_retain, Retain.opp]
  simp [StrictPart, and_comm]

omit [Graph X] in
theorem Actual.allowed (h : Actual R C x y e) : Allowed R C x y e :=
  fun he => (not_retain.mpr h) he.1

omit [Graph X] in
theorem Allowed.some_bit (R : X → X → Prop) (C : X → Prop) (x y : X) :
    ∃ e, Allowed R C x y e := by
  by_cases h : Allowed R C x y true
  · exact ⟨true, h⟩
  · exact ⟨false, fun he => h (fun ht => ht.2
      ((Retain.opp (e := true)).mp he.1))⟩

omit [Graph X] in
theorem Allowed.move (h : StrictPart (Retain R C e) x z)
    (ha : Allowed R C x y e) : Actual R C z y e := by
  apply not_retain.mp
  intro he
  exact ha ⟨h.1.trans he, fun h' => h.2 (he.trans h')⟩

omit [Graph X] in
theorem actual_both (hi : Inc (Less R C) x y) (h : Actual R C x y e) :
    ∀ b, Actual R C x y b := by
  have h₁ : ¬ StrictPart (Retain R C e) y x := by
    cases e
    · intro he
      exact hi.1 ⟨(Retain.opp (e := true)).mp he.1,
        fun ht => he.2 ((Retain.opp (e := true)).mpr ht)⟩
    · exact hi.2
  have h₂ : Actual R C x y (!e) := Classical.byContradiction
    fun hn => h₁ (strict_iff.mpr ⟨h, hn⟩)
  intro b
  cases e <;> cases b <;> assumption

namespace Stage.Reflecting
variable [Finite I] [Nonempty X] [Saturated X] [ShortOrders X] {s : Stage I R}

/-- All four directions occur on every pair of distinct entries. -/
theorem pair (hs : s.Reflecting) (i j : I) (hij : i ≠ j) (b c : Bool) :
    ∃ w, s.sys.Dir R w ∧ w i = b ∧ w j = c := by
  obtain ⟨C, hC⟩ := hs.safe
  obtain ⟨t, ht⟩ := hs.row.exists_mem
  obtain ⟨a, ha, hfs, hinc⟩ := hs.incomparable
    (D₂.strict (Retain.d s.test (C.d i) true)) inferInstance ht
  obtain ⟨v, hv, hact⟩ := hs.acts_of_fs ha ht hfs
  have hall (b : Bool) : ∃ w, s.sys.Dir R w ∧ w i = b ∧ w j = v j := by
    classical
    let w := fun k => if k = i then b else v k
    refine ⟨w, hC ha ht hfs w ?_, by simp [w], by simp [w, hij.symm]⟩
    intro k
    by_cases e : k = i
    · subst k
      exact actual_both hinc ((hact i).mono (C.incl i)) _
    · simpa only [w, ite_eq_right e] using (hact k).mono (C.incl k)
  by_cases e : v j = c
  · exact e ▸ hall b
  obtain ⟨w, hw, hi, hj⟩ := hall (!b)
  refine ⟨_, hw.flip, by simp [hi], ?_⟩

  rw [hj]
  revert e; cases v j <;> cases c <;> decide

end Stage.Reflecting

end TraceOrder

/-! ## Unstable rectangles have unbounded induced matchings (Corollary 3.4) -/

section Rectangle
open Set
universe u
variable {X : Type u} [Graph X] {A : Base X} {P Q : X → Prop} {R : X → X → Prop}

def rect (P Q : X → Prop) : Sys Bool X := ⟨P, fun _ => Q, fun _ _ => True⟩

theorem rect.reg (hp : TD A P) (hq : TD A Q) : Sys.Regular A (rect P Q) :=
  ⟨hp, fun _ => hq, Separated.trivial _⟩

omit [Graph X] in
theorem rect.long (hop : HasOrderProperty (OnRectangle R {x | P x} {z | Q z})) :
    (rect P Q).Long R := by
  refine ⟨fun _ => true, fun n => ?_⟩
  obtain ⟨a, b, h⟩ := hop n
  exact ⟨⟨fun i => (a i).val, fun _ j => (b j).val, fun i => (a i).property,
    fun _ i => (b i).property, fun _ _ _ => trivial, fun _ i j e => iff_of_true ((h i j).mpr e) rfl,
    fun _ i j e => iff_of_false (fun ht => e.not_ge ((h i j).mp ht).le) (by decide)⟩⟩

variable [Saturated X] [Nonempty X] [ShortOrders X]

theorem rect.opposite (hr : D₂ A R) (hp : TD A P) (hq : TD A Q) (hl : (rect P Q).Long R) :
    (rect P Q).Dir R id := by
  let s : Stage Bool R := ⟨A, _, hr, rect.reg hp hq, hl⟩
  obtain ⟨s', hle, hs⟩ := s.exists_reflecting
  obtain ⟨w, hw, h₀, h₁⟩ := hs.pair false true (by decide) false true
  have he : w = id := by funext i; cases i <;> assumption
  exact he ▸ (hw.mono (show s'.sys ≤ rect P Q from hle.2))

def rect.tail (P Q : X → Prop) (R : X → X → Prop) (p : X × X) :=
  rect (fun x => P x ∧ ¬ R x p.2) (fun z => Q z ∧ ¬ R p.1 z)

theorem rect.edge (hr : D₂ A R) (hp : TD A P) (hq : TD A Q) (hl : (rect P Q).Long R) :
    ∃ (x z : X), P x ∧ Q z ∧ R x z ∧ (rect.tail P Q R (x, z)).Long R := by
  have hd := rect.opposite hr hp hq hl
  have t : Sub A (fun t : (X × X) × X => t) := Sub.refl _
  have ht : Sys.Family A (rect.tail P Q R) :=
    ⟨(hp.comp t.second).and (hr.comp (t.second.pair t.first.second)).not.td,
      fun _ => (hq.comp t.second).and (hr.comp (t.first.first.pair t.second)).not.td,
      (D.truth _).td⟩
  have hw : ∃ p : X × X, (P p.1 ∧ Q p.2 ∧ R p.1 p.2) ∧
      (rect.tail P Q R p).Dir R (fun _ => false) := by
    apply ht.exists_dir hr ((hp.comp (Sub.fst _)).and ((hq.comp (Sub.snd _)).and hr.td))
    intro n
    obtain ⟨g⟩ := hd (n + 2)
    let f (j : Fin n) := j.succ.succ
    let k := g.reindex f (fun _ _ h => Fin.succ_lt_succ_iff.mpr (Fin.succ_lt_succ_iff.mpr h))
    refine ⟨(g.row 0, g.col true 1), ⟨g.mem_rows 0, g.mem_cols true 1,
      (g.above true 0 1 (by simp)).mpr rfl⟩,
      ⟨⟨k.row, fun _ => k.col false, fun i => ⟨k.mem_rows i, ?_⟩,
        fun _ j => ⟨k.mem_cols false j, ?_⟩, fun _ _ _ => trivial, fun _ => k.above false,
        fun _ => k.below false⟩⟩⟩
    · exact fun e => Bool.noConfusion ((g.below true (f i) 1
        (by change 1 < i.val + 1 + 1; omega)).mp e)
    · exact fun e => Bool.noConfusion ((g.above false 0 (f j) (Fin.succ_pos _)).mp e)
  obtain ⟨⟨x, z⟩, ⟨hx, hz, h⟩, he⟩ := hw
  exact ⟨x, z, hx, hz, h, he.long⟩

theorem rect.matching (hr : D₂ A R) (hp : TD A P) (hq : TD A Q)
    (hl : (rect P Q).Long R) (n : ℕ) :
    ∃ a b : Fin n → X, (∀ i, P (a i)) ∧ (∀ i, Q (b i)) ∧ ∀ i j, R (a i) (b j) ↔ i = j := by
  induction n generalizing P Q A with
  | zero => exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨x, z, hx, hz, hxz, h⟩ := rect.edge hr hp hq hl
    have hle := A.le_add (x, z)
    have ht := A.extend_pair x z
    obtain ⟨a, b, ha, hb, hab⟩ := ih (hr.mono hle)
      ((hp.mono hle).and ((D.atRight (p := R) hr z).not.mono ht.2).td)
      ((hq.mono hle).and ((D.atLeft (p := R) hr x).not.mono ht.1).td) h
    refine ⟨Fin.cons x a, Fin.cons z b, ?_, ?_, ?_⟩
    · intro i; cases i using Fin.cases with
      | zero => exact hx
      | succ i => simpa using (ha i).1
    · intro i; cases i using Fin.cases with
      | zero => exact hz
      | succ i => simpa using (hb i).1
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · simpa using hxz
      · rename_i j; simp [(hb j).2, Ne.symm (Fin.succ_ne_zero j)]
      · rename_i i; simp [(ha i).2]
      · rename_i i j; simpa using hab i j

theorem unbounded_matching (hr : D₂ A R) (hp : TD A P) (hq : TD A Q)
    (hop : HasOrderProperty (OnRectangle R {x | P x} {z | Q z})) (n : ℕ) :
    HasInducedMatching (OnRectangle R {x | P x} {z | Q z}) n := by
  obtain ⟨a, b, ha, hb, h⟩ := rect.matching hr hp hq (rect.long hop) n
  exact ⟨fun i => ⟨_, ha i⟩, fun j => ⟨_, hb j⟩, h⟩

end Rectangle

end NIPOrders.Cuts
