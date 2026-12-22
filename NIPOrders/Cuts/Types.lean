module

public import NIPOrders.Cuts.Language
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sigma
public import NIPOrders.Statement

/-!
# Saturation, types and finite satisfiability

A type-definable set (`TD`) is determined by its definable neighbourhoods.
Saturation gives the projection and separation lemmas for these sets and
the extension lemma `Same.extend` for equality of types. Ultrafilters record
finite satisfiability. The chapter ends with the hypotheses of the reduct
theorem, `Tame` and `ShortOrders`.
-/

@[expose] public section
namespace NIPOrders.Cuts

/-!
## Countable saturation, types and definable neighbourhoods

We work with realized types. Countability of the reduct means that over a
countable base an arbitrary intersection of definable sets uses just
countably many distinct tests, including for countable tuples.
-/

section Compact
open Set Filter
universe u
variable {X Y Z W : Type u} [Graph X] [Block X Y] [Block X Z] [Block X W]
  {A B : Base X} {P Q : Y → Prop}

theorem D.countable (A : Base X) (Y : Type u) [Block X Y] :
    Set.Countable {P : Y → Prop | D A P} := by
  apply (countable_range (fun a : Test (↥A ⊕ Ix X Y) => fun y => a.eval (assign A y))).mono
  rintro P ⟨a, h⟩
  exact ⟨a, funext fun y => propext (h y).symm⟩

def FIP {I : Type*} (p : I → Y → Prop) : Prop :=
  ∀ s : Finset I, ∃ y, ∀ i ∈ s, p i y

class Saturated (X : Type u) [Graph X] : Prop where
  realize (A : Base X) (Y : Type u) [Block X Y]
    (p : ℕ → Y → Prop) (hd : ∀ i, D A (p i)) (h : FIP p) : ∃ y, ∀ i, p i y

theorem inhabitedBlock (X : Type u) [Nonempty X] (Y : Type u) [Block X Y] : Nonempty Y :=
  ⟨(Block.unpack (X := X)).symm (fun _ => Classical.arbitrary X)⟩

theorem realize_def [Saturated X] {I : Type*} {p : I → Y → Prop} (hd : ∀ i, D A (p i))
    (h : FIP p) : ∃ y, ∀ i, p i y := by
  classical
  cases isEmpty_or_nonempty I with
  | inl he => exact ⟨(h ∅).choose, fun i => isEmptyElim i⟩
  | inr hn =>
    have hc : (range p).Countable := (D.countable A Y).mono (range_subset_iff.mpr hd)
    obtain ⟨f, hf⟩ := hc.exists_eq_range (range_nonempty p)
    choose g hg using fun n => (show f n ∈ range p from hf.symm ▸ mem_range_self n)
    obtain ⟨y, hy⟩ := Saturated.realize A Y (fun n => p (g n)) (fun n => hd _) (by
      intro s
      obtain ⟨y, hy⟩ := h (s.image g)
      exact ⟨y, fun n hn => hy _ (Finset.mem_image_of_mem _ hn)⟩)
    refine ⟨y, fun i => ?_⟩
    obtain ⟨n, he⟩ := (show p i ∈ range f from hf ▸ mem_range_self i)
    rw [← he, ← hg]
    exact hy n

def TD (A : Base X) (P : Y → Prop) : Prop :=
  ∀ y, (∀ q : Y → Prop, D A q → (∀ z, P z → q z) → q y) → P y

theorem D.td (h : D A P) : TD A P := fun _ k => k P h (fun _ t => t)

namespace TD
theorem of_iff (h : TD A P) (e : ∀ y, P y ↔ Q y) : TD A Q :=
  (show P = Q from funext fun y => propext (e y)) ▸ h

theorem mono (h : TD A P) (hab : A ≤ B) : TD B P :=
  fun y k => h y (fun q hq => k q (hq.mono hab))

theorem comp {f : Y → Z} {P : Z → Prop} (h : TD A P) (hf : Sub A f) :
    TD A (fun y => P (f y)) :=
  fun _y k => h _ (fun _q hq hsub => k _ (hq.comp hf) (fun _ hx => hsub _ hx))

theorem and (h : TD A P) (k : TD A Q) : TD A (fun y => P y ∧ Q y) :=
  fun _y l => ⟨h _ (fun _q hq e => l _ hq (fun z hz => e z hz.1)),
    k _ (fun _q hq e => l _ hq (fun z hz => e z hz.2))⟩

theorem all {I : Sort*} {F : I → Y → Prop} (h : ∀ i, TD A (F i)) :
    TD A (fun y => ∀ i, F i y) :=
  fun _y k i => h i _ fun q hq e => k q hq fun z hz => e z (hz i)

theorem or (h : TD A P) (k : TD A Q) : TD A (fun y => P y ∨ Q y) := by
  classical
  intro y hy
  by_cases hp : P y
  · exact .inl hp
  obtain ⟨p, hd, hs, hn⟩ := not_forall.mp (mt (h y) hp) |>.imp (fun _ h' => by
    simp only [not_imp] at h'; exact h')
  exact .inr (k y fun q hq e => (hy _ (hd.or hq)
    (fun z hz => hz.imp (hs z) (e z))).resolve_left hn)

theorem any {I : Type*} [Finite I] {F : I → Y → Prop} (h : ∀ i, TD A (F i)) :
    TD A (fun y => ∃ i, F i y) := by
  classical
  let := Fintype.ofFinite I
  suffices ∀ s : Finset I, TD A (fun y => ∃ i ∈ s, F i y) by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (D.const (Y := Y) A False).td
  | @insert i s _ ih => simpa only [Finset.exists_mem_insert] using (h i).or ih

def Nbhd (A : Base X) (P : Y → Prop) := {q : Y → Prop // D A q ∧ ∀ y, P y → q y}

theorem realize [Saturated X] {I : Type*} {p : I → Y → Prop}
    (hd : ∀ i, TD A (p i)) (h : FIP p) : ∃ y, ∀ i, p i y := by
  classical
  let J := Σ i, Nbhd A (p i)
  let q (j : J) := j.2.val
  have hf : FIP q := by
    intro s
    obtain ⟨y, hy⟩ := h (s.image Sigma.fst)
    exact ⟨y, fun j hj => j.2.property.2 y (hy _ (Finset.mem_image_of_mem _ hj))⟩
  obtain ⟨y, hy⟩ := realize_def (fun j : J => j.2.property.1) hf
  exact ⟨y, fun i => hd i y fun r hr hs => hy ⟨i, ⟨r, hr, hs⟩⟩⟩

theorem finite [Saturated X] {I : Type*} {p : I → Y → Prop}
    (hd : ∀ i, TD A (p i)) (h : ¬ ∃ y, ∀ i, p i y) :
    ∃ s : Finset I, ¬ ∃ y, ∀ i ∈ s, p i y :=
  not_forall.mp (mt (realize hd) h)

theorem finite_with [Saturated X] {I : Type*} {p : I → Y → Prop}
    (hc : TD A P) (hd : ∀ i, TD A (p i)) (h : ¬ ∃ y, P y ∧ ∀ i, p i y) :
    ∃ s : Finset I, ¬ ∃ y, P y ∧ ∀ i ∈ s, p i y := by
  classical
  let q (i : Option I) (y : Y) := i.elim (P y) (fun j => p j y)
  have hq : ∀ i, TD A (q i) := by rintro (_|i); exact hc; exact hd _
  obtain ⟨s, hs⟩ := finite hq (by
    rintro ⟨y, hy⟩; exact h ⟨y, hy none, fun i => hy (some i)⟩)
  refine ⟨s.eraseNone, ?_⟩
  rintro ⟨y, hy, hp⟩
  apply hs
  refine ⟨y, ?_⟩
  rintro (_|i) hi
  · exact hy
  · exact hp _ (by simpa using hi)

theorem separate [Saturated X] (h : TD A P) (k : TD A Q) (e : ∀ y, P y → ¬ Q y) :
    ∃ p, D A p ∧ (∀ y, P y → p y) ∧ (∀ y, Q y → ¬ p y) := by
  have hn (i : Nbhd A P) := i.property.1.td
  obtain ⟨s, hs⟩ := finite_with (p := fun i : Nbhd A P => i.val) k hn (by
    rintro ⟨y, hy, hp⟩
    exact e y (h y fun q hq e => hp ⟨q, hq, e⟩) hy)
  exact ⟨_, D.allFinset s (F := fun i => i.val) (fun i _ => i.property.1),
    fun y hy i _ => i.property.2 y hy, fun y hy hp => hs ⟨y, hy, hp⟩⟩

theorem definable [Saturated X] (h : TD A P) (k : TD A (fun y => ¬ P y)) : D A P := by
  obtain ⟨p, hp, h₁, h₂⟩ := h.separate k (fun _ hy hn => hn hy)
  exact hp.of_iff fun y => ⟨fun h' => Classical.byContradiction (fun hn => h₂ y hn h'), h₁ y⟩

theorem ex [Saturated X] [Nonempty X] {F : Y → Z → Prop}
    (h : TD A (fun p : Y × Z => F p.1 p.2)) : TD A (fun y => ∃ z, F y z) := by
  let I := Nbhd A (fun p : Y × Z => F p.1 p.2)
  intro y hy
  have hd (i : I) : D (A.add y) (fun z => i.val (y, z)) :=
    (i.property.1.mono (A.le_add y)).comp ((Sub.const (A.contains_add y)).pair (Sub.refl _))
  have hf : FIP (fun i : I => fun z => i.val (y, z)) := by
    intro s
    have hd' := D.allFinset s (F := fun i => i.val) (fun i _ => i.property.1)
    exact hy _ (D.ex (F := fun x z => ∀ i ∈ s, i.val (x, z)) hd')
      (by rintro x ⟨z, hz⟩; exact ⟨z, fun i _ => i.property.2 _ hz⟩)
  obtain ⟨z, hz⟩ := realize_def hd hf
  exact ⟨z, h (y, z) fun q hq e => hz ⟨q, hq, e⟩⟩

end TD

end Compact

/-!
## Realized types

Over countable sets we use equivalence of realized tuples and extend the
equivalence by compactness. This suffices in place of monster automorphisms.
-/

section Types
open Set Filter
universe u

variable {X Y Z W : Type u} [Graph X] [Block X Y] [Block X Z] [Block X W]
  {A B : Base X} {x y z : Y} {u v : Z} {P : Y → Prop}

theorem D.pull {p : Y → Prop} (h : D (A.add u) p) :
    ∃ q : Y → Z → Prop, D A (fun t : Y × Z => q t.1 t.2) ∧ ∀ y, p y ↔ q y u := by
  classical
  obtain ⟨a, ha⟩ := h
  have sel (i : A.add u) : ∃ j : ↥A ⊕ Ix X Z, i.val = assign A u j := by
    rcases i.property with hi|⟨j, hj⟩
    · exact ⟨.inl ⟨i, hi⟩, rfl⟩
    · exact ⟨.inr j, hj.symm⟩
  choose g hg using sel
  let f : (↥(A.add u) ⊕ Ix X Y) → (↥A ⊕ Ix X (Y × Z)) :=
    Sum.elim (fun i => Sum.map id Sum.inr (g i)) (fun j => .inr (.inl j))
  refine ⟨fun y z => (a.rename f).eval (assign A (y, z)), ⟨_, fun _ => Iff.rfl⟩, fun y => ?_⟩
  simp only [Test.eval_rename, ha]
  apply iff_of_eq
  apply congrArg a.eval
  funext i
  cases i with
  | inr => rfl
  | inl i =>
    refine (hg i).trans ?_
    simp only [Function.comp_apply, f, Sum.elim_inl]
    cases g i <;> rfl

theorem D.atRight {p : Y → Z → Prop} (h : D A (fun t : Y × Z => p t.1 t.2))
    (u : Z) : D (A.add u) (fun y => p y u) :=
  (h.mono (A.le_add u)).comp ((Sub.refl _).pair (Sub.const (A.contains_add u)))

theorem D.atLeft {p : Y → Z → Prop} (h : D A (fun t : Y × Z => p t.1 t.2))
    (x : Y) : D (A.add x) (fun z => p x z) :=
  (h.mono (A.le_add x)).comp ((Sub.const (A.contains_add x)).pair (Sub.refl _))

theorem TD.atRight {p : Y → Z → Prop} (h : TD A (fun t : Y × Z => p t.1 t.2))
    (u : Z) : TD (A.add u) (fun y => p y u) :=
  (h.mono (A.le_add u)).comp ((Sub.refl _).pair (Sub.const (A.contains_add u)))

theorem TD.atLeft {p : Y → Z → Prop} (h : TD A (fun t : Y × Z => p t.1 t.2))
    (x : Y) : TD (A.add x) (fun z => p x z) :=
  (h.mono (A.le_add x)).comp ((Sub.const (A.contains_add x)).pair (Sub.refl _))

/-- Equality of complete types over a base. -/
def Same (A : Base X) (x y : Y) : Prop :=
  ∀ p : Y → Prop, D A p → (p x ↔ p y)

namespace Same

@[refl] theorem refl (A : Base X) (x : Y) : Same A x x := fun _ _ => Iff.rfl
@[symm] theorem symm (h : Same A x y) : Same A y x := fun p hp => (h p hp).symm
theorem trans (h : Same A x y) (k : Same A y z) : Same A x z :=
  fun p hp => (h p hp).trans (k p hp)
theorem mono (h : Same A x y) (hBA : B ≤ A) : Same B x y :=
  fun p hp => h p (hp.mono hBA)
theorem map (h : Same A x y) {f : Y → Z} (hf : Sub A f) :
    Same A (f x) (f y) := fun _p hp => h _ (hp.comp hf)

theorem apply (h : Same A x y) (hp : D A P) : P x ↔ P y := h P hp

theorem td (h : Same A x y) (hp : TD A P) : P x ↔ P y := by
  have aux {a b : Y} (ha : Same A a b) (hh : P a) : P b :=
    hp b fun q hq he => (ha q hq).mp (he a hh)
  exact ⟨aux h, aux h.symm⟩

theorem typeDef (A : Base X) (x : Y) : TD A (Same A x) := by
  intro y hy p hp
  exact hy _ ((D.const A (p x)).iff hp) (fun z hz => hz p hp)

theorem typeDefPair (A : Base X) : TD A (fun t : Y × Y => Same A t.1 t.2) := by
  intro y hy p hp
  exact hy _ ((hp.comp (Sub.fst A)).iff (hp.comp (Sub.snd A))) (fun z hz => hz p hp)

theorem swap (h : Same A (x, u) (y, v)) : Same A (u, x) (v, y) :=
  h.map (f := fun p => (p.2, p.1)) ((Sub.snd A).pair (Sub.fst A))

theorem left (h : Same A (x, u) (y, v)) : Same A x y := h.map (Sub.fst _)
theorem right (h : Same A (x, u) (y, v)) : Same A u v := h.map (Sub.snd _)

theorem over (h : Same A (x, u) (y, u)) : Same (A.add u) x y := by
  intro p hp
  obtain ⟨q, hq, he⟩ := hp.pull
  exact (he _).trans ((h _ hq).trans (he _).symm)

theorem pair (h : Same (A.add u) x y) : Same A (x, u) (y, u) :=
  fun p hp => h _ (D.atRight (p := fun a b => p (a, b)) hp u)

theorem extend [Saturated X] [Nonempty X] (h : Same A x y) (u : Z) :
    ∃ v, Same A (x, u) (y, v) := by
  have ht := TD.ex (F := fun a b => Same A (x, u) (a, b)) (typeDef A (x, u))
  exact (h.td ht).mp ⟨u, refl _ _⟩

theorem extendLeft [Saturated X] [Nonempty X] (h : Same A x y) (u : Z) :
    ∃ v, Same A (u, x) (v, y) := by
  obtain ⟨v, hv⟩ := h.extend u
  exact ⟨v, hv.swap⟩

theorem atIdx {I : Type} [Countable I] {a b : I → Y} (h : Same A a b) (i : I) :
    Same A (a i) (b i) := h.map (Sub.atIdx A i)

theorem all_imp (h : ∀ p : Y → Prop, D A p → p x → p y) : Same A x y := by
  refine fun p hp => ⟨h p hp, fun hy => ?_⟩
  by_contra hx
  exact h _ hp.not hx hy

end Same

/-- A complete type, viewed as a nonempty locus. -/
structure Locus (A : Base X) (P : Y → Prop) : Prop where
  td : TD A P
  exists_mem : ∃ x, P x
  same : ∀ ⦃x y⦄, P x → P y → Same A x y

theorem Locus.of_point (A : Base X) (x : Y) : Locus A (Same A x) :=
  ⟨Same.typeDef A x, ⟨x, Same.refl _ _⟩, fun _ _ hx hy => hx.symm.trans hy⟩

theorem Locus.iff_same (h : Locus A P) (hx : P x) : P y ↔ Same A x y :=
  ⟨fun hy => h.same hx hy, fun he => (he.td h.td).mp hx⟩

theorem Locus.not_both (h : Locus A P) {Q : Y → Prop} (hd : D A Q)
    (hx : P x) (hy : P y) (hq : Q x) : Q y := (h.same hx hy).apply hd |>.mp hq

theorem TD.exists_neighborhood [Saturated X] {q : Y → Prop}
    (hp : TD A P) (hq : D B q) (h : A ≤ B) (hs : ∀ y, P y → q y) :
    ∃ p, D A p ∧ (∀ y, P y → p y) ∧ (∀ y, p y → q y) := by
  let I := TD.Nbhd A P
  obtain ⟨s, hs'⟩ := TD.finite_with (p := fun i : I => i.val) hq.not.td
    (fun i => (i.property.1.mono h).td) (by
      rintro ⟨y, hn, hy⟩
      exact hn (hs y (hp y (fun r hr he => hy ⟨r, hr, he⟩))))
  exact ⟨_, D.allFinset s (F := fun i => i.val) (fun i _ => i.property.1),
    fun y hy i _ => i.property.2 y hy,
    fun y hy => Classical.byContradiction (fun hn => hs' ⟨y, hn, hy⟩)⟩

end Types

/-! ## Collecting the finite parameter tuple of a formula -/

section Parameters
open Set
universe u

variable {X Y Z W : Type u} [Graph X] [Nonempty X] [Block X Y] [Block X Z] [Block X W]
  {A B : Base X} {P : Y → Prop}

theorem D.params (h : D B P) (A : Base X) :
    ∃ (n : ℕ) (b : Fin n → X) (q : Y → (Fin n → X) → Prop),
      B.Contains b ∧ D A (fun t : Y × (Fin n → X) => q t.1 t.2) ∧ ∀ y, P y ↔ q y b := by
  classical
  obtain ⟨a, ha⟩ := h
  let s := Sum.inl ⁻¹' a.support
  have hs : s.Finite := a.finite_support.preimage (fun _ _ _ _ e => Sum.inl.inj e)
  let := hs.fintype
  let n := Fintype.card s
  let e : s ≃ Fin n := Fintype.equivFin _
  let b (i : Fin n) := (e.symm i).val.val
  let V := Y × (Fin n → X)
  let f : (B ⊕ Ix X Y) → Option (A ⊕ Ix X V) :=
    Sum.elim (fun i => if hi : i ∈ s then some (.inr (.inr (e ⟨i, hi⟩, PUnit.unit))) else none)
      (fun j => some (.inr (.inl j)))
  let c := (a.rename f).ex
  refine ⟨n, b, fun y z => c.eval (assign A (y, z)), ?_, ⟨c, fun _ => Iff.rfl⟩, fun y => ?_⟩
  · exact (B.contains_array b).mpr (fun i => (B.contains_one _).mpr (e.symm i).val.property)
  · have he (t : X) :
        a.eval (assign B y) ↔ a.eval ((fun i => i.elim t (assign A (y, b))) ∘ f) := by
      apply a.eval_congr
      rintro (i|i) hi
      · simp only [Function.comp_apply, f, Sum.elim_inl, dite_eq_left (show i ∈ s from hi)]
        change i.val = b (e ⟨i, hi⟩)
        simp [b]
      · rfl
    simp only [ha, c, Test.eval, Test.eval_rename]
    exact ⟨fun h => ⟨Classical.arbitrary X, (he _).mp h⟩, fun ⟨t, ht⟩ => (he t).mpr ht⟩

omit [Nonempty X] in
theorem D.inst {q : Y → Z → Prop} {z : Z} (h : D A (fun t : Y × Z => q t.1 t.2))
    (hz : A.Contains z) : D A (fun y => q y z) :=
  h.comp ((Sub.refl _).pair (Sub.const hz))

omit [Nonempty X] in
theorem TD.inst {q : Y → Z → Prop} {z : Z} (h : TD A (fun t : Y × Z => q t.1 t.2))
    (hz : A.Contains z) : TD A (fun y => q y z) :=
  h.comp ((Sub.refl _).pair (Sub.const hz))

omit [Graph X] [Nonempty X] in
theorem Base.in_join {b : ℕ → Base X} {x : X} (h : x ∈ Base.join b) :
    ∃ n, x ∈ b n := mem_iUnion.mp h

omit [Graph X] [Nonempty X] in
theorem Base.contains_stage {b : ℕ → Base X} (hm : Monotone b) {n : ℕ} {a : Fin n → X}
    (h : (Base.join b).Contains a) : ∃ k, (b k).Contains a := by
  classical
  have h' : ∀ i, a i ∈ Base.join b := by simpa using h
  choose k hk using fun i => in_join (h' i)
  refine ⟨Finset.univ.sup k, ?_⟩
  simp only [contains_array, contains_one]
  exact fun i => (hm (Finset.le_sup (f := k) (Finset.mem_univ i))) (hk i)

theorem D.atStage {b : ℕ → Base X} (hm : Monotone b) (h : D (Base.join b) P) :
    ∃ n, D (b n) P := by
  obtain ⟨n, a, q, ha, hq, e⟩ := h.params ⊥
  obtain ⟨i, hi⟩ := Base.contains_stage hm ha
  exact ⟨i, (D.inst (q := q) (hq.mono (bot_le : ⊥ ≤ b i)) hi).of_iff (fun _ => (e _).symm)⟩

/-- Package any finite collection of predicates, possibly on different
blocks, by moving a common finite tuple of parameters into variables. -/
theorem common_params {I : Type*} [Finite I] {Y : I → Type u}
    [∀ i, Block X (Y i)] {p : ∀ i, Y i → Prop}
    (h : ∀ i, D B (p i)) (A : Base X) :
    ∃ (n : ℕ) (b : Fin n → X) (q : ∀ i, Y i → (Fin n → X) → Prop),
      B.Contains b ∧ (∀ i, D A (fun t : Y i × (Fin n → X) => q i t.1 t.2)) ∧
      ∀ i y, p i y ↔ q i y b := by
  classical
  choose n c r hc hr he using fun i => (h i).params A
  let := Fintype.ofFinite I
  let m := Fintype.card (Σ i, Fin (n i))
  let e : (Σ i, Fin (n i)) ≃ Fin m := Fintype.equivFin _
  let b (l : Fin m) := c (e.symm l).1 (e.symm l).2
  let sel (i : I) (z : Fin m → X) (j : Fin (n i)) := z (e ⟨i, j⟩)
  have hs (i : I) : Sub A (sel i) :=
    Sub.family (f := sel i) (fun j => Sub.atIdx A (e ⟨i, j⟩))
  refine ⟨m, b, fun i y z => r i y (sel i z), ?_, fun i => ?_, fun i y => ?_⟩
  · simp only [Base.contains_array, Base.contains_one] at hc ⊢
    exact fun l => hc _ _
  · exact (hr i).comp ((Sub.fst _).pair ((hs i).comp (Sub.snd _)))
  · have hx : sel i b = c i := by
      funext j
      exact congrArg (fun p : Σ i, Fin (n i) => c p.1 p.2) (e.symm_apply_apply ⟨i, j⟩)
    simp only [hx, he]

end Parameters

/-! ## Finite satisfiability on realized tuples -/

section Coheir
open Set Filter
universe u
variable {X Y Z W : Type u} [Graph X] [Block X Y] [Block X Z] [Block X W]
  {A B : Base X} {x y : Y} {z v : Z} {P : Y → Prop} {F : Ultrafilter Y}

/-- The finite intersection property yields an ultrafilter containing
all the specified sets. -/
theorem FIP.ultra {I : Type*} {p : I → Y → Prop} (h : FIP p) :
    ∃ F : Ultrafilter Y, ∀ i, ∀ᶠ y in F, p i y := by
  classical
  let S := range (fun i => {y | p i y})
  have hS (s : Finset (Set Y)) (hs : ↑s ⊆ S) : (⋂₀ (↑s : Set (Set Y))).Nonempty := by
    choose idx hi using fun q : s => hs q.property
    obtain ⟨y, hy⟩ := h (Finset.univ.image idx)
    refine ⟨y, mem_sInter.mpr fun q hq => ?_⟩
    let t : s := ⟨q, hq⟩
    have h' : y ∈ {y | p (idx t) y} := hy _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))
    exact (show {y | p (idx t) y} = q from hi t) ▸ h'
  obtain ⟨F, hF⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty S hS
  exact ⟨F, fun i => hF (mem_range_self i)⟩

theorem FIP.of_ultra {I : Type*} {p : I → Y → Prop} (F : Ultrafilter Y)
    (h : ∀ i, ∀ᶠ y in F, p i y) : FIP p := by
  intro s
  have hm : ∀ᶠ y in F, ∀ i : s, p i y := eventually_all.mpr (fun i => h i)
  exact (hm.mono fun _ hy i hi => hy ⟨i, hi⟩).exists

/-- A coheir is represented by an ultrafilter on the home model. -/
def Based (A : Base X) (F : Ultrafilter Y) := ∀ᶠ y in F.toFilter, A.Contains y

def Follows (F : Ultrafilter Y) (A : Base X) (y : Y) : Prop :=
  ∀ p : Y → Prop, D A p → (p y ↔ ∀ᶠ u in F, p u)

def FS (A : Base X) (x : Y) (z : Z) : Prop :=
  ∀ p : Y → Prop, D (A.add z) p → p x → ∃ y, A.Contains y ∧ p y

namespace Follows

theorem of_imp (h : ∀ p : Y → Prop, D A p → p x → ∀ᶠ y in F, p y) :
    Follows F A x := by
  refine fun p hp => ⟨h p hp, fun he => ?_⟩
  by_contra hn
  exact Ultrafilter.eventually_not.mp (h _ hp.not hn) he

theorem realize [Saturated X] (F : Ultrafilter Y) (A : Base X) :
    ∃ x : Y, Follows F A x := by
  let I := {p : Y → Prop // D A p ∧ ∀ᶠ y in F, p y}
  have hf := FIP.of_ultra (p := fun i : I => i.val) F (fun i => i.property.2)
  obtain ⟨x, hx⟩ := realize_def (fun i : I => i.property.1) hf
  refine ⟨x, of_imp fun p hp hpx => ?_⟩
  by_contra hn
  exact hx ⟨_, hp.not, Ultrafilter.eventually_not.mpr hn⟩ hpx

theorem mono (h : Follows F B y) (hab : A ≤ B) : Follows F A y :=
  fun p hp => h p (hp.mono hab)

theorem same (h : Follows F A x) (k : Follows F A y) : Same A x y :=
  fun p hp => (h p hp).trans (k p hp).symm

theorem congr (h : Follows F A x) (he : Same A x y) : Follows F A y :=
  fun p hp => (he p hp).symm.trans (h p hp)

theorem fs (h : Follows F (A.add z) x) (hb : Based A F) : FS A x z :=
  fun _p hp ht => (hb.and ((h _ hp).mp ht)).exists

end Follows

theorem Based.invariant {q : Y → Z → Prop} (h : Based A F) (he : Same A z v)
    (hd : D A (fun p : Y × Z => q p.1 p.2)) :
    (∀ᶠ x in F, q x z) ↔ ∀ᶠ x in F, q x v := by
  apply eventually_congr
  exact h.mono fun t ht => he _ (hd.comp ((Sub.const ht).pair (Sub.refl _)))

theorem Based.congr (h : Based A F) (he : Same A (x, z) (y, v))
    (hx : Follows F (A.add z) x) : Follows F (A.add v) y := by
  intro p hp
  obtain ⟨q, hq, e⟩ := hp.pull
  refine (e y).trans (((he _ hq).symm.trans (hx _ (D.atRight (p := q) hq z))).trans ?_)
  exact (h.invariant (q := q) he.right hq).trans
    (eventually_congr (Eventually.of_forall (fun t => (e t).symm)))

theorem Based.follows_pair (h : Based A F) (he : Same A z v)
    (hx : Follows F (A.add z) x) (hy : Follows F (A.add v) y) :
    Same A (x, z) (y, v) := by
  intro p hp
  let q : Y → Z → Prop := fun y z => p (y, z)
  exact (hx _ (D.atRight (p := q) hp z)).trans
    ((h.invariant (q := q) he hp).trans (hy _ (D.atRight (p := q) hp v)).symm)

theorem FS.ultra (h : FS A x z) : ∃ F : Ultrafilter Y, Based A F ∧
    Follows F (A.add z) x := by
  let I := {p : Y → Prop // D (A.add z) p ∧ p x}
  let p (i : I) (y : Y) := A.Contains y ∧ i.val y
  have hf : FIP p := by
    intro s
    obtain ⟨y, hy, hs⟩ := h _ (D.allFinset s (F := fun i => i.val)
      (fun i _ => i.property.1)) (fun i _ => i.property.2)
    exact ⟨y, fun i hi => ⟨hy, hs i hi⟩⟩
  obtain ⟨F, hF⟩ := hf.ultra
  refine ⟨F, ?_, Follows.of_imp (fun p hp hx => ?_)⟩
  · exact (hF ⟨_, D.truth _, trivial⟩).mono fun _ hy => hy.1
  · exact (hF ⟨p, hp, hx⟩).mono fun _ hy => hy.2

theorem FS.congr (h : FS A x z) (he : Same A (x, z) (y, v)) : FS A y v := by
  obtain ⟨F, hb, hf⟩ := h.ultra
  exact (hb.congr he hf).fs hb

theorem FS.right {f : Z → W} (h : FS A x z) (hf : Sub A f) : FS A x (f z) := by
  intro p hp
  refine h p (hp.mono (Base.add_le (A.le_add z) ?_))
  intro i
  obtain ⟨j|j, hj⟩ := hf i
  · rw [hj]; exact A.le_add z j.property
  · rw [hj]; exact A.mem_add z j

theorem FS.left {f : Y → W} (h : FS A x z) (hf : Sub A f) : FS A (f x) z := by
  intro p hp hx
  obtain ⟨y, hy, hp'⟩ := h _ (hp.comp (hf.mono (A.le_add z))) hx
  refine ⟨f y, fun i => ?_, hp'⟩
  obtain ⟨j|j, hj⟩ := hf i
  · rw [hj]; exact j.property
  · rw [hj]; exact hy j

/-- Over a fixed locus the finite-satisfiability relation is type-definable. -/
theorem Locus.fs_closed {Q : Z → Prop} (h : Locus A Q) :
    TD A (fun t : Y × Z => Q t.2 ∧ FS A t.1 t.2) := by
  rintro ⟨y, z⟩ hlim
  have hz : Q z := (h.td.comp (Sub.snd (Y := Y) A)) (y, z)
    fun q hq e => hlim _ hq (fun t ht => e t ht.1)
  refine ⟨hz, fun p hp hy => ?_⟩
  obtain ⟨q, hq, he⟩ := hp.pull
  by_contra hn
  have hnq : ¬ q y z := hlim _ hq.not (by
    rintro ⟨a, b⟩ ⟨hb, hfs⟩ hq'
    obtain ⟨a', ha', ht⟩ := hfs _ (D.atRight (p := q) hq b) hq'
    exact hn ⟨a', ha', (he _).mpr (((h.same hb hz).apply
      (hq.comp ((Sub.const ha').pair (Sub.refl _)))).mp ht)⟩)
  exact hnq ((he y).mp hy)

end Coheir

/-! ## The two hypotheses in the binary reduct -/

section Hypotheses
universe u

/-- A separate shattering bound for every definable relation. The bound
also applies to formulas on blocks of countable tuples. -/
class Tame (X : Type u) [Graph X] : Prop where
  bound {Y Z : Type u} [Block X Y] [Block X Z] {A : Base X} {r : Y → Z → Prop} :
    D A (fun p : Y × Z => r p.1 p.2) → ∃ k, ¬ Shatters r k

/-- Every definable total preorder on a definable subset of the home sort
has a finite bound on the lengths of its strict chains. -/
class ShortOrders (X : Type u) [Graph X] : Prop where
  bounded {A : Base X} {U : X → Prop} {r : X → X → Prop} :
    D A U → D A (fun p : X × X => r p.1 p.2) →
    LinearQuasiOrderOn {x | U x} r →
    ¬ ∀ n, ∃ a : Fin n → X, (∀ i, U (a i)) ∧ ∀ i j, i < j → StrictPart r (a i) (a j)

def ReductTheorem (uX : Type u) [Graph uX] : Prop :=
  ∀ [Nonempty uX] [Saturated uX] [Tame uX] [ShortOrders uX],
    ¬ HasOrderProperty (edge : uX → uX → Prop)

end Hypotheses

end NIPOrders.Cuts
