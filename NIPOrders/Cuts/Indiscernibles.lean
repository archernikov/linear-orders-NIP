module

public import NIPOrders.Cuts.Tables
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Field.Basic

/-!
# Indiscernible arrays and independent replacements

Finite Ramsey arguments and saturation give mutually indiscernible
rational sequences carrying the tables. In `AllTables.replace`, a common
countable base lets us replace entries independently by realizations
of the corresponding limit types.
-/

@[expose] public section
namespace NIPOrders.Cuts

/-! ## Index sets for indiscernible arrays -/

section Index
open Function Set
variable {I J K L : Type} {f g : I → ℚ} {a b : J → ℚ} {U V : Set ℚ}

def Inside (U : Set ℚ) (f : I → ℚ) := ∀ i, f i ∈ U
def Earlier (f : I → ℚ) (a : J → ℚ) := ∀ i j, f i < a j
def MatchIdx (f g : I → ℚ) := ∀ i j, f i < f j ↔ g i < g j

theorem Inside.mono (h : Inside U f) (hu : U ⊆ V) : Inside V f := fun i => hu (h i)
theorem Inside.comp (h : Inside U f) (k : J → I) : Inside U (f ∘ k) := fun i => h (k i)
theorem Inside.sum (h : Inside U f) (k : Inside U a) : Inside U (Sum.elim f a) :=
  fun i => by cases i with | inl i => exact h i | inr j => exact k j
theorem Earlier.comp (h : Earlier f a) (e : K → I) (e' : L → J) :
    Earlier (f ∘ e) (a ∘ e') := fun _i _j => h _ _
theorem Earlier.sum (hf : Earlier f a) {c : K → ℚ} (hc : Earlier f c) :
    Earlier f (Sum.elim a c) := by rintro i (j|j); exact hf i j; exact hc i j
theorem Earlier.left (hf : Earlier f a) {c : K → ℚ} (hc : Earlier c a) :
    Earlier (Sum.elim f c) a := by rintro (i|i) j; exact hf i j; exact hc i j

namespace MatchIdx

theorem refl (f : I → ℚ) : MatchIdx f f := fun _ _ => Iff.rfl
theorem symm (h : MatchIdx f g) : MatchIdx g f := fun i j => (h i j).symm
theorem trans (h : MatchIdx f g) {k} (e : MatchIdx g k) : MatchIdx f k :=
  fun i j => (h i j).trans (e i j)
theorem comp (h : MatchIdx f g) (e : K → I) : MatchIdx (f ∘ e) (g ∘ e) :=
  fun _ _ => h _ _
theorem eq (h : MatchIdx f g) {i j} (e : f i = f j) : g i = g j := by
  apply le_antisymm
  · exact not_lt.mp fun t => (ne_of_lt ((h _ _).mpr t)) e.symm
  · exact not_lt.mp fun t => (ne_of_lt ((h _ _).mpr t)) e
theorem mono [LinearOrder I] (hf : StrictMono f) (hg : StrictMono g) :
    MatchIdx f g := fun _ _ => hf.lt_iff_lt.trans hg.lt_iff_lt.symm
theorem anti [LinearOrder I] (hf : StrictAnti f) (hg : StrictAnti g) :
    MatchIdx f g := fun _ _ => hf.lt_iff_gt.trans hg.lt_iff_gt.symm
theorem const (i j : ℚ) : MatchIdx (fun _ : I => i) (fun _ => j) := by
  intro _ _; simp
theorem sum (h : MatchIdx f g) (e : MatchIdx a b) (hf : Earlier f a) (hg : Earlier g b) :
    MatchIdx (Sum.elim f a) (Sum.elim g b) := by
  rintro (i|i) (j|j)
  · exact h i j
  · exact iff_of_true (hf i j) (hg i j)
  · exact iff_of_false (hf j i).not_gt (hg j i).not_gt
  · exact e i j

end MatchIdx

/-- A stream of indices inside an open interval. -/
theorem growing {u v : ℚ} (hu : u < v) :
    ∃ f : ℕ → ℚ, StrictMono f ∧ Inside (Ioo u v) f := by
  let T := Ioo u v
  have next (x : T) : ∃ y : T, x < y := by
    obtain ⟨a, h, k⟩ := exists_between x.property.2
    exact ⟨⟨a, x.property.1.trans h, k⟩, h⟩
  choose g hg using next
  obtain ⟨c, hc, hc'⟩ := exists_between hu
  let f : ℕ → T := Nat.rec (motive := fun _ => T) ⟨c, hc, hc'⟩ (fun _ x => g x)
  exact ⟨fun n => (f n).val, strictMono_nat_of_lt_succ (fun n => hg (f n)), fun n => (f n).property⟩

theorem falling {u v : ℚ} (hu : u < v) :
    ∃ f : ℕ → ℚ, StrictAnti f ∧ Inside (Ioo u v) f := by
  let T := Ioo u v
  have next (x : T) : ∃ y : T, y < x := by
    obtain ⟨a, h, k⟩ := exists_between x.property.1
    exact ⟨⟨a, h, k.trans x.property.2⟩, k⟩
  choose g hg using next
  obtain ⟨c, hc, hc'⟩ := exists_between hu
  let f : ℕ → T := Nat.rec (motive := fun _ => T) ⟨c, hc, hc'⟩ (fun _ x => g x)
  exact ⟨fun n => (f n).val, strictAnti_nat_of_succ_lt (fun n => hg (f n)), fun n => (f n).property⟩

end Index

/-! ## From finite profiles to countable indiscernible arrays -/

section Indisc
open Function Set
universe u
variable {X Y : Type u} [Graph X] [Block X Y] {A : Base X} {I J : Type} {r : ℕ}
  {U V : Set ℚ} {C : Fin r → ℚ → X}

def Indisc (A : Base X) (U : Set ℚ) (z : ℚ → Y) :=
  ∀ {I : Type} [Countable I] {f g : I → ℚ}, Inside U f → Inside U g → MatchIdx f g →
    Same A (z ∘ f) (z ∘ g)

/-- Reindex each axis independently. -/
def Mutual (A : Base X) (U : Set ℚ) (C : Fin r → ℚ → X) :=
  ∀ {I : Type} [Countable I] {f g : Fin r → I → ℚ}, (∀ i, Inside U (f i)) →
    (∀ i, Inside U (g i)) → (∀ i, MatchIdx (f i) (g i)) →
    Same A (fun i => C i ∘ f i) (fun i => C i ∘ g i)

def samples (C : Fin r → ℚ → X) (k : Fin r → ℕ)
    (f : ∀ i, Fin (k i) → ℚ) (j : Slots k) := C j.1 (f j.1 j.2)

theorem MatchIdx.finite {f g : I → ℚ} (h : MatchIdx f g) (s : Finset I) :
    ∃ (n : ℕ) (x y : Fin n → ℚ) (p : I → Fin n), StrictMono x ∧ StrictMono y ∧
      ∀ i ∈ s, x (p i) = f i ∧ y (p i) = g i := by
  classical
  by_cases hs : s.Nonempty
  · let t := s.image f
    let e := t.orderIsoOfFin rfl
    let z (j : Fin t.card) := (e j).val
    have hz : StrictMono z := fun _ _ h => e.strictMono h
    have he (j) : ∃ i, z j = f i := by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (e j).property
      exact ⟨i, hi.symm⟩
    choose a ha using he
    obtain ⟨i, hi⟩ := hs
    let p (k) := e.symm (if hk : k ∈ s then ⟨f k, Finset.mem_image_of_mem _ hk⟩
      else ⟨f i, Finset.mem_image_of_mem _ hi⟩)
    refine ⟨_, z, g ∘ a, p, hz, ?_, fun j hj => ?_⟩
    · intro j k h'
      exact (h _ _).mp ((ha j) ▸ (ha k) ▸ hz h')
    · have hp : z (p j) = f j := by simp [p, z, hj]
      exact ⟨hp, h.eq ((ha _).symm.trans hp)⟩
  · refine ⟨1, fun _ => 0, fun _ => 0, fun _ => 0, fun _ _ h => by omega,
      fun _ _ h => by omega, fun j hj => (hs ⟨j, hj⟩).elim⟩

theorem D.support {p : Y → Prop} (hp : D A p) :
    ∃ s : Finset (Ix X Y), ∀ y y' : Y, (∀ i ∈ s, vec y i = vec y' i) → (p y ↔ p y') := by
  classical
  obtain ⟨a, ha⟩ := hp
  let t : Set (Ix X Y) := Sum.inr ⁻¹' a.support
  have ht : t.Finite := a.finite_support.preimage (fun _ _ _ _ h => Sum.inr.inj h)
  refine ⟨ht.toFinset, fun y y' h => (ha y).trans (Iff.trans ?_ (ha y').symm)⟩
  apply a.eval_congr
  rintro (i|i) hi
  · rfl
  · exact h i (ht.mem_toFinset.mpr hi)

theorem mutual_of_finite
    (h : ∀ k (f g : ∀ i, Fin (k i) → ℚ), (∀ i, StrictMono (f i)) → (∀ i, StrictMono (g i)) →
      Same A (samples C k f) (samples C k g)) : Mutual A univ C := by
  classical
  intro I _ f g _ _ he P hp
  obtain ⟨s, hs⟩ := hp.support
  let t := s.image (fun i : Ix X (Fin r → I → X) => i.2.1)
  choose k x y p hx hy hxy using fun i => (he i).finite t
  let u (b : Slots k → X) (i : Fin r) (j : I) := b ⟨i, p i j⟩
  have hu : Sub A u := Sub.family fun i => Sub.family fun j => Sub.atIdx A (⟨i, p i j⟩ : Slots k)
  have ht (i : Ix X (Fin r → I → X)) (hi : i ∈ s) : i.2.1 ∈ t :=
    Finset.mem_image_of_mem _ hi
  refine (hs _ (u (samples C k x)) ?_).trans
    (((h k x y hx hy).map hu).apply hp |>.trans (hs (u (samples C k y)) _ ?_))
  · intro i hi
    change C i.1 (f i.1 i.2.1) = C i.1 (x i.1 (p i.1 i.2.1))
    exact congrArg _ (hxy _ _ (ht i hi)).1.symm
  · intro i hi
    change C i.1 (y i.1 (p i.1 i.2.1)) = C i.1 (g i.1 i.2.1)
    exact congrArg _ (hxy _ _ (ht i hi)).2

end Indisc

/-! ## Product Ramsey with finitely many tests and hereditary constraints -/

section ThinTests
open Function
universe u
variable {X : Type u} [Graph X] {A : Base X} {r n m : ℕ}

def takeLists {J : Type} (C : Fin r → J → X) (f : Fin r → Fin n → J) : Lists r n X :=
  fun i => C i ∘ f i

def Hereditary (P : ∀ n, Lists r n X → Prop) :=
  ∀ {m n} {C : Lists r n X}, P n C → ∀ {f : Fin r → Fin m → Fin n},
    (∀ i, StrictMono (f i)) → P m (takeLists C f)

structure Probe (A : Base X) (r : ℕ) where
  k : Fin r → ℕ
  test : (Slots k → X) → Prop
  over : D A test
  left : ∀ i, Fin (k i) → ℚ
  right : ∀ i, Fin (k i) → ℚ
  inc : ∀ i, StrictMono (left i)
  inc' : ∀ i, StrictMono (right i)
  m : ℕ
  tbl : Fin r → Fin m → ℚ
  increasing : ∀ i, StrictMono (tbl i)

namespace Probe

def uniform (p : Probe A r) (C : Lists r n X) :=
  ∀ f g : ∀ i, Fin (p.k i) → Fin n, (∀ i, StrictMono (f i)) → (∀ i, StrictMono (g i)) →
    (p.test (fun j => C j.1 (f j.1 j.2)) ↔ p.test (fun j => C j.1 (g j.1 j.2)))

theorem uniform.sub {p : Probe A r} {C : Lists r n X} (h : p.uniform C)
    {f : Fin r → Fin m → Fin n} (hf : ∀ i, StrictMono (f i)) : p.uniform (takeLists C f) :=
  fun g e hg he => h (fun i => f i ∘ g i) (fun i => f i ∘ e i)
    (fun i => (hf i).comp (hg i)) (fun i => (hf i).comp (he i))

theorem thin (p : Probe A r) (n : ℕ) :
    ∃ m, ∀ C : Lists r m X, ∃ f : Fin r → Fin n → Fin m,
      (∀ i, StrictMono (f i)) ∧ p.uniform (takeLists C f) := by
  classical
  obtain ⟨sizes, h⟩ := finiteProductRamsey_increasing (C := Bool) r p.k (fun _ => n)
  let m := Finset.univ.sup sizes
  let e (i) : Fin (sizes i) ↪o Fin m :=
    ProjectionLimits.finInitialEmbedding (Finset.le_sup (Finset.mem_univ i))
  refine ⟨m, fun C => ?_⟩
  obtain ⟨g, b, hg, hb⟩ := h (fun f => decide (p.test (fun j => C j.1 (e j.1 (f j.1 j.2)))))
  refine ⟨fun i => e i ∘ g i, fun i => (e i).strictMono.comp (hg i), fun a a' ha ha' => ?_⟩
  have he := (hb a ha).trans (hb a' ha').symm
  simpa [takeLists] using (iff_of_eq (congrArg (· = true) he))

theorem thinMany {P : ∀ n, Lists r n X → Prop} (hp : Hereditary P) (h : ∀ n, ∃ C, P n C)
    (s : Finset (Probe A r)) (n : ℕ) :
    ∃ C : Lists r n X, P n C ∧ ∀ p ∈ s, p.uniform C := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    obtain ⟨C, hC⟩ := h n
    exact ⟨C, hC, by simp⟩
  | @insert p s _ ih =>
    obtain ⟨m, hm⟩ := p.thin n
    obtain ⟨C, hC, hs⟩ := ih m
    obtain ⟨f, hf, hu⟩ := hm C
    refine ⟨_, hp hC hf, fun q hq => ?_⟩
    rcases Finset.mem_insert.mp hq with rfl|e
    · exact hu
    · exact (hs _ e).sub hf

end Probe

end ThinTests

/-! ## Extracting countable mutually indiscernible arrays -/

section Extract
open Function Set
universe u
variable {X : Type u} [Graph X] [Nonempty X] [Saturated X] {A : Base X}
  {r n : ℕ} {P : ∀ n, Lists r n X → Prop}

def Probe.holds (P : ∀ n, Lists r n X → Prop) (j : Probe A r) (C : Fin r → ℚ → X) :=
  P j.m (takeLists C j.tbl) ∧
    (j.test (samples C j.k j.left) ↔ j.test (samples C j.k j.right))

omit [Nonempty X] [Saturated X] in
theorem Probe.closed (hd : ∀ n, TD A (P n)) (j : Probe A r) : TD A (j.holds P) := by
  have h (f : ∀ i, Fin (j.k i) → ℚ) : D A (fun C => j.test (samples C j.k f)) :=
    j.over.comp (Sub.family fun t => (Sub.atIdx A t.1).idx (f t.1 t.2))
  exact ((hd _).comp (Sub.family fun i => Sub.family fun k =>
    (Sub.atIdx A i).idx (j.tbl i k))).and ((h j.left).iff (h j.right)).td

def Probe.points (p : Probe A r) : Finset ℚ :=
  Finset.univ.image (fun i : Slots p.k => p.left i.1 i.2) ∪
  Finset.univ.image (fun i : Slots p.k => p.right i.1 i.2) ∪
  Finset.univ.image (fun i : Fin r × Fin p.m => p.tbl i.1 i.2)

omit [Saturated X] in
theorem Probe.consistent (hp : Hereditary P) (h : ∀ n, ∃ C, P n C) :
    FIP (fun j : Probe A r => j.holds P) := by
  classical
  intro s
  let T := s.biUnion Probe.points
  let e := (T.orderIsoOfFin rfl).symm
  obtain ⟨C, hC, hu⟩ := Probe.thinMany hp h s T.card
  let z (i : Fin r) (q : ℚ) := if hq : q ∈ T then C i (e ⟨q, hq⟩) else Classical.arbitrary X
  have lift {k : Fin r → ℕ} (g : ∀ i, Fin (k i) → ℚ)
      (hg : ∀ i, StrictMono (g i)) (ht : ∀ i j, g i j ∈ T) :
      ∃ f : ∀ i, Fin (k i) → Fin T.card, (∀ i, StrictMono (f i)) ∧
        ∀ i j, z i (g i j) = C i (f i j) :=
    ⟨fun i j => e ⟨g i j, ht i j⟩, fun i _ _ h' => e.strictMono (hg i h'),
      fun i j => dite_eq_left (ht i j)⟩
  refine ⟨z, fun p hps => ?_⟩
  have hsub : p.points ⊆ T := Finset.subset_biUnion_of_mem Probe.points hps
  obtain ⟨f, hf, he⟩ := lift (k := fun _ => p.m) p.tbl p.increasing
    (fun i j => hsub (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)))
  obtain ⟨l, hl, he₁⟩ := lift p.left p.inc (fun i j => hsub (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨i, j⟩, Finset.mem_univ _, rfl⟩))))
  obtain ⟨u, hu', he₂⟩ := lift p.right p.inc' (fun i j => hsub (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨i, j⟩, Finset.mem_univ _, rfl⟩))))
  constructor
  · rw [show takeLists z p.tbl = takeLists C f from funext fun i => funext (he i)]
    exact hp hC hf
  · rw [show samples z p.k p.left = (fun j => C j.1 (l j.1 j.2)) from
          funext fun j => he₁ j.1 j.2,
        show samples z p.k p.right = (fun j => C j.1 (u j.1 j.2)) from
          funext fun j => he₂ j.1 j.2]
    exact hu p hps l u hl hu'

theorem extract (hd : ∀ n, TD A (P n)) (hp : Hereditary P) (h : ∀ n, ∃ C, P n C) :
    ∃ C, Mutual A univ C ∧ ∀ n (f : Fin r → Fin n → ℚ), (∀ i, StrictMono (f i)) →
      P n (takeLists C f) := by
  obtain ⟨C, hC⟩ := TD.realize (Probe.closed hd) (Probe.consistent hp h)
  have h₀ : ∀ i : Fin r, StrictMono (fun j : Fin 0 => j.elim0 (α := ℚ)) := by
    intro i j; exact j.elim0
  refine ⟨C, mutual_of_finite ?_, fun n f hf => ?_⟩
  · intro k f g hf hg p hp'
    exact (hC ⟨k, p, hp', f, g, hf, hg, 0, fun _ j => j.elim0, h₀⟩).2
  · exact (hC ⟨fun _ => 0, fun _ => True, D.truth _, fun _ j => j.elim0, fun _ j => j.elim0,
      h₀, h₀, n, f, hf⟩).1

end Extract

/-! ## Ordered streams of columns in an indiscernible table -/

section Streams
open Function Set Filter
universe u
variable {X Y : Type u} [Graph X] [Block X Y] {A B : Base X} {r n : ℕ}
  {U : Set ℚ}

noncomputable def Stream (z : ℕ → Y) := Ultrafilter.map z (hyperfilter ℕ)

theorem stream_event {z : ℕ → Y} {p : Y → Prop} :
    (∀ᶠ y in (Stream z).toFilter, p y) ↔ ∀ᶠ j in (hyperfilter ℕ).toFilter, p (z j) :=
  Iff.rfl

theorem Follows.td {F : Ultrafilter Y} {y : Y} (h : Follows F A y) {p : Y → Prop}
    (hp : TD A p) (he : ∀ᶠ x in F.toFilter, p x) : p y :=
  hp y fun q hq h' => (h q hq).mpr (he.mono (fun x => h' x))

theorem Follows.typeDef (A : Base X) (F : Ultrafilter Y) : TD A (Follows F A) := by
  intro y h p hp
  exact h _ (hp.iff (D.const _ _)) fun _ e => e p hp

structure OrderedStreams (τ : ℕ → ℕ → ℚ) : Prop where
  grows : ∀ j, StrictMono (τ j)
  before : ∀ ⦃i j⦄, i < j → Earlier (τ i) (τ j)

theorem ordered_streams {l u : ℚ} (h : l < u) :
    ∃ τ, OrderedStreams τ ∧ ∀ j, Inside (Ioo l u) (τ j) := by
  obtain ⟨g, hg, he⟩ := growing h
  choose τ hτ h' using fun j => growing (hg (Nat.lt_succ_self j))
  exact ⟨τ, ⟨hτ, fun i j h a b =>
    lt_of_lt_of_le ((h' i a).2) ((hg.monotone h).trans (h' j b).1.le)⟩,
    fun j t => ⟨(he j).1.trans (h' j t).1, (h' j t).2.trans (he _).2⟩⟩

variable {I H : Type} {R : X → X → Prop} {S : Sys I X} {a : Fin r → I}
  {f : H → I} {b : H → Bool} {z : H → X} {C : Fin r → ℚ → X} {τ : ℕ → ℕ → ℚ}

def AllTables (S : Sys I X) (R : X → X → Prop) (a : Fin r → I) (f : H → I)
    (b : H → Bool) (z : H → X) (C : Fin r → ℚ → X) :=
  ∀ n (e : Fin r → Fin n → ℚ), (∀ i, StrictMono (e i)) → Table S R a f b z (takeLists C e)

omit [Graph X] in
theorem AllTables.col (h : AllTables S R a f b z C) (i : Fin r) (u : ℚ) :
    S.col (a i) (C i u) :=
  (h 1 (fun _ _ => u) (fun _ _ _ h' => by omega)).2.1 i 0

theorem FreeSigns.extract_tables [Finite I] [Finite H] [Nonempty X] [Saturated X]
    {s : Stage I R} {d : ℕ} {a : Fin (d + 1) → I}
    (ht : Threshold R d) (hf : Injective f) (h : FreeSigns s a f b) :
    ∃ z C, Mutual (s.base.add z) univ C ∧ AllTables s.sys R a f b z C := by
  let P (n : ℕ) (z : H → X) := ∃ C : Lists (d + 1) n X, Table s.sys R a f b z C
  have td (n) : TD s.base (P n) := TD.ex (F := fun z (C : Lists (d + 1) n X) =>
    Table s.sys R a f b z C) (Table.td s.reg s.test a f b n)
  have hm : ∀ ⦃n m⦄, n ≤ m → ∀ z, P m z → P n z := by
    rintro n m e z ⟨C, hC⟩
    exact ⟨_, hC.sub (fun _ => Fin.strictMono_castLE e)⟩
  obtain ⟨z, hz⟩ := TD.of_decreasing td hm (h.table ht hf)
  obtain ⟨C, hC, hC'⟩ := extract (P := fun n (C : Lists (d + 1) n X) =>
    Table s.sys R a f b z C) (fun n => TD.atLeft (p := fun z C => Table s.sys R a f b z C)
      (Table.td s.reg s.test a f b n) z) (fun ht _ he => ht.sub he) hz
  exact ⟨z, C, hC, hC'⟩

end Streams

/-! ## A common diagonal for all columns in each of finitely many intervals -/

section Bands
open Function
universe u
variable {X : Type u} {I H : Type} {R : X → X → Prop} {S : Sys I X}
  {r n m : ℕ} {a : Fin r → I} {f : H → I} {b : H → Bool} {z : H → X}
  {C : Fin r → ℚ → X} {τ : ℕ → ℕ → ℚ} {p : Fin r → Fin m → Fin n}

def band (C : Fin r → ℚ → X) (τ : ℕ → ℕ → ℚ) (n k : ℕ) : Lists r n X :=
  fun i j => C i (τ j.val k)

theorem AllTables.finite_bands (h : AllTables S R a f b z C) (ht : OrderedStreams τ)
    (η : Bool) (hp : ∀ i, StrictMono (p i)) (N : ℕ) :
    ∃ (w : I → Bool) (t : Fin r → Bool) (g : Sys.Grid I X m),
      (S.rows (Pins R z b η)).Pattern R w g ∧ ∀ k ≤ N, Reads R g.1 (band C τ n k) p t := by
  let T := Finset.univ.image (fun j : Fin n × Fin (N + 1) => τ j.1.val j.2.val)
  let e := T.orderIsoOfFin rfl
  let u (j : Fin n) (k : Fin (N + 1)) : ↥T :=
    ⟨τ j.val k.val, Finset.mem_image.mpr ⟨(j, k), Finset.mem_univ _, rfl⟩⟩
  let v (j k) := e.symm (u j k)
  have hv {j j' : Fin n} (hj : j < j') (k k') : v j k < v j' k' :=
    e.symm.strictMono (ht.before hj _ _)
  have he (j k) : (e (v j k)).val = τ j.val k.val := by simp [v, u]
  obtain ⟨w, t, g, hg, h₁, h₂⟩ := (h _ (fun _ i => (e i).val)
    (fun _ _ _ h => e.strictMono h)).2.2 m η (fun i j => v (p i j) 0)
    (fun i _ _ h' => hv (hp i h') _ _)
  refine ⟨w, t, g, hg, fun k hk => ?_⟩
  let l : Fin (N + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  constructor
  · intro i j y hy
    simpa only [band, takeLists, comp_apply, he, l] using h₁ i j _ (hv hy 0 l)
  · intro i j y hy
    simpa only [band, takeLists, comp_apply, he, l] using h₂ i j _ (hv hy l 0)

variable [Graph X] [Nonempty X] [Saturated X] [Finite I] [Finite H] {A : Base X}

omit [Nonempty X] in
theorem AllTables.bands (h : AllTables S R a f b z C) (ht : OrderedStreams τ)
    (hs : S.Regular A) (hr : D₂ A R) (η : Bool) (hp : ∀ i, StrictMono (p i)) :
    ∃ (w : I → Bool) (t : Fin r → Bool) (g : Sys.Grid I X m),
      (S.rows (Pins R z b η)).Pattern R w g ∧ ∀ k, Reads R g.1 (band C τ n k) p t := by
  let B := A.add (z, C)
  have hB : A ≤ B := A.le_add _
  have hm : B.Contains (z, C) := A.contains_add _
  simp only [Base.contains_pair, Base.contains_array] at hm
  let P (N) (s : (I → Bool) × (Fin r → Bool)) (g : Sys.Grid I X m) :=
    (S.rows (Pins R z b η)).Pattern R s.1 g ∧ ∀ k ≤ N, Reads R g.1 (band C τ n k) p s.2
  have hle {k l : ℕ} (e : k ≤ l) (s g) (hg : P l s g) : P k s g :=
    ⟨hg.1, fun j hj => hg.2 j (hj.trans e)⟩
  have ht' (N) : ∃ s g, P N s g := by
    obtain ⟨w, t, g, hg⟩ := h.finite_bands ht η hp N
    exact ⟨(w, t), g, hg⟩
  obtain ⟨s, he⟩ := constant_of_directed (p := fun N s => ∃ g, P N s g)
    (fun i j => ⟨max i j, fun t ⟨g, hg⟩ =>
      ⟨⟨g, hle (le_max_left ..) _ _ hg⟩, ⟨g, hle (le_max_right ..) _ _ hg⟩⟩⟩) ht'
  have hpins : TD B (Pins R z b η) :=
    TD.all fun i => (((hr.mono hB).comp ((Sub.refl B).pair
      (Sub.const (hm.1 i)))).iff (D.const _ _)).td
  have tr (i : Fin r) (j : Fin m) (u : Fin n) (k : ℕ) :
      D B (fun g : Sys.Grid I X m => R (g.1 j) (band C τ n k i u)) :=
    (hr.mono hB).comp (((Sub.fst _).idx j).pair (Sub.const (hm.2 i _)))
  have hd (N) : TD B (P N s) := by
    refine (((hs.mono hB).rows hpins).pattern (hr.mono hB) s.1 m).and ?_
    exact TD.all fun k => TD.guard
      ((TD.all fun i => TD.all fun j => TD.all fun u =>
        ((tr i j u k).iff (D.const _ _)).td.guard _).and
       (TD.all fun i => TD.all fun j => TD.all fun u =>
        ((tr i j u k).iff (D.const _ _)).td.guard _)) _
  obtain ⟨g, hg⟩ := TD.of_decreasing hd (fun _ _ e => hle e s) he
  exact ⟨s.1, s.2, g, (hg 0).1, fun k => (hg k).2 k le_rfl⟩

end Bands

/-! ## Replacing columns independently by realizations of their limit types -/

section Replace
open Function Filter
universe u
variable {X : Type u} [Graph X] [Nonempty X] [Saturated X] {I H : Type}
  [Finite I] [Finite H] {R : X → X → Prop} {S : Sys I X}
  {r n m : ℕ} {a : Fin r → I} {f : H → I} {b : H → Bool} {z : H → X}
  {C : Fin r → ℚ → X} {τ : ℕ → ℕ → ℚ} {p : Fin r → Fin m → Fin n}
  {A B : Base X}

def FollowsLists (C : Fin r → ℚ → X) (τ : ℕ → ℕ → ℚ) (B : Base X) (D : Lists r n X) :=
  ∀ i j, Follows (Stream (C i ∘ τ j.val)) B (D i j)

omit [Nonempty X] [Saturated X] in
theorem FollowsLists.mono {D : Lists r n X} (hd : FollowsLists C τ B D)
    (hab : A ≤ B) : FollowsLists C τ A D :=
  fun i j => (hd i j).mono hab

omit [Nonempty X] in
theorem AllTables.replace_one (h : AllTables S R a f b z C) (ht : OrderedStreams τ)
    (hs : S.Regular A) (hr : D₂ A R) (η : Bool) (hp : ∀ i, StrictMono (p i)) :
    ∃ B : Base X, ∀ D : Lists r n X, FollowsLists C τ B D → Diagonal S R z b D η p := by
  obtain ⟨w, t, g, hg, he⟩ := h.bands ht hs hr η hp
  let B := A.add g.1
  have hm (j) : B.Contains (g.1 j) := (Base.contains_array _ _).mp (A.contains_add g.1) j
  have hd (j) (e : Bool) : D B (fun u => R (g.1 j) u ↔ e = true) :=
    ((hr.mono (A.le_add _)).comp ((Sub.const (hm j)).pair (Sub.refl _))).iff (D.const _ _)
  refine ⟨B, fun D hD => ⟨w, t, g, hg, ?_, ?_⟩⟩
  · intro i j u hju
    exact (hD i u _ (hd j (t i))).mpr (stream_event.mpr
      (.of_forall fun k => (he k).1 i j u hju))
  · intro i j u huj
    have hd' := ((hr.mono (A.le_add g.1)).comp ((Sub.const (hm j)).pair
      (Sub.refl _))).iff (NIPOrders.Cuts.D.const _ (t i = false))
    exact (hD i u _ hd').mpr (stream_event.mpr
      (.of_forall fun k => (he k).2 i j u huj))

omit [Nonempty X] in
theorem AllTables.replace (h : AllTables S R a f b z C) (ht : OrderedStreams τ)
    (hs : S.Regular A) (hr : D₂ A R) :
    ∃ B : Base X, A ≤ B ∧ ∀ n (D : Lists r n X), FollowsLists C τ B D → Table S R a f b z D := by
  let J := Σ n m : ℕ, Bool × {p : Fin r → Fin m → Fin n // ∀ i, StrictMono (p i)}
  choose E hE using fun j : J => h.replace_one ht hs hr j.2.2.1 j.2.2.2.property
  let B := A ⊔ Base.join E
  have hab : A ≤ B := le_sup_left
  have hpin := (h 1 (fun _ _ => 0) (fun _ _ _ h' => by omega)).1
  refine ⟨B, hab, fun n D hd => ⟨hpin, ?_, ?_⟩⟩
  · exact fun i j => (hd i j).td ((hs.col (a i)).mono hab) (stream_event.mpr
      (.of_forall fun k => h.col _ _))
  · intro m η p hp
    let j : J := ⟨n, m, η, p, hp⟩
    exact hE j D (hd.mono ((Base.le_join E j).trans le_sup_right))

end Replace

/-! ## Two indiscernible lists with independent reindexing -/

section Joint
open Function Set
universe u
variable {X Y Z : Type u} [Graph X] [Block X Y] [Block X Z]
  {A B : Base X} {I J K : Type} {r : ℕ} {U V : Set ℚ}
  {P : ℚ → Y} {Q : ℚ → Z} {C : Fin (r + 1) → ℚ → X}

def Joint (A : Base X) (U : Set ℚ) (P : ℚ → Y) (Q : ℚ → Z) :=
  ∀ {I J : Type} [Countable I] [Countable J] {a b : I → ℚ} {c d : J → ℚ},
    Inside U a → Inside U b → Inside U c → Inside U d →
    MatchIdx a b → MatchIdx c d → Same A (P ∘ a, Q ∘ c) (P ∘ b, Q ∘ d)

def front (C : Fin (r + 1) → ℚ → X) (x : ℚ) (i : Fin r) := C i.castSucc x
def finalCol (C : Fin (r + 1) → ℚ → X) := C (Fin.last r)

theorem MatchIdx.pad {a b : I → ℚ} (h : MatchIdx a b) (ha : Inside U a) (hb : Inside U b)
    (hu : U.Nonempty) {e : I → K} (he : Injective e) :
    ∃ a' b' : K → ℚ, Inside U a' ∧ Inside U b' ∧ MatchIdx a' b' ∧ a' ∘ e = a ∧ b' ∘ e = b := by
  classical
  cases isEmpty_or_nonempty I with
  | inl hi =>
    obtain ⟨t, ht⟩ := hu
    exact ⟨fun _ => t, fun _ => t, fun _ => ht, fun _ => ht, .refl _,
      funext fun i => isEmptyElim i, funext fun i => isEmptyElim i⟩
  | inr hi =>
    let f := invFun e
    have hf : LeftInverse f e := leftInverse_invFun he
    exact ⟨_, _, ha.comp f, hb.comp f, h.comp f,
      funext fun i => congrArg a (hf i), funext fun i => congrArg b (hf i)⟩

theorem Mutual.joint (h : Mutual A U C) (hu : U.Nonempty) : Joint A U (front C) (finalCol C) := by
  intro I J _ _ a b c d ha hb hc hd hab hcd
  obtain ⟨a', b', ha', hb', hab', ea, eb⟩ := hab.pad ha hb hu (e := Sum.inl (β := J)) Sum.inl_injective
  obtain ⟨c', d', hc', hd', hcd', ec, ed⟩ := hcd.pad hc hd hu (e := Sum.inr (α := I)) Sum.inr_injective
  let f : Fin (r + 1) → I ⊕ J → ℚ := Fin.lastCases c' (fun _ => a')
  let g : Fin (r + 1) → I ⊕ J → ℚ := Fin.lastCases d' (fun _ => b')
  have hf (i) : Inside U (f i) := by
    cases i using Fin.lastCases <;> simp [f, ha', hc']
  have hg (i) : Inside U (g i) := by
    cases i using Fin.lastCases <;> simp [g, hb', hd']
  have he (i) : MatchIdx (f i) (g i) := by
    cases i using Fin.lastCases <;> simp [f, g, hab', hcd']
  let read (z : Fin (r + 1) → I ⊕ J → X) :=
    (fun i (k : Fin r) => z k.castSucc (.inl i), fun j => z (Fin.last r) (.inr j))
  have hread : Sub A read :=
    Sub.pair (Sub.family fun (i : I) => Sub.family fun (k : Fin r) =>
        (Sub.atIdx A k.castSucc).idx (Sum.inl (β := J) i))
      (Sub.family fun (j : J) => (Sub.atIdx A (Fin.last r)).idx (Sum.inr (α := I) j))
  have ep (i) : a' (.inl i) = a i := congrFun ea i
  have eq (i) : b' (.inl i) = b i := congrFun eb i
  have er (i) : c' (.inr i) = c i := congrFun ec i
  have es (i) : d' (.inr i) = d i := congrFun ed i
  simpa [read, f, g, front, finalCol, Function.comp_def, ep, eq, er, es] using! (h hf hg he).map hread

theorem Joint.left (h : Joint A U P Q) : Indisc A U P := by
  intro I _ f g hf hg he
  exact (h hf hg hf hf he (.refl _)).left

theorem Joint.right (h : Joint A U P Q) : Indisc A U Q := by
  intro I _ f g hf hg he
  exact (h hf hf hf hg (.refl _) he).right

theorem Joint.one {p p' q q' : ℚ} (h : Joint A U P Q)
    (hp : p ∈ U) (hp' : p' ∈ U) (hq : q ∈ U) (hq' : q' ∈ U) :
    Same A (P p, Q q) (P p', Q q') :=
  (h (a := fun _ : Unit => p) (b := fun _ => p') (c := fun _ : Unit => q) (d := fun _ => q')
    (fun _ => hp) (fun _ => hp') (fun _ => hq) (fun _ => hq') (.const _ _) (.const _ _)).map
    (((Sub.fst _).idx ()).pair ((Sub.snd _).idx ()))

end Joint

end NIPOrders.Cuts
