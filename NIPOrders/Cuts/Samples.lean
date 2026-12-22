module

public import NIPOrders.Cuts.Differences
public import NIPOrders.Cuts.Types
public import NIPOrders.Traces
public import Mathlib.Tactic.FinCases

/-!
# Counting local traces on incomparable sets

We compare the two directed differences of row traces after truncating
their sizes. A long strict chain in the resulting definable comparison
would violate `ShortOrders`. The finite counting argument in `Sample.finite`
then gives local bounds for coding traces in `local_codes`.
-/

@[expose] public section
namespace NIPOrders.Cuts

/-! ## Definability of truncated difference comparison -/

section Counting
open Set
universe u v
variable {X Y : Type u} [Graph X] [Block X Y] {A : Base X} {W : Type v}
  {f : X → W} {P Q : Y → X → Prop} {r : X → X → Prop}

omit [Graph X] in
theorem encard_image_iff (f : X → W) (s : Set X) (k : ℕ) :
    (k : ℕ∞) ≤ (f '' s).encard ↔
      ∃ a : Fin k → X, (∀ i, a i ∈ s) ∧ Function.Injective (f ∘ a) := by
  rw [le_encard_iff_exists_fin_injective]
  constructor
  · rintro ⟨b, hb, hi⟩
    choose a ha he using hb
    have : f ∘ a = b := funext he
    exact ⟨a, ha, this.symm ▸ hi⟩
  · rintro ⟨a, ha, hi⟩
    exact ⟨_, fun i => mem_image_of_mem f (ha i), hi⟩

theorem truncated_le (a b : ℕ∞) (k : ℕ) :
    min a k ≤ min b k ↔ ∀ i : Fin (k + 1), (i.val : ℕ∞) ≤ a → (i.val : ℕ∞) ≤ b := by
  constructor
  · intro h i hi
    have ht : (i.val : ℕ∞) ≤ k := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    exact (le_min hi ht).trans (h.trans (min_le_left _ _))
  · intro h
    obtain ⟨i, hi, hle⟩ := ENat.le_natCast_iff.mp (min_le_right a (↑k : ℕ∞))
    apply le_min _ (min_le_right ..)
    rw [hi]
    exact h ⟨i, Nat.lt_succ_of_le hle⟩ (by simpa only [← hi] using min_le_left a (↑k : ℕ∞))

variable [Nonempty X]

theorem D₂.count_image (hf : D₂ A (fun a b => f a = f b)) (hp : D₂ A P) (k : ℕ) :
    D A (fun y => (k : ℕ∞) ≤ (f '' {x | P y x}).encard) := by
  have ht : Sub A (fun t : Y × (Fin k → X) => t) := Sub.refl _
  have he (i j : Fin k) := hf.comp ((ht.second.idx i).pair (ht.second.idx j))
  have hk : D A (fun t : Y × (Fin k → X) => Function.Injective (f ∘ t.2)) :=
    (D.all (F := fun (i : Fin k) (t : Y × (Fin k → X)) => ∀ j, f (t.2 i) = f (t.2 j) → i = j)
      fun i => D.all fun j => (he i j).imp (D.const _ _)).of_iff fun _ =>
        ⟨fun h i j => h i j, fun h _ _ e => h e⟩
  exact (D.ex (F := fun y (a : Fin k → X) => (∀ i, P y (a i)) ∧ Function.Injective (f ∘ a))
    ((D.all fun i => hp.comp (ht.first.pair (ht.second.idx i))).and hk)).of_iff
      fun _ => (encard_image_iff _ _ _).symm

theorem D₂.diff_image (hf : D₂ A (fun a b => f a = f b))
    (hp : D₂ A P) (hq : D₂ A Q) (k : ℕ) :
    D A (fun y => (k : ℕ∞) ≤ ((f '' {x | P y x}) \ (f '' {x | Q y x})).encard) := by
  have ht : Sub A (fun t : (Y × X) × X => t) := Sub.refl _
  have hd := D.ex (F := fun (t : Y × X) z => Q t.1 z ∧ f z = f t.2)
    ((hq.comp (ht.first.first.pair ht.second)).and
      (hf.comp (ht.second.pair ht.first.second)))
  refine (D₂.count_image (P := fun y x => P y x ∧ ¬ ∃ z, Q y z ∧ f z = f x)
    hf (hp.and hd.not) k).of_iff ?_
  intro y
  have he : f '' {x | P y x ∧ ¬ ∃ z, Q y z ∧ f z = f x} =
      (f '' {x | P y x}) \ (f '' {x | Q y x}) := by
    ext w
    constructor
    · rintro ⟨x, ⟨hx, hn⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, hn⟩
    · rintro ⟨⟨x, hx, rfl⟩, hn⟩
      exact ⟨x, ⟨hx, hn⟩, rfl⟩
  rw [he]

theorem D₂.compare (hf : D₂ A (fun a b => f a = f b)) (hp : D₂ A P) (hq : D₂ A Q)
    (k : ℕ) (hb : ∀ y, ((f '' {x | P y x}) \ (f '' {x | Q y x})).encard ≤ k ∨
      ((f '' {x | Q y x}) \ (f '' {x | P y x})).encard ≤ k) :
    D A (fun y => CompareDifferences (f '' {x | P y x}) (f '' {x | Q y x})) :=
  (D.all (fun i : Fin ((k + 1) + 1) => (D₂.diff_image hf hp hq i.val).imp
    (D₂.diff_image hf hq hp i.val))).of_iff fun y =>
      ((compareDifferences_iff_truncated _ _ k (hb y)).trans (truncated_le _ _ _)).symm

omit [Nonempty X] in
theorem D₂.strict (h : D₂ A r) : D₂ A (StrictPart r) := h.and (D₂.swap h).not
omit [Nonempty X] in
theorem D₂.inc (h : D₂ A r) : D₂ A (Inc r) := h.not.and (D₂.swap h).not

theorem ShortOrders.uniform [Saturated X] [ShortOrders X] {r : Y → X → X → Prop}
    (hd : D₂ A (fun y (p : X × X) => r y p.1 p.2))
    (hr : ∀ y, LinearQuasiOrderOn univ (r y)) :
    ¬ ∀ n, ∃ y, ∃ a : Fin n → X, ∀ i j, i < j → StrictPart (r y) (a i) (a j) := by
  intro h
  let p (n : ℕ) (y : Y) := ∃ a : Fin n → X, ∀ i j, i < j → StrictPart (r y) (a i) (a j)
  have hp (n : ℕ) : TD A (p n) := by
    have t : Sub A (fun t : Y × (Fin n → X) => t) := Sub.refl _
    have h' (i j : Fin n) := hd.comp (t.first.pair ((t.second.idx i).pair (t.second.idx j)))
    apply D.td
    exact D.ex (F := fun y (a : Fin n → X) => ∀ i j, i < j → StrictPart (r y) (a i) (a j))
      (D.all fun i => D.all fun j => ((h' i j).and (h' j i).not).guard _)
  obtain ⟨y, hy⟩ := TD.of_decreasing hp (by
    rintro n m hle y ⟨a, ha⟩
    exact ⟨a ∘ Fin.castLE hle, fun _ _ h => ha _ _ h⟩) h
  have hd' : D₂ (A.add y) (r y) := D.atLeft (p := fun y (p : X × X) => r y p.1 p.2) hd y
  refine ShortOrders.bounded (r := r y) (D.truth _) hd' (hr y) fun n => ?_
  obtain ⟨a, ha⟩ := hy n
  exact ⟨a, fun _ => trivial, ha⟩

end Counting

/-! ## Images of intervals in a strict partial order (Lemma 2.1) -/

section Intervals
open Set
universe u v
variable {X : Type u} [Graph X] {A : Base X} {W : Type v}
  {f : X → W} {U : X → Prop} {r : X → X → Prop} {k : ℕ}

structure Sample (A : Base X) (U : X → Prop) (r : X → X → Prop) (f : X → W) (k : ℕ) :
    Prop where
  dom : D A U
  rel : D₂ A r
  codes : D₂ A (fun a b => f a = f b)
  order : IsStrictOrder X r
  bound : ∀ t, U t → (f '' {x | U x ∧ Inc r x t}).encard ≤ k

def interval (U : X → Prop) (r : X → X → Prop) (f : X → W) (a b : X) :=
  f '' {x | U x ∧ r a x ∧ r x b}

namespace Sample
theorem dual (h : Sample A U r f k) : Sample A U (fun x y => r y x) f k :=
  ⟨h.dom, D₂.swap h.rel, h.codes,
    { irrefl := fun a => h.order.irrefl a
      trans := fun _ _ _ h₁ h₂ => h.order.trans _ _ _ h₂ h₁ },
    fun t ht => by simpa only [Inc, and_comm] using h.bound t ht⟩

theorem trans (h : Sample A U r f k) {x y z} (hx : r x y) (hy : r y z) : r x z :=
  h.order.trans _ _ _ hx hy

theorem narrow (h : Sample A U r f k) {a b c : X} (he : r b c) :
    interval U r f a b ⊆ interval U r f a c :=
  image_mono fun _ e => ⟨e.1, e.2.1, h.trans e.2.2 he⟩

theorem difference (h : Sample A U r f k) (a b c : X) :
    (interval U r f a b \ interval U r f a c).encard ≤ k ∨
    (interval U r f a c \ interval U r f a b).encard ≤ k := by
  by_cases e : interval U r f a b ⊆ interval U r f a c
  · left; rw [sdiff_eq_empty.mpr e, encard_empty]; exact zero_le
  obtain ⟨w, ⟨x, ⟨hx, ha, hb⟩, rfl⟩, hw⟩ := not_subset.mp e
  right
  refine (encard_le_encard ?_).trans (h.bound x hx)
  rintro _ ⟨⟨y, ⟨hy, ha', hc⟩, rfl⟩, hw'⟩
  exact ⟨y, ⟨hy, fun he => hw' ⟨y, ⟨hy, ha', h.trans he hb⟩, rfl⟩,
    fun he => hw ⟨x, ⟨hx, ha, h.trans he hc⟩, rfl⟩⟩, rfl⟩

theorem comparison [Nonempty X] (h : Sample A U r f k) :
    D₂ A (fun a (p : X × X) =>
      CompareDifferences (interval U r f a p.1) (interval U r f a p.2)) := by
  have t : Sub A (fun t : (X × X × X) × X => t) := Sub.refl _
  have ht {g : ((X × X × X) × X) → X} (hg : Sub A g) :=
    (h.dom.comp t.second).and ((h.rel.comp (t.first.first.pair t.second)).and
      (h.rel.comp (t.second.pair hg)))
  exact D₂.compare h.codes (P := fun (p : X × X × X) x => U x ∧ r p.1 x ∧ r x p.2.1)
    (Q := fun p x => U x ∧ r p.1 x ∧ r x p.2.2)
    (ht t.first.second.first) (ht t.first.second.second) k (fun _ => h.difference ..)

variable [Nonempty X] [Saturated X] [ShortOrders X]
theorem bounded (h : Sample A U r f k) :
    ¬ ∀ n, ∃ (a : X) (b : Fin n → X),
      ∀ i j, i < j → interval U r f a (b i) ⊂ interval U r f a (b j) := by
  intro he
  apply ShortOrders.uniform
    (r := fun a x y => CompareDifferences (interval U r f a x) (interval U r f a y))
    h.comparison (fun a => linearQuasiOrderOn_compareDifferences (S := interval U r f a)
      k (h.difference a))
  intro n
  obtain ⟨a, b, hb⟩ := he n
  exact ⟨a, b, fun i j e => strictPart_compareDifferences_of_ssubset (hb i j e)⟩

end Sample

end Intervals

/-! ## Thinning chains of distinct codes -/

section Thin
open Set
universe u v

theorem ramsey_two {C : Type*} [Finite C] (p : ℕ → ℕ → C) :
    ∃ (g : ℕ → ℕ) (c : C), StrictMono g ∧ ∀ i j, i < j → p (g i) (g j) = c := by
  obtain ⟨g, c, hg, hc⟩ := infiniteRamsey_increasing 2 (fun a => p (a 0) (a 1))
  exact ⟨g, c, hg, fun i j h => hc ![i, j] (by
    intro a b h'
    fin_cases a <;> fin_cases b <;> first | exact h | exact (by contradiction))⟩

theorem ramsey_three {C : Type*} [Finite C] (p : ℕ → ℕ → ℕ → C) :
    ∃ (g : ℕ → ℕ) (c : C), StrictMono g ∧
      ∀ i j k, i < j → j < k → p (g i) (g j) (g k) = c := by
  obtain ⟨g, c, hg, hc⟩ := infiniteRamsey_increasing 3 (fun a => p (a 0) (a 1) (a 2))
  refine ⟨g, c, hg, fun i j k h₁ h₂ => hc ![i, j, k] ?_⟩
  intro a b h'
  fin_cases a <;> fin_cases b <;> first | exact h₁ | exact h₂ | exact h₁.trans h₂ | contradiction

theorem constant_subseq {C : Type*} [Finite C] (p : ℕ → C) :
    ∃ (g : ℕ → ℕ) (c : C), StrictMono g ∧ ∀ i, p (g i) = c := by
  obtain ⟨g, c, hg, hc⟩ := ramsey_two fun i _ => p i
  exact ⟨g, c, hg, fun i => hc i _ (Nat.lt_succ_self i)⟩

theorem orient_chain {X : Type*} (r : X → X → Prop) (hirr : ∀ x, ¬r x x) (t : ℕ → X) :
    ∃ g : ℕ → ℕ, StrictMono g ∧
      ((∀ i j, i < j → r (t (g i)) (t (g j))) ∨
       (∀ i j, i < j → r (t (g j)) (t (g i))) ∨
       (∀ i j, Inc r (t (g i)) (t (g j)))) := by
  classical
  obtain ⟨g, ⟨u, v⟩, hg, hc⟩ := ramsey_two fun i j =>
    (decide (r (t i) (t j)), decide (r (t j) (t i)))
  refine ⟨g, hg, ?_⟩
  by_cases hu : u = true
  · left; intro i j h; exact of_decide_eq_true ((congrArg Prod.fst (hc i j h)).trans hu)
  right
  by_cases hv : v = true
  · left; intro i j h; exact of_decide_eq_true ((congrArg Prod.snd (hc i j h)).trans hv)
  have he (i j) (h : i < j) : Inc r (t (g i)) (t (g j)) :=
    ⟨fun ht => hu ((congrArg Prod.fst (hc i j h)).symm.trans (decide_eq_true ht)),
      fun ht => hv ((congrArg Prod.snd (hc i j h)).symm.trans (decide_eq_true ht))⟩
  by_cases hx : ∀ i, ¬ r (t (g i)) (t (g i))
  · right
    intro i j
    rcases lt_trichotomy i j with h|rfl|h
    · exact he i j h
    · exact ⟨hx _, hx _⟩
    · exact ⟨(he _ _ h).2, (he _ _ h).1⟩
  · exact (hx (fun i => hirr _)).elim

variable {X : Type u} [Graph X] {A : Base X} {W : Type v}
  {f : X → W} {U : X → Prop} {r : X → X → Prop} {k : ℕ}
  [Nonempty X] [Saturated X] [ShortOrders X]

namespace Sample

theorem equal_intervals (h : Sample A U r f k) (a : ℕ → X)
    (ha : ∀ i j, i < j → r (a i) (a j)) :
    ∃ (g : ℕ → ℕ) (L : Set W), StrictMono g ∧
      ∀ i j, i < j → interval U r f (a (g i)) (a (g j)) = L := by
  classical
  let T (i j : ℕ) := interval U r f (a i) (a j)
  obtain ⟨g, ⟨u, v⟩, hg, hc⟩ := ramsey_three fun i j l =>
    (decide (T i j = T i l), decide (T i l = T j l))
  have hu : u = true := by
    by_contra hn
    apply h.bounded
    intro n
    refine ⟨a (g 0), fun i => a (g (i.val + 1)), fun i j hij => ?_⟩
    have e := Nat.add_lt_add_right hij 1
    refine ssubset_of_subset_of_ne (h.narrow (ha _ _ (hg e))) ?_
    exact fun ht => hn ((congrArg Prod.fst (hc 0 _ _ (Nat.zero_lt_succ _) e)).symm.trans
      (decide_eq_true ht))
  have hrev (i j) : interval U (fun x y => r y x) f (a j) (a i) = T i j := by
    unfold T interval
    congr 1
    ext x; exact and_congr_right fun _ => and_comm
  have hv : v = true := by
    by_contra hn
    apply h.dual.bounded
    intro n
    refine ⟨a (g n), fun i => a (g i.rev.val), fun i j hij => ?_⟩
    have e := Fin.rev_lt_rev.mpr hij
    refine ssubset_of_subset_of_ne (h.dual.narrow (ha _ _ (hg e))) ?_
    rw [hrev, hrev]
    intro ht
    exact hn ((congrArg Prod.snd (hc _ _ n e i.rev.isLt)).symm.trans (decide_eq_true ht.symm))
  have first (i j l) (hij : i < j) (hjl : j < l) : T (g i) (g j) = T (g i) (g l) :=
    of_decide_eq_true ((congrArg Prod.fst (hc i j l hij hjl)).trans hu)
  have second (i j l) (hij : i < j) (hjl : j < l) : T (g i) (g l) = T (g j) (g l) :=
    of_decide_eq_true ((congrArg Prod.snd (hc i j l hij hjl)).trans hv)
  refine ⟨g, T (g 0) (g 1), hg, fun i j hij => ?_⟩
  change T (g i) (g j) = _
  have he : T (g 0) (g j) = T (g 0) (g 1) := by
    by_cases hj : j = 1
    · rw [hj]
    exact (first 0 1 j (by decide) (by omega)).symm
  by_cases hi : i = 0
  · subst i; exact he
  exact (second 0 i j (by omega) hij).symm.trans he

end Sample

end Thin

/-! ## Finite image from bounded samples on incomparable sets -/

section Samples
open Set
universe u v
variable {X : Type u} [Graph X] {A : Base X} {W : Type v}
  {f : X → W} {U P Q : X → Prop} {r : X → X → Prop} {k : ℕ}
  [Nonempty X] [Saturated X] [ShortOrders X]

omit [Saturated X] in
/-- Two definable sets with comparable cross pairs cannot interleave
arbitrarily often on a chain. -/
theorem no_interleave [IsStrictOrder X r]
    (hr : D₂ A r) (hp : D A P) (hq : D A Q)
    (h : ∀ x, P x → ∀ y, Q y → r x y ∨ r y x)
    (a : ℕ → X) (ha : ∀ i, Q (a i)) (ht : ∀ i j, i < j → r (a i) (a j))
    (he : ∀ i j, i < j → ∃ x, P x ∧ r (a i) x ∧ r x (a j)) : False := by
  let L (t : X) := {x | P x ∧ r x t}
  let R (x y : X) := L x ⊆ L y
  have ht' : Sub A (fun p : (X × X) × X => p) := Sub.refl _
  have hd : D₂ A R := by
    have h₁ := (hp.comp ht'.second).and (hr.comp (ht'.second.pair ht'.first.first))
    have h₂ := (hp.comp ht'.second).and (hr.comp (ht'.second.pair ht'.first.second))
    exact (D.allBlock (F := fun (p : X × X) x =>
      (P x ∧ r x p.1) → P x ∧ r x p.2) (h₁.imp h₂)).of_iff fun _ =>
        ⟨fun k _ => k _, fun k _ h => k h⟩
  have ho : LinearQuasiOrderOn {x | Q x} R :=
    ⟨fun _ _ => Set.Subset.rfl, fun _ _ _ _ _ _ h₁ h₂ => Set.Subset.trans h₁ h₂,
      fun _ _ hy hz => lowerTraces_nested_of_crossComparable
        (A := {x | P x}) (B := {x | Q x}) (r := r) h _ hy _ hz⟩
  apply ShortOrders.bounded (r := R) hq hd ho
  intro n
  refine ⟨fun i => a i, fun i => ha _, fun i j hij => ?_⟩
  obtain ⟨x, hx, hi, hj⟩ := he i j hij
  refine ⟨fun _ h => ⟨h.1, _root_.trans h.2 (ht i j hij)⟩, fun h => ?_⟩
  exact irrefl x (_root_.trans (h (show x ∈ L (a j) from ⟨hx, hj⟩)).2 hi)

namespace Sample

theorem no_chain (h : Sample A U r f k) (a : ℕ → X) (ha : ∀ i, U (a i))
    (hi : Function.Injective (f ∘ a)) (ht : ∀ i j, i < j → r (a i) (a j)) : False := by
  classical
  obtain ⟨g, L, hg, hL⟩ := h.equal_intervals a ht
  let b := a ∘ g
  have hb (i) : U (b i) := ha _
  have hbt (i j) (e : i < j) : r (b i) (b j) := ht _ _ (hg e)
  have mem (j : Fin (k + 1)) : f (b (j.val + 1)) ∈ L := by
    rw [← hL 0 (j.val + 2) (by omega)]
    exact ⟨_, ⟨hb _, hbt _ _ (Nat.zero_lt_succ _), hbt _ _ (Nat.lt_succ_self _)⟩, rfl⟩
  have miss (i : ℕ) : ∃ j : Fin (k + 1),
      f (b (j.val + 1)) ∉ f '' {x | U x ∧ Inc r x (b i)} := by
    by_contra! hn
    have hle := (le_encard_iff_exists_fin_injective _ _).mpr
      ⟨fun j => f (b (j.val + 1)), hn, fun j l e =>
        Fin.ext (Nat.succ.inj (hg.injective (hi e)))⟩
    have hbad := hle.trans (h.bound _ (hb i))
    exact (Nat.not_succ_le_self k) (by exact_mod_cast hbad)
  choose j hj using miss
  obtain ⟨d, m, hd, hm⟩ := constant_subseq j
  let c := b (m.val + 1)
  let P (x : X) := U x ∧ f x = f c
  let Q (t : X) := U t ∧ ¬ ∃ x, P x ∧ Inc r x t
  have hc := A.le_add c
  have hr := h.rel.mono hc
  have hp : D (A.add c) P := (h.dom.mono hc).and
    (D.atRight (p := fun x y => f x = f y) h.codes c)
  have hq : D (A.add c) Q := (h.dom.mono hc).and
    (D.ex (F := fun t x => P x ∧ Inc r x t) ((hp.comp (Sub.snd _)).and
      ((D₂.inc hr).comp ((Sub.snd _).pair (Sub.fst _))))).not
  let := h.order
  apply no_interleave (r := r) hr hp hq _ (b ∘ d) _
    (fun _ _ e => hbt _ _ (hd e)) _
  · intro x hx y hy
    exact or_iff_not_imp_left.mpr fun hn => Classical.byContradiction fun hn' =>
      hy.2 ⟨x, hx, hn, hn'⟩
  · intro i
    refine ⟨hb _, ?_⟩
    rintro ⟨x, hx, he⟩
    have hh := hj (d i)
    rw [hm i] at hh
    exact hh ⟨x, ⟨hx.1, he⟩, hx.2⟩
  · intro i j hij
    have hl := mem m
    rw [← hL _ _ (hd hij)] at hl
    obtain ⟨x, ⟨hx, h₁, h₂⟩, he⟩ := hl
    exact ⟨x, ⟨hx, he⟩, h₁, h₂⟩

theorem finite (h : Sample A U r f k) : (f '' {x | U x}).Finite := by
  by_contra hn
  let g := Set.Infinite.natEmbedding _ hn
  choose t ht he using fun i => (g i).property
  have hi : Function.Injective (f ∘ t) := by
    intro i j e
    exact g.injective (Subtype.ext ((he i).symm.trans (e.trans (he j))))
  obtain ⟨p, hp, hc|hc|hc⟩ := orient_chain r h.order.irrefl t
  · exact h.no_chain (t ∘ p) (fun _ => ht _) (hi.comp hp.injective) hc
  · exact h.dual.no_chain (t ∘ p) (fun _ => ht _) (hi.comp hp.injective) hc
  · have hs : range (f ∘ t ∘ p) ⊆ f '' {x | U x ∧ Inc r x (t (p 0))} := by
      rintro _ ⟨i, rfl⟩
      exact ⟨_, ⟨ht _, hc i 0⟩, rfl⟩
    exact infinite_range_of_injective (hi.comp hp.injective)
      ((finite_of_encard_le_coe (h.bound _ (ht (p 0)))).subset hs)

end Sample

end Samples

/-! ## Locally bounded codes on a type -/

section LocalCodes
open Set
universe u v
variable {X Y : Type u} [Graph X] [Block X Y] {A : Base X} {W : Type v}
  {f : X → W} {U P Q : X → Prop} {r : X → X → Prop} {k : ℕ}
  {I : Type} {R : X → X → Prop} {s : Stage I R}

omit [Graph X] in
theorem encard_le_of_no_list {p : X → Prop}
    (h : ¬ ∃ t : Fin (k + 1) → X, (∀ i, p (t i)) ∧ Function.Injective (f ∘ t)) :
    (f '' {x | p x}).encard ≤ k := by
  have ht := lt_of_not_ge (mt (encard_image_iff f {x | p x} (k + 1)).mp h)
  rw [Nat.cast_add, Nat.cast_one] at ht
  exact (ENat.lt_add_one_iff (by simp)).mp ht

/-- A single definable neighborhood suffices at all the coordinates
of a finite block. -/
theorem TD.shrink [Saturated X] {J : Type} [Finite J] {T : Y → Prop}
    (hp : TD A P) (ht : TD A T) {g : J → Y → X} (hg : ∀ j, Sub A (g j))
    (hn : ¬ ∃ y, T y ∧ ∀ j, P (g j y)) :
    ∃ U, D A U ∧ (∀ x, P x → U x) ∧ ¬ ∃ y, T y ∧ ∀ j, U (g j y) := by
  obtain ⟨C, hc⟩ := Box.shrink ht (Q := fun _ => P) (fun _ => hp) hg hn
  exact ⟨_, D.all C.d, fun _ hx j => C.incl j _ hx,
    fun ⟨y, hy, he⟩ => hc ⟨y, hy, fun j => he j j⟩⟩

theorem Sample.near [Nonempty X] [Saturated X] (hp : TD A P) (hr : D₂ A r) (ho : IsStrictOrder X r)
    (hf : D₂ A (fun x y => f x = f y))
    (hb : ∀ t, P t → (f '' {x | P x ∧ Inc r x t}).encard ≤ k) :
    ∃ U, (∀ x, P x → U x) ∧ Sample A U r f k := by
  let Y := X × (Fin (k + 1) → X)
  let g (j : Option (Fin (k + 1))) (y : Y) := j.elim y.1 y.2
  let bad (y : Y) := (∀ i, Inc r (y.2 i) y.1) ∧ Function.Injective (f ∘ y.2)
  have t : Sub A (fun y : Y => y) := Sub.refl _
  have hg : ∀ j, Sub A (g j) := by
    rintro (_|j)
    · exact t.first
    · exact t.second.idx j
  have hd : D A bad := by
    have he (i j) := hf.comp ((t.second.idx i).pair (t.second.idx j))
    have hi : D A (fun y : Y => Function.Injective (f ∘ y.2)) :=
      (D.all (F := fun i (y : Y) => ∀ j, f (y.2 i) = f (y.2 j) → i = j)
        fun i => D.all fun j => (he i j).imp (D.const _ _)).of_iff fun _ =>
          ⟨fun h i j => h i j, fun h _ _ h' => h h'⟩
    exact (D.all fun i => (D₂.inc hr).comp ((t.second.idx i).pair t.first)).and hi
  obtain ⟨U, hu, hsub, hno⟩ := hp.shrink hd.td hg (by
    rintro ⟨y, ⟨hc, hi⟩, hy⟩
    have hle := (encard_image_iff f {x | P x ∧ Inc r x y.1} (k + 1)).mpr
      ⟨y.2, fun i => ⟨hy (some i), hc i⟩, hi⟩
    have hn := hle.trans (hb _ (hy none))
    exact Nat.not_succ_le_self k (by exact_mod_cast hn))
  refine ⟨U, hsub, hu, hr, hf, ho, fun a ha => encard_le_of_no_list ?_⟩
  rintro ⟨b, hb, hi⟩
  exact hno ⟨(a, b), ⟨fun i => (hb i).2, hi⟩, by
    rintro (_|i)
    · exact ha
    · exact (hb i).1⟩

namespace Stage.Reflecting
variable [Finite I] [Nonempty X] [Saturated X]

omit [Saturated X] in
theorem codes (hs : s.Reflecting) (hu : D s.base U)
    (hf : D₂ s.base (fun x y => f x = f y)) (h : (f '' {x | U x}).Finite) :
    ∀ x, U x → ∃ a, s.base.Contains a ∧ f x = f a := by
  classical
  let Z := ↥(f '' {x | U x})
  let := h.fintype
  let n := Fintype.card Z
  let e : Z ≃ Fin n := Fintype.equivFin _
  choose a ha he using fun i : Fin n => (e.symm i).property
  let p (b : Fin n → X) := ∀ x, U x → ∃ i, f x = f (b i)
  have hd : D s.base p := D.allBlock (F := fun (b : Fin n → X) x => U x → ∃ i, f x = f (b i))
    ((hu.comp (Sub.snd _)).imp (D.any fun i => hf.comp ((Sub.snd _).pair ((Sub.fst _).idx i))))
  have hp : p a := by
    intro x hx
    let j : Z := ⟨f x, x, hx, rfl⟩
    refine ⟨e j, ?_⟩
    rw [he, Equiv.symm_apply_apply]
  obtain ⟨b, hb, hb'⟩ := hs.elementary hd hp
  intro x hx
  obtain ⟨i, hi⟩ := hb' x hx
  exact ⟨b i, (s.base.contains_array _).mp hb i, hi⟩

theorem local_codes [ShortOrders X] (hs : s.Reflecting)
    (hr : D₂ s.base r) (ho : IsStrictOrder X r)
    (hf : D₂ s.base (fun x y => f x = f y))
    (hb : ∀ t, s.sys.row t → (f '' {x | s.sys.row x ∧ Inc r x t}).encard ≤ k) :
    ∀ x, s.sys.row x → ∃ a, s.base.Contains a ∧ f x = f a := by
  obtain ⟨U, hU, hd⟩ := Sample.near hs.row.td hr ho hf hb
  exact fun x hx => hs.codes hd.dom hf hd.finite _ (hU x hx)

end Stage.Reflecting

end LocalCodes

end NIPOrders.Cuts
