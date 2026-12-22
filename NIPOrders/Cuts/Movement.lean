module

public import NIPOrders.Cuts.Edges

/-!
# Moving witnesses and bounding matchings

Conjugate sections distinguish many rows. Move a pair and its common
upper bounds back to the chosen section to color each edge. No two edges
in an induced matching can share a color, contradicting the unbounded
matchings from the two-entry argument. This proves `reduct_theorem`.
-/

@[expose] public section
namespace NIPOrders.Cuts

/-! ## Completeness of the remaining column over the movement parameters -/

section MoveBase
open Function TraceComparison
universe u
variable {X : Type u} [Graph X] {R : X → X → Prop} {I : Type} [Finite I]
  {n m : ℕ} {s : Stage I R} {c : Fin (n + 1) → X} {z v x y : X} {B : Base X}

namespace Frame
variable [Nonempty X] [Saturated X] [Tame X] (F : Frame s n m)

theorem spare_column {t : Fin (n + 3) → X} (ht : F.Product t)
    {p q : Fin (n + 3)} (hpq : p ≠ q) :
    ∃ B : Base X, s.base ≤ B ∧ (∀ i, i ≠ p → i ≠ q → B.Contains (t i)) ∧
      ∀ a, F.Q (positions n p) a → Same B (t p) a := by
  let J := {i : Fin (n + 3) // i ≠ p ∧ i ≠ q}
  let u := fun i : J => t i.val
  let B := s.base.add u
  refine ⟨B, s.base.le_add u, fun i hip hiq =>
    (Base.contains_array _ _).mp (s.base.contains_add u) ⟨i, hip, hiq⟩, fun a ha => ?_⟩
  let b := update t p a
  have hb : F.Product b := by
    intro i
    by_cases h : i = p
    · subst i; simpa [b] using ha
    · simpa [b, h] using ht i
  let g := F.axis ∘ positions n ∘ q.succAbove
  have hg : Injective g := F.injective.comp (Injective.comp
    Fin.succAbove_right_injective Fin.succAbove_right_injective)
  have h := F.reflect.product_complete F.threshold hg
    (x := t ∘ q.succAbove) (y := b ∘ q.succAbove) (fun i => ht _) (fun i => hb _)
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hpq
  choose e he using fun i : J => Fin.exists_succAbove_eq i.property.2
  have hsub : Sub s.base (fun v : Fin (n + 2) → X => (v k, fun i : J => v (e i))) :=
    (Sub.atIdx _ _).pair (Sub.family fun _ => Sub.atIdx _ _)
  have h' := h.map hsub
  have h₁ : (fun i : J => t (q.succAbove (e i))) = u := funext fun i => congrArg t (he i)
  have h₂ : (fun i : J => b (q.succAbove (e i))) = u := by
    funext i
    rw [he]
    exact update_of_ne i.property.1 _ _
  simp only [comp_apply, hk, h₁, h₂] at h'
  have heq : b p = a := update_self _ _ _
  rw [heq] at h'
  exact h'.over

theorem move_base (hc : F.Fixed c) (hz : F.Q (leftPosition n) z)
    (hv : F.Q (rightPosition n) v) {J : Finset (Fin (n + 1))} (hj : J.card < n) :
    ∃ (B : Base X) (j : Fin (n + 1)), s.base ≤ B ∧ B.Contains z ∧ B.Contains v ∧
      (∀ i ∈ J, B.Contains (c i)) ∧ j ∉ J ∧
      ∀ a, F.Q (fixedPosition j) a → Same B (c j) a := by
  have h : 1 < Jᶜ.card := by rw [Finset.card_compl, Fintype.card_fin]; omega
  obtain ⟨j, hj, l, hl, hjl⟩ := Finset.one_lt_card.mp h
  have hslot : Injective (slot (n := n)) := fun i k e => Fin.ext (congrArg (fun t : Fin (n + 3) => t.val) e)
  obtain ⟨B, hab, hm, he⟩ := F.spare_column (F.product hc hz hv) (hslot.ne hjl)
  refine ⟨B, j, hab, ?_, ?_, ?_, Finset.mem_compl.mp hj, ?_⟩
  · have h (i : Fin (n + 1)) : firstEnd n ≠ slot i := by
      intro e
      have he' : n + 1 = i.val := congrArg (fun t : Fin (n + 3) => t.val) e
      omega
    simpa using hm _ (h j) (h l)
  · have h (i : Fin (n + 1)) : lastEnd n ≠ slot i := by
      intro e
      have he' : n + 2 = i.val := congrArg (fun t : Fin (n + 3) => t.val) e
      omega
    simpa using hm _ (h j) (h l)
  · intro i hi
    have hij : i ≠ j := fun e => Finset.mem_compl.mp hj (e ▸ hi)
    have hil : i ≠ l := fun e => Finset.mem_compl.mp hl (e ▸ hi)
    simpa using hm _ (hslot.ne hij) (hslot.ne hil)
  · simpa only [positions_slot, withEnds_slot] using he

end Frame

end MoveBase

/-! ## Separation by conjugate sections -/

section SectionSeparation
open Function TraceComparison
universe u
variable {X : Type u} [Graph X] {R : X → X → Prop} {I : Type} [Finite I]
  {n m : ℕ} {s : Stage I R} {c : Fin (n + 1) → X} {z v x y : X} {B : Base X}

section Patterns
variable {Y : Type u} [Block X Y] {U : Y → X → Prop} {t : Y}

/-- There is a realization of the parameter type on which membership differs. -/
def Distinguishes (B : Base X) (U : Y → X → Prop) (t : Y) (x y : X) :=
  ∃ t', Same B t t' ∧ ¬ (U t' x ↔ U t' y)

theorem Distinguishes.separated [Saturated X] [Nonempty X] (hu : D₂ B U) (t : Y) :
    Separated B (Distinguishes B U t) := by
  intro x y h
  let A := B.add (x, y)
  have hl := B.le_add (x, y)
  obtain ⟨hx, hy⟩ := (Base.contains_pair _ _ _).mp (B.contains_add (x, y))
  have hd : D A (fun v => U v x ↔ U v y) :=
    ((hu.mono hl).comp ((Sub.refl _).pair (Sub.const hx))).iff
      ((hu.mono hl).comp ((Sub.refl _).pair (Sub.const hy)))
  obtain ⟨V, hV, hin, hout⟩ := (Same.typeDef B t).exists_neighborhood hd hl
    (fun v hv => Classical.byContradiction fun hn => h ⟨v, hv, hn⟩)
  let E (a b : X) := ∀ v, V v → (U v a ↔ U v b)
  refine ⟨E, ?_, ?_, ?_, hout⟩
  · have p : Sub B (fun p : (X × X) × Y => p) := Sub.refl _
    exact D.allBlock (F := fun (p : X × X) v => V v → (U v p.1 ↔ U v p.2))
      ((hV.comp p.second).imp ((hu.comp (p.second.pair p.first.first)).iff
        (hu.comp (p.second.pair p.first.second))))
  · exact ⟨fun _ _ _ => Iff.rfl, fun e _ hv => (e _ hv).symm,
      fun e f _ hv => (e _ hv).trans (f _ hv)⟩
  · rintro a b ⟨v, hv, hn⟩ he
    exact hn (he v (hin _ hv))

end Patterns

theorem Same.test_eq {A : Base X} (h : Same B x y) (hr : D₂ A R)
    (hab : A ≤ B) (hz : B.Contains z) : R x z ↔ R y z :=
  h.apply ((hr.mono hab).comp ((Sub.refl _).pair (Sub.const hz)))

theorem Same.ends {A : Base X} (h : Same B x y) (hr : D₂ A R)
    (hab : A ≤ B) (hz : B.Contains z) (hv : B.Contains v) (he : Ends R z v x) :
    Ends R z v y := ⟨(not_congr (h.test_eq hr hab hz)).mp he.1, (h.test_eq hr hab hv).mp he.2⟩

namespace Frame
variable (F : Frame s n m)

omit [Finite I] in
theorem unequal (hc : F.Fixed c) (hab : s.base ≤ B)
    (h : Distinguishes B (SectionAt R) c x y) : ¬ F.L.eqv x y := by
  rintro he
  obtain ⟨t, ht, hd⟩ := h
  have ht' := F.fixed_same hc (ht.mono hab)
  apply hd
  exact forall_congr' fun i => iff_congr (F.equal he _ _ (ht' i)) Iff.rfl

end Frame

end SectionSeparation

/-! ## Many rows separated by conjugates of a single section -/

section Conjugates
open Function TraceComparison
universe u
variable {X : Type u} [Graph X] {R : X → X → Prop} {I : Type} [Finite I]
  {n m : ℕ} {s : Stage I R} {c : Fin (n + 1) → X} {z v x y : X} {B : Base X}

theorem many_of_fresh {Y : Type u} [Block X Y] {t : Y} {S : X → X → Prop}
    (hs : Separated B S)
    (h : ∀ k (a : Fin k → Y × X), (∀ i, Same B (t, x) (a i)) →
      ∃ b : Y × X, Same B (t, x) b ∧ ∀ i, S b.2 (a i).2) :
    Many (Same B x) S := by
  have aux (k : ℕ) : ∃ a : Fin k → Y × X, (∀ i, Same B (t, x) (a i)) ∧
      ∀ i j, i ≠ j → S (a i).2 (a j).2 := by
    induction k with
    | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ k ih =>
      obtain ⟨a, ha, he⟩ := ih
      obtain ⟨b, hb, hb'⟩ := h k a ha
      refine ⟨Fin.cons b a, ?_, ?_⟩
      · intro i
        cases i using Fin.cases
        · simpa using hb
        · simpa using ha _
      · intro i j hne
        cases i using Fin.cases <;> cases j using Fin.cases
        · exact (hne rfl).elim
        · simpa using hb' _
        · simpa using hs.symm (hb' _)
        · simpa using he _ _ (fun e => hne (congrArg Fin.succ e))
  intro k
  obtain ⟨a, ha, hp⟩ := aux k
  exact ⟨fun i => (a i).2, fun i => (ha i).right, hp⟩

namespace Frame
variable [Nonempty X] [Saturated X] (F : Frame s n m)

theorem conjugates (hc : F.Fixed c) (hz : F.Q (leftPosition n) z)
    (hv : F.Q (rightPosition n) v) (hab : s.base ≤ B)
    (hz' : B.Contains z) (hv' : B.Contains v)
    (j : Fin (n + 1)) (hj : ∀ a, F.Q (fixedPosition j) a → Same B (c j) a)
    (hx : F.L.dom x) (hw : SectionAt R c x) (hend : Ends R z v x) :
    Many (Same B x) (Distinguishes B (SectionAt R) c) := by
  have hd := sectionAt_d (s.test.mono hab) n
  refine many_of_fresh (t := c) (Distinguishes.separated hd c) ?_
  intro k a ha
  let A := B.add a
  have hba := B.le_add a
  have hsa := hab.trans hba
  obtain ⟨G, hG, he⟩ := F.reflect.column (F.axis (fixedPosition j)) (!sectionWord j)
  obtain ⟨u, hu⟩ := Follows.realize G A
  have hu' := hG.mem (F.reflect.col _) hsa hu
  obtain ⟨⟨t, y⟩, hy⟩ := (hj u hu').extend (c, x)
  have hty := hy.right
  have htu : t j = u := by
    have p : Sub B (fun p : X × (Fin (n + 1) → X) × X => p) := Sub.refl _
    exact (hy.apply (D.eq (p.second.first.idx j) p.first)).mp rfl
  refine ⟨(t, y), hty, fun i => ⟨t, hty.left, ?_⟩⟩
  have ht : SectionAt R t y := (hty.apply hd).mp hw
  have hi : A.Contains (a i) := (Base.contains_array _ _).mp (B.contains_add a) i
  have hmem := ((A.contains_pair (a i).1 (a i).2).mp hi).1
  have hrow : F.L.dom (a i).2 := ((ha i).right.apply (F.L.rows.mono hab)).mp hx
  have hbit := F.change_answer (F.fixed_same hc ((ha i).left.mono hab)) hz hv hsa
    hmem (hz'.mono hba) (hv'.mono hba) j hu' hu he hrow (((ha i).apply hd).mp hw)
    ((ha i).right.ends s.test hab hz' hv' hend)
  intro h
  apply hbit
  rw [← htu]
  exact h.mp ht j

end Frame

end Conjugates

/-! ## Moving a separating pair and its upper bounds back to the given section -/

section MoveRows
open Function TraceComparison
universe u
variable {X : Type u} [Graph X] {R : X → X → Prop} {I : Type} [Finite I]
  {n m : ℕ} {s : Stage I R} {c : Fin (n + 1) → X} {z v x y : X} {B : Base X}

omit [Graph X] in
theorem Upper.swap {r d : ℕ} {C : Fin r → X → Prop} {Z : X → Prop}
    (h : Upper R C d Z x y) : Upper R C d Z y x := by
  intro H b hb
  obtain ⟨u, hu, ht⟩ := h H b hb
  exact ⟨u, hu, fun i hi => (ht i hi).symm⟩

namespace Frame
variable [Nonempty X] [Saturated X] (F : Frame s n m)

omit [Finite I] in
theorem move_pair (hc : F.Fixed c) (hab : s.base ≤ B)
    (hx : F.L.dom x) (h : Many (Same B x) (Distinguishes B (SectionAt R) c)) :
    ∃ u v, Same B x u ∧ Same B x v ∧ SectionAt R c u ∧ ¬ SectionAt R c v ∧
      Upper R F.C (n + 1) (Same B x) u v := by
  have hd := sectionAt_d (s.test.mono hab) n
  have hZ := Same.typeDef B x
  obtain ⟨u, v, hu, hv, ⟨t, ht, hn⟩, he⟩ := F.L.upper F.threshold F.wide hab hZ
    (Distinguishes.separated hd c) h (fun _ e => (e.apply (F.L.rows.mono hab)).mp hx)
    (fun _ _ e => F.unequal hc hab e)
  obtain ⟨⟨a, b⟩, hab'⟩ := ht.symm.extend (u, v)
  have ha := hu.trans hab'.right.left
  have hb := hv.trans hab'.right.right
  have h' : Upper R F.C (n + 1) (Same B x) a b := (hab'.right.td
    (Upper.closed (s.test.mono hab) (fun i => (F.defined i).mono hab) hZ (n + 1))).mp he
  have e₁ : SectionAt R t u ↔ SectionAt R c a :=
    hab'.apply (hd.comp ((Sub.fst B).pair (Sub.snd B).first))
  have e₂ : SectionAt R t v ↔ SectionAt R c b :=
    hab'.apply (hd.comp ((Sub.fst B).pair (Sub.snd B).second))
  change ¬ (SectionAt R t u ↔ SectionAt R t v) at hn
  rw [e₁, e₂] at hn
  by_cases hw : SectionAt R c a
  · exact ⟨a, b, ha, hb, hw, fun h => hn (iff_of_true hw h), h'⟩
  · exact ⟨b, a, hb, ha, Classical.byContradiction fun h => hn (iff_of_false hw h), hw, h'.swap⟩

variable (hc : F.Fixed c)

omit [Finite I] [Nonempty X] [Saturated X] in
theorem endpoints (a : F.Row) : (F.comparison hc).HasEndpoints z v a ↔ Ends R z v a.val := by
  simp only [HasEndpoints, F.answer hc, Bool.false_eq_true, iff_false, iff_true]
  rfl

omit [Finite I] in
theorem move_same (hab : s.base ≤ B) (hz : B.Contains z) (hv : B.Contains v)
    {J : Finset (Fin (n + 1))} (hm : ∀ i ∈ J, B.Contains (c i))
    {a b : F.Row} (he : Same B a.val b.val) (h : (F.comparison hc).CanMove z v J a) :
    (F.comparison hc).CanMove z v J b := by
  intro H w hw
  obtain ⟨u, hu, hr, hj⟩ := h H w hw
  obtain ⟨y, hy⟩ := he.extend u.val
  let t : F.Row := ⟨y, (hy.right.apply (F.L.rows.mono hab)).mp u.property⟩
  refine ⟨t, (F.endpoints hc t).mpr
    (hy.right.ends s.test hab hz hv ((F.endpoints hc u).mp hu)), ?_, ?_⟩
  · intro i hi
    exact (F.retains hc _ _ _ _).mpr
      ((hy.apply ((Retain.d s.test (F.defined i) (w i)).mono hab)).mp
        ((F.retains hc _ _ _ _).mp (hr i hi)))
  · intro i hi hi'
    exact (F.answer hc t (c i) _).mpr ((hy.right.test_eq s.test hab (hm i hi)).symm.trans
      ((F.answer hc u (c i) _).mp (hj i hi hi')))

end Frame

end MoveRows

/-! ## Each edge admits a color, with at most one edge of each color in a matching -/

section Coloring
open Function TraceComparison
universe u
variable {X : Type u} [Graph X] {R : X → X → Prop} {I : Type} [Finite I]
  {n m : ℕ} {s : Stage I R} {c : Fin (n + 1) → X} {z v x y : X} {B : Base X}

namespace Frame
variable [Nonempty X] [Saturated X] [Tame X] (F : Frame s n m) (hc : F.Fixed c)

/-- The movement proposition for the alternating section. -/
theorem color (hz : F.Q (leftPosition n) z) (hv : F.Q (rightPosition n) v)
    (h : F.Edge c z v) :
    ∃ i a, (F.comparison hc).ColoredWitness sectionWord i z v a := by
  apply (F.comparison hc).exists_coloredWitness ((F.edge_iff hc).mp h)
  intro J a hJ hw hmove
  obtain ⟨B, j, hab, hz', hv', hm, _, hj⟩ := F.move_base hc hz hv hJ
  obtain ⟨ha, hend⟩ := (F.witness hc a).mp hw
  have hmany := F.conjugates hc hz hv hab hz' hv' j hj a.property ha hend
  obtain ⟨u, t, hu, ht, hwu, hwt, hupper⟩ := F.move_pair hc hab a.property hmany
  obtain ⟨i, hi⟩ := not_forall.mp hwt
  have hdif : ¬ (R u (c i) ↔ R t (c i)) := fun he => hi (he.symm.trans (hwu i))
  have hi' : i ∉ J := fun h => hdif ((hu.symm.trans ht).test_eq s.test hab (hm i h))
  have hd := F.L.rows.mono hab
  let b : F.Row := ⟨u, (hu.apply hd).mp a.property⟩
  let d : F.Row := ⟨t, (ht.apply hd).mp a.property⟩
  refine ⟨i, hi', b, d, (F.witness hc b).mpr ⟨hwu, hu.ends s.test hab hz' hv' hend⟩, ?_, ?_⟩
  · intro he
    exact hdif (((F.answer hc b (c i) _).mp he).trans
      ((F.answer hc d (c i) _).mp rfl).symm)
  · intro H w hw
    obtain ⟨y, hy, hret⟩ := hupper H w hw
    let e : F.Row := ⟨y, (hy.apply hd).mp a.property⟩
    exact ⟨e, F.move_same hc hab hz' hv' hm hy hmove, fun g hg =>
      ⟨(F.retains hc g _ b e).mpr (hret _ hg).1, (F.retains hc g _ d e).mpr (hret _ hg).2⟩⟩

include hc in
theorem small_matching {k : ℕ} (h : HasInducedMatching (F.relation c) k) : k ≤ n + 1 := by
  obtain ⟨a, b, he⟩ := h
  let S := F.comparison hc
  choose color row hr using fun i =>
    F.color hc (a i).property (b i).property ((he i i).mpr rfl)
  have between {i j : Fin k} (hne : i ≠ j) (hij : color i = color j) :
      S.StrictTrace (middlePosition n) (row i) (row j) := by
    have h' : S.ColoredWitness sectionWord (color i) (a j).val (b j).val (row j) := by
      rw [hij]; exact hr j
    exact S.separation_of_colored_witnesses_at (F.local_bound hc (a i).property)
      (F.col _ (a i).property) (F.col _ (b j).property) (hr i) h'
      (fun h => hne ((he i j).mp ((F.edge_iff hc).mpr h)))
  have hinj : Injective color := by
    intro i j hij
    by_contra hne
    exact (between hne hij).2 (between (Ne.symm hne) hij.symm).1
  simpa using Fintype.card_le_of_injective color hinj

include F in
theorem impossible [ShortOrders X] : False := by
  obtain ⟨t, ht⟩ := F.exists_fixed
  exact Nat.not_succ_le_self _ (F.small_matching ht (F.matching ht (n + 2)))

end Frame

end Coloring

/-! ## Instability forces a definable infinite linear quasi-order -/

section Main
universe u

/-- Without a definable linear quasi-order with arbitrarily long finite
strict chains, instability would give a frame. Its edges admit both
unbounded induced matchings and a fixed finite bound on their size. -/
theorem reduct_theorem (X : Type u) [Graph X] : ReductTheorem X := by
  intro _ _ _ _ hop
  let S := rect (fun _ : X => True) (fun _ : X => True)
  have hl : S.Long edge := by
    apply rect.long
    intro k
    obtain ⟨a, b, h⟩ := hop k
    exact ⟨fun i => ⟨a i, trivial⟩, fun i => ⟨b i, trivial⟩, h⟩
  let s : Stage Bool (edge : X → X → Prop) :=
    ⟨⊥, S, D.rel (Sub.fst _) (Sub.snd _), rect.reg (D.truth _).td (D.truth _).td, hl⟩
  obtain ⟨d, ht⟩ := threshold_exists s true
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.positive.ne'
  obtain ⟨I, hI, t, m, ⟨F⟩⟩ := ht.frame
  exact F.impossible

end Main

end NIPOrders.Cuts
