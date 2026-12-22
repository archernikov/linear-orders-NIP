module

public import NIPOrders.Cuts.Products

/-!
# Removing exterior pins and controlling allowed words

Common columns for two opposite exterior sections allow a single flip.
Removing the exterior restrictions produces arbitrarily long lists with
exactly the bounded-change words. The lemma `Tight.control` carries the
bound to definable sets of rows and columns modulo an equivalence relation.
-/

@[expose] public section
namespace NIPOrders.Cuts

/-! ## Common columns and independent rows in the four large sets -/

section BothSections
open Function
universe u
variable {X : Type u} [Graph X] [Nonempty X] [Saturated X]
  {R : X → X → Prop} {I H J : Type} [Finite I] [Finite H] [Finite J]
  {s : Stage I R} {d r : ℕ} {a : Fin r → I} {f : H → I} {b : H → Bool}
  {u : Fin r → Bool}

theorem CutBox.good {g : J → I} {e : Fin r → J} {u : J → Bool}
    (L : CutBox s (g ∘ e) f b) (h : s.Stable g)
    (hu : s.sys.Proj R g u) (η : Bool) :
    ∃ c, GoodColumns s.sys R f g b u η L.z c ∧ ∀ i, L.q i (c (e i)) := by
  obtain ⟨t, ht, he⟩ := (L.st η).exists_reflecting
  have hle := (L.le η).trans ht
  choose c hc using fun i => (he.col (g i)).exists_mem
  have hq (i) := L.holds η i (Sys.col_of_le ht.2 _ (hc (e i)))
  refine ⟨c, ⟨L.mem, fun i => Sys.col_of_le hle.2 _ (hc i), fun δ => ?_⟩, hq⟩
  have hu' : t.sys.Proj R g (fun i => switch δ (u i)) := by
    have hv : t.sys.Proj R g u := (h.eq (Stage.Refines.of_le hle)).mpr hu
    cases δ
    · exact hv
    · exact hv.flip
  refine (he.project_long hu' hc).mono ?_
  exact ⟨fun _ hx => ⟨Sys.row_of_le hle.2 hx.1, (Sys.row_of_le ht.2 hx.1).2, hx.2⟩,
    fun i _ => Sys.col_of_le hle.2 i, fun _ _ => Sys.sep_of_le hle.2⟩

theorem FreeSigns.both [Tame X] {g : J → I} {e : Fin (d + 1) → J} {u : J → Bool}
    (ht : Threshold R d) (ha : Injective (g ∘ e)) (hf : Injective f) (h : FreeSigns s (g ∘ e) f b)
    (hstable : s.Stable g) (hu : s.sys.Proj R g u) :
    ∃ (z : H → X) (c : Bool → J → X), (∀ η, GoodColumns s.sys R f g b u η z (c η)) ∧
      ∀ i, c false (e i) = c true (e i) := by
  by_contra hn
  let P (η : Bool) (y : (H → X) × (Fin (d + 1) → X)) :=
    ∃ c, GoodColumns s.sys R f g b u η y.1 c ∧ ∀ i, y.2 i = c (e i)
  have hd (η) : TD s.base (P η) := TD.ex
    (F := fun y : (H → X) × (Fin (d + 1) → X) => fun c =>
      GoodColumns s.sys R f g b u η y.1 c ∧ ∀ i, y.2 i = c (e i))
    (((GoodColumns.closed s f g b u η).comp ((Sub.fst _).first.pair (Sub.snd _))).and
      (TD.all fun i => (D.eq ((Sub.fst _).second.idx i) ((Sub.snd _).idx (e i))).td))
  obtain ⟨p, hp, he, hne⟩ := (hd false).separate (hd true)
    (by
      rintro y ⟨c, hc, ec⟩ ⟨c', hc', ec'⟩
      exact hn ⟨y.1, (fun η => if η then c' else c),
        by rintro (_|_); exact hc; exact hc', fun i => (ec i).symm.trans (ec' i)⟩)
  obtain ⟨L, hl⟩ := h.decide_on ht ha hf (p := fun z c => p (z, c)) hp
  obtain ⟨c, hc, hc'⟩ := L.good hstable hu false
  obtain ⟨c', hd, hd'⟩ := L.good hstable hu true
  exact hne (L.z, c' ∘ e) ⟨c', hd, fun _ => rfl⟩
    ((hl (c ∘ e) (c' ∘ e) hc' hd').mp (he (L.z, c ∘ e) ⟨c, hc, fun _ => rfl⟩))

theorem GoodColumns.choose (hs : s.Reflecting)
    {g : J → I} {u : J → Bool} {η : Bool} {z : H → X} {c : J → X}
    (h : GoodColumns s.sys R f g b u η z c) (δ : Bool) {Y : Type u} [Block X Y] (y : Y) :
    ∃ x, s.sys.row x ∧ Pins R z b η x ∧ Pins R c u δ x ∧ FS s.base y x := by
  let B := (s.base.add (z, c)).add y
  have hle : s.base ≤ B := (s.base.le_add _).trans (Base.le_add _ _)
  have hp : D B (FiberRows R b u η δ z c) :=
    (D.atLeft (p := fun t : (H → X) × (J → X) => FiberRows R b u η δ t.1 t.2)
      (FiberRows.definable s.test b u η δ) (z, c)).mono (Base.le_add _ _)
  obtain ⟨x, hx, hfs⟩ := hs.pick_row (s.sys.rows_le _) hle
    (Base.contains_add _ y) ((s.reg.mono hle).rows hp.td) (h.2.2 δ)
  exact ⟨x, hx.1, hx.2.1, hx.2.2, hfs⟩

end BothSections

/-! ## Omitted alternating words in both sections -/

section Omit
open Function BinaryWord
universe u
variable {X : Type u} [Graph X] {R : X → X → Prop} {I H : Type}
  {s : Stage I R} {n m d : ℕ} {l : Fin (n + 1) → I} {f : H → I} {b : H → Bool}
  {g : Fin (m + 1) → Fin (n + 1)}

theorem changes_alt {w : Word n} (hw : alternating w) : changes w = n := by
  simp [changes, (alternating_iff _).mp hw]

theorem changes_neg (w : Word n) : changes (complement w) = changes w := by
  have h : equalNeighbors (complement w) = equalNeighbors w := by
    ext i; simp [equalNeighbors, complement]
  simp [changes, h]

theorem Spaced.comp {g : Fin m → Fin (n + 1)} (hg : Spaced d (Finset.univ.image g))
    {J : Type} [Fintype J] (e : J → Fin m) :
    Spaced d (Finset.univ.image (g ∘ e)) := by
  apply hg.sub
  intro i hi
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
  exact Finset.mem_image_of_mem g (Finset.mem_univ _)

namespace Pinned
variable (hp : Pinned s l f b d)
include hp

theorem sub_stable {J : Type} (g : J → Fin (n + 1)) : s.Stable (l ∘ g) :=
  hp.stable.sub (Sum.inl ∘ g)

theorem bound {w : I → Bool} (hw : s.sys.Dir R w)
    {η : Bool} (hη : ∀ i, w (f i) = switch η (b i)) : changes (w ∘ l) ≤ d := by
  have he {v : I → Bool} (hv : s.sys.Dir R v) (he : ∀ i, v (f i) = b i) :
      changes (v ∘ l) ≤ d := by
    apply (hp.exact _).mp
    refine ⟨v, hv, ?_⟩
    funext j
    rcases j with i|i
    · rfl
    · exact he i
  cases η with
  | false => exact he hw hη
  | true =>
    rw [← changes_neg]
    exact he hw.flip (fun i => by simp [hη])

theorem omit_alt {g : Fin (d + 2) → Fin (n + 1)} (hg : StrictMono g)
    {u : Word (d + 1)} (hu : alternating u) (η : Bool) :
    ¬ s.sys.Proj R (Sum.elim (l ∘ g) f) (Sum.elim u (fun i => switch η (b i))) := by
  rintro ⟨w, hw, h⟩
  have he : (w ∘ l) ∘ g = u := funext fun i => congrFun h (.inl i)
  have ht := (changes_sub (w ∘ l) hg).trans
    (hp.bound hw (η := η) fun i => congrFun h (.inr i))
  rw [he, changes_alt hu] at ht
  exact (Nat.lt_succ_self d).not_ge ht

theorem inj_sub {J : Type} {e : J → Fin (n + 1)} (he : Injective e) :
    Injective (Sum.elim (l ∘ e) f) :=
  sum_inj (hp.left.comp he) hp.right fun _ _ => hp.disjoint _ _

end Pinned

omit [Graph X] in
theorem Pins.actual {J : Type} {z : J → X} {w : J → Bool} {η : Bool} {x y : X}
    (hx : Pins R z w (!η) x) (hy : Pins R z w η y)
    {D : J → X → Prop} (hz : ∀ i, D i (z i)) (i : J) :
    Actual R (D i) x y (switch (!η) (w i)) := by
  refine ⟨_, hz i, hx i, ?_⟩
  cases η <;> simpa using hy i

end Omit

/-! ## The four rows force closure under a single flip -/

section ExteriorFlip
open Function BinaryWord
universe u
variable {X : Type u} [Graph X] [Nonempty X] [Saturated X] [Tame X]
  {R : X → X → Prop} {I H : Type} [Finite I] [Finite H]
  {s : Stage I R} {n m d : ℕ} {l : Fin (n + 1) → I} {f : H → I} {b : H → Bool}
  {g : Fin (m + 1) → Fin (n + 1)} {w : Word m}

theorem Pinned.flip (hp : Pinned s l f b d) (ht : Threshold R d) (hs : s.Reflecting)
    (hg : StrictMono g) (hroom : Spaced d (Finset.univ.image g))
    (hw : s.sys.Proj R (l ∘ g) w) (hw' : d < changes w) (j : Fin (m + 1)) :
    s.sys.Proj R (l ∘ g) (BinaryWord.flip w j) := by
  classical
  obtain ⟨α, hα, ⟨p, rfl⟩, hAlt⟩ := exists_alternating_subword_through w hw' j
  let e := α ∘ p.succAbove
  have hei : Injective e := hα.injective.comp Fin.succAbove_right_injective
  have hgi := hg.injective.comp hei
  have ha : FreeSigns s ((l ∘ g) ∘ e) f b :=
    Or.inr fun _ c => hp.force hgi (hroom.comp e) le_rfl c
  obtain ⟨z, c, hc, hcommon⟩ := ha.both (g := l ∘ g) (e := e) ht
    (hp.left.comp hgi) hp.right (hp.sub_stable g) hw
  choose y hy hyh hyc _ using fun η =>
    (hc η).choose hs false (Classical.arbitrary X)
  choose x hx hxh hxc hfs using fun η => (hc η).choose hs true y
  have hind (η δ) : FS s.base (y δ) (x η) := (hfs η).left (Sub.atIdx _ δ)
  obtain ⟨C, hC⟩ := hs.safe
  let D := C.dom (l (g (α p)))
  let v := w (α p)
  have hact (η i) : Actual R (C.dom (l (g i))) (y η) (x η) (w i) :=
    ⟨_, C.incl _ _ ((hc η).2.1 i), hyc η i, by simpa using hxc η i⟩
  by_contra hmiss
  have strict (η) : StrictPart (Retain R D v) (x η) (y η) := by
    apply strict_iff.mpr
    refine ⟨hact _ _, fun h => hmiss (hC.project hs (hp.left.comp hg.injective)
      (hy η) (hx η) (hind _ _) ?_)⟩
    intro i
    by_cases h' : i = α p
    · subst i; simpa [BinaryWord.flip, D, v] using h
    · simpa only [BinaryWord.flip, ite_eq_right h', comp_apply] using hact η i
  have cross (η) : Retain R D v (y (!η)) (x η) := by
    by_contra hnot
    have he := not_retain.mp hnot
    apply hp.omit_alt (hg.comp hα) hAlt (!η)
    apply hC.project hs (hp.inj_sub (hg.comp hα).injective) (hy _) (hx η) (hind η (!η))
    rintro (i|i)
    · by_cases h : i = p
      · subst i; exact he
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
      have eq : c (!η) (e k) = c η (e k) := by
        cases η
        · exact (hcommon k).symm
        · exact hcommon k
      refine ⟨c (!η) (e k), C.incl _ _ ((hc (!η)).2.1 _), hyc _ _, ?_⟩
      rw [eq]
      simpa [e] using hxc η (e k)
    · exact Pins.actual (hyh (!η)) (hxh η)
        (D := fun i => C.dom (f i)) (fun j => C.incl _ _ ((hc η).1 j)) i
  exact (strict false).2 ((cross true).trans ((strict true).1.trans (cross false)))

end ExteriorFlip

/-! ## Eliminating exterior conditions and producing lists of every length -/

section LongLists
open Function Set BinaryWord
universe u
variable {X : Type u} [Graph X] [Nonempty X] [Saturated X] [Tame X]
  {R : X → X → Prop} {I H : Type} [Finite I] [Finite H]
  {s : Stage I R} {n m d q : ℕ} {l : Fin (n + 1) → I} {f : H → I} {b : H → Bool}
  {g : Fin (m + 1) → Fin (n + 1)}

theorem high_extension (h : q + d + 1 ≤ m) (v : Fin q → Bool) :
    ∃ w : Word m, d < changes w ∧ w ∘ Fin.castLE (by omega : q ≤ m + 1) = v := by
  let w (j : Fin (m + 1)) := if h : j.val < q then v ⟨j.val, h⟩ else decide (j.val % 2 = 0)
  let α (i : Fin (d + 2)) : Fin (m + 1) := ⟨q + i.val, by omega⟩
  have hm : StrictMono α := fun _ _ h => Nat.add_lt_add_left h q
  have he : alternating (w ∘ α) := by
    intro i
    simp [w, α]
    omega
  refine ⟨w, by have := changes_sub w hm; rw [changes_alt he] at this; exact this, ?_⟩
  funext i
  simp [w]

theorem Pinned.upper (hp : Pinned s l f b d) (ht : Threshold R d) (hs : s.Reflecting)
    (hg : StrictMono g) (hroom : Spaced d (Finset.univ.image g))
    (hq : ¬ Shatters R q) (hlen : q + d + 1 ≤ m) :
    ∀ w, s.sys.Proj R (l ∘ g) w → changes w ≤ d := by
  intro w hw
  by_contra! hn
  let V := {w | s.sys.Proj R (l ∘ g) w}
  have hall := mem_of_changes_gt (d := d) V (fun _ h => Sys.Proj.flip h)
    (fun _ h he j _ => hp.flip ht hs hg hroom h he j) ⟨w, hw, hn⟩
  let e := Fin.castLE (by omega : q ≤ m + 1)
  have hrob : Robust R (univ : Set (Fin q → Bool)) := by
    refine ⟨I, inferInstance, s, l ∘ g ∘ e, (hp.left.comp hg.injective).comp
      (Fin.strictMono_castLE _).injective, hp.sub_stable _, fun u => ⟨fun _ => ?_, fun _ => trivial⟩⟩
    obtain ⟨v, hv, he⟩ := high_extension hlen u
    rw [← he]
    exact Sys.Proj.sub (hall v hv) e
  exact hrob.bounded hq rfl

theorem sparse_list (d m : ℕ) :
    ∃ (n : ℕ) (g : Fin (m + 1) → Fin (n + 1)), StrictMono g ∧
      Spaced d (Finset.univ.image g) := by
  let g (i : Fin (m + 1)) : Fin (d + 1 + 3 * m + 1) := ⟨d + 1 + 3 * i.val, by omega⟩
  refine ⟨_, g, fun i j h => by simp [g]; omega, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    simp [g]
  · intro i hi j hj
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hj
    simp only [g, Fin.lt_def]; omega

theorem Threshold.lists (ht : Threshold R d) (m : ℕ) : Robust R (smallWords d m) := by
  obtain ⟨H, hH, b, V, hv, he⟩ := ht.exact_section 0
  obtain ⟨I, hI, s, _, _, _, _⟩ := hv
  obtain ⟨q, hq⟩ := Tame.bound (r := R) s.test
  let k := max m (q + d + 1)
  obtain ⟨n, g, hg, hroom⟩ := sparse_list d k
  obtain ⟨H, hH, b, V, hv, he⟩ := ht.exact_section n
  obtain ⟨I, hI, s, j, hj, hst, hv', hs⟩ := hv.reflect
  let l := j ∘ Sum.inl
  let f := j ∘ Sum.inr
  have hj' : Sum.elim l f = j := by funext i; cases i <;> rfl
  have hp : Pinned s l f b d := by
    refine ⟨hj' ▸ hj, by rw [hj']; exact hst, fun w => ?_⟩
    rw [hj']
    exact ((he w).trans (hv' _)).symm
  have hu := hp.upper ht hs hg hroom hq (le_max_right ..)
  let e := Fin.castLE (Nat.succ_le_succ (le_max_left m (q + d + 1)))
  have hme : StrictMono e := Fin.strictMono_castLE _
  have hle (u) (h : s.sys.Proj R ((l ∘ g) ∘ e) u) : changes u ≤ d := by
    obtain ⟨v, hv, rfl⟩ := h
    exact (changes_sub (v ∘ l ∘ g) hme).trans (hu _ ⟨v, hv, rfl⟩)
  have hinj := (hp.left.comp hg.injective).comp hme.injective
  exact ⟨I, hI, s, _, hinj, hp.sub_stable (g ∘ e), fun w => (ht.exact_if s hinj hle w).symm⟩

end LongLists

/-! ## Positivity of the threshold and composition over one row -/

section Compose
open Function BinaryWord
universe u
variable {X : Type u} [Graph X] [Nonempty X] [Saturated X]
  {R : X → X → Prop} {I : Type} [Finite I]
  {s : Stage I R} {d : ℕ} {x y z : X} {T : Sys I X}

theorem Threshold.positive [Tame X] [ShortOrders X] (ht : Threshold R d) : 0 < d := by
  obtain ⟨I, hI, s, l, hl, _, he, hs⟩ := (ht.lists 1).reflect
  obtain ⟨w, hw, h₀, h₁⟩ := hs.pair (l 0) (l 1) (hl.ne (by decide)) false true
  have h : changes (w ∘ l) ≤ d := (he _).mpr ⟨w, hw, rfl⟩
  have ha : alternating (w ∘ l) := by
    intro i
    rw [Subsingleton.elim i (0 : Fin 1)]
    change w (l 0) ≠ w (l 1)
    simp [h₀, h₁]
  rwa [changes_alt ha] at h

namespace Stage.Reflecting

/-- If the type of the parameter over x is finitely satisfiable in
the base, a large family defined over the base and x can also be cut
by an instance holding at x. -/
theorem compose (hs : s.Reflecting) (hx : s.sys.row x)
    (hle : T ≤ s.sys) (ht : T.Regular (s.base.add x)) (hl : T.Long R)
    {p : X → X → Prop} (hp : D₂ s.base p) (hz : FS s.base z x) (he : p x z) :
    (T.rows (fun u => p u z)).Long R := by
  have h := s.base.le_add x
  have hf := ht.family_rows (p := fun v u => p u v) ((D₂.swap hp).mono h).td
  apply hz.closed (hf.long (s.test.mono h)) (D.atLeft (p := p) hp x) he
  intro v hv he'
  exact hl.mono ⟨fun _ hu => ⟨hu, hs.row.not_both (Q := fun u => p u v) (hp.comp
    ((Sub.refl _).pair (Sub.const hv))) hx (Sys.row_of_le hle hu) he'⟩,
    fun _ _ => id, fun _ _ => id⟩

/-- Keep the answer at z, while prescribing the type of the new row
over x by a chosen row coheir. -/
theorem move_over (hs : s.Reflecting) (hx : s.sys.row x) (hz : FS s.base z x)
    {F : Ultrafilter X} {w : I → Bool} (hf : Co s.base s.sys.row F)
    (hw : s.sys.Word R F w) (y : X) :
    ∃ u, s.sys.row u ∧ Follows F (s.base.add x) u ∧
      (R u z ↔ R x z) ∧ FS s.base x u ∧ FS s.base y u := by
  let A := s.base.add x
  let T := s.sys.rows (Follows F A)
  have ht : T.Regular A := (s.reg.mono (s.base.le_add x)).rows (Follows.typeDef A F)
  let p (u v : X) := R u v ↔ R x z
  have hp : D₂ s.base p := s.test.iff (D.const _ _)
  have hl := hs.compose hx (s.sys.rows_le _) ht (hs.weave hf hw (s.base.le_add x)).long
    hp hz Iff.rfl
  let B := (A.add z).add (x, y)
  have h : A.add z ≤ B := Base.le_add _ _
  have hle : s.base ≤ B := ((s.base.le_add x).trans (A.le_add z)).trans h
  have hreg : (T.rows (fun u => p u z)).Regular B :=
    (ht.mono ((A.le_add z).trans h)).rows
      ((D.atRight (p := p) hp z).mono ((Base.add_le ((s.base.le_add x).trans (A.le_add z)) (A.contains_add z)).trans h)).td
  obtain ⟨u, ⟨⟨hu, hu'⟩, he⟩, hfs⟩ := hs.pick_row
    ((T.rows_le _).trans (s.sys.rows_le _)) hle (Base.contains_add _ (x, y)) hreg hl
  exact ⟨u, hu, hu', he, hfs.left (Sub.fst _), hfs.left (Sub.snd _)⟩

end Stage.Reflecting

end Compose

/-! ## Moving a row without changing its answer at an anchor -/

section Anchor
open Function BinaryWord
universe u
variable {X : Type u} [Graph X] [Nonempty X] [Saturated X]
  {R : X → X → Prop} {I : Type} [Finite I] {s : Stage I R}
  {n m d : ℕ} {l : Fin (n + 1) → I} {C : Box s.base s.sys.col} {x y u : X}

structure Tight (s : Stage I R) (l : Fin (n + 1) → I) (d : ℕ) : Prop where
  inj : Injective l
  reflect : s.Reflecting
  exact : ∀ w, s.sys.Proj R l w ↔ changes w ≤ d

theorem Threshold.tight [Tame X] (ht : Threshold R d) (n : ℕ) :
    ∃ (I : Type) (_ : Finite I) (s : Stage I R) (l : Fin (n + 1) → I), Tight s l d := by
  obtain ⟨I, hI, s, l, hl, _, he, hs⟩ := (ht.lists n).reflect
  exact ⟨I, hI, s, l, hl, hs, fun w => (he w).symm⟩

theorem Tight.upper (h : Tight s l d) (hc : s.Safe C) (hx : s.sys.row x) (hy : s.sys.row y)
    (hxy : FS s.base x y) {w : Word n} (hw : ∀ i, Actual R (C.dom (l i)) x y (w i)) :
    changes w ≤ d :=
  (h.exact w).mp (hc.project h.reflect h.inj hx hy hxy hw)

theorem Tight.strict (h : Tight s l d) (hc : s.Safe C) (hx : s.sys.row x) (hu : s.sys.row u)
    (hux : FS s.base u x) {S : Finset (Fin (n + 1))} {w : Word n}
    (hw : Forces d S w) (he : ∀ i, Actual R (C.dom (l i)) u x (w i)) {j} (hj : j ∈ S) :
    StrictPart (Retain R (C.dom (l j)) (w j)) x u := by
  refine strict_iff.mpr ⟨he _, fun hn => ?_⟩
  have hf : changes (BinaryWord.flip w j) ≤ d := by
    apply h.upper hc hu hx hux
    intro i
    by_cases e : i = j
    · subst i; simpa [BinaryWord.flip] using hn
    · simpa [BinaryWord.flip, e] using he i
  have h' := hw.2 _ hf (fun i hi => by simp [BinaryWord.flip, show i ≠ j from fun e => hi (e ▸ hj)])
  simpa [BinaryWord.flip] using congrFun h' j

theorem Tight.no_anchor (h : Tight s l d) (hc : s.Safe C) (ht : Threshold R d)
    (hd : 0 < d) (hx : s.sys.row x) (hy : s.sys.row y)
    {g : Fin (d + 2) → Fin (n + 1)} (hg : StrictMono g)
    (hroom : Spaced d (Finset.univ.image g)) {v : Word (d + 1)} (hv : alternating v)
    (ha : ∀ i, Allowed R (C.dom (l (g i))) x y (v i) ∨ Agree R (s.sys.col (l (g i))) x y)
    (j : Fin (d + 2)) (hj : Actual R (s.sys.col (l (g j))) x y (v j)) : False := by
  obtain ⟨z, hz, hxz, hyz⟩ := hj
  let e := j.succAbove
  let S := Finset.univ.image (g ∘ e)
  have hi := hg.injective.comp (show Injective e from Fin.succAbove_right_injective)
  obtain ⟨w, hw, he⟩ := force_on hi (hroom.comp e) le_rfl (v ∘ e)
  obtain ⟨a, ha', hbit⟩ := (h.exact _).mpr hw.1
  obtain ⟨F, hF, hword⟩ := h.reflect.co ha'
  obtain ⟨u, hu, hux, hu', hf, hf'⟩ := h.reflect.move_over hx (h.reflect.pure ht hd hx hz).2 hF hword y
  have hact (i) : Actual R (s.sys.col (l i)) u x (w i) := by
    rw [← hbit]
    exact h.reflect.actual hx hF hword hux _
  have hC (i) := (hact i).mono (C.incl _)
  have hbits (i) : Actual R (C.dom (l (g i))) u y (v i) := by
    by_cases h' : i = j
    · subst i; exact ⟨z, C.incl _ _ hz, hu'.trans hxz, hyz⟩
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq h'
    change e k = i at hk
    subst i
    have hi' : g (e k) ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ k)
    have he' : w (g (e k)) = v (e k) := congrFun he k
    rw [← he']
    rcases ha (e k) with ha|ha
    · rw [← he'] at ha
      exact Allowed.move (h.strict hc hx hu (h.reflect.reverse hx hf) hw hC hi') ha
    · obtain ⟨t, ht', h₁, h₂⟩ := hact (g (e k))
      exact ⟨t, C.incl _ _ ht', h₁, (ha _ ht').symm.trans h₂⟩
  obtain ⟨t, ht', ht''⟩ := hc.project h.reflect (h.inj.comp hg.injective) hu hy
    (h.reflect.reverse hy hf') (u := v) hbits
  have hle := (changes_sub (t ∘ l) hg).trans ((h.exact _).mp ⟨t, ht', rfl⟩)
  have heq : (t ∘ l) ∘ g = v := ht''
  rw [heq, changes_alt hv] at hle
  exact (Nat.lt_succ_self d).not_ge hle

end Anchor

/-! ## Allowed words on pairs of rows -/

section AllowedWords
open Function BinaryWord
universe u
variable {X : Type u} {R : X → X → Prop} {I : Type}
  {n m d : ℕ} {l : Fin (n + 1) → I} {x y : X}

def Modest (R : X → X → Prop) (D : Fin (m + 1) → X → Prop) (d : ℕ) (x y : X) :=
  ∀ w : Word m, (∀ i, Allowed R (D i) x y (w i)) → changes w ≤ d

theorem Modest.definable [Graph X] [Nonempty X] {A : Base X} {D : Fin (m + 1) → X → Prop}
    (hr : D₂ A R) (hd : ∀ i, NIPOrders.Cuts.D A (D i)) (d) : D₂ A (Modest R D d) :=
  NIPOrders.Cuts.D.all fun w => (NIPOrders.Cuts.D.all fun i => Allowed.d hr (hd i) (w i)).imp
    (NIPOrders.Cuts.D.const _ _)

theorem not_agree {P : X → Prop} : ¬ Agree R P x y ↔ ∃ e, Actual R P x y e := by
  simp only [Agree, not_forall, Actual]
  constructor
  · rintro ⟨z, hz, h⟩
    by_cases he : R x z
    · exact ⟨true, z, hz, by simp [he], by simp; tauto⟩
    · exact ⟨false, z, hz, by simp [he], by simp; tauto⟩
  · rintro ⟨_|_, z, hz, hx, hy⟩ <;> exact ⟨z, hz, by simp_all⟩

theorem alt_at (i : Fin (n + 1)) (e : Bool) :
    ∃ w : Word n, alternating w ∧ w i = e := by
  let w : Word n := fun j => decide (j.val % 2 = 0)
  have hw : alternating w := by intro j; simp [w]; omega
  by_cases h : w i = e
  · exact ⟨w, hw, h⟩
  · exact ⟨complement w, alternating_complement hw, by
      change (!w i) = e
      revert h; cases w i <;> cases e <;> decide⟩

/-- If at least one bit is actual, every set of d + 1 positions
contains a difference. -/
theorem few_equal {P : Fin (m + 1) → X → Prop}
    (hxy : ¬ ∀ i, Agree R (P i) x y)
    (h : ∀ g : Fin (d + 2) → Fin (m + 1), StrictMono g → ∀ j e, Actual R (P (g j)) x y e →
      (∀ i, i ≠ j → Agree R (P (g i)) x y) → False)
    (S : Finset (Fin (m + 1))) (hs : d + 1 ≤ S.card) : ∃ i ∈ S, ¬ Agree R (P i) x y := by
  classical
  obtain ⟨i, hi⟩ := not_forall.mp hxy
  obtain ⟨e, he⟩ := not_agree.mp hi
  by_contra! hn
  obtain ⟨T, ht, ht'⟩ := Finset.exists_subset_card_eq hs
  have hi' : i ∉ T := fun h => hi (hn i (ht h))
  let U := insert i T
  have hu : U.card = d + 2 := by simp [U, hi', ht']
  let a := U.orderIsoOfFin hu
  let g (i : Fin (d + 2)) := (a i).val
  let j := a.symm ⟨i, Finset.mem_insert_self _ _⟩
  have hj : g j = i := by simp [g, j]
  have hg : StrictMono g := fun _ _ h => a.strictMono h
  apply h g hg j e (hj.symm ▸ he)
  intro k hk
  have he' := Finset.mem_insert.mp (show g k ∈ U from (a k).property)
  exact hn _ (ht (he'.resolve_left (fun e => hk (hg.injective (e.trans hj.symm)))))

variable [Graph X] [Nonempty X] [Saturated X] [Finite I]
  {s : Stage I R} {C : Box s.base s.sys.col} {g : Fin (m + 1) → Fin (n + 1)}

theorem Tight.modest (h : Tight s l d) (hc : s.Safe C) (ht : Threshold R d)
    (hd : 0 < d) (hx : s.sys.row x) (hy : s.sys.row y)
    (hg : StrictMono g) (hroom : Spaced d (Finset.univ.image g)) (hlen : 2 * d + 2 ≤ m)
    (hxy : ¬ ∀ i, Agree R (s.sys.col (l (g i))) x y) :
    Modest R (fun i => C.dom (l (g i))) d x y := by
  classical
  intro w hw
  by_contra! hn
  obtain ⟨α, hα, _, ha⟩ := exists_alternating_subword_through w hn 0
  let S := (Finset.univ.image α)ᶜ
  have hs : d + 1 ≤ S.card := by
    simp only [S, Finset.card_compl, Finset.card_image_of_injective _ hα.injective,
      Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨i, hi, hneq⟩ := few_equal (P := fun i => s.sys.col (l (g i))) hxy (d := d)
    (fun β hβ j e he heq => by
      obtain ⟨v, hv, hv'⟩ := alt_at j e
      refine h.no_anchor hc ht hd hx hy (hg.comp hβ) (hroom.comp β) hv ?_ j
        (by rw [hv']; exact he)
      intro a
      by_cases h : a = j
      · subst a; rw [hv']; exact .inl (he.mono (C.incl _)).allowed
      · exact .inr (heq a h)) S hs
  obtain ⟨e, he⟩ := not_agree.mp hneq
  let v := update w i e
  have heq : v ∘ α = w ∘ α := funext fun j => update_of_ne
    (fun eq => Finset.mem_compl.mp hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, eq⟩)) _ _
  have hv : d < changes v := by
    have h' := changes_sub v hα
    rw [heq, changes_alt ha] at h'
    exact h'
  obtain ⟨β, hβ, ⟨j, hj⟩, hv'⟩ := exists_alternating_subword_through v hv i
  refine h.no_anchor hc ht hd hx hy (hg.comp hβ) (hroom.comp β) hv' ?_ j
    (by simpa [v, hj] using he)
  intro k
  left
  by_cases h' : β k = i
  · simpa [v, h'] using (he.mono (C.incl _)).allowed
  · simpa [v, h'] using hw (β k)

end AllowedWords

/-! ## A definable row neighborhood and an equivalence controlling allowed words -/

section Control
open Function BinaryWord
universe u
variable {X : Type u} [Graph X] {I : Type} {A : Base X}
  {R : X → X → Prop} {n m d : ℕ} {s : Stage I R} {l : Fin (n + 1) → I}

structure Control (A : Base X) (R : X → X → Prop) (d m : ℕ) where
  dom : X → Prop
  col : Fin (m + 1) → X → Prop
  eqv : X → X → Prop
  test : D₂ A R
  rows : D A dom
  cols : ∀ i, D A (col i)
  equiv : Equivalence eqv
  defined : D₂ A eqv
  limit : ∀ ⦃x y⦄, dom x → dom y → ¬ eqv x y → Modest R col d x y

structure Control.Covers (L : Control A R d m) (S : Sys I X) (a : Fin (m + 1) → I) : Prop where
  row : ∀ ⦃x⦄, S.row x → L.dom x
  col : ∀ i ⦃z⦄, S.col (a i) z → L.col i z
  equal : ∀ ⦃x y⦄, L.eqv x y → ∀ i, Agree R (S.col (a i)) x y

variable [Nonempty X] [Saturated X] [Finite I]

omit [Nonempty X] in
theorem restrict_agree {P Q : X → Prop} {G : X → X → Prop}
    (hr : D₂ A R) (hp : TD A P) (hq : TD A Q) (hg : D₂ A G)
    (h : ∀ x y, P x → P y → ¬ G x y → Agree R Q x y) :
    ∃ D' U, D A D' ∧ D A U ∧ (∀ x, P x → D' x) ∧ (∀ z, Q z → U z) ∧
      ∀ x y, D' x → D' y → ¬ G x y → Agree R U x y := by
  let F (i : Option Bool) := i.elim Q (fun _ => P)
  let g (i : Option Bool) (t : (X × X) × X) := i.elim t.2 (fun e => if e then t.1.2 else t.1.1)
  have hf (i) : TD A (F i) := by cases i; exact hq; exact hp
  have hs (i) : Sub A (g i) := by
    rcases i with _|(_|_)
    · exact Sub.snd _
    · exact (Sub.fst _).first
    · exact (Sub.fst _).second
  have hd : TD A (fun t : (X × X) × X =>
      ¬ G t.1.1 t.1.2 ∧ ¬ (R t.1.1 t.2 ↔ R t.1.2 t.2)) :=
    ((hg.not.comp (Sub.fst _)).and
      (((hr.comp ((Sub.fst _).first.pair (Sub.snd _))).iff
        (hr.comp ((Sub.fst _).second.pair (Sub.snd _)))).not)).td
  obtain ⟨C, hC⟩ := Box.shrink hd hf hs (by
    rintro ⟨⟨⟨x, y⟩, z⟩, ⟨he, hn⟩, ht⟩
    exact hn (h x y (ht (some false)) (ht (some true)) he z (ht none)))
  refine ⟨_, _, (C.d (some false)).and (C.d (some true)), C.d none,
    fun x hx => ⟨C.incl _ _ hx, C.incl _ _ hx⟩, C.incl none, fun x y hx hy he z hz => ?_⟩
  by_contra hn
  apply hC
  refine ⟨((x, y), z), ⟨he, hn⟩, ?_⟩
  rintro (_|(_|_))
  · exact hz
  · exact hx.1
  · exact hy.2

theorem Tight.control (h : Tight s l d) (ht : Threshold R d) (hd : 0 < d)
    {g : Fin (m + 1) → Fin (n + 1)} (hg : StrictMono g)
    (hroom : Spaced d (Finset.univ.image g)) (hlen : 2 * d + 2 ≤ m) :
    ∃ L : Control s.base R d m, L.Covers s.sys (l ∘ g) := by
  classical
  obtain ⟨C, hC⟩ := h.reflect.safe
  let U := fun i => C.dom (l (g i))
  have hu (i) : D s.base (U i) := C.d _
  have he (i) (x y) (hx : s.sys.row x) (hy : s.sys.row y) (hn : ¬ Modest R U d x y) :
      Agree R (s.sys.col (l (g i))) x y := by
    by_contra h'
    exact hn (h.modest hC ht hd hx hy hg hroom hlen (fun eq => h' (eq i)))
  choose W V hw hv hin hcol he' using fun i => restrict_agree s.test s.reg.row
    (s.reg.col (l (g i))) (Modest.definable s.test hu d) (he i)
  let E (x y : X) := ∀ i, Agree R (V i) x y
  have hE : Equivalence E := ⟨fun x i => (Agree.eqv _ _).refl x,
    fun h i => (Agree.eqv _ _).symm (h i), fun h h' i => (Agree.eqv _ _).trans (h i) (h' i)⟩
  have hdE : D₂ s.base E := D.all fun i => Agree.d s.test (hv i)
  let L : Control s.base R d m := ⟨fun x => ∀ i, W i x, U, E, s.test, D.all hw, hu, hE, hdE,
    fun _ _ hx hy hn => Classical.byContradiction fun ht =>
      hn (fun i => he' i _ _ (hx i) (hy i) ht)⟩
  exact ⟨L, fun _ hx i => hin i _ hx, fun _ _ hx => C.incl _ _ hx,
    fun _ _ he i z hz => he i z (hcol i z hz)⟩

end Control

end NIPOrders.Cuts
