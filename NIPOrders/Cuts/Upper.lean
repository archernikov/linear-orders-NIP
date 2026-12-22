module

public import NIPOrders.Cuts.Control

/-!
# Common bounds for prescribed trace comparisons

Space the chosen positions so that the signs on a small subset can still
be forced after losing a bounded number of other positions. Homogenize
a chain of separated rows and use its directions to obtain simultaneous
upper bounds for the prescribed comparisons in `Control.upper`.
-/

@[expose] public section
namespace NIPOrders.Cuts

/-! ## Prescriptions after deleting a bounded number of positions -/

section Wide
open Function BinaryWord
variable {r n m d k : ℕ} {g : Fin r → Fin (m + 1)} {T : Finset (Fin (m + 1))}

structure Wide (d : ℕ) (g : Fin r → Fin (m + 1)) : Prop where
  large : d + 1 + r ≤ m
  mono : StrictMono g
  front : ∀ i, d + 1 + (d + 1 + r) ≤ (g i).val
  gaps : ∀ ⦃i j⦄, i < j → (g i).val + 2 + (d + 1 + r) < (g j).val

theorem wide_list (d r) : ∃ (m : ℕ) (g : Fin r → Fin (m + 1)), 2 * d + 2 ≤ m ∧ Wide d g := by
  let step := 2 * d + r + 5
  let m := step * (r + 1)
  let g (i : Fin r) : Fin (m + 1) := ⟨step * (i.val + 1), Nat.lt_succ_of_le
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ i.isLt.le))⟩
  have hfront (i : Fin r) : step ≤ (g i).val := Nat.le_mul_of_pos_right _ (by omega)
  have hl : step ≤ m := Nat.le_mul_of_pos_right _ (by omega)
  have hgap {i j : Fin r} (h : i < j) : (g i).val + step ≤ (g j).val := by
    change step * (i.val + 1) + step ≤ step * (j.val + 1)
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (Nat.succ_le_succ h)
  refine ⟨m, g, by omega, by omega, ?_, ?_, ?_⟩
  · exact fun _ _ h => Fin.lt_def.mpr (by have := hgap h; omega)
  · exact fun i => by have := hfront i; omega
  · exact fun _ _ h => by have := hgap h; omega

theorem mono_lower {e : Fin (k + 1) → Fin (m + 1)} (he : StrictMono e)
    (i : Fin (k + 1)) : i.val ≤ (e i).val := by
  induction i using Fin.induction with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have h : (e i.castSucc).val < (e i.succ).val := he Fin.castSucc_lt_succ
    simp only [Fin.val_castSucc] at ih
    simpa using Nat.succ_le_of_lt (lt_of_le_of_lt ih h)

theorem mono_upper {e : Fin (k + 1) → Fin (m + 1)} (he : StrictMono e)
    (i : Fin (k + 1)) : (e i).val + k ≤ i.val + m := by
  have h : StrictMono (fun i => (e (Fin.rev i)).rev) :=
    fun _ _ h => Fin.rev_lt_rev.mpr (he (Fin.rev_lt_rev.mpr h))
  have hh := mono_lower h i.rev
  simp only [Fin.rev_rev, Fin.val_rev] at hh
  omega

theorem Wide.ranks (hw : Wide d g) {e : Fin (k + 1) → Fin (m + 1)}
    (he : StrictMono e) (hk : m ≤ k + (d + 1 + r))
    (S : Finset (Fin (k + 1))) (hs : ∀ i ∈ S, ∃ j, e i = g j) : Spaced d S := by
  constructor
  · intro i hi
    obtain ⟨j, hj⟩ := hs i hi
    have ht := mono_upper he i
    rw [hj] at ht
    have := hw.front j
    omega
  · intro i hi j hj h
    obtain ⟨u, hu⟩ := hs i hi
    obtain ⟨v, hv⟩ := hs j hj
    have h' := he h
    rw [hu, hv] at h'
    have ha := hw.gaps (hw.mono.lt_iff_lt.mp h')
    have hb := mono_lower he i
    have hc := mono_upper he j
    rw [hu] at hb; rw [hv] at hc
    omega

theorem enum_sub {K : Finset (Fin (m + 1))} (he : K.card = k + 1) (ht : T.card = n + 1)
    (h : K ⊆ T) :
    ∃ f : Fin (k + 1) → Fin (n + 1), StrictMono f ∧ T.orderEmbOfFin ht ∘ f = K.orderEmbOfFin he := by
  let e := K.orderIsoOfFin he
  let a := T.orderIsoOfFin ht
  let f (i) := a.symm ⟨(e i).val, h (e i).property⟩
  refine ⟨f, fun _ _ h => a.symm.strictMono (e.strictMono h), ?_⟩
  funext i
  exact congrArg Subtype.val (a.apply_symm_apply _)

end Wide

/-! ## Forcing specified answers from a co-large list of strict positions -/

section Lock
open Function BinaryWord
variable {r n m d k : ℕ} {g : Fin r → Fin (m + 1)} {K : Finset (Fin (m + 1))}

theorem Wide.size (hw : Wide d g) (hK : Kᶜ.card ≤ d + 1 + r) :
    ∃ k, K.card = k + 1 := by
  have he := Finset.card_le_univ K
  rw [Fintype.card_fin] at he
  rw [Finset.card_compl, Fintype.card_fin] at hK
  have := hw.large
  exact ⟨K.card - 1, by omega⟩

theorem Wide.lock (hw : Wide d g) (hK : Kᶜ.card ≤ d + 1 + r) (hk : K.card = k + 1)
    (H : Finset (Fin r)) (hH : H.card ≤ d + 1) (b : Fin r → Bool) :
    ∃ w : Word k, changes w ≤ d ∧ ∀ u : Word m, changes u ≤ d →
      u ∘ K.orderEmbOfFin hk = w → ∀ i ∈ H, u (g i) = b i := by
  classical
  let T := K ∪ H.image g
  have hsub : K ⊆ T := Finset.subset_union_left
  have hc : Tᶜ.card ≤ d + 1 + r :=
    by
      rw [Finset.card_compl] at hK ⊢
      exact (Nat.sub_le_sub_left (Finset.card_le_card hsub) _).trans hK
  obtain ⟨n, hn⟩ := hw.size hc
  have hlen : m ≤ n + (d + 1 + r) := by
    rw [Finset.card_compl, Fintype.card_fin, hn] at hc; omega
  let e := T.orderEmbOfFin hn
  let S := Finset.univ.filter (fun i => e i ∈ H.image g)
  have hsp : Spaced d S := hw.ranks e.strictMono hlen S (fun i hi => by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hi).2
    exact ⟨j, hj.symm⟩)
  have hs : S.card ≤ d + 1 := by
    have h : S.image e ⊆ H.image g := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      exact (Finset.mem_filter.mp hj).2
    rw [← Finset.card_image_of_injective S e.injective]
    exact (Finset.card_le_card h).trans (Finset.card_image_le.trans hH)
  let v := extend g b (fun _ => false)
  obtain ⟨w, hw', he⟩ := hsp.force hs (v ∘ e)
  obtain ⟨a, ha, ha'⟩ := enum_sub hk hn hsub
  refine ⟨w ∘ a, (changes_sub w ha).trans hw'.1, fun u hu hu' i hi => ?_⟩
  have heu : u ∘ e = w := by
    refine hw'.2 _ ((changes_sub u e.strictMono).trans hu) ?_
    intro j hj
    have he' : e j ∈ K := (Finset.mem_union.mp (show e j ∈ T from
      T.orderEmbOfFin_mem hn _)).resolve_right (fun h => hj (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, h⟩))
    obtain ⟨t, ht⟩ := (show e j ∈ Set.range (K.orderEmbOfFin hk) by
      rw [Finset.range_orderEmbOfFin]; exact he')
    have h' : a t = j := e.injective ((congrFun ha' t).trans ht)
    exact (congrArg u ht.symm).trans ((congrFun hu' t).trans (congrArg w h'))
  have hmem := Finset.mem_image_of_mem g hi
  obtain ⟨j, hj⟩ := (show g i ∈ Set.range e by
    unfold e; rw [Finset.range_orderEmbOfFin]; exact Finset.mem_union_right _ hmem)
  have hs' : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hj]; exact hmem⟩
  exact (congrArg u hj.symm).trans ((congrFun heu j).trans
    ((he j hs').trans ((congrArg v hj).trans (hw.mono.injective.extend_apply _ _ _))))

end Lock

/-! ## The number of positions allowing both bits -/

section Flexible
open Function BinaryWord
universe u
variable {X : Type u} {R : X → X → Prop} {x y : X} {d k m r : ℕ}
  {C : Fin (m + 1) → X → Prop} {g : Fin (k + 1) → Fin (m + 1)}

theorem Modest.sub (h : Modest R C d x y) (hg : StrictMono g) :
    Modest R (C ∘ g) d x y := by
  intro v hv
  obtain ⟨w, hw, he⟩ := extend_bits (p := fun i => Allowed R (C i) x y) (u := v)
    hg.injective (fun _ => Allowed.some_bit ..) hv
  rw [← he]
  exact (changes_sub w hg).trans (h w hw)

theorem Modest.no_alt (h : Modest R C d x y)
    {g : Fin (d + 2) → Fin (m + 1)} (hg : StrictMono g) {w : Word (d + 1)}
    (hw : alternating w) (he : ∀ i, Allowed R (C (g i)) x y (w i)) : False := by
  have ht := h.sub hg w he
  rw [changes_alt hw] at ht
  exact (Nat.lt_succ_self d).not_ge ht

theorem Modest.few (h : Modest R C d x y) (T : Finset (Fin (m + 1)))
    (ht : ∀ i ∈ T, ∀ b, Allowed R (C i) x y b) : T.card ≤ d + 1 := by
  by_contra! hn
  obtain ⟨S, hs, he⟩ := Finset.exists_subset_card_eq hn
  obtain ⟨v, hv, _⟩ := alt_at (0 : Fin (d + 2)) false
  exact h.no_alt (S.orderEmbOfFin he).strictMono hv (fun _ => ht _
    (hs (S.orderEmbOfFin_mem he _)) _)

/-- A restriction off the test position that forces an allowed bit there
forces retention of that answer. -/
theorem Modest.retain [Graph X] (h : Modest R C d x y)
    (hg : Injective g) {w : Word k} (hw : ∀ i, Actual R (C (g i)) x y (w i))
    {j : Fin (m + 1)} (hj : ∀ i, g i ≠ j)
    {e : Bool} (lock : ∀ v : Word m, changes v ≤ d → v ∘ g = w → v j = e) :
    Retain R (C j) e y x := by
  classical
  by_contra hn
  have he := (not_retain.mp hn).swap.allowed
  obtain ⟨v, hv, hvg⟩ := extend_bits (p := fun i => Allowed R (C i) x y) (u := w)
    hg (fun _ => Allowed.some_bit ..) (fun i => (hw i).allowed)
  have hd : changes (update v j (!e)) ≤ d := by
    apply h
    intro i
    by_cases h' : i = j
    · subst i; simpa using he
    · simpa [h'] using hv i
  have ht := lock _ hd (by
    funext i
    simp only [comp_apply, update_of_ne (hj i)]
    exact congrFun hvg i)
  simp at ht

end Flexible

/-! ## Homogeneous chains of trace inclusions -/

section Chains
open Function
universe u
variable {X : Type u} {Z : X → Prop} {S R : X → X → Prop} {m n d r : ℕ}

def Many (Z : X → Prop) (S : X → X → Prop) :=
  ∀ n, ∃ x : Fin n → X, (∀ i, Z (x i)) ∧ ∀ i j, i ≠ j → S (x i) (x j)

theorem Many.homogeneous {Y : Type*} [Finite Y] (h : Many Z S) (F : X → X → Y) :
    ∃ c, ∀ n, ∃ x : Fin n → X, (∀ i, Z (x i)) ∧ (∀ i j, i ≠ j → S (x i) (x j)) ∧
      ∀ i j, i < j → F (x i) (x j) = c := by
  let p (n) (c : Y) := ∃ x : Fin n → X, (∀ i, Z (x i)) ∧ (∀ i j, i ≠ j → S (x i) (x j)) ∧
      ∀ i j, i < j → F (x i) (x j) = c
  have down {i j} (e : i ≤ j) (c) (hj : p j c) : p i c := by
    obtain ⟨x, hx, hs, he⟩ := hj
    have hm := Fin.strictMono_castLE e
    exact ⟨x ∘ Fin.castLE e, fun _ => hx _, fun _ _ h => hs _ _ (hm.injective.ne h),
      fun _ _ h => he _ _ (hm h)⟩
  refine constant_of_directed (p := p) (fun i j => ⟨max i j, fun c e =>
    ⟨down (le_max_left ..) c e, down (le_max_right ..) c e⟩⟩) (fun n => ?_)
  obtain ⟨m, hm⟩ := finiteRamsey_increasing (C := Y) 2 n
  obtain ⟨x, hx, hs⟩ := h m
  obtain ⟨g, c, hg, he⟩ := hm (fun a => F (x (a 0)) (x (a 1)))
  refine ⟨c, x ∘ g, fun _ => hx _, fun _ _ h => hs _ _ (hg.injective.ne h), fun i j h => ?_⟩
  let f (a : Fin 2) := if a = 0 then i else j
  have hf : StrictMono f := by
    intro a b h'
    have ha : a = 0 := by omega
    have hb : b = 1 := by omega
    simpa [f, ha, hb] using h
  exact he f hf

variable [Graph X] {A : Base X} {L : Control A R d m} {g : Fin r → Fin (m + 1)}

/-- Outside the reserved entries, remove the few entries on which
both bits are allowed. -/
theorem Control.chain (L : Control A R d m) (h : Many Z S)
    (hZ : ∀ x, Z x → L.dom x) (hS : ∀ x y, S x y → ¬ L.eqv x y) (g : Fin r → Fin (m + 1)) :
    ∃ (K : Finset (Fin (m + 1))) (b : Fin (m + 1) → Bool), Kᶜ.card ≤ d + 1 + r ∧
      (∀ i ∈ K, ∀ j, i ≠ g j) ∧
      ∀ n, ∃ x : Fin n → X, (∀ i, Z (x i)) ∧ (∀ i j, i ≠ j → S (x i) (x j)) ∧
        ∀ i j, i < j → ∀ k ∈ K, StrictPart (Retain R (L.col k) (b k)) (x j) (x i) := by
  classical
  let F (x y : X) (i : Fin (m + 1)) (b : Bool) := decide (Allowed R (L.col i) x y b)
  obtain ⟨c, hc⟩ := h.homogeneous F
  let T := Finset.univ.filter (fun i => ∀ b, c i b = true)
  let K := (T ∪ Finset.univ.image g)ᶜ
  obtain ⟨y, hy, hs, he⟩ := hc 2
  have hco := he 0 1 (by decide)
  have hm := L.limit (hZ _ (hy 0)) (hZ _ (hy 1)) (hS _ _ (hs 0 1 (by decide)))
  have hf := hm.few T (by
    intro i hi b
    have hh := (Finset.mem_filter.mp hi).2 b
    rw [← hco] at hh
    exact of_decide_eq_true hh)
  have hcard : Kᶜ.card ≤ d + 1 + r := by
    unfold K
    rw [compl_compl]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add hf (Finset.card_image_le.trans (by simp)))
  have hout (i) (hi : i ∈ K) := Finset.mem_compl.mp hi
  choose b hb using fun i => Allowed.some_bit R (L.col i) (y 0) (y 1)
  refine ⟨K, b, hcard, fun i hi j e => hout i hi
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, e.symm⟩)), fun n => ?_⟩
  obtain ⟨x, hx, hx', hx''⟩ := hc n
  refine ⟨x, hx, hx', fun i j hij k hk => ?_⟩
  have hn : ¬ Allowed R (L.col k) (x i) (x j) (!b k) := by
    intro h'
    apply hout k hk
    apply Finset.mem_union_left
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, fun e => ?_⟩
    by_cases h : e = b k
    · rw [← hco, h]
      exact decide_eq_true (hb _)
    · have he : e = !b k := by revert h; cases e <;> cases b k <;> decide
      rw [← hx'' i j hij, he]
      exact decide_eq_true h'
  have he' := Classical.not_not.mp hn
  exact ⟨Retain.opp.mp he'.1, fun h => he'.2 (Retain.opp.mpr h)⟩

end Chains

/-! ## Turning chains into simultaneous half-graphs -/

section ChainSystem
open Function BinaryWord
universe u
variable {X : Type u} [Graph X] {A B : Base X} {R S : X → X → Prop}
  {Z : X → Prop} {d k m : ℕ} {g : Fin (k + 1) → Fin (m + 1)}

namespace Control
variable (L : Control A R d m)

def system (Z : X → Prop) (S : X → X → Prop) (g : Fin (k + 1) → Fin (m + 1)) :
    Sys (Fin (k + 1)) X := ⟨Z, L.col ∘ g, S⟩

theorem regular (h : A ≤ B) (hz : TD B Z) (hs : Separated B S) :
    (L.system Z S g).Regular B := ⟨hz, fun i => ((L.cols (g i)).mono h).td, hs⟩

theorem system_long {w : Word k}
    (h : ∀ n, ∃ x : Fin n → X, (∀ i, Z (x i)) ∧ (∀ i j, i ≠ j → S (x i) (x j)) ∧
      ∀ i j, i < j → ∀ l, StrictPart (Retain R (L.col (g l)) (w l)) (x j) (x i)) :
    (L.system Z S g).Long R := by
  refine ⟨w, fun n => ?_⟩
  obtain ⟨x, hx, hs, hc⟩ := h (2 * n)
  let u (i : Fin n) : Fin (2 * n) := ⟨2 * i.val, by omega⟩
  let v (i : Fin n) : Fin (2 * n) := ⟨2 * i.val + 1, by omega⟩
  have hu : StrictMono u := fun i j h => Fin.lt_def.mpr (by simp [u]; omega)
  have hv (i) : u i < v i := Fin.lt_def.mpr (by simp [u, v])
  have hb {i j} (h : i < j) : v i < u j :=
    Fin.lt_def.mpr (by simp only [u, v]; omega)
  choose c hmem h₁ h₂ using fun l i => (strict_iff.mp (hc _ _ (hv i) l)).1
  refine ⟨⟨x ∘ u, c, fun _ => hx _, hmem, fun _ _ h => hs _ _ (hu.injective.ne h), ?_, ?_⟩⟩
  · intro l i j h
    exact (hc _ _ (hu h) l).1 _ (hmem l j) (h₁ l j)
  · intro l i j h
    have he := (Retain.opp.mpr (hc _ _ (hb h) l).1) (c l j) (hmem l j) (by simpa using h₂ l j)
    simpa [Sys.diagram, comp_apply] using he

theorem system_bound (hZ : ∀ x, Z x → L.dom x) (hS : ∀ x y, S x y → ¬ L.eqv x y)
    (hg : StrictMono g) {w : Word k} (hw : (L.system Z S g).Dir R w) :
    changes w ≤ d := by
  obtain ⟨a⟩ := hw 3
  have hm := L.limit (hZ _ (a.mem_rows 0)) (hZ _ (a.mem_rows 2))
    (hS _ _ (a.separated 0 2 (by decide)))
  apply hm.sub hg w
  intro i
  exact Actual.allowed ⟨_, a.mem_cols i 1, a.above i 0 1 (by decide), a.below i 2 1 (by decide)⟩

theorem stage_exact [Nonempty X] [Saturated X]
    (ht : Threshold R d) (hZ : ∀ x, Z x → L.dom x) (hS : ∀ x y, S x y → ¬ L.eqv x y)
    (hg : StrictMono g) {s : Stage (Fin (k + 1)) R} (hle : s.sys ≤ L.system Z S g) :
    ∀ w, changes w ≤ d → s.sys.Dir R w := by
  have he : ∀ w, s.sys.Proj R id w → changes w ≤ d := by
    rintro _ ⟨w, hw, rfl⟩
    exact L.system_bound hZ hS hg (hw.mono hle)
  intro w hw
  obtain ⟨u, hu, rfl⟩ := (ht.exact_if s injective_id he w).mpr hw
  exact hu

end Control

end ChainSystem

/-! ## Common upper bounds for signed trace inclusions -/

section Upper
open Function BinaryWord
universe u
variable {X : Type u} [Graph X] [Nonempty X] [Saturated X]
  {A B : Base X} {R S : X → X → Prop} {I : Type} [Finite I] {s : Stage I R}
  {x y : X} {Z : X → Prop} {d k m r : ℕ} {g : Fin r → Fin (m + 1)}

theorem Stage.Reflecting.above_two (hs : s.Reflecting)
    (hx : s.sys.row x) (hy : s.sys.row y) {w : I → Bool} (hw : s.sys.Dir R w) :
    ∃ u, s.sys.row u ∧ ∀ v, v = x ∨ v = y → s.sys.sep u v ∧ s.sys.Acts R u v w := by
  obtain ⟨F, hF, hv⟩ := hs.co hw
  obtain ⟨u, hu⟩ := Follows.realize F (s.base.add (x, y))
  refine ⟨u, hF.mem hs.row (s.base.le_add _) hu, fun v e => ?_⟩
  have h₁ : s.sys.row v := e.elim (fun h => h.symm ▸ hx) (fun h => h.symm ▸ hy)
  have h₂ : s.base.add v ≤ s.base.add (x, y) := by
    rcases e with rfl|rfl
    · exact (s.base.extend_pair v y).1
    · exact (s.base.extend_pair x v).2
  exact ⟨hs.sep h₁ ((hu.mono h₂).fs hF.based), hs.actual h₁ hF hv (hu.mono h₂)⟩

def Upper (R : X → X → Prop) (C : Fin r → X → Prop) (d : ℕ)
    (Z : X → Prop) (x y : X) :=
  ∀ (H : Finset (Fin r)) (b : Fin r → Bool), H.card ≤ d + 1 →
    ∃ u, Z u ∧ ∀ i ∈ H, Retain R (C i) (b i) x u ∧ Retain R (C i) (b i) y u

theorem Upper.closed {C : Fin r → X → Prop} (hr : D₂ A R)
    (hc : ∀ i, D A (C i)) (hz : TD A Z) (d : ℕ) : TD₂ A (Upper R C d Z) := by
  refine TD.all fun H => TD.all fun b => TD.guard (TD.ex ?_) _
  have t : Sub A (fun t : (X × X) × X => t) := Sub.refl _
  exact (hz.comp t.second).and (TD.all fun i => TD.guard
    ((((Retain.d hr (hc i) (b i)).comp (t.first.first.pair t.second)).and
      ((Retain.d hr (hc i) (b i)).comp (t.first.second.pair t.second))).td) _)

namespace Control
variable {L : Control A R d m}

theorem upper (L : Control A R d m) (ht : Threshold R d) (hg : Wide d g)
    (hab : A ≤ B) (hz : TD B Z) (hs : Separated B S) (h : Many Z S)
    (hZ : ∀ x, Z x → L.dom x) (hS : ∀ x y, S x y → ¬ L.eqv x y) :
    ∃ x y, Z x ∧ Z y ∧ S x y ∧ Upper R (L.col ∘ g) d Z x y := by
  obtain ⟨K, b, hK, hout, hc⟩ := L.chain h hZ hS g
  obtain ⟨k, hk⟩ := hg.size hK
  let e := K.orderEmbOfFin hk
  have mem (i) : e i ∈ K := K.orderEmbOfFin_mem hk i
  have hl : (L.system Z S e).Long R := by
    apply L.system_long (w := b ∘ e)
    intro n
    obtain ⟨x, hx, he, hc'⟩ := hc n
    exact ⟨x, hx, he, fun i j e' l => hc' i j e' _ (mem l)⟩
  let t : Stage (Fin (k + 1)) R := ⟨B, L.system Z S e, L.test.mono hab, L.regular hab hz hs, hl⟩
  obtain ⟨s, hst, hr⟩ := t.exists_reflecting
  have hle : s.sys ≤ L.system Z S e := hst.2
  obtain ⟨w, ⟨a⟩⟩ := s.long.draw 2
  let x := a.row 0
  let y := a.row 1
  have hx : s.sys.row x := a.mem_rows _
  have hy : s.sys.row y := a.mem_rows _
  refine ⟨x, y, Sys.row_of_le hle hx, Sys.row_of_le hle hy,
    Sys.sep_of_le hle (a.separated 0 1 (by decide)), fun H ε hε => ?_⟩
  obtain ⟨w', hw, hlock⟩ := hg.lock hK hk H hε ε
  have hdir := L.stage_exact ht hZ hS e.strictMono hle _ hw
  obtain ⟨u, hu, he⟩ := hr.above_two hx hy hdir
  have hz' : Z u := Sys.row_of_le hle hu
  have hr' (v) (hv : s.sys.row v) (hv' : v = x ∨ v = y) (i) (hi : i ∈ H) :
      Retain R (L.col (g i)) (ε i) v u := by
    obtain ⟨hsep, hbit⟩ := he v hv'
    have hm := L.limit (hZ _ hz') (hZ _ (Sys.row_of_le hle hv))
      (hS _ _ (Sys.sep_of_le hle hsep))
    exact hm.retain e.injective (w := w') (fun j => (hbit j).mono
      (fun _ h => Sys.col_of_le hle j h)) (fun j => hout _ (mem j) i)
      (fun v hv he => hlock v hv he i hi)
  exact ⟨u, hz', fun i hi =>
    ⟨hr' x hx (.inl rfl) i hi, hr' y hy (.inr rfl) i hi⟩⟩

end Control

end Upper

end NIPOrders.Cuts
