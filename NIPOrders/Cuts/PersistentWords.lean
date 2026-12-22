module

public import NIPOrders.Cuts.Rectangles
public import NIPOrders.Alternation
public import NIPOrders.ProjectionLimits

/-!
# Persistent projections and the least alternation gap

A projection is stable when refinements, including the addition of
auxiliary entries, preserve its words. Homogeneous limits of sections
reduce the first omission to one list. The resulting `threshold_exists`
sets the number of changes used in the rest of the proof.
-/

@[expose] public section
namespace NIPOrders.Cuts

/-! ## Persistent projections with auxiliary entries -/

section Persistence
open Set Function DirectionSystems
universe u
variable {X : Type u} [Graph X] {I J K L M : Type} {R : X → X → Prop}

namespace Stage

/-- A refinement can also introduce additional column lists. -/
structure Refines (s : Stage I R) (t : Stage J R) (g : I → J) : Prop where
  inj : Injective g
  base : s.base ≤ t.base
  le : t.sys.copy g ≤ s.sys

variable {s : Stage I R} {t : Stage J R} {a : Stage K R}
  {f : L → I} {g : I → J} {e : J → K}

theorem Refines.trans (h : s.Refines t g) (k : t.Refines a e) :
    s.Refines a (e ∘ g) :=
  ⟨k.inj.comp h.inj, h.base.trans k.base, (Sys.copy_le k.le g).trans h.le⟩

theorem Refines.of_le {s' : Stage I R} (h : s ≤ s') : s.Refines s' id :=
  ⟨injective_id, h.1, h.2⟩

theorem Refines.dir (h : s.Refines t g) {v : J → Bool} (hv : t.sys.Dir R v) :
    s.sys.Dir R (v ∘ g) := (hv.copy g).mono h.le

theorem Refines.proj (h : s.Refines t g) {u : L → Bool} (hu : t.sys.Proj R (g ∘ f) u) :
    s.sys.Proj R f u := by
  obtain ⟨v, hv, rfl⟩ := hu
  exact ⟨_, h.dir hv, rfl⟩

def Stable (s : Stage I R) (f : L → I) :=
  ∀ ⦃J : Type⦄ [Finite J] (t : Stage J R) (g : I → J), s.Refines t g →
    ∀ u, s.sys.Proj R f u → t.sys.Proj R (g ∘ f) u

theorem Stable.eq [Finite J] (h : s.Stable f) (hle : s.Refines t g) {u : L → Bool} :
    t.sys.Proj R (g ∘ f) u ↔ s.sys.Proj R f u :=
  ⟨hle.proj, h t g hle u⟩

theorem Stable.up (h : s.Stable f) (hle : s.Refines t g) : t.Stable (g ∘ f) := by
  intro K _ a e ha u hu
  exact h a (e ∘ g) (hle.trans ha) u (hle.proj hu)

theorem Stable.sub (h : s.Stable f) (k : M → L) : s.Stable (f ∘ k) := by
  rintro J _ t g hle _ ⟨w, hw, rfl⟩
  exact (h t g hle (w ∘ f) ⟨w, hw, rfl⟩).sub k

/-- Minimize the projection, allowing an arbitrary finite number of
auxiliary entries. -/
theorem persistent [Finite I] [Finite L] (s : Stage I R) (f : L → I) :
    ∃ (J : Type) (_ : Finite J) (t : Stage J R) (g : I → J), s.Refines t g ∧ t.Stable (g ∘ f) := by
  classical
  let := Fintype.ofFinite L
  let p (n : ℕ) := ∃ (J : Type) (_ : Finite J) (t : Stage J R) (g : I → J),
    s.Refines t g ∧ (projected (t.sys.diagram R) (g ∘ f)).card = n
  have he : ∃ n, p n :=
    ⟨_, I, inferInstance, s, id, Refines.of_le le_rfl, rfl⟩
  obtain ⟨J, hJ, t, g, hg, hc⟩ := Nat.find_spec he
  refine ⟨J, hJ, t, g, hg, ?_⟩
  intro K hK a e ha u hu
  have hle : projected (a.sys.diagram R) (e ∘ (g ∘ f)) ⊆ projected (t.sys.diagram R) (g ∘ f) :=
    fun _ h => mem_projected.mpr (ha.proj (mem_projected.mp h))
  have hn := Nat.find_min' he (show p (projected (a.sys.diagram R) (e ∘ (g ∘ f))).card from
    ⟨K, hK, a, e ∘ g, hg.trans ha, rfl⟩)
  have hEq := Finset.eq_of_subset_of_card_le hle (hc ▸ hn)
  apply mem_projected.mp
  rw [hEq]
  exact mem_projected.mpr hu

theorem stable_reflection [Saturated X] [Nonempty X] [Finite I] [Finite L]
    (s : Stage I R) (f : L → I) :
    ∃ (J : Type) (_ : Finite J) (t : Stage J R) (g : I → J),
      s.Refines t g ∧ t.Stable (g ∘ f) ∧ t.Reflecting := by
  obtain ⟨J, hJ, t, g, hg, ht⟩ := s.persistent f
  obtain ⟨a, ha, he⟩ := t.exists_reflecting
  exact ⟨J, hJ, a, g, hg.trans (.of_le ha), ht.up (.of_le ha), he⟩

def copy (s : Stage I R) (g : J → I) : Stage J R :=
  ⟨s.base, s.sys.copy g, s.test, s.reg.copy g, s.long.copy g⟩

theorem copy_rep {g : J → I} {f : I → J} (h : LeftInverse g f) (s : Stage I R) :
    s.Refines (s.copy g) f :=
  ⟨h.injective, le_rfl, ⟨fun _ => id, fun i _ hx => by
    change s.sys.col (g (f i)) _ at hx
    rwa [h i] at hx, fun _ _ => id⟩⟩
end Stage

/-- A projected set of words unchanged by all further refinements. -/
def Robust (R : X → X → Prop) (V : Set (L → Bool)) : Prop :=
  ∃ (I : Type) (_ : Finite I) (s : Stage I R) (f : L → I),
    Injective f ∧ s.Stable f ∧ ∀ w, w ∈ V ↔ s.sys.Proj R f w

namespace Robust
variable {V : Set (L → Bool)}

theorem reflect [Saturated X] [Nonempty X] (h : Robust R V) :
    ∃ (I : Type) (_ : Finite I) (s : Stage I R) (f : L → I),
      Injective f ∧ s.Stable f ∧ (∀ w, w ∈ V ↔ s.sys.Proj R f w) ∧ s.Reflecting := by
  obtain ⟨I, hI, s, f, hf, hs, hv⟩ := h
  obtain ⟨t, ht, he⟩ := s.exists_reflecting
  exact ⟨I, hI, t, f, hf, hs.up (.of_le ht), fun w => (hv w).trans (hs.eq (.of_le ht)).symm, he⟩

theorem nonempty (h : Robust R V) : V.Nonempty := by
  obtain ⟨I, hI, s, f, hf, hs, hv⟩ := h
  obtain ⟨w, hw⟩ := s.long
  exact ⟨_, (hv _).mpr ⟨w, hw, rfl⟩⟩

theorem flip (h : Robust R V) {w} (hw : w ∈ V) : (fun i => !w i) ∈ V := by
  obtain ⟨I, hI, s, f, hf, hs, hv⟩ := h
  exact (hv _).mpr ((hv w).mp hw).flip

theorem sub (h : Robust R V) {g : M → L} (hg : Injective g) {W : Set (M → Bool)}
    (e : ∀ u, u ∈ W ↔ ∃ w ∈ V, w ∘ g = u) : Robust R W := by
  obtain ⟨I, hI, s, f, hf, hs, hv⟩ := h
  refine ⟨I, hI, s, f ∘ g, hf.comp hg, hs.sub g, fun u => (e u).trans ?_⟩
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ((hv w).mp hw).sub g
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w ∘ f, (hv _).mpr ⟨w, hw, rfl⟩, rfl⟩

theorem bounded [Nonempty X] [Saturated X] {n : ℕ} {V : Set (Fin n → Bool)}
    (h : Robust R V) (hq : ¬ Shatters R n) : V ≠ univ := by
  obtain ⟨I, hI, s, f, hf, hs, hv, he⟩ := h.reflect
  choose c hc using fun i => (he.col (f i)).exists_mem
  intro hall
  classical
  refine hq ⟨c, fun t => ?_⟩
  let w (i : Fin n) := decide (i ∈ t)
  have hw : w ∈ V := hall.symm ▸ mem_univ _
  obtain ⟨a, _, ha⟩ := (he.project_iff hf).mp ((hv w).mp hw) c hc
  exact ⟨a, fun i => by simpa [w] using ha i⟩

theorem exists_robust [Finite I] [Finite L] (s : Stage I R) {f : L → I} (hf : Injective f) :
    ∃ V : Set (L → Bool), Robust R V := by
  obtain ⟨J, hJ, t, g, hg, ht⟩ := s.persistent f
  exact ⟨_, J, hJ, t, g ∘ f, hg.inj.comp hf, ht, fun _ => Iff.rfl⟩

end Robust

end Persistence

/-! ## Fixing exterior letters and projecting onto sublists -/

section Sections
open Set Function
universe u
variable {X : Type u} [Graph X] {I J K L M H : Type} {R : X → X → Prop}
  {V : Set (I → Bool)} {U : Set (J → Bool)}

scoped instance (priority := low) finiteSum [Finite I] [Finite J] : Finite (I ⊕ J) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  infer_instance

def Section (R : X → X → Prop) (U : Set (I → Bool)) : Prop :=
  ∃ (H : Type) (_ : Finite H) (v : H → Bool) (V : Set (I ⊕ H → Bool)),
    Robust R V ∧ ∀ u, u ∈ U ↔ Sum.elim u v ∈ V

theorem sum_inj {f : I → L} {g : J → L} (hf : Injective f) (hg : Injective g)
    (hd : ∀ i j, f i ≠ g j) : Injective (Sum.elim f g) := by
  rintro (a|a) (b|b) h
  · exact congrArg Sum.inl (hf h)
  · exact (hd _ _ h).elim
  · exact (hd _ _ h.symm).elim
  · exact congrArg Sum.inr (hg h)

theorem Robust.sectioned (hv : Robust R V) : Section R V := by
  let g := Sum.elim (id : I → I) (Empty.elim : Empty → I)
  have hg : Injective g := sum_inj injective_id (fun a => a.elim) (fun _ j => j.elim)
  let W := (fun w => w ∘ g) '' V
  refine ⟨Empty, inferInstance, Empty.elim, W, hv.sub hg (fun _ => Iff.rfl), fun u => ?_⟩
  constructor
  · intro hu
    refine ⟨u, hu, ?_⟩
    funext i; cases i with
    | inl => rfl
    | inr e => exact e.elim
  · rintro ⟨w, hw, e⟩
    have h : w = u := funext fun i => congrFun e (Sum.inl i)
    exact h ▸ hw

namespace Section

theorem sub (hv : Section R V) {f : J → I} (hf : Injective f)
    (e : ∀ u, u ∈ U ↔ ∃ v ∈ V, v ∘ f = u) : Section R U := by
  obtain ⟨H, hH, w, W, hw, he⟩ := hv
  let g : J ⊕ H → I ⊕ H := Sum.map f id
  have hg : Injective g :=
    sum_inj (f := fun j => Sum.inl (f j)) (g := Sum.inr) (Sum.inl_injective.comp hf)
      Sum.inr_injective (fun _ _ h => nomatch h)
  let W' := (fun w => w ∘ g) '' W
  refine ⟨H, hH, w, W', hw.sub hg (fun _ => Iff.rfl), fun u => (e u).trans ?_⟩
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨_, (he _).mp hv, by funext j; cases j <;> rfl⟩
  · rintro ⟨v, hv, eq⟩
    refine ⟨v ∘ Sum.inl, (he _).mpr ?_, funext fun j => congrFun eq (Sum.inl j)⟩
    have h : Sum.elim (v ∘ Sum.inl) w = v := by
      funext j
      cases j with
      | inl => rfl
      | inr j => exact (congrFun eq (Sum.inr j)).symm
    rwa [h]

theorem fix [Finite K] {W : Set (J ⊕ K → Bool)} (h : Section R W) (b : K → Bool)
    (e : ∀ u, u ∈ U ↔ Sum.elim u b ∈ W) : Section R U := by
  obtain ⟨H, hH, w, V, hv, he⟩ := h
  let g : J ⊕ (K ⊕ H) ≃ (J ⊕ K) ⊕ H := (Equiv.sumAssoc _ _ _).symm
  let V' := (fun w => w ∘ g) '' V
  refine ⟨K ⊕ H, inferInstance, Sum.elim b w, V', hv.sub g.injective (fun _ => Iff.rfl),
    fun u => ((e u).trans (he _)).trans ?_⟩
  have heq : Sum.elim (Sum.elim u b) w ∘ g = Sum.elim u (Sum.elim b w) := by
    funext j; rcases j with _|_|_ <;> rfl
  constructor
  · exact fun h => ⟨_, h, heq⟩
  · rintro ⟨v, hv', eq⟩
    have ev : v = Sum.elim (Sum.elim u b) w := funext fun z => by
      obtain ⟨j, rfl⟩ := g.surjective z
      exact congrFun (eq.trans heq.symm) j
    exact ev ▸ hv'

theorem freeze [Finite K] (h : Section R V) {f : J → I} {g : K → I} (b : K → Bool)
    (hf : Injective f) (hg : Injective g) (hd : ∀ i j, f i ≠ g j)
    (e : ∀ u, u ∈ U ↔ ∃ v ∈ V, v ∘ f = u ∧ v ∘ g = b) : Section R U := by
  let V' := (fun w => w ∘ Sum.elim f g) '' V
  have hv : Section R V' := h.sub (sum_inj hf hg hd) (fun _ => Iff.rfl)
  apply hv.fix b
  intro u
  rw [e]
  constructor
  · rintro ⟨w, hw, he, he'⟩
    refine ⟨w, hw, ?_⟩
    funext j; cases j with
    | inl j => exact congrFun he j
    | inr j => exact congrFun he' j
  · rintro ⟨w, hw, he⟩
    exact ⟨w, hw, funext fun j => congrFun he (Sum.inl j), funext fun j => congrFun he (Sum.inr j)⟩

theorem extend [Finite K] (h : Section R V) {e : J ⊕ K ≃ I} (b : K → Bool)
    (he : ∀ u, u ∈ U ↔ (Sum.elim u b) ∘ e.symm ∈ V) : Section R U := by
  let W := {w | w ∘ e.symm ∈ V}
  have hw : Section R W := by
    apply h.sub e.injective
    intro w
    constructor
    · exact fun h => ⟨_, h, by simp [comp_def]⟩
    · rintro ⟨v, hv, rfl⟩
      change _ ∘ _ ∈ V
      simpa [comp_def] using hv
  exact hw.fix b he

end Section

end Sections

/-! ## The least limiting length and sections with exactly d changes -/

section Threshold
open Set Function List SuffixSections
universe u
variable {X : Type u} [Graph X] {R : X → X → Prop} {W : Language}
  {k n d : ℕ}

def smallWords (d n : ℕ) : Set (BinaryWord.Word n) :=
  {w | BinaryWord.changes w ≤ d}

/-- A one-list limit. Every length is a section and every word can
be extended on the left. -/
structure FromSections (R : X → X → Prop) (W : Language) : Prop where
  sections : ∀ n, Section R {w : Fin n → Bool | W.word (ofFn w)}
  extend : ∀ s, W.word s → ∀ n, ∃ w : Fin n → Bool, W.word (ofFn w ++ s)

def freezeSuffix (W : Language) (s : List Bool) : Language where
  word w := W.word (w ++ s)
  close h := W.close (h.append (Sublist.refl _))

theorem ofFn_sum {m : ℕ} (a : Fin n → Bool) (b : Fin m → Bool) :
    ofFn (Sum.elim a b ∘ finSumFinEquiv.symm) = ofFn a ++ ofFn b := by
  let e := (finSumFinEquiv (m := n) (n := m))
  have h₁ : (fun i : Fin n => Sum.elim a b (e.symm (i.castAdd m))) = a := by
    funext i
    rw [← finSumFinEquiv_apply_left]
    exact congrArg (Sum.elim a b) (e.symm_apply_apply (Sum.inl i))
  have h₂ : (fun j : Fin m => Sum.elim a b (e.symm (Fin.natAdd n j))) = b := by
    funext j
    rw [← finSumFinEquiv_apply_right]
    exact congrArg (Sum.elim a b) (e.symm_apply_apply (Sum.inr j))
  rw [ofFn_add]
  exact congrArg₂ List.append (congrArg ofFn h₁) (congrArg ofFn h₂)

theorem FromSections.suffix (h : FromSections R W) (s : List Bool) :
    FromSections R (freezeSuffix W s) := by
  constructor
  · intro n
    apply (h.sections (n + s.length)).extend (e := finSumFinEquiv) s.get
    intro u
    change W.word (ofFn u ++ s) ↔ W.word _
    rw [ofFn_sum, ofFn_get]
  · intro t ht n
    obtain ⟨w, hw⟩ := h.extend (t ++ s) ht n
    exact ⟨w, by simpa only [freezeSuffix, List.append_assoc] using hw⟩

theorem FromSections.grow_zero (h : FromSections R W) (hb : Both W 0 []) :
    ∃ b, Thick W (finish b 1) [] := by
  classical
  have hn : W.word [] := by simpa [finish, spread] using hb false 1
  by_contra! he
  have small (b : Bool) : ∃ m, ¬ W.word (replicate m b) := by
    by_contra! hx
    exact he b (fun n => by simpa [finish] using hx n)
  obtain ⟨m, hm⟩ := small false
  obtain ⟨n, hn'⟩ := small true
  obtain ⟨w, hw⟩ := h.extend _ hn (m + n)
  rw [append_nil] at hw
  have hf : (ofFn w).count false < m :=
    lt_of_not_ge fun h => hm (W.close (same_letters _ _ _ h) hw)
  have ht : (ofFn w).count true < n :=
    lt_of_not_ge fun h => hn' (W.close (same_letters _ _ _ h) hw)
  have hlen := count_false_true (ofFn w)
  rw [length_ofFn] at hlen
  omega

def Gap (R : X → X → Prop) (k : ℕ) : Prop :=
  ∃ W, FromSections R W ∧ Both W k [] ∧ ∀ b, ¬ Thick W (finish b (k + 1)) []

structure Threshold (R : X → X → Prop) (d : ℕ) : Prop where
  grow : ∀ {W : Language}, FromSections R W → ∀ k, k ≤ d →
    Both W k [] → ∃ b, Thick W (finish b (k + 1)) []
  exact_section : ∀ n, Section R (smallWords d n)

theorem Threshold.of_gap (hex : ∃ k, Gap R k) : ∃ d, Threshold R d := by
  classical
  let h := Nat.find hex
  obtain ⟨W, hw, hb, hf⟩ := Nat.find_spec hex
  have hpos : 0 < h := by
    by_contra! hn
    have he : Nat.find hex = 0 := Nat.eq_zero_of_le_zero hn
    rw [he] at hb hf
    obtain ⟨b, h⟩ := hw.grow_zero hb
    exact hf b h
  have grow {V : Language} (hv : FromSections R V) (k : ℕ) (hk : k < h)
      (hb : Both V k []) : ∃ b, Thick V (finish b (k + 1)) [] := by
    by_contra! hn
    exact Nat.find_min hex hk ⟨V, hv, hb, hn⟩
  have hmin (k : ℕ) (hk : k < h) (s : List Bool) (he : Both W k s) :
      ∃ b, Thick W (finish b (k + 1)) s := by
    obtain ⟨b, h⟩ := grow (hw.suffix s) k hk
      (fun b n => by simpa only [freezeSuffix, append_nil] using he b n)
    exact ⟨b, fun n => by simpa only [freezeSuffix, append_nil] using h n⟩
  obtain ⟨q, hq⟩ := exists_section_iff_changes_lt W hpos hb hf hmin
  refine ⟨h - 1, fun hv k hk => grow hv k (by omega), fun n => ?_⟩
  have he : smallWords (h - 1) n =
      {w : Fin (n + 1) → Bool | (freezeSuffix W (q ++ [])).word (ofFn w)} := by
    ext w
    change BinaryWord.changes w ≤ h - 1 ↔ W.word _
    rw [hq]
    omega
  rw [he]
  exact (hw.suffix _).sections _

end Threshold

/-! ## Homogeneous limits of simultaneous lists -/

section Profiles
open Set Function List Filter ProjectionLimits
universe u
variable {X : Type u} [Graph X] {R : X → X → Prop} {I : Type} {r : ℕ}

abbrev Slots {I : Type} (k : I → ℕ) := Σ i, Fin (k i)
abbrev Uniform (I : Type) (n : ℕ) := Word (I := I) (fun _ => n)

def unroll {k : I → ℕ} (V : Set (Word k)) : Set (Slots k → Bool) :=
  {v | (fun i j => v ⟨i, j⟩) ∈ V}

def pack {k : I → ℕ} (w : Word k) (t : Slots k) := w t.1 t.2

theorem mem_unroll {k : I → ℕ} {V : Set (Word k)} {w : Word k} :
    pack w ∈ unroll V ↔ w ∈ V := Iff.rfl

theorem Section.project {k l : I → ℕ} {V : Set (Word l)}
    (h : Section R (unroll V)) (e : ∀ i, Fin (k i) ↪o Fin (l i)) :
    Section R (unroll (ProjectionLimits.project V e)) := by
  let g (t : Slots k) : Slots l := ⟨t.1, e t.1 t.2⟩
  have hg : Injective g := by
    rintro ⟨i, a⟩ ⟨j, b⟩ he
    have h : i = j := congrArg Sigma.fst he
    subst j
    have : e i a = e i b := eq_of_heq (Sigma.mk.inj he).2
    rw [(e i).injective this]
  apply h.sub hg
  intro w
  constructor
  · rintro ⟨v, hv, he⟩
    exact ⟨pack v, hv, funext fun ⟨i, j⟩ => congrFun (congrFun he i) j⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨_, hv, rfl⟩

/-- Each individual projection of the limit is realized on a sublist
in one of the original systems. -/
theorem sample_limit (W : (N : ℕ) → Set (Uniform (Fin r) N))
    (hne : ∀ n, (W n).Nonempty) :
    ∃ D : Stabilized (Fin r), ∀ k : Fin r → ℕ,
      ∃ (N : ℕ) (f : ∀ i, Fin (k i) ↪o Fin N), project (W N) f = D.limit k := by
  classical
  choose N f hf using thin_finite_families W
  let V (m : ℕ) := project (W (N m)) (f m)
  have hhom (k : Fin r → ℕ) : ∀ᶠ m in atTop, ∀ e g : ∀ i, Fin (k i) ↪o Fin m,
      project (V m) e = project (V m) g := by
    obtain ⟨b, hb⟩ := profile_bounded k
    exact (eventually_ge_atTop b).mono (fun m hm e g => hf m k
      (fun i => (hb i).trans hm) e g)
  let D := stabilize V (fun m => (hne _).image _) hhom
  refine ⟨D, fun k => ?_⟩
  let := D.sampling_neBot
  obtain ⟨b, hb⟩ := profile_bounded k
  obtain ⟨m, hm, he⟩ := ((D.stable k).and ((eventually_ge_atTop b).filter_mono
    D.sampling_le_atTop)).exists
  let e (i) := finInitialEmbedding ((hb i).trans he)
  exact ⟨N m, _, (project_project (W (N m)) e (f m)).symm.trans (hm e)⟩

namespace Profiles
open scoped Classical
variable {D : Stabilized I} {l l' : I → List Bool}

def accepts (D : Stabilized I) (l : I → List Bool) :=
  (fun i => (l i).get) ∈ D.limit (fun i => (l i).length)

theorem accepts_iff {k : I → ℕ} (D : Stabilized I) (v : Word k) :
    accepts D (fun i => ofFn (v i)) ↔ v ∈ D.limit k := by
  let k' := fun i => (ofFn (v i)).length
  have e : k' = k := funext fun _ => length_ofFn
  have h (a : I → ℕ) (he : a = k) :
      (fun i j => v i (Fin.cast (congrFun he i) j)) ∈ D.limit a ↔ v ∈ D.limit k := by
    subst a; rfl
  have hf : (fun i => (ofFn (v i)).get) =
      (fun i (j : Fin (k' i)) => v i (Fin.cast (congrFun e i) j)) :=
    funext fun i => funext fun j => get_ofFn _ j
  unfold accepts
  rw [hf]
  exact h k' e

variable [Fintype I]

theorem accepts.sub (h : accepts D l) (hs : ∀ i, l' i <+ l i) : accepts D l' := by
  choose e he using fun i => sublist_iff_exists_fin_orderEmbedding_get_eq.mp (hs i)
  unfold accepts at *
  rw [← D.project_limit e]
  exact ⟨_, h, funext fun i => funext fun j => (he i j).symm⟩

theorem accepts.lift (h : accepts D l) {k : I → ℕ}
    (e : ∀ i, Fin (l i).length ↪o Fin (k i)) :
    ∃ w : Word k, w ∈ D.limit k ∧ ∀ i j, w i (e i j) = (l i).get j := by
  unfold accepts at h
  rw [← D.project_limit e] at h
  obtain ⟨w, hw, he⟩ := h
  exact ⟨w, hw, fun i j => congrFun (congrFun he i) j⟩

theorem accepts.prepend (h : accepts D l) (i : I) (n : ℕ) :
    ∃ a : Fin n → Bool, accepts D (fun j => (if j = i then ofFn a else []) ++ l j) := by
  classical
  let m (j) := if j = i then n else 0
  let k (j) := m j + (l j).length
  let e (j) : Fin (l j).length ↪o Fin (k j) :=
    OrderEmbedding.ofStrictMono (Fin.natAdd (m j)) (fun _ _ h => Nat.add_lt_add_left h _)
  obtain ⟨w, hw, he⟩ := h.lift e
  let p (j) := fun a : Fin (m j) => w j (Fin.castAdd (l j).length a)
  have ht (j) : ofFn (w j) = ofFn (p j) ++ l j := by
    have hh : (fun a => w j (Fin.natAdd (m j) a)) = (l j).get := funext (he j)
    rw [ofFn_add, hh, ofFn_get]; rfl
  let a := fun i' : Fin n => p i (Fin.cast (by simp [m]) i')
  have ha (j) : (if j = i then ofFn a else []) = ofFn (p j) := by
    by_cases e : j = i
    · subst j
      rw [ite_eq_left rfl]
      exact (ofFn_congr (show m i = n by simp [m]) (p i)).symm
    · rw [ite_eq_right e]
      symm
      exact List.eq_nil_of_length_eq_zero (by simp [m, e])
  refine ⟨a, ?_⟩
  have hfun : (fun j => (if j = i then ofFn a else []) ++ l j) = (fun i => ofFn (w i)) :=
    funext fun j => by rw [ha, ← ht]
  rw [hfun]
  exact (accepts_iff D w).mpr hw

end Profiles

end Profiles

/-! ## Freezing thick words on all but one axis -/

section OneAxis
open Set Function List Filter ProjectionLimits SuffixSections
open scoped Classical
universe u
variable {X : Type u} [Graph X] {R : X → X → Prop} {I : Type}

theorem finite_stable {α : Type*} [Finite α] {p : ℕ → α → Prop}
    (h : ∀ n m, n ≤ m → ∀ a, p m a → p n a) :
    ∃ n, ∀ a, (∀ m, p m a) ↔ p n a := by
  let := Fintype.ofFinite α
  have claim (a : α) : ∃ n, p n a → ∀ m, p m a := by
    by_cases h : ∀ m, p m a
    · exact ⟨0, fun _ => h⟩
    obtain ⟨n, hn⟩ := not_forall.mp h
    exact ⟨n, fun ha => (hn ha).elim⟩
  choose f hf using claim
  exact ⟨Finset.univ.sup f, fun a => ⟨fun ha => ha _, fun ha =>
    hf a (h _ _ (Finset.le_sup (Finset.mem_univ a)) a ha)⟩⟩

namespace Profiles
variable [Fintype I] {D : Stabilized I}

def SectionLimit (R : X → X → Prop) (D : Stabilized I) :=
  ∀ k, Section R (unroll (D.limit k))

noncomputable def put (i : I) (l : I → List Bool) (s : List Bool) : I → List Bool :=
  fun j => if j = i then s else l j

theorem SectionLimit.one (hd : SectionLimit R D) (i : I) (l : I → List Bool) (n : ℕ) :
    Section R {w : Fin n → Bool | accepts D (put i l (ofFn w))} := by
  let k (j) := if j = i then n else (l j).length
  have hi : k i = n := by simp [k]
  have hj (j) (h : j ≠ i) : k j = (l j).length := by simp [k, h]
  let f (a : Fin n) : Slots k := ⟨i, Fin.cast hi.symm a⟩
  let B := {p : Slots k // p.1 ≠ i}
  let b (p : B) := (l p.val.1).get (Fin.cast (hj _ p.property) p.val.2)
  let v (w : Fin n → Bool) : Word k := fun j a =>
    if e : j = i then w (Fin.cast (by subst j; exact hi) a)
    else (l j).get (Fin.cast (hj _ e) a)
  have hv (w) : put i l (ofFn w) = fun j => ofFn (v w j) := by
    funext j
    by_cases h : j = i
    · subst j
      simp only [put, v]
      exact ofFn_congr hi.symm w
    · simp only [put, ite_eq_right h, v, dite_eq_right h]
      exact (ofFn_get (l j)).symm.trans (ofFn_congr (hj _ h).symm (l j).get)
  have hf : Injective f := by
    intro a b e
    have h := eq_of_heq (Sigma.mk.inj e).2
    exact Fin.ext (congrArg (@Fin.val (k i)) h)
  have hdis (a : Fin n) (p : B) (e : f a = p.val) : False :=
    p.property (congrArg Sigma.fst e.symm)
  refine (hd k).freeze (f := f) (g := Subtype.val) b hf Subtype.val_injective hdis ?_
  intro w
  change accepts D (put i l (ofFn w)) ↔ _
  rw [hv, accepts_iff]
  have h₁ : pack (v w) ∘ f = w := by
    funext a; simp [pack, v, f]
  have h₂ : (pack (v w)) ∘ (Subtype.val : B → Slots k) = b := by
    funext p; simp [pack, v, b, p.property]
  constructor
  · exact fun hw => ⟨pack (v w), hw, h₁, h₂⟩
  · rintro ⟨u, hu, he, he'⟩
    have h : u = pack (v w) := by
      funext p
      by_cases hp : p.1 = i
      · obtain ⟨j, a⟩ := p
        change j = i at hp
        subst j
        have e : f (Fin.cast hi a) = ⟨i, a⟩ := by simp [f]
        rw [← e]
        exact congrFun (he.trans h₁.symm) _
      · exact congrFun (he'.trans h₂.symm) (⟨p, hp⟩ : B)
    exact mem_unroll.mp (h ▸ hu)

def line (D : Stabilized I) (i : I) (l : I → List Bool) : Language where
  word s := ∀ n, accepts D (put i (fun j => spread n (l j)) s)
  close := by
    intro a b h hb n
    exact (hb n).sub (fun j => by unfold put; split; exact h; exact Sublist.refl _)

theorem line_mono (D : Stabilized I) (i : I) (l : I → List Bool) (s : List Bool)
    {m n : ℕ} (h : m ≤ n) :
    accepts D (put i (fun j => spread n (l j)) s) →
      accepts D (put i (fun j => spread m (l j)) s) :=
  fun e => e.sub fun j => by
    unfold put
    split
    · exact Sublist.refl _
    · exact spread_mono h _

theorem SectionLimit.from_line (hd : SectionLimit R D) (i : I) (l : I → List Bool) :
    FromSections R (line D i l) := by
  constructor
  · intro n
    obtain ⟨m, hm⟩ := finite_stable
      (p := fun m (w : Fin n → Bool) => accepts D (put i (fun j => spread m (l j)) (ofFn w)))
      (fun _ _ h w => line_mono D i l _ h)
    have h : {w : Fin n → Bool | (line D i l).word (ofFn w)} =
        {w : Fin n → Bool | accepts D (put i (fun j => spread m (l j)) (ofFn w))} :=
      Set.ext hm
    rw [h]
    exact hd.one i _ _
  · intro s hs n
    let p (m) (a : Fin n → Bool) := accepts D (put i (fun j => spread m (l j)) (ofFn a ++ s))
    obtain ⟨m, hm⟩ := finite_stable (p := p) (fun _ _ h _ => line_mono D i l _ h)
    obtain ⟨a, ha⟩ := (hs m).prepend i n
    refine ⟨a, (hm a).mpr ?_⟩
    have he : (fun j => (if j = i then ofFn a else []) ++ put i (fun j => spread m (l j)) s j)
        = put i (fun j => spread m (l j)) (ofFn a ++ s) := by
      funext j
      by_cases e : j = i <;> simp [put, e]
    rw [he] at ha
    exact ha

end Profiles

end OneAxis

/-! ## Existence of the least limiting length from NIP -/

section LeastLength
open Set Function List Filter ProjectionLimits SuffixSections Profiles
universe u
variable {X : Type u} [Graph X] {R : X → X → Prop} {I : Type} {W : Language}

theorem single_language [Finite I] (s : Stage I R) (i : I) :
    ∃ W, FromSections R W ∧ W.word [] ∧
      ∀ n, Robust R {w : Fin n → Bool | W.word (ofFn w)} := by
  classical
  choose V hv using fun n => Robust.exists_robust (s.copy (fun _ : Fin n => i)) injective_id
  let T (n : ℕ) := {v : Uniform (Fin 1) n | v 0 ∈ V n}
  have ht (n) : (T n).Nonempty := by
    obtain ⟨v, hv'⟩ := (hv n).nonempty
    exact ⟨fun _ => v, hv'⟩
  obtain ⟨D, hd⟩ := sample_limit T ht
  let W : Language := ⟨fun w => accepts D (fun _ => w),
    fun {_ _} h hw => accepts.sub hw (fun _ => h)⟩
  have hw (n) : Robust R {w : Fin n → Bool | W.word (ofFn w)} := by
    obtain ⟨N, f, hf⟩ := hd (fun _ => n)
    apply (hv N).sub (f 0).injective
    intro w
    change accepts D (fun _ => ofFn w) ↔ _
    rw [accepts_iff D (k := fun _ => n) (fun _ => w), ← hf]
    constructor
    · rintro ⟨v, hv', he⟩
      exact ⟨v 0, hv', congrFun he 0⟩
    · rintro ⟨v, hv', rfl⟩
      refine ⟨fun _ => v, hv', ?_⟩
      funext j
      rw [Subsingleton.elim j 0]
      rfl
  refine ⟨W, ⟨fun n => (hw n).sectioned, ?_⟩, ?_, hw⟩
  · intro u h n
    obtain ⟨w, hw'⟩ := (show accepts D (fun _ => u) from h).prepend 0 n
    refine ⟨w, accepts.sub hw' (fun j => ?_)⟩
    simp only [Subsingleton.elim j 0, ite_true]
    exact Sublist.refl _
  · obtain ⟨w, h⟩ := (hw 0).nonempty
    change W.word (ofFn w) at h
    simpa using h

theorem sublist_double_start (l : List Bool) (b : Bool) :
    l <+ start b (2 * l.length) := by
  induction l with
  | nil => exact Sublist.slnil
  | cons a l ih =>
    rw [length_cons, Nat.mul_add, Nat.mul_one, start, start, Bool.not_not]
    have hs : [a] <+ [b, !b] := singleton_sublist.mpr (by cases a <;> cases b <;> simp)
    exact hs.append ih

theorem spread_not (n : ℕ) (l : List Bool) :
    (spread n l).map Bool.not = spread n (l.map Bool.not) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [spread, flatMap_cons, map_append, map_replicate, map_cons] at *
    rw [ih]

theorem gap_of_single [Nonempty X] [Saturated X] {q : ℕ}
    (hq : ¬ Shatters R q) (hs : FromSections R W) (h₀ : W.word [])
    (hw : ∀ n, Robust R {w : Fin n → Bool | W.word (ofFn w)}) :
    ∃ n, Gap R n := by
  classical
  have hcomp {l} (hl : W.word l) : W.word (l.map Bool.not) := by
    have he : l.get ∈ {w : Fin l.length → Bool | W.word (ofFn w)} := by
      simpa only [mem_ofPred_eq, ofFn_get] using hl
    have hm : W.word (ofFn (Bool.not ∘ l.get)) := (hw l.length).flip he
    rwa [← map_ofFn, ofFn_get] at hm
  have bound : ¬ Both W (2 * q) [] := by
    intro h
    obtain ⟨a, ha⟩ := exists_finish_eq_start (2 * q) false
    have he : W.word (start false (2 * q)) := by
      rw [ha]; simpa using h a 1
    apply (hw q).bounded hq
    apply eq_univ_of_forall
    intro w
    exact W.close (by simpa only [length_ofFn] using sublist_double_start (ofFn w) false) he
  have hex : ∃ n, ¬ Both W n [] := ⟨_, bound⟩
  have hzero : Both W 0 [] := fun _ _ => by simpa [finish, spread] using h₀
  have hn := Nat.find_spec hex
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero
    (show Nat.find hex ≠ 0 by intro he; rw [he] at hn; contradiction)
  have hb : Both W d [] := not_not.mp (Nat.find_min hex (by omega))
  rw [hd] at hn
  refine ⟨d, W, hs, hb, fun b he => hn (fun a n => ?_)⟩
  by_cases ha : a = b
  · exact ha.symm ▸ he n
  have ht : a = !b := by revert ha; cases a <;> cases b <;> decide
  rw [ht]
  simpa only [append_nil, spread_not, finish_flip] using hcomp (he n)

theorem threshold_exists [Nonempty X] [Saturated X] [Tame X] [Finite I]
    (s : Stage I R) (i : I) : ∃ d, Threshold R d := by
  obtain ⟨q, hq⟩ := Tame.bound (r := R) s.test
  obtain ⟨W, hs, h₀, hw⟩ := single_language s i
  exact Threshold.of_gap (gap_of_single hq hs h₀ hw)

end LeastLength

end NIPOrders.Cuts
