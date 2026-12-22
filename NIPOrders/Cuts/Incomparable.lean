module

public import NIPOrders.Cuts.Samples
public import Mathlib.Order.Zorn

/-!
# An incomparable pair on a reflecting system

A minimal family of positive sets replaces the maximal partial type of
the manuscript. The finite trace bound and the five-set cover rule out
a finite local count. The resulting abundance of separated rows gives
`Stage.Reflecting.incomparable`.
-/

@[expose] public section
namespace NIPOrders.Cuts

/-!
## A minimal family of positive sets

The complements of members of an ideal of small sets are the conditions of
a partial type. Equivalently we can work with the family of sets positive
modulo the ideal. Consistency in definable families is required to be closed.
-/

section Positive
open Set Filter
universe u
variable {X Y : Type u} [Graph X] [Block X Y] {A : Base X}
  {P U V : X → Prop} {r : X → X → Prop} {J : Set (X → Prop)}

structure Positive (A : Base X) (P : X → Prop) (r : X → X → Prop)
    (J : Set (X → Prop)) : Prop where
  hit : ∀ ⦃Z⦄, Z ∈ J → ∃ x, P x ∧ Z x
  up : ∀ ⦃Z W⦄, (∀ x, Z x → W x) → Z ∈ J → W ∈ J
  split : ∀ ⦃Z⦄, Z ∈ J → ∀ W : X → Prop,
    (fun x => Z x ∧ W x) ∈ J ∨ (fun x => Z x ∧ ¬ W x) ∈ J
  inc : ∀ t, P t → (fun x => Inc r x t) ∈ J
  closed : ∀ {Y : Type u} [Block X Y] {Z : Y → X → Prop}, D₂ A Z →
    TD A (fun y => Z y ∈ J)

def MinimalPos (A : Base X) (P : X → Prop) (r : X → X → Prop)
    (J : Set (X → Prop)) : Prop :=
  Positive A P r J ∧ ∀ K, Positive A P r K → K ⊆ J → J ⊆ K

theorem exists_minimal_pos [Nonempty X] [Saturated X]
    (hp : TD A P) (hr : IsStrictOrder X r) : ∃ J, MinimalPos A P r J := by
  classical
  let S := {J | Positive A P r J}
  let J₀ := {U : X → Prop | ∃ x, P x ∧ U x}
  have hj : J₀ ∈ S := by
    refine ⟨fun _ => id, ?_, ?_, fun t ht => ⟨t, ht, hr.irrefl t, hr.irrefl t⟩, ?_⟩
    · rintro Z W h ⟨x, hx, hz⟩
      exact ⟨x, hx, h x hz⟩
    · rintro Z ⟨x, hx, hz⟩ W
      by_cases h : W x
      · exact .inl ⟨x, hx, hz, h⟩
      · exact .inr ⟨x, hx, hz, h⟩
    · intro Y _ Z hd
      exact TD.ex (F := fun y x => P x ∧ Z y x) ((hp.comp (Sub.snd _)).and hd.td)
  have hlim : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ K ∈ S, ∀ j ∈ c, K ⊆ j := by
    intro c hc hchain hn
    let K := {Z | ∀ j : c, Z ∈ j.val}
    obtain ⟨a, ha⟩ := hn
    have h (i : c) : Positive A P r i.val := hc i.property
    refine ⟨K, ⟨fun _ e => (h ⟨a, ha⟩).hit (e _), fun _ _ hle he i => (h i).up hle (he i),
      ?_, fun t ht i => (h i).inc t ht, ?_⟩, fun j hj _ e => e ⟨j, hj⟩⟩
    · intro Z hz W
      by_contra! e
      obtain ⟨i, hi⟩ := not_forall.mp e.1
      obtain ⟨j, hj⟩ := not_forall.mp e.2
      rcases hchain.total i.property j.property with hij|hji
      · exact ((h i).split (hz i) W).elim hi (fun he => hj (hij he))
      · exact ((h j).split (hz j) W).elim (fun he => hi (hji he)) hj
    · intro Y _ Z hd
      exact TD.all fun i => (h i).closed (Z := Z) hd
  obtain ⟨K, _, hk⟩ := zorn_superset_nonempty S hlim J₀ hj
  exact ⟨K, hk.1, fun _ h hle => hk.2 h hle⟩

def Supports (J : Set (X → Prop)) (F : Ultrafilter X) : Prop :=
  ∀ Z : X → Prop, (∀ᶠ x in F, Z x) → Z ∈ J

namespace Positive

theorem avoid (h : Positive A P r J) (hu : U ∈ J) (hv : V ∉ J) :
    (fun x => U x ∧ ¬ V x) ∈ J :=
  (h.split hu V).resolve_left fun he => hv (h.up (fun _ hk => hk.2) he)

theorem support (h : Positive A P r J) (hu : U ∈ J) :
    ∃ F : Ultrafilter X, Supports J F ∧ ∀ᶠ x in F, U x := by
  classical
  let L := {q : X → Prop // q ∉ J}
  let p (i : L) (x : X) := U x ∧ ¬ i.val x
  have pos (s : Finset L) : (fun x => U x ∧ ∀ i ∈ s, ¬ i.val x) ∈ J := by
    induction s using Finset.induction_on with
    | empty => simpa using hu
    | @insert a s _ ih =>
      exact h.up (by
        intro x hx
        simp only [Finset.forall_mem_insert]
        exact ⟨hx.1.1, hx.2, hx.1.2⟩) (h.avoid ih a.property)
  have hf : FIP p := by
    intro s
    obtain ⟨x, _, hx, he⟩ := h.hit (pos s)
    exact ⟨x, fun i hi => ⟨hx, he i hi⟩⟩
  obtain ⟨F, hF⟩ := hf.ultra
  have h0 : (fun _ => False) ∉ J := by
    intro he
    obtain ⟨_, _, hx⟩ := h.hit he
    exact hx
  refine ⟨F, fun Z hZ => ?_, (hF ⟨_, h0⟩).mono fun _ he => he.1⟩
  by_contra hn
  obtain ⟨_, ⟨_, h₁⟩, h₂⟩ := ((hF ⟨Z, hn⟩).and hZ).exists
  exact h₁ h₂

end Positive

end Positive

/-! ## Counting distinct assignments on a definable column domain -/

section TraceCount
open Set Filter
open scoped Classical
universe u
variable {X Y : Type u} [Graph X] [Block X Y] {A : Base X}
  {P U V C : X → Prop} {r R : X → X → Prop} {J : Set (X → Prop)}
  {n : ℕ} {F : Ultrafilter X}

def answers (R : X → X → Prop) (C : X → Prop) (F : Ultrafilter X) : Set X :=
  {z | C z ∧ ∀ᶠ x in F, R x z}

def traces (J : Set (X → Prop)) (R : X → X → Prop) (C U : X → Prop) : Set (Set X) :=
  {T | ∃ F, Supports J F ∧ (∀ᶠ x in F, U x) ∧ answers R C F = T}

omit [Graph X] in
theorem traces_mono (h : ∀ x, U x → V x) : traces J R C U ⊆ traces J R C V := by
  rintro _ ⟨F, hf, hu, rfl⟩
  exact ⟨F, hf, hu.mono h, rfl⟩

omit [Graph X] in
theorem traces_split (J : Set (X → Prop)) (R : X → X → Prop) (C U V : X → Prop) :
    traces J R C U = traces J R C (fun x => U x ∧ V x) ∪
      traces J R C (fun x => U x ∧ ¬ V x) := by
  refine Set.Subset.antisymm ?_ (union_subset
    (traces_mono fun _ h => h.1) (traces_mono fun _ h => h.1))
  rintro _ ⟨F, hf, hu, rfl⟩
  by_cases h : ∀ᶠ x in F, V x
  · exact .inl ⟨F, hf, hu.and h, rfl⟩
  · exact .inr ⟨F, hf, hu.and (Ultrafilter.eventually_not.mpr h), rfl⟩

noncomputable def response (R : X → X → Prop) (F : Ultrafilter X) (z : X) : Bool :=
  decide (∀ᶠ x in F, R x z)

omit [Graph X] in
theorem response_spec (R : X → X → Prop) (F : Ultrafilter X) (z : X) :
    ∀ᶠ x in F, (R x z ↔ response R F z = true) := by
  by_cases h : ∀ᶠ x in F, R x z
  · simp [response, h]
  · simpa [response, h] using Ultrafilter.eventually_not.mpr h

omit [Graph X] in
theorem response_eq {z : X} {e : Bool} (h : ∀ᶠ x in F, (R x z ↔ e = true)) :
    response R F z = e := by
  obtain ⟨x, hx, hx'⟩ := ((response_spec R F z).and h).exists
  have h' := hx.symm.trans hx'
  revert h'
  cases response R F z <;> cases e <;> decide

omit [Graph X] in
theorem answers_eq {G : Ultrafilter X} :
    answers R C F = answers R C G ↔ ∀ z, C z → response R F z = response R G z := by
  have hm (F : Ultrafilter X) (z) : z ∈ answers R C F ↔ C z ∧ response R F z = true := by
    simp [answers, response]
  constructor
  · intro e z hz
    have h := Set.ext_iff.mp e z
    rw [hm, hm] at h
    revert h
    cases response R F z <;> cases response R G z <;> simp [hz]
  · intro h
    ext z
    rw [hm, hm]
    exact and_congr_right fun hz => by rw [h z hz]

abbrev TestsAt (n : ℕ) := Fin n × Fin n
abbrev Choices (n : ℕ) := Fin n → TestsAt n → Bool

def CountWitness (J : Set (X → Prop)) (R : X → X → Prop) (C U : X → Prop)
    (w : Choices n) (c : TestsAt n → X) : Prop :=
  (∀ i j, i ≠ j → C (c (i, j)) ∧ w i (i, j) ≠ w j (i, j)) ∧
  ∀ i, (fun x => U x ∧ ∀ a, R x (c a) ↔ w i a = true) ∈ J

theorem Positive.count_iff [Nonempty X] (h : Positive A P r J)
    (R : X → X → Prop) (C U : X → Prop) (n : ℕ) :
    (n : ℕ∞) ≤ (traces J R C U).encard ↔ ∃ w : Choices n, ∃ c, CountWitness J R C U w c := by
  rw [le_encard_iff_exists_fin_injective]
  constructor
  · rintro ⟨T, hT, hi⟩
    choose F hf he ht using hT
    have claim (a : TestsAt n) : ∃ z, a.1 ≠ a.2 → C z ∧
        response R (F a.1) z ≠ response R (F a.2) z := by
      by_cases e : a.1 = a.2
      · exact ⟨Classical.arbitrary X, fun hn => (hn e).elim⟩
      have hh : ¬ answers R C (F a.1) = answers R C (F a.2) := by
        rw [ht, ht]
        exact fun h => e (hi h)
      rw [answers_eq] at hh
      simp only [not_forall] at hh
      obtain ⟨z, hz, hn⟩ := hh
      exact ⟨z, fun _ => ⟨hz, hn⟩⟩
    choose c hc using claim
    refine ⟨fun i a => response R (F i) (c a), c, fun i j => hc (i, j), fun i => ?_⟩
    exact hf i _ ((he i).and (eventually_all.mpr fun _ => response_spec ..))
  · rintro ⟨w, c, hc, hp⟩
    choose F hf ht using fun i => h.support (hp i)
    refine ⟨fun i => answers R C (F i),
      fun i => ⟨F i, hf i, (ht i).mono fun _ h => h.1, rfl⟩, fun i j e => ?_⟩
    by_contra hn
    obtain ⟨hz, hne⟩ := hc i j hn
    have ha (l : Fin n) := response_eq (R := R)
      ((ht l).mono fun _ h => h.2 (i, j))
    exact hne ((ha i).symm.trans (((answers_eq.mp e) _ hz).trans (ha j)))

theorem Positive.count [Nonempty X] [Saturated X] (h : Positive A P r J)
    (hr : D₂ A R) (hc : D A C) {U : Y → X → Prop} (hu : D₂ A U) (n : ℕ) :
    TD A (fun y => (n : ℕ∞) ≤ (traces J R C (U y)).encard) := by
  let B := TestsAt n → X
  have t : Sub A (fun t : Y × B => t) := Sub.refl _
  have t' : Sub A (fun t : (Y × B) × X => t) := Sub.refl _
  have hw (w : Choices n) : TD A (fun t : Y × B => CountWitness J R C (U t.1) w t.2) := by
    refine (TD.all fun i => TD.all fun j =>
      (((hc.comp (t.second.idx (i, j))).and (D.const _ _)).guard _).td).and (TD.all fun i => ?_)
    exact h.closed (Z := fun (p : Y × B) x => U p.1 x ∧ ∀ a, R x (p.2 a) ↔ w i a = true)
      ((hu.comp (t'.first.first.pair t'.second)).and (D.all fun a =>
        (hr.comp (t'.second.pair (t'.first.second.idx a))).iff (D.const _ _)))
  exact (TD.any (F := fun w y => ∃ c, CountWitness J R C (U y) w c)
    (fun w => TD.ex (F := fun y c => CountWitness J R C (U y) w c) (hw w))).of_iff
      fun _ => (h.count_iff _ _ _ _).symm

end TraceCount

/-! ## The finite-count case and the five-set cover -/

section FiniteTraces
open Set Filter
universe u
variable {X : Type u} [Graph X] {A : Base X}
  {P U V C : X → Prop} {r R : X → X → Prop} {J : Set (X → Prop)}
  {n k : ℕ} {F : Ultrafilter X} {x t : X}

abbrev Incomp (r : X → X → Prop) (t x : X) := Inc r x t
abbrev localTraces (J : Set (X → Prop)) (r R : X → X → Prop) (C : X → Prop) (t : X) :=
  traces J R C (Incomp r t)

def offered (J : Set (X → Prop)) (r R : X → X → Prop) (C : X → Prop) (t z : X) :=
  C z ∧ (fun x => Incomp r t x ∧ R x z) ∈ J

namespace Positive

theorem supported_mem (h : Positive A P r J) (hf : Supports J F) : ∀ᶠ x in F, P x := by
  by_contra hn
  obtain ⟨x, hx, hn'⟩ := h.hit (hf _ (Ultrafilter.eventually_not.mpr hn))
  exact hn' hx

theorem offered_eq (h : Positive A P r J) (R : X → X → Prop) (C : X → Prop) (t z : X) :
    offered J r R C t z ↔ ∃ T ∈ localTraces J r R C t, z ∈ T := by
  constructor
  · rintro ⟨hz, he⟩
    obtain ⟨F, hF, hf⟩ := h.support he
    exact ⟨_, ⟨F, hF, hf.mono fun _ h => h.1, rfl⟩, hz, hf.mono fun _ h => h.2⟩
  · rintro ⟨_, ⟨F, hF, hf, rfl⟩, hz, hz'⟩
    exact ⟨hz, hF _ (hf.and hz')⟩

theorem omitted_iff (h : Positive A P r J) (hk : (localTraces J r R C t).encard = k)
    (z : X) : ¬ offered J r R C t z ↔ ¬ C z ∨
      (k : ℕ∞) ≤ (traces J R C (fun x => Incomp r t x ∧ ¬ R x z)).encard := by
  let L := localTraces J r R C t
  let L' := traces J R C (fun x => Incomp r t x ∧ ¬ R x z)
  have hle : L' ⊆ L := traces_mono fun _ h => h.1
  constructor
  · intro hn
    by_cases hz : C z
    · right
      have he : L ⊆ L' := by
        rintro _ ⟨F, hf, ht, rfl⟩
        have hb : ¬ ∀ᶠ x in F, R x z := fun e => hn ⟨hz, hf _ (ht.and e)⟩
        exact ⟨F, hf, ht.and (Ultrafilter.eventually_not.mpr hb), rfl⟩
      exact hk.ge.trans (encard_le_encard he)
    exact .inl hz
  · rintro (hn|hn) he
    · exact hn he.1
    have hf : L.Finite := finite_of_encard_eq_coe hk
    have hh : L' = L := hf.eq_of_subset_of_encard_le' hle (hk.le.trans hn)
    obtain ⟨T, hT, hz⟩ := (h.offered_eq _ _ t z).mp he
    obtain ⟨F, _, hF, rfl⟩ := (show T ∈ L' from hh.symm ▸ hT)
    exact Ultrafilter.eventually_not.mp (hF.mono fun _ h => h.2) hz.2

theorem count_const [Nonempty X] [Saturated X] (h : Positive A P r J) (hp : Locus A P)
    (hr : D₂ A r) (hR : D₂ A R) (hc : D A C) (ht : P t)
    (hk : (localTraces J r R C t).encard = k) :
    ∀ a, P a → (localTraces J r R C a).encard = k := by
  have hd (n : ℕ) := h.count (U := Incomp r) hR hc (D₂.swap (D₂.inc hr)) n
  intro a ha
  have he (n : ℕ) : (n : ℕ∞) ≤ k ↔ (n : ℕ∞) ≤ (localTraces J r R C a).encard := by
    rw [← hk]
    exact (hp.same ht ha).td (hd n)
  apply le_antisymm _ ((he k).mp le_rfl)
  have hl := lt_of_not_ge (mt (he (k + 1)).mpr (by exact_mod_cast (Nat.not_succ_le_self k)))
  rw [Nat.cast_add, Nat.cast_one] at hl
  exact (ENat.lt_add_one_iff (by simp)).mp hl

theorem offered_formula [Nonempty X] [Saturated X] (h : Positive A P r J) (hp : TD A P)
    (hr : D₂ A r) (hR : D₂ A R) (hc : D A C)
    (hk : ∀ a, P a → (localTraces J r R C a).encard = k) :
    ∃ f, D₂ A f ∧ ∀ a, P a → ∀ z, f a z ↔ offered J r R C a z := by
  have t : Sub A (fun t : (X × X) × X => t) := Sub.refl _
  have hi := (D₂.inc hr).comp (t.second.pair t.first.first)
  have hs := hR.comp (t.second.pair t.first.second)
  have ho : TD₂ A (offered J r R C) := (hc.comp (Sub.snd _)).td.and
    (h.closed (Z := fun (a : X × X) x => Incomp r a.1 x ∧ R x a.2) (hi.and hs))
  have hn := (hc.comp (Sub.snd A (Y := X))).not.td.or
    (h.count (U := fun (a : X × X) x => Incomp r a.1 x ∧ ¬ R x a.2)
      hR hc (hi.and hs.not) k)
  have hd := hp.comp (Sub.fst A (Z := X))
  obtain ⟨p, hp', hyes, hno⟩ := (hd.and ho).separate (hd.and hn)
    (fun y hy hn => (h.omitted_iff (hk y.1 hy.1) y.2).mpr hn.2 hy.2)
  refine ⟨fun a z => p (a, z), hp', fun a ha z => ⟨fun h' => ?_, fun he => hyes _ ⟨ha, he⟩⟩⟩
  by_contra he
  exact hno (a, z) ⟨ha, (h.omitted_iff (hk a ha) z).mp he⟩ h'

theorem finite_cover (h : Positive A P r J) (ho : IsStrictOrder X r)
    (ht : P t) (a : Fin n → X) (ha : ∀ i, P (a i) ∧ Inc r (a i) t)
    (R : X → X → Prop) (C : X → Prop) :
    ∃ b : Fin 5 → X, (∀ j, P (b j)) ∧
      ∀ i, localTraces J r R C (a i) ⊆ ⋃ j, localTraces J r R C (b j) := by
  let Y := {x : X // P x}
  let s (x y : Y) := r x.val y.val
  let : IsStrictOrder Y s :=
    { irrefl := fun x => ho.irrefl _
      trans := fun _ _ _ h₁ h₂ => ho.trans _ _ _ h₁ h₂ }
  let b (i : Fin n) : Y := ⟨a i, (ha i).1⟩
  obtain ⟨c, hc⟩ := inc_union_covered_by_five (r := s) (⟨t, ht⟩ : Y) b
    (fun i => ⟨(ha i).2.2, (ha i).2.1⟩)
  refine ⟨fun j => (c j).val, fun j => (c j).property, ?_⟩
  rintro i _ ⟨F, hf, ht, rfl⟩
  have he : ∀ᶠ x in F, ∃ j, Incomp r (c j).val x :=
    ((h.supported_mem hf).and ht).mono fun x hx => hc ⟨x, hx.1⟩ ⟨i, hx.2⟩
  obtain ⟨j, hj⟩ := Ultrafilter.eventually_exists_iff.mp he
  exact mem_iUnion.mpr ⟨j, F, hf, hj, rfl⟩

end Positive

end FiniteTraces

/-! ## A finite local trace count forces a definable set of answers -/

section Offered
open Set Filter
universe u
variable {X : Type u} [Graph X] {A : Base X}
  {P U V C : X → Prop} {r R : X → X → Prop} {J : Set (X → Prop)}
  {n k : ℕ} {F : Ultrafilter X} {x t : X}

omit [Graph X] in
theorem enumerate_traces {T : Set (Set X)} (h : T.encard = k) :
    ∃ a : Fin k → Set X, ∀ t ∈ T, ∃ i, a i = t := by
  classical
  let := (finite_of_encard_eq_coe h).fintype
  let e := Fintype.equivFinOfCardEq (ENat.natCast_inj.mp ((coe_fintypeCard T).trans h))
  exact ⟨fun i => (e.symm i).val, fun t ht => ⟨e ⟨t, ht⟩, by simp⟩⟩

abbrev codeBound (k : ℕ) := Fintype.card (Fin 5 → Fin k → Bool)

theorem Positive.local_bound (h : Positive A P r J) (ho : IsStrictOrder X r)
    (hk : ∀ a, P a → (localTraces J r R C a).encard = k)
    {f : X → X → Prop} (hf : ∀ a, P a → ∀ z, f a z ↔ offered J r R C a z) :
    ∀ t, P t → (f '' {a | P a ∧ Inc r a t}).encard ≤ codeBound k := by
  classical
  intro t ht
  apply encard_le_of_no_list
  rintro ⟨a, ha, hi⟩
  obtain ⟨b, hb, hcov⟩ := h.finite_cover ho ht a ha R C
  choose c hc using fun j => enumerate_traces (hk _ (hb j))
  let T (i) := localTraces J r R C (a i)
  let d (i) (j : Fin 5) (l : Fin k) := decide (c j l ∈ T i)
  have sub (i i') (hii : d i = d i') : T i ⊆ T i' := by
    intro w hw
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov i hw)
    obtain ⟨l, rfl⟩ := hc j _ hj
    have he := congrFun (congrFun hii j) l
    exact of_decide_eq_true (he.symm.trans (decide_eq_true hw))
  have inj : Function.Injective d := by
    intro i i' he
    have ht : T i = T i' := Set.Subset.antisymm (sub i i' he) (sub i' i he.symm)
    apply hi
    funext z
    apply propext
    simp only [Function.comp_apply, hf _ (ha i).1, hf _ (ha i').1, h.offered_eq]
    change (∃ w ∈ T i, z ∈ w) ↔ ∃ w ∈ T i', z ∈ w
    rw [ht]
  have hle := Fintype.card_le_of_injective d inj
  rw [Fintype.card_fin] at hle
  exact Nat.not_succ_le_self _ hle

theorem D₂.eq_functions [Nonempty X] {f : X → X → Prop} (hf : D₂ A f) :
    D₂ A (fun x y => f x = f y) := by
  have t : Sub A (fun t : (X × X) × X => t) := Sub.refl _
  exact (D.allBlock (F := fun (p : X × X) z => f p.1 z ↔ f p.2 z)
    ((hf.comp (t.first.first.pair t.second)).iff
      (hf.comp (t.first.second.pair t.second)))).of_iff fun _ =>
        ⟨fun h => funext fun z => propext (h z), fun h z => iff_of_eq (congrFun h z)⟩

variable [Saturated X] [Nonempty X] [ShortOrders X] {I : Type} [Finite I] {s : Stage I R}

theorem Stage.Reflecting.offered_def (hs : s.Reflecting) (h : Positive s.base s.sys.row r J)
    (hr : D₂ s.base r) (ho : IsStrictOrder X r) {E : X → X → Prop}
    (hE : D₂ s.base E) (hc : D s.base C) (ht : s.sys.row t)
    (hf : (localTraces J r E C t).Finite) : D s.base (offered J r E C t) := by
  classical
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hf.encard_lt_top.ne
  have hcount := h.count_const hs.row hr hE hc ht hk.symm
  obtain ⟨f, hd, hf⟩ := h.offered_formula hs.row.td hr hE hc hcount
  obtain ⟨m, hm, he⟩ := hs.local_codes hr ho (D₂.eq_functions hd) (h.local_bound ho hcount hf) t ht
  exact (hd.comp ((Sub.const hm).pair (Sub.refl _))).of_iff fun z => by
    change f m z ↔ _
    rw [← he]
    exact hf t ht z

end Offered

/-! ## Refining the positive family by demanding infinitely many traces -/

section PositiveRefinement
open Set Filter
universe u
variable {X : Type u} [Graph X] [Saturated X] [Nonempty X] {A : Base X}
  {P U V C : X → Prop} {r R : X → X → Prop} {J : Set (X → Prop)}
  {F : Ultrafilter X} {x t : X}

namespace MinimalPos

theorem near (h : MinimalPos A P r J) (hp : TD A P) (hr : D₂ A r) (hu : U ∈ J) :
    ∃ t, P t ∧ (fun x => Incomp r t x ∧ U x) ∈ J := by
  let K := {V : X → Prop | ∃ t, P t ∧ (fun x => Incomp r t x ∧ V x) ∈ J}
  have hle : K ⊆ J := by
    rintro Z ⟨t, _, hz⟩
    exact h.1.up (fun _ h => h.2) hz
  refine h.2 K ⟨fun _ h' => h.1.hit (hle h'), ?_, ?_, ?_, ?_⟩ hle hu
  · rintro Z W he ⟨t, ht, hz⟩
    exact ⟨t, ht, h.1.up (fun x h => ⟨h.1, he x h.2⟩) hz⟩
  · rintro Z ⟨t, ht, hz⟩ W
    rcases h.1.split hz W with hw|hw
    · exact .inl ⟨t, ht, h.1.up (fun _ h => ⟨h.1.1, h.1.2, h.2⟩) hw⟩
    · exact .inr ⟨t, ht, h.1.up (fun _ h => ⟨h.1.1, h.1.2, h.2⟩) hw⟩
  · intro t ht
    exact ⟨t, ht, h.1.up (fun _ h => ⟨h, h⟩) (h.1.inc t ht)⟩
  · intro Y _ Z hd
    have t : Sub A (fun t : (Y × X) × X => t) := Sub.refl _
    exact TD.ex (F := fun y a => P a ∧ (fun x => Incomp r a x ∧ Z y x) ∈ J)
      ((hp.comp (Sub.snd _)).and (h.1.closed
        (Z := fun (t : Y × X) x => Incomp r t.2 x ∧ Z t.1 x)
        (((D₂.inc hr).comp (t.second.pair t.first.second)).and
          (hd.comp (t.first.first.pair t.second)))))

theorem infinite (h : MinimalPos A P r J) (hp : Locus A P)
    (hr : D₂ A r) (hR : D₂ A R) (hc : D A C)
    (ht : P t) (hi : (localTraces J r R C t).Infinite) (hu : U ∈ J) :
    (traces J R C U).Infinite := by
  let K := {Z : X → Prop | (traces J R C Z).Infinite}
  have hle : K ⊆ J := by
    intro Z hz
    obtain ⟨_, F, hF, hz', _⟩ := Set.Infinite.nonempty (show (traces J R C Z).Infinite from hz)
    exact hF _ hz'
  refine h.2 K ⟨fun _ hz => h.1.hit (hle hz), ?_, ?_, ?_, ?_⟩ hle hu
  · intro Z W he hz
    exact Set.Infinite.mono (traces_mono he) hz
  · intro Z hz W
    by_contra! hn
    exact hz (by
      rw [traces_split J R C Z W]
      exact Set.Finite.union (not_not.mp hn.1) (not_not.mp hn.2))
  · intro a ha
    change (localTraces J r R C a).Infinite
    intro hf
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hf.encard_lt_top.ne
    exact hi (finite_of_encard_eq_coe (h.1.count_const hp hr hR hc ha hk.symm t ht))
  · intro Y _ Z hd
    refine (TD.all (h.1.count (U := Z) hR hc hd)).of_iff fun y => ⟨fun he hf => ?_, fun hi n => ?_⟩
    · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hf.encard_lt_top.ne
      have hle := he (k + 1)
      rw [← hk] at hle
      exact Nat.not_succ_le_self k (by exact_mod_cast hle)
    · change (traces J R C (Z y)).Infinite at hi
      rw [hi.encard_eq]
      exact le_top

end MinimalPos

namespace Stage.Reflecting
variable [ShortOrders X] {I : Type} [Finite I] {s : Stage I R}

theorem many (hs : s.Reflecting) (h : MinimalPos s.base s.sys.row r J)
    (hr : D₂ s.base r) (ho : IsStrictOrder X r)
    (i : I) (hc : D s.base C) (hC : ∀ z, s.sys.col i z → C z) (hu : U ∈ J) :
    (traces J R C U).Infinite := by
  obtain ⟨t, ht⟩ := hs.row.exists_mem
  apply h.infinite hs.row hr s.test hc ht _ hu
  intro hf
  have hd := hs.offered_def h.1 hr ho s.test hc ht hf
  obtain ⟨z, hz⟩ := (hs.col i).exists_mem
  have claim (e : Bool) : offered J r R C t z ↔ e = true := by
    obtain ⟨G, hg, he⟩ := hs.column i e
    have eq (z : X) (hm : s.base.Contains z) (hz' : C z) :
        offered J r R C t z ↔ R t z := by
      have hd' := s.test.comp ((Sub.refl _).pair (Sub.const hm))
      constructor
      · intro H
        obtain ⟨x, hx, _, hrx⟩ := h.1.hit H.2
        exact hs.row.not_both (Q := fun x => R x z) hd' hx ht hrx
      · intro H
        refine ⟨hz', ?_⟩
        rcases h.1.split (h.1.inc t ht) (fun x => R x z) with hy|hy
        · exact hy
        · obtain ⟨x, hx, _, hn⟩ := h.1.hit hy
          exact (hn (hs.row.not_both (Q := fun x => R x z) hd' ht hx H)).elim
    rw [hg.follows hz _ hd]
    have h' := (hg.based.and (hg.event hc hz (hC _ hz))).and (he ht)
    constructor
    · intro H
      obtain ⟨c, ⟨⟨hm, hc'⟩, hbit⟩, hc''⟩ := (h'.and H).exists
      exact hbit.mp ((eq c hm hc').mp hc'')
    · intro H
      exact h'.mono fun c h => (eq c h.1.1 h.1.2).mpr (h.2.mpr H)
  have hbad := (claim false).symm.trans (claim true)
  simp at hbad

end Stage.Reflecting

end PositiveRefinement

/-! ## Avoiding the old equivalence classes -/

section AvoidClasses
open Set Filter
universe u
variable {X : Type u} [Graph X] [Nonempty X] [Saturated X] [ShortOrders X]
  {I : Type} [Finite I] {P U : X → Prop} {r R E d : X → X → Prop}
  {J : Set (X → Prop)} {s : Stage I R}

namespace Stage.Reflecting

theorem class_small (hs : s.Reflecting) (h : MinimalPos s.base s.sys.row r J)
    (hr : D₂ s.base r) (ho : IsStrictOrder X r) (he : D₂ s.base E)
    (heq : Equivalence E) (ha : ∀ x y, s.sys.sep x y → ¬ E x y) (y : X) :
    (fun x => E x y) ∉ J := by
  intro hu
  obtain ⟨t, ht, hpos⟩ := h.near s.reg.row hr hu
  let C : X → Prop := fun _ => True
  have hd : D s.base C := D.truth _
  have many : (localTraces J r E C t).Infinite := by
    intro hf
    have hdef := hs.offered_def h.1 hr ho he hd ht hf
    have hy : offered J r E C t y := ⟨trivial, hpos⟩
    obtain ⟨m, hm, _, hpos'⟩ := hs.elementary hdef hy
    obtain ⟨x, hx, _, hxm⟩ := h.1.hit hpos'
    exact ha _ _ (Sys.sep_base s.long hs.row s.reg.sep hm hx) (heq.symm hxm)
  apply h.infinite hs.row hr he hd ht many hu
  apply Set.Finite.subset (finite_singleton {z | E y z})
  rintro _ ⟨F, hF, hf, rfl⟩
  apply Set.mem_singleton_iff.mpr
  ext z
  change (True ∧ ∀ᶠ x in F, E x z) ↔ E y z
  constructor
  · intro hz
    obtain ⟨x, hx, hz'⟩ := (hf.and hz.2).exists
    exact heq.trans (heq.symm hx) hz'
  · exact fun hyz => ⟨trivial, hf.mono fun _ h => heq.trans h hyz⟩

/-- Realize the supporting ultrafilter over the old row to handle a
definable separation requirement given by arbitrarily many equivalences. -/
theorem keep_sep (hs : s.Reflecting) (h : MinimalPos s.base s.sys.row r J)
    (hr : D₂ s.base r) (ho : IsStrictOrder X r)
    (hd : D₂ s.base d) (hsep : Separated s.base d)
    (hle : ∀ x y, s.sys.sep x y → d x y) (y : X) (hu : U ∈ J) :
    (fun x => U x ∧ d x y) ∈ J := by
  obtain ⟨F, hF, hU⟩ := h.1.support hu
  obtain ⟨x, hx⟩ := Follows.realize F (s.base.add y)
  have ht : d x y := by
    by_contra hn
    obtain ⟨E, he, heq, ha, hxy⟩ := hsep x y hn
    exact hs.class_small h hr ho he heq (fun x y e => ha x y (hle x y e)) y
      (hF _ ((hx _ (D.atRight (p := E) he y)).mp hxy))
  exact hF _ (hU.and ((hx _ (D.atRight (p := d) hd y)).mp ht))

end Stage.Reflecting

end AvoidClasses

/-! ## Two columns separating future rows -/

section SplitTraces
open Set Filter
universe u
variable {X : Type u} {I : Type} {U V C : X → Prop} {R : X → X → Prop}
  {J : Set (X → Prop)} {S : Sys I X}

/-- The two columns agree on the rows already chosen and give prescribed
opposite answers throughout the remaining set. -/
def SplitPair (R : X → X → Prop) (C : X → Prop) (a : Finset X) (V : X → Prop)
    (u v : X) := C u ∧ C v ∧ (∀ y ∈ a, R y u ↔ R y v) ∧ ∀ x, V x → R x u ∧ ¬ R x v

theorem SplitPair.mono {a : Finset X} {u v : X} (h : SplitPair R C a V u v)
    (hle : ∀ x, U x → V x) : SplitPair R C a U u v :=
  ⟨h.1, h.2.1, h.2.2.1, fun _ he => h.2.2.2 _ (hle _ he)⟩

theorem split_columns (a : Finset X) (h : (traces J R C U).Infinite) :
    ∃ V, V ∈ J ∧ (∀ x, V x → U x) ∧ ∃ u v, SplitPair R C a V u v := by
  classical
  let code (z : X) (j : a) := decide (R j.val z)
  let decode (w : Set (↥a → Bool)) := {z | C z ∧ code z ∈ w}
  by_contra hn
  apply h
  apply (finite_range decode).subset
  rintro _ ⟨F, hf, hu, rfl⟩
  refine ⟨code '' answers R C F, ?_⟩
  ext v
  constructor
  · rintro ⟨hv, u, ⟨hcu, hu'⟩, he⟩
    refine ⟨hv, ?_⟩
    by_contra hbad
    have ht := hu.and (hu'.and (Ultrafilter.eventually_not.mpr hbad))
    refine hn ⟨_, hf _ ht, fun _ h => h.1, u, v, hcu, hv, ?_, fun _ h => h.2⟩
    intro y hy
    have e := congrFun he (⟨y, hy⟩ : a)
    simpa [code] using e
  · intro hv
    exact ⟨hv.1, v, hv, rfl⟩

theorem split_all [Finite I] (h : ∀ i V, V ∈ J → (traces J R (S.col i) V).Infinite)
    (a : Finset X) (hu : U ∈ J) :
    ∃ V, V ∈ J ∧ (∀ x, V x → U x) ∧ ∀ i, ∃ u v, SplitPair R (S.col i) a V u v := by
  classical
  let := Fintype.ofFinite I
  suffices ∀ s : Finset I, ∃ V, V ∈ J ∧ (∀ x, V x → U x) ∧
      ∀ i ∈ s, ∃ u v, SplitPair R (S.col i) a V u v by
    simpa only [Finset.mem_univ, true_implies] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨U, hu, fun _ => id, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨V, hv, hle, hc⟩ := ih
    obtain ⟨W, hw, hle', u, v, hp⟩ := split_columns a (h i V hv)
    refine ⟨W, hw, fun x h => hle _ (hle' _ h), fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ⟨u, v, hp⟩
    obtain ⟨a, b, hp⟩ := hc j hj
    exact ⟨a, b, hp.mono hle'⟩

namespace Sys
variable [Finite I]

theorem of_split_pairs {x : ℕ → X} {u v : ℕ → I → X}
    (hx : ∀ n, S.row (x n)) (hsep : ∀ n m, n ≠ m → S.sep (x n) (x m))
    (hu : ∀ n i, S.col i (u n i)) (hv : ∀ n i, S.col i (v n i))
    (h₁ : ∀ n m, n < m → ∀ i, R (x n) (u m i) ↔ R (x n) (v m i))
    (h₂ : ∀ n m, m < n → ∀ i, R (x n) (u m i) ∧ ¬ R (x n) (v m i)) :
    S.Long R := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨g, w, hg, hw⟩ := ramsey_two fun n m i => decide (R (x n) (u m i))
  let z (i : I) (n : ℕ) := if w i = true then v (g n) i else u (g n) i
  have hz (i : I) (n : ℕ) : S.col i (z i n) := by
    unfold z; split
    · exact hv _ _
    · exact hu _ _
  refine ⟨w, fun n => ⟨⟨fun j => x (g j), fun i j => z i j, fun j => hx _,
    fun i j => hz _ _, fun i j h => hsep _ _ (hg.injective.ne (Fin.val_ne_of_ne h)), ?_, ?_⟩⟩⟩
  · intro i a b h
    have he : R (x (g a)) (u (g b) i) ↔ w i = true := by
      rw [← congrFun (hw a b h) i]; simp
    change R _ (z i b) ↔ _
    unfold z; split
    · exact (h₁ _ _ (hg h) i).symm.trans he
    · exact he
  · intro i a b h
    have he := h₂ _ _ (hg h) i
    change R _ (z i b) ↔ _
    cases e : w i <;> simp [z, e, he.1, he.2]

theorem long_from_ideal (hj : ∀ V ∈ J, ∃ x, S.row x ∧ V x)
    (hi : ∀ i V, V ∈ J → (traces J R (S.col i) V).Infinite)
    (hs : ∀ ⦃x y⦄, S.sep x y → S.sep y x)
    (hp : ∀ y V, V ∈ J → (fun x => V x ∧ S.sep x y) ∈ J)
    (hu : U ∈ J) : (S.rows U).Long R := by
  classical
  let State := Finset X × ↥J
  have step (s : State) : ∃ (x : X) (W : ↥J), S.row x ∧ s.2.val x ∧
      (∀ y, W.val y → s.2.val y ∧ S.sep y x) ∧
      ∀ i, ∃ u v, SplitPair R (S.col i) s.1 W.val u v := by
    obtain ⟨x, hx, hm⟩ := hj _ s.2.property
    obtain ⟨V, hv, he, hc⟩ := split_all hi s.1 (hp x _ s.2.property)
    exact ⟨x, ⟨V, hv⟩, hx, hm, he, hc⟩
  choose x W hx hm he hc using step
  choose u v hpair using hc
  let next (s : State) : State := (insert (x s) s.1, W s)
  let f : ℕ → State := Nat.rec (∅, ⟨U, hu⟩) (fun _ => next)
  have hrows : Monotone (fun n => (f n).1) :=
    monotone_nat_of_le_succ (fun n => Finset.subset_insert _ _)
  have hsets : Antitone (fun n => {y | (f n).2.val y}) :=
    antitone_nat_of_succ_le (fun n _ h => (he (f n) _ h).1)
  have hmem (n) : U (x (f n)) := hsets (Nat.zero_le n) (hm (f n))
  have before (n m : ℕ) (h : n < m) : x (f n) ∈ (f m).1 :=
    hrows (show n + 1 ≤ m from h) (Finset.mem_insert_self ..)
  have after (n m : ℕ) (h : m < n) : (W (f m)).val (x (f n)) :=
    hsets (show m + 1 ≤ n from h) (hm _)
  refine of_split_pairs (x := x ∘ f) (u := u ∘ f) (v := v ∘ f)
    (fun n => ⟨hx _, hmem n⟩) ?_ (fun n i => (hpair (f n) i).1)
    (fun n i => (hpair (f n) i).2.1) (fun n m h i => (hpair (f m) i).2.2.1 _ (before n m h))
    (fun n m h i => (hpair (f m) i).2.2.2 _ (after n m h))
  intro n m h
  rcases lt_or_gt_of_ne h with e|e
  · exact hs (he (f n) _ (after m n e)).2
  · exact (he (f m) _ (after n m e)).2

end Sys

end SplitTraces

/-!
## Large incomparability sets

Here we need the incomparability assertion only on the row type of a
reflecting system. The proof uses the local trace counts in place of the
general extension criterion for arbitrary types.
-/

section Incomparable
open Set
universe u
variable {X : Type u} [Graph X] [Nonempty X] [Saturated X] {A B : Base X}
  {I : Type} [Finite I] {P U : X → Prop} {r R : X → X → Prop}
  {S : Sys I X} {s : Stage I R} {t : X}

omit [Nonempty X] in
theorem Sys.long_of_row_approx (hs : Regular A S) (hr : D₂ A R)
    (hab : A ≤ B) (hu : TD B U) (hl : ∀ T, S ≤ T → Def A T → (T.rows U).Long R) :
    (S.rows U).Long R := by
  let f (a : Approx A S) := a.val.rows U
  have hm {a b : Approx A S} (he : a.val ≤ b.val) : f a ≤ f b :=
    ⟨fun _ h => ⟨row_of_le he h.1, h.2⟩, fun i _ => col_of_le he i, fun _ _ => sep_of_le he⟩
  have h (a : Approx A S) : Regular B (f a) := (a.property.2.reg.mono hab).rows hu
  have hd : (meet f).Long R := meet_long_directed (hr.mono hab) h (by
    intro a b
    obtain ⟨c, hc, hc'⟩ := Approx.directed a b
    exact ⟨c, hm hc, hm hc'⟩) (fun a => hl _ a.property.1 a.property.2)
  have ht : meet f ≤ meet (fun a : Approx A S => a.val) :=
    le_meet fun a => (meet_le f a).trans (a.val.rows_le _)
  have he := ht.trans hs.of_approx
  exact hd.mono ⟨fun _ h => ⟨row_of_le he h, (h (Classical.arbitrary _)).2⟩,
    fun i _ => col_of_le he i, fun _ _ => sep_of_le he⟩

namespace Stage.Reflecting
variable [ShortOrders X]

theorem long_incomp (hs : s.Reflecting) (hr : D₂ s.base r) (ho : IsStrictOrder X r)
    (ht : s.sys.row t) : (s.sys.rows (Incomp r t)).Long R := by
  obtain ⟨J, h⟩ := exists_minimal_pos s.reg.row ho
  apply Sys.long_of_row_approx s.reg s.test (s.base.le_add t)
    (D.atRight (p := Inc r) (D₂.inc hr) t).td
  intro T hle hd
  exact Sys.long_from_ideal (J := J) (fun V hv => by
      obtain ⟨x, hx, he⟩ := h.1.hit hv
      exact ⟨x, Sys.row_of_le hle hx, he⟩)
    (fun i _ hu => hs.many h hr ho i (hd.col i) (fun _ => Sys.col_of_le hle i) hu)
    (fun _ _ h => hd.avoid.symm h)
    (fun y _ hu => hs.keep_sep h hr ho hd.sep hd.avoid (fun _ _ => Sys.sep_of_le hle) y hu)
    (h.1.inc t ht)

theorem incomparable (hs : s.Reflecting) (hr : D₂ s.base r) (ho : IsStrictOrder X r)
    (ht : s.sys.row t) :
    ∃ x, s.sys.row x ∧ FS s.base x t ∧ Inc r x t := by
  have hd := D.atRight (p := Inc r) (D₂.inc hr) t
  obtain ⟨x, ⟨hx, hi⟩, hf⟩ := hs.pick_row (s.sys.rows_le _) (s.base.le_add t)
    (s.base.contains_add t) ((s.reg.mono (s.base.le_add t)).rows hd.td) (hs.long_incomp hr ho ht)
  exact ⟨x, hx, hs.reverse ht hf, hi⟩

end Stage.Reflecting

end Incomparable

end NIPOrders.Cuts
