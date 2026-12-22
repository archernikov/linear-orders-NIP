module

public import NIPOrders.Cuts.Insertion

/-!
# Maximal alternation and complete products of column types

Maximal alternating blocks give a common realization and the separation
lemma `Joint.separate`. We use `Mutual.rectangle` to make one formula
constant on a product while retaining the cut tables. Reflection then
proves `Stage.Reflecting.product_complete` for the selected column types.
-/

@[expose] public section
namespace NIPOrders.Cuts

/-! ## Maximal alternating blocks and a common realization for all the cuts -/

section Capacity
open Function Set
universe u
variable {X Y Z : Type u} [Graph X] [Block X Y] [Block X Z]
  {A B : Base X} {U : Set ℚ} {P : ℚ → Y} {Q : ℚ → Z}
  {R : Y → Z → Prop} {s : Rails U} {γ : ℕ → ℚ} {τ : ℕ → ℕ → ℚ}
  {k : ℕ} {v : ℚ}

theorem Indisc.one {u v : ℚ} (h : Indisc A U P) (hu : u ∈ U) (hv : v ∈ U) :
    Same A (P u) (P v) :=
  (h (f := fun _ : Unit => u) (g := fun _ => v) (fun _ => hu) (fun _ => hv)
    (.const _ _)).atIdx ()

def Capacity (A : Base X) (P : ℚ → Y) (Q : ℚ → Z) (R : Y → Z → Prop)
    (s : Rails U) (γ : ℕ → ℚ) (v : ℚ) (k : ℕ) :=
  ∃ (x : Pairs k → Y) (z : Z), Same (s.base A P Q) (P ∘ γ ∘ place) x ∧
    Same (s.base A P Q) (Q v) z ∧ Osc R x z

variable [Saturated X] [Nonempty X] [Tame X]

theorem Joint.maximize (h : Joint A U P Q) (hr : D₂ A R)
    (hg : Inside s.gap γ) (eg : StrictMono γ) (v : ℚ) :
    ∃ k, Capacity A P Q R s γ v k ∧ ¬ Capacity A P Q R s γ v (k + 1) := by
  classical
  obtain ⟨n, hn⟩ := bounded_osc hr
  have hb {k} (hc : Capacity A P Q R s γ v k) : k < n := by
    obtain ⟨x, z, hx, _, he⟩ := hc
    have ht := Indisc.twins h.left eg (hg.mono s.mid) k
    exact lt_of_not_ge fun e => hn k e x (ht.congr (hx.mono (A.le_add _))) z he
  have h₀ : Capacity A P Q R s γ v 0 :=
    ⟨_, _, .refl _ _, .refl _ _, fun a => a.1.elim0⟩
  let T := (Finset.range n).filter (Capacity A P Q R s γ v)
  have hm {k} (hc : Capacity A P Q R s γ v k) : k ∈ T :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hb hc), hc⟩
  have ht : T.Nonempty := ⟨0, hm h₀⟩
  let k := T.max' ht
  have hk : k ∈ T := T.max'_mem _
  exact ⟨k, (Finset.mem_filter.mp hk).2, fun hc => (Nat.lt_succ_self k).not_ge
    (Finset.le_max' T _ (hm hc))⟩

theorem Joint.common (h : Joint A U P Q) (hr : D₂ A R)
    (hg : Inside s.gap γ) (eg : StrictMono γ) (ht : ∀ j, Inside s.gap (τ j))
    (et : ∀ j, StrictMono (τ j)) (hv : v ∈ s.gap)
    (hab : s.base A P Q ≤ B) (hc : Capacity A P Q R s γ v k) :
    ∃ y, Follows (Stream (blocks P γ k)) B y ∧
      ∀ j, ∃ w, Follows (Stream (Q ∘ τ j)) B w ∧
        Same (s.base A P Q) (Q v) w ∧ Osc R y w := by
  obtain ⟨x, z, hx, hz, he⟩ := hc
  obtain ⟨y, hy⟩ := Follows.realize (Stream (blocks P γ k)) B
  refine ⟨y, hy, fun j => ?_⟩
  have hq : Indisc (s.base A P Q) s.gap Q := Joint.right (h.gap s)
  have hle : A ≤ B := (A.le_add _).trans hab
  obtain ⟨y', w, ho, hy', hw⟩ := h.base_change s hg (ht j) eg (et j) hr hle hx
    ((Indisc.one hq (ht j _) hv).trans hz) he
  obtain ⟨w', hw'⟩ := (hy'.same hy).extend w
  have hfw := hw.congr hw'.right
  exact ⟨w', hfw, Same.eq_of_event (hfw.mono hab) (fun i => Indisc.one hq hv (ht j i)),
    (hw'.apply ((Osc.definable hr k).mono hle)).mp ho⟩

end Capacity

/-! ## Appending one more alternating pair -/

section Append
open Function Set
universe u
variable {X Y Z : Type u} [Graph X] [Block X Y] [Block X Z]
  {A : Base X} {U : Set ℚ} {P : ℚ → Y} {Q : ℚ → Z}
  {R : Y → Z → Prop} {s : Rails U} {γ : ℕ → ℚ}
  {k : ℕ} {v c : ℚ}

def appendPair {T : Type*} (x : Pairs k → T) (y z : T) (a : Pairs (k + 1)) : T :=
  Fin.lastCases (if a.2 then z else y) (fun j => x (j, a.2)) a.1

@[simp] theorem appendPair_cast {T : Type*} (x : Pairs k → T) (y z : T)
    (i : Fin k) (b : Bool) :
    appendPair x y z (i.castSucc, b) = x (i, b) := by simp [appendPair]

@[simp] theorem appendPair_last {T : Type*} (x : Pairs k → T) (y z : T) (b : Bool) :
    appendPair x y z (Fin.last k, b) = (if b then z else y) := by simp [appendPair]

theorem appendPair_map {T T' : Type*} (f : T → T') (x : Pairs k → T) (y z : T) :
    f ∘ appendPair x y z = appendPair (f ∘ x) (f y) (f z) := by
  funext ⟨i, b⟩
  cases i using Fin.lastCases <;> cases b <;> simp

omit [Graph X] in
theorem appendPair_sub {c : Y} (hc : A.Contains c) (k : ℕ) :
    Sub A (fun x : (Pairs k → Y) × Y => appendPair x.1 x.2 c) := by
  apply Sub.family
  rintro ⟨i, b⟩
  cases i using Fin.lastCases with
  | last =>
    cases b
    · simpa using (Sub.snd (Y := Pairs k → Y) (Z := Y) A)
    · simpa using (Sub.const (Y := (Pairs k → Y) × Y) hc)
  | cast i =>
    simpa using ((Sub.fst (Y := Pairs k → Y) (Z := Y) A).idx (i, b))

theorem Osc.append {x : Pairs k → Y} {z : Z} (hx : Osc R x z)
    {a b : Y} (ha : ¬ R a z) (hb : R b z) : Osc R (appendPair x a b) z := by
  rintro ⟨i, e⟩
  cases i using Fin.lastCases with
  | last => cases e <;> simp [ha, hb]
  | cast i => simpa using hx (i, e)

theorem appended_indices (hg : Inside s.gap γ) (eg : StrictMono γ)
    (hc : c ∈ s.gap) (hb : ∀ i, γ i < c) (k : ℕ) :
    let a := appendPair (k := k) (γ ∘ place) c (s.hi 0)
    Inside (s.trim 1).gap a ∧ MatchIdx a (γ ∘ place) := by
  intro a
  let e := (Fin.last k, true)
  have hh : ∀ i : Pairs (k + 1), i ≠ e → a i ∈ s.gap ∧
      place i < place e := by
    rintro ⟨i, b⟩ hi
    cases i using Fin.lastCases with
    | last =>
      cases b
      · simpa [a, e, place] using hc
      · exact (hi rfl).elim
    | cast i =>
      exact ⟨by simpa [a] using hg (place (i, b)), place_before (Fin.castSucc_lt_last i) _ _⟩
  have hea : a e = s.hi 0 := by simp [e, a]
  have ha {i j} (hi : i ≠ e) (hj : j ≠ e) : a i < a j ↔ place i < place j := by
    rcases i with ⟨i, b⟩
    rcases j with ⟨j, d⟩
    cases i using Fin.lastCases <;> cases j using Fin.lastCases
    · cases b <;> cases d <;> simp_all only [e, ne_eq, not_true_eq_false]; simp
    · rename_i j
      cases b
      · exact iff_of_false (by simpa [a] using (hb (place (j, d))).not_gt)
          (place_before (Fin.castSucc_lt_last j) _ _).not_gt
      · exact (hi rfl).elim
    · rename_i i
      cases d
      · exact iff_of_true (by simpa [a] using (hb (place (i, b))))
          (place_before (Fin.castSucc_lt_last i) _ _)
      · exact (hj rfl).elim
    · simp only [a, appendPair_cast, comp_apply, eg.lt_iff_lt, place, Fin.val_castSucc]
  constructor
  · intro i
    by_cases h : i = e
    · rw [h, hea]
      exact ⟨s.between _ _, s.up (by decide : 0 < 1 + 0)⟩
    · exact s.sub_trim 1 (hh i h).1
  · intro i j
    simp only [comp_apply, eg.lt_iff_lt]
    by_cases hi : i = e
    · subst i
      by_cases hj : j = e
      · simp [hj]
      · rw [hea]; exact iff_of_false (hh j hj).1.2.not_gt (hh j hj).2.not_gt
    by_cases hj : j = e
    · rw [hj, hea]; exact iff_of_true (hh i hi).1.2 (hh i hi).2
    exact ha hi hj

end Append

/-! ## Maximality forces the formula on the following interval -/

section MaximalBlock
open Function Set
universe u
variable {X Y Z : Type u} [Graph X] [Block X Y] [Block X Z]
  [Saturated X] [Nonempty X]
  {A B : Base X} {U : Set ℚ} {P : ℚ → Y} {Q : ℚ → Z}
  {R : Y → Z → Prop} {s : Rails U} {γ : ℕ → ℚ}
  {k : ℕ} {v c : ℚ}

theorem Joint.push (h : Joint A U P Q) (hr : D₂ A R)
    (hg : Inside s.gap γ) (eg : StrictMono γ) (hv : v ∈ s.gap)
    (hc : c ∈ s.gap) (hb : ∀ i, γ i < c)
    (hpos : R (P (s.hi 0)) (Q v))
    {x : Pairs k → Y} {y : Y} {z : Z}
    (hx : Same (s.base A P Q) (P ∘ γ ∘ place, P c) (x, y))
    (hz : Same (s.base A P Q) (Q v) z)
    (he : Osc R x z) (hneg : ¬R y z) : Capacity A P Q R s γ v (k + 1) := by
  let a := appendPair (k := k) (γ ∘ place) c (s.hi 0)
  let x' := appendPair x y (P (s.hi 0))
  let t := s.trim 1
  have hle := s.trim_le 1 A P Q
  have hp : (s.base A P Q).Contains (P (s.hi 0)) := by
    have h' := A.contains_add (s.params P Q)
    simp only [Rails.params, Base.contains_pair, Base.contains_array] at h'
    exact h'.1 (.inr 0)
  have ha : Same (t.base A P Q) (P ∘ a) x' := by
    rw [show a = appendPair (k := k) (γ ∘ place) c (s.hi 0) from rfl, appendPair_map]
    exact (hx.map (appendPair_sub hp k)).mono hle
  have hright := (hz.apply ((hr.mono (A.le_add _)).comp
    ((Sub.const hp).pair (Sub.refl _)))).mp hpos
  have ho : Osc R x' z := he.append hneg hright
  obtain ⟨hai, hmatch⟩ := appended_indices hg eg hc hb k
  have ht := h.with_tails t s hai (hg.comp place)
    (c := fun _ : Unit => v) (d := fun _ => v)
    (fun _ => s.sub_trim 1 hv) (fun _ => hv) hmatch (.refl _)
  obtain ⟨⟨u, w⟩, hu⟩ := ht.right.extendLeft (x', z)
  have hf : Same A (P ∘ a, t.params P Q) (P ∘ γ ∘ (place (n := k + 1)), s.params P Q) :=
    ht.map ((Sub.fst _).first.pair (Sub.snd _))
  have hv' : Same A (Q v, t.params P Q) (Q v, s.params P Q) :=
    ht.map (((Sub.fst _).second.idx ()).pair (Sub.snd _))
  have hs : Same A (x', t.params P Q) (u, s.params P Q) :=
    hu.map ((Sub.fst _).first.pair (Sub.snd _))
  have hz' : Same A (z, t.params P Q) (w, s.params P Q) :=
    hu.map ((Sub.fst _).second.pair (Sub.snd _))
  exact ⟨u, w, (hf.symm.trans (ha.pair.trans hs)).over,
    (hv'.symm.trans ((hz.mono hle).pair.trans hz')).over,
    (hu.left.apply (Osc.definable hr _)).mp ho⟩

theorem Joint.following (h : Joint A U P Q) (hr : D₂ A R)
    (hg : Inside s.gap γ) (eg : StrictMono γ) (hv : v ∈ s.gap)
    (hc : c ∈ s.gap) (hb : ∀ i, γ i < c) (hpos : R (P c) (Q v))
    (hmax : ¬ Capacity A P Q R s γ v (k + 1))
    (hab : s.base A P Q ≤ B) (hbc : B.Contains (P c)) {x : Pairs k → Y}
    (hx : Follows (Stream (blocks P γ k)) B x)
    {y : Y} {z : Z} (hy : Same ((s.base A P Q).add x) (P c) y)
    (hz : Same (s.base A P Q) (Q v) z) (he : Osc R x z) : R y z := by
  by_contra hn
  have hj : Indisc (s.base A P Q) s.gap P := Joint.left (h.gap s)
  have hi : Same (s.base A P Q) (P ∘ γ ∘ place, P c) (x, P c) := by
    have hx' : Follows (Stream (blocks P γ k)) ((s.base A P Q).add (P c)) x := by
      exact hx.mono (Base.add_le hab hbc)
    refine (Same.eq_of_event hx' (y := P ∘ γ ∘ place) (fun m => ?_)).pair
    let f := (pairsRank k).chunk γ m
    have hf : Inside s.gap f := fun i => hg _
    have hm : MatchIdx (γ ∘ place) f := fun i j =>
      eg.lt_iff_lt.trans (eg.lt_iff_lt.trans ((pairsRank k).addr_same m i j)).symm
    have ht := hj ((hg.comp (place (n := k))).sum (a := fun _ : Unit => c) (fun _ => hc))
      (hf.sum (a := fun _ : Unit => c) (fun _ => hc))
      (hm.sum (.refl _) (fun _ _ => hb _) (fun _ _ => hb _))
    exact (ht.map (Sub.pair (Sub.family fun i => Sub.atIdx _ (Sum.inl i))
      (Sub.atIdx _ (Sum.inr ())))).over
  exact hmax (h.push hr hg eg hv hc hb
    ((h.one (s.mid hc) (s.inHi 0) (s.mid hv) (s.mid hv)).apply hr |>.mp hpos)
    (hi.trans hy.pair.swap) hz he hn)

end MaximalBlock

/-! ## A definable condition for the remaining factors -/

section Separate
open Function Set
universe u
variable {X Y Z : Type u} [Graph X] [Block X Y] [Block X Z]
  [Saturated X] [Nonempty X] [Tame X]
  {A B : Base X} {U : Set ℚ} {P : ℚ → Y} {Q : ℚ → Z}
  {R : Y → Z → Prop} {s : Rails U} {γ : ℕ → ℚ} {τ : ℕ → ℕ → ℚ}
  {c : ℚ}

theorem Joint.separate (h : Joint A U P Q) (hr : D₂ A R) (hc : c ∈ s.gap)
    (hpos : R (P c) (Q c)) (hg : Inside s.gap γ) (eg : StrictMono γ)
    (hb : ∀ i, γ i < c) (ht : ∀ j, Inside s.gap (τ j)) (et : ∀ j, StrictMono (τ j))
    (hab : s.base A P Q ≤ B) (hm : B.Contains (P c)) :
    ∃ k x, Follows (Stream (blocks P γ k)) B x ∧
      ∃ (p : Y → Prop) (q : Z → Prop),
        D ((s.base A P Q).add x) p ∧ TD ((s.base A P Q).add x) q ∧ p (P c) ∧
        (∀ j, ∃ w, Follows (Stream (Q ∘ τ j)) B w ∧ q w) ∧
        ∀ y z, p y → q z → R y z := by
  obtain ⟨k, hk, hmax⟩ := h.maximize hr hg eg c
  obtain ⟨x, hx, hw⟩ := h.common hr hg eg ht et hc hab hk
  let E := (s.base A P Q).add x
  let q (v : Z) := Same (s.base A P Q) (Q c) v ∧ Osc R x v
  have hle : A ≤ s.base A P Q := A.le_add _
  have hE : A ≤ E := hle.trans (Base.le_add _ _)
  have hq : TD E q :=
    ((Same.typeDef _ _).mono (Base.le_add _ _)).and
      (D.atLeft (p := fun y v => Osc R y v) ((Osc.definable hr k).mono hle) x).td
  have hd : TD E (fun y => ∃ z, q z ∧ ¬ R y z) := TD.ex (F := fun y z => q z ∧ ¬ R y z)
    ((hq.comp (Sub.snd _)).and (hr.not.mono hE).td)
  have he (y) (hy : Same E (P c) y) : ¬ ∃ z, q z ∧ ¬ R y z := by
    rintro ⟨z, ⟨hz, ho⟩, hn⟩
    exact hn (h.following hr hg eg hc hc hb hpos hmax hab hm hx hy hz ho)
  obtain ⟨p, hp, hp', hp''⟩ := (Same.typeDef E (P c)).separate hd he
  refine ⟨k, x, hx, p, q, hp, hq, hp' _ (.refl _ _), hw, fun y z py qz => ?_⟩
  exact Classical.byContradiction fun hn => hp'' y ⟨z, qz, hn⟩ py

end Separate

/-! ## The interior lists stay indiscernible over the new parameters -/

section Interior
open Function Set
universe u
variable {X Y Z : Type u} [Graph X] [Block X Y] [Block X Z]
  {A B : Base X} {U V : Set ℚ} {I J : Type} [Countable I] [Countable J]
  {k r : ℕ} {C : Fin r → ℚ → X} {D : Fin (r + 1) → ℚ → X}

theorem Mutual.base_mono (h : Mutual A U C) (hab : B ≤ A) : Mutual B U C :=
  fun hf hg he => (h hf hg he).mono hab

theorem Mutual.away (h : Mutual A U C) (hvu : V ⊆ U) {w : I → ℚ}
    (hw : Inside U w) (ha : ∀ i, (∀ v ∈ V, w i < v) ∨ ∀ v ∈ V, v < w i) :
    Mutual (A.add (fun i => C i ∘ w)) V C := by
  intro J _ f g hf hg he
  have hm (i : Fin r) : MatchIdx (Sum.elim (f i) w) (Sum.elim (g i) w) := by
    rintro (j|j) (l|l)
    · exact he i j l
    · rcases ha l with h₁|h₁
      · exact iff_of_false (h₁ _ (hf i j)).not_gt (h₁ _ (hg i j)).not_gt
      · exact iff_of_true (h₁ _ (hf i j)) (h₁ _ (hg i j))
    · rcases ha j with h₁|h₁
      · exact iff_of_true (h₁ _ (hf i l)) (h₁ _ (hg i l))
      · exact iff_of_false (h₁ _ (hf i l)).not_gt (h₁ _ (hg i l)).not_gt
    · exact Iff.rfl
  have hh := h (fun i => ((hf i).mono hvu).sum hw) (fun i => ((hg i).mono hvu).sum hw) hm
  exact (hh.map (Sub.pair
    (Sub.family fun i => Sub.family fun j => (Sub.atIdx A i).idx (Sum.inl j))
    (Sub.family fun i => Sub.family fun j => (Sub.atIdx A i).idx (Sum.inr j)))).over

theorem Mutual.prefix (h : Mutual A U D) (hu : U.Nonempty) :
    Mutual A U (fun i : Fin r => D i.castSucc) := by
  intro I _ f g hf hg he
  obtain ⟨q, hq⟩ := hu
  let c := fun _ : I => q
  let f' : Fin (r + 1) → I → ℚ := Fin.lastCases c f
  let g' : Fin (r + 1) → I → ℚ := Fin.lastCases c g
  have hc : Inside U c := fun _ => hq
  have hf' (i) : Inside U (f' i) := by cases i using Fin.lastCases <;> simp [f', hc, hf]
  have hg' (i) : Inside U (g' i) := by cases i using Fin.lastCases <;> simp [g', hc, hg]
  have he' (i) : MatchIdx (f' i) (g' i) := by
    cases i using Fin.lastCases <;> simp [f', g', he, MatchIdx.refl]
  have hm := (h hf' hg' he').map
    (Sub.family fun (i : Fin r) => Sub.atIdx A i.castSucc)
  simpa [f', g'] using hm

theorem Mutual.add_limit {u : ℕ → Y} {y : Y} (h : ∀ n, Mutual (A.add (u n)) U C)
    (hab : A ≤ B) (hc : B.Contains C) (hy : Follows (Stream u) B y) :
    Mutual (A.add y) U C := by
  intro I _ f g hf hg he
  have hm (e : Fin r → I → ℚ) : B.Contains (fun i => C i ∘ e i) := by
    simp only [Base.contains_array] at hc ⊢
    exact fun i j => hc _ _
  have hd : TD B (fun x : Y =>
      Same A ((fun i => C i ∘ f i), x) ((fun i => C i ∘ g i), x)) :=
    ((Same.typeDefPair A).mono hab).comp
      (((Sub.const (hm f)).pair (Sub.refl B)).pair ((Sub.const (hm g)).pair (Sub.refl B)))
  exact (hy.td hd (stream_event.mpr (.of_forall fun i => (h i hf hg he).pair))).over

theorem Mutual.interior (h : Mutual A U D) {s : Rails U}
    {γ : ℕ → ℚ} (hg : Inside s.gap γ) (hv : V ⊆ s.gap)
    (hb : ∀ i, ∀ v ∈ V, γ i < v)
    {x : Pairs k → Fin r → X} (hx : Follows (Stream (blocks (front D) γ k)) B x)
    (hab : s.base A (front D) (finalCol D) ≤ B) (hD : B.Contains D) :
    Mutual ((s.base A (front D) (finalCol D)).add x) V D := by
  refine Mutual.add_limit (fun j => ?_) hab hD hx
  let w := Sum.elim s.idx ((pairsRank k).chunk γ j)
  have hw : Inside U w := s.inside.sum (fun _ => s.mid (hg _))
  have ha (i) : (∀ v ∈ V, w i < v) ∨ ∀ v ∈ V, v < w i := by
    rcases i with (i|i)|i
    · exact .inl fun _ hv' => lt_of_le_of_lt (s.down.antitone (Nat.zero_le i)) (hv hv').1
    · exact .inr fun _ hv' => (hv hv').2.trans_le (s.up.monotone (Nat.zero_le i))
    · exact .inl (hb _)
  let E := A.add (fun i => D i ∘ w)
  suffices he : (s.base A (front D) (finalCol D)).add (blocks (front D) γ k j) ≤ E from
    by
      intro I _ f g hf hg hfg
      exact Mutual.base_mono (h.away (hv.trans s.mid) hw ha) he hf hg hfg
  have hm : E.Contains (fun i => D i ∘ w) := A.contains_add _
  simp only [Base.contains_array] at hm
  apply Base.add_le
  · apply Base.add_le (A.le_add _)
    simp only [Rails.params, Base.contains_pair, Base.contains_array]
    exact ⟨fun j i => hm i.castSucc (.inl j), fun j => hm (Fin.last r) (.inl j)⟩
  · simp only [Base.contains_array]
    exact fun i l => hm l.castSucc (.inr i)

end Interior

/-! ## Rectangles deciding a formula while allowing every designated cut -/

section RectangleType
open Function Set
universe u
variable {X : Type u} [Graph X] [Saturated X] [Nonempty X] [Tame X]
  {A B : Base X} {r : ℕ} {τ : ℕ → ℕ → ℚ} {c d e l u : ℚ}

def putLast {Y : Type*} (y : Fin r → Y) (z : Y) : Fin (r + 1) → Y := Fin.lastCases z y

@[simp] theorem putLast_cast {Y : Type*} (y : Fin r → Y) (z : Y) (i : Fin r) :
    putLast y z i.castSucc = y i := by simp [putLast]
@[simp] theorem putLast_end {Y : Type*} (y : Fin r → Y) (z : Y) :
    putLast y z (Fin.last r) = z := by simp [putLast]
@[simp] theorem putLast_join {Y : Type*} (y : Fin (r + 1) → Y) :
    putLast (fun i : Fin r => y i.castSucc) (y (Fin.last r)) = y := by
  funext i; cases i using Fin.lastCases <;> simp

omit [Graph X] [Saturated X] [Nonempty X] [Tame X] in
theorem putLast_sub (A : Base X) (r : ℕ) :
    Sub A (fun t : (Fin r → X) × X => putLast t.1 t.2) := by
  apply Sub.family
  intro i
  cases i using Fin.lastCases with
  | last => simpa using (Sub.snd (Y := Fin r → X) (Z := X) A)
  | cast i => simpa using ((Sub.fst (Y := Fin r → X) (Z := X) A).idx i)

def Rect (B : Base X) (C : Fin r → ℚ → X) (τ : ℕ → ℕ → ℚ)
    (p : (Fin r → X) → Prop) :=
  ∃ (E : Base X) (q : Fin r → X → Prop), B ≤ E ∧ (∀ i, TD E (q i)) ∧
    (∀ i j, ∃ y, Follows (Stream (C i ∘ τ j)) B y ∧ q i y) ∧
    ∀ y, (∀ i, q i (y i)) → p y

theorem Mutual.rectangle {C : Fin r → ℚ → X}
    (h : Mutual A (Ioo l u) C) (hl : l < d) (hu : e < u) (hc : c ∈ Ioo d e)
    (ht : ∀ j, Inside (Ioo d e) (τ j)) (et : ∀ j, StrictMono (τ j))
    (hab : A ≤ B) (hC : B.Contains C) {p : (Fin r → X) → Prop}
    (hp : D A p) (he : p (fun i => C i c)) : Rect B C τ p := by
  induction r generalizing A B l u with
  | zero =>
    refine ⟨B, Fin.elim0, le_rfl, fun i => i.elim0, fun i => i.elim0, fun y _ => ?_⟩
    rwa [Subsingleton.elim y (fun i => C i c)]
  | succ r ih =>
    obtain ⟨s, hs₁, hs₂⟩ := Rails.surrounds hl (hc.1.trans hc.2) hu
    obtain ⟨d', hl', hd'⟩ := exists_between hs₁
    obtain ⟨e', he', hu'⟩ := exists_between hs₂
    obtain ⟨γ, eg, hg⟩ := growing hl'
    have hγ : Inside s.gap γ := fun i =>
      ⟨(hg i).1, (hg i).2.trans (hd'.trans (hc.1.trans (hc.2.trans hs₂)))⟩
    have hv : Ioo d' e' ⊆ s.gap := Ioo_subset_Ioo hl'.le hu'.le
    have hv' : Ioo d e ⊆ s.gap := Ioo_subset_Ioo hs₁.le hs₂.le
    let P := front C
    let Q := finalCol C
    let R (y : Fin r → X) (z : X) := p (putLast y z)
    have hr : D₂ A R := hp.comp (putLast_sub A r)
    have hpos : R (P c) (Q c) := by
      change p (putLast (fun i : Fin r => C i.castSucc c) (C (Fin.last r) c))
      rw [show putLast (fun i : Fin r => C i.castSucc c) (C (Fin.last r) c) =
        (fun i => C i c) from putLast_join (fun i => C i c)]
      exact he
    have hJ : Joint A (Ioo l u) P Q := h.joint ⟨c, s.mid (hv' hc)⟩
    simp only [Base.contains_array] at hC
    have hB : s.base A P Q ≤ B := by
      apply Base.add_le hab
      simp only [Rails.params, Base.contains_pair, Base.contains_array]
      exact ⟨fun _ _ => hC _ _, fun _ => hC _ _⟩
    have hm : B.Contains (P c) := (Base.contains_array _ _).mpr fun _ => hC _ _
    obtain ⟨k, x, hx, g, q, hg', hq, hgc, hq', hR⟩ :=
      hJ.separate hr (hv' hc) hpos hγ eg (fun i => (hg i).2.trans (hd'.trans hc.1))
        (fun j => (ht j).mono hv') et hB hm
    let D := fun i : Fin r => C i.castSucc
    have hmut : Mutual ((s.base A P Q).add x) (Ioo d' e') C :=
      Mutual.interior h hγ hv (fun i _ hy => (hg i).2.trans hy.1) hx hB
        (by simpa only [Base.contains_array])
    have hpre : Mutual ((s.base A P Q).add x) (Ioo d' e') D :=
      Mutual.prefix hmut ⟨c, hd'.trans hc.1, hc.2.trans he'⟩
    have hle := Base.add_le (hB.trans (B.le_add x)) (B.contains_add x)
    have hD : (B.add x).Contains D := by
      apply Base.Contains.mono _ (B.le_add x)
      simp only [Base.contains_array]
      exact fun i j => hC _ _
    obtain ⟨E, w, hE, hw, hw', hwg⟩ := ih hpre hd' he' hle hD hg' hgc
    have hBE := (B.le_add x).trans hE
    refine ⟨E, putLast w q, hBE, ?_, ?_, fun y hy => ?_⟩
    · intro i
      cases i using Fin.lastCases with
      | last => rw [putLast_end]; exact hq.mono (hle.trans hE)
      | cast i => rw [putLast_cast]; exact hw i
    · intro i j
      cases i using Fin.lastCases with
      | last => rw [putLast_end]; exact hq' j
      | cast i =>
        rw [putLast_cast]
        obtain ⟨z, hz, hz'⟩ := hw' i j
        exact ⟨z, hz.mono (B.le_add _), hz'⟩
    · have hg'' := hwg (fun i => y i.castSucc) (fun i => by simpa using hy i.castSucc)
      have hq'' : q (y (Fin.last r)) := by simpa using hy (Fin.last r)
      simpa only [R, putLast_join] using hR _ _ hg'' hq''

end RectangleType

/-! ## Simultaneous refinements in two sections -/

section CopyLemma
open Function Set
universe u
variable {X : Type u} [Graph X] {R : X → X → Prop}
  {I H : Type} [Finite H] {s : Stage I R}
  {d r n : ℕ} {a : Fin r → I} {f : H → I} {b : H → Bool}

/-- Column restrictions and exterior realizations common to both sections. -/
structure CutBox (s : Stage I R) (a : Fin r → I) (f : H → I) (b : H → Bool) where
  z : H → X
  mem : ∀ i, s.sys.col (f i) (z i)
  B : Base X
  ext : s.base.add z ≤ B
  q : Fin r → X → Prop
  td : ∀ i, TD B (q i)
  long : ∀ η, ((s.sys.rows (Pins R z b η)).cols (guardAxes a q)).Long R

namespace CutBox
variable (L : CutBox s a f b)

theorem base : s.base ≤ L.B := (s.base.le_add _).trans L.ext

def st (η : Bool) : Stage I R where
  base := L.B
  sys := (s.sys.rows (Pins R L.z b η)).cols (guardAxes a L.q)
  test := s.test.mono L.base
  reg := ((s.reg.mono L.base).rows
    (((D.atLeft (p := fun z => Pins R z b η) (Pins.definable s.test b η) L.z).mono L.ext).td)).cols
      (fun i => TD.all fun j => (L.td j).guard (a j = i))
  long := L.long η

theorem le (η) : s ≤ L.st η :=
  ⟨L.base, ⟨fun _ h => h.1, fun _ _ h => h.1, fun _ _ => id⟩⟩

theorem holds (η) (i) {c : X} (hc : (L.st η).sys.col (a i) c) : L.q i c := hc.2 i rfl

end CutBox

variable [Finite I] [Nonempty X] [Saturated X] [Tame X]

theorem FreeSigns.decide_on {a : Fin (d + 1) → I} (ht : Threshold R d)
    (ha : Injective a) (hf : Injective f) (h : FreeSigns s a f b)
    {p : (H → X) → (Fin (d + 1) → X) → Prop} (hp : D₂ s.base p) :
    ∃ L : CutBox s a f b, ∀ x y, (∀ i, L.q i (x i)) → (∀ i, L.q i (y i)) →
      (p L.z x ↔ p L.z y) := by
  classical
  obtain ⟨z, C, hC, hall⟩ := h.extract_tables ht hf
  obtain ⟨τ, hτ, hτ'⟩ := ordered_streams (by decide : (0 : ℚ) < 2)
  obtain ⟨B, hB, hD⟩ := hall.replace hτ s.reg s.test
  let E := (B.add C).add z
  have hle : B ≤ E := (B.le_add C).trans (Base.le_add _ _)
  have hab : s.base.add z ≤ E := Base.add_le (hB.trans hle) ((B.add C).contains_add z)
  have hc : E.Contains C := (B.contains_add C).mono (Base.le_add _ _)
  let target (y) := p z y ↔ p z (fun i => C i 1)
  have hd : D (s.base.add z) target :=
    (D.atLeft (p := p) hp z).iff (D.const _ _)
  have hm : Mutual (s.base.add z) (Ioo (-1) 3) C :=
    fun ha hb he => hC (fun i => (ha i).mono (subset_univ _)) (fun i => (hb i).mono (subset_univ _)) he
  obtain ⟨A, q, hA, hq, hf', he⟩ := hm.rectangle (c := 1) (d := 0) (e := 2)
    (by decide) (by decide) (by constructor <;> decide) hτ' hτ.grows hab hc hd Iff.rfl
  have hz := (hall 1 (fun _ _ => 0) (fun _ _ _ h' => by omega)).1
  choose D hF hq' using hf'
  have hl := Table.guard (S := s.sys) (R := R) (f := f) (b := b) (h := z) (P := q) ha
    (fun n => ⟨fun i j => D i j.val, hD n _ (fun i j => (hF i j.val).mono hle),
      fun i j => hq' i j.val⟩)
  exact ⟨⟨z, hz, A, hab.trans hA, q, hq, hl⟩, fun x y hx hy => (he x hx).trans (he y hy).symm⟩

end CopyLemma

/-! ## Completeness of small products and large row fibers -/

section Complete
open Function Set
universe u
variable {X : Type u} [Graph X] [Nonempty X] [Saturated X]
  {R : X → X → Prop} {I H J : Type} [Finite I] [Finite H] [Finite J]
  {s : Stage I R} {d r : ℕ} {a : Fin (d + 1) → I} {f : H → I} {b : H → Bool}

theorem Stage.Reflecting.product_complete [Tame X] (hs : s.Reflecting)
    (ht : Threshold R d) (ha : Injective a) {x y : Fin (d + 1) → X}
    (hx : ∀ i, s.sys.col (a i) (x i)) (hy : ∀ i, s.sys.col (a i) (y i)) :
    Same s.base x y := by
  intro p hp
  have hf : FreeSigns s a (Empty.elim : Empty → I) Empty.elim := .inl inferInstance
  obtain ⟨L, hL⟩ := hf.decide_on ht ha (fun i => i.elim) (p := fun _ y => p y)
    (hp.comp (Sub.snd _))
  let t := L.st false
  have h := L.le false
  obtain ⟨u, hu⟩ := hs.row.exists_mem
  have both {v : Fin (d + 1) → X} (hv : ∀ i, s.sys.col (a i) (v i)) :
      ∃ w, (p w ↔ p v) ∧ ∀ i, L.q i (w i) := by
    obtain ⟨⟨_, w⟩, hw, _, hw'⟩ := hs.product h.1 t.reg h.2 t.long
      (P := fun z => p z.2 ↔ p v) ((hp.comp (Sub.snd _)).iff (D.const _ _)) hu hv Iff.rfl
    exact ⟨w, hw, fun i => L.holds _ i (hw' i)⟩
  obtain ⟨u, he, hu⟩ := both hx
  obtain ⟨v, he', hv⟩ := both hy
  exact he.symm.trans ((hL u v hu hv).trans he')

theorem Stage.Reflecting.project_long (hs : s.Reflecting)
    {g : J → I} {u : J → Bool} (h : s.sys.Proj R g u)
    {z : J → X} (hz : ∀ i, s.sys.col (g i) (z i)) :
    (s.sys.rows (fun x => ∀ i, R x (z i) ↔ u i = true)).Long R := by
  obtain ⟨w, hw, rfl⟩ := h
  obtain ⟨F, hF, hv⟩ := hs.co hw
  have he := s.base.le_add z
  have hm := (Base.contains_array _ _).mp (s.base.contains_add z)
  exact (hs.weave hF hv he).long.mono
    ⟨fun _ hx => ⟨hx.1, fun i => (hv _).at_param (s.test.mono he) (hz i) (hm i) hx.2⟩,
      fun _ _ => id, fun _ _ => id⟩

def FiberRows (R : X → X → Prop) (b : H → Bool) (u : J → Bool) (η δ : Bool)
    (z : H → X) (c : J → X) (x : X) := Pins R z b η x ∧ Pins R c u δ x

def GoodColumns (S : Sys I X) (R : X → X → Prop) (f : H → I) (g : J → I)
    (b : H → Bool) (u : J → Bool) (η : Bool) (z : H → X) (c : J → X) :=
  (∀ i, S.col (f i) (z i)) ∧ (∀ i, S.col (g i) (c i)) ∧
  ∀ δ, (S.rows (FiberRows R b u η δ z c)).Long R

omit [Nonempty X] [Saturated X] in
theorem FiberRows.definable {A : Base X} (hr : D₂ A R) (b : H → Bool) (u : J → Bool) (η δ : Bool) :
    D₂ A (fun t : (H → X) × (J → X) => FiberRows R b u η δ t.1 t.2) :=
  ((Pins.definable hr b η).comp ((Sub.fst _).first.pair (Sub.snd _))).and
    ((Pins.definable hr u δ).comp ((Sub.fst _).second.pair (Sub.snd _)))

theorem GoodColumns.closed (s : Stage I R) (f : H → I) (g : J → I)
    (b : H → Bool) (u : J → Bool) (η : Bool) :
    TD₂ s.base (GoodColumns s.sys R f g b u η) := by
  refine (TD.all fun i => (s.reg.col (f i)).comp ((Sub.fst _).idx i)).and
    ((TD.all fun i => (s.reg.col (g i)).comp ((Sub.snd _).idx i)).and (TD.all fun δ => ?_))
  exact (s.reg.family_rows (p := fun t : (H → X) × (J → X) => FiberRows R b u η δ t.1 t.2)
    (FiberRows.definable s.test b u η δ).td).long s.test

end Complete

end NIPOrders.Cuts
