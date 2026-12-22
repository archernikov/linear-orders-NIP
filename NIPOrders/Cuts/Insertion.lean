module

public import NIPOrders.Cuts.Indiscernibles

/-!
# NIP and insertions into indiscernible sequences

NIP bounds oscillation on pairs of consecutive blocks. We use this bound
to exchange insertions while preserving the required types. The results
`Joint.exchange` and `Joint.base_change` are used to separate a single
formula on a product of cuts.
-/

@[expose] public section
namespace NIPOrders.Cuts

/-! ## Naming the two tails of each indiscernible list -/

section Rails
open Function Set
universe u
variable {X Y Z : Type u} [Graph X] [Block X Y] [Block X Z]
  {A B : Base X} {I J K : Type} {r : ℕ} {U V : Set ℚ}
  {P : ℚ → Y} {Q : ℚ → Z}

abbrev Tails := ℕ ⊕ ℕ

structure Rails (U : Set ℚ) where
  lo : ℕ → ℚ
  hi : ℕ → ℚ
  down : StrictAnti lo
  up : StrictMono hi
  sep : lo 0 < hi 0
  inLo : Inside U lo
  inHi : Inside U hi
  mid' : ∀ {a b c}, a ∈ U → b ∈ U → a ≤ c → c ≤ b → c ∈ U
  mid : Ioo (lo 0) (hi 0) ⊆ U

namespace Rails
variable (s : Rails U)

def idx := Sum.elim s.lo s.hi
def gap := Ioo (s.lo 0) (s.hi 0)

def params (P : ℚ → Y) (Q : ℚ → Z) := (P ∘ s.idx, Q ∘ s.idx)

def base (A : Base X) (P : ℚ → Y) (Q : ℚ → Z) := A.add (s.params P Q)

theorem between (i j) : s.lo i < s.hi j :=
  lt_of_le_of_lt (s.down.antitone (Nat.zero_le i))
    (s.sep.trans_le (s.up.monotone (Nat.zero_le j)))

theorem inside : Inside U s.idx := s.inLo.sum s.inHi

theorem lower {a : I → ℚ} (h : Inside s.gap a) : Earlier s.lo a :=
  fun i j => lt_of_le_of_lt (s.down.antitone (Nat.zero_le i)) (h j).1

theorem upper {a : I → ℚ} (h : Inside s.gap a) : Earlier a s.hi :=
  fun i j => (h i).2.trans_le (s.up.monotone (Nat.zero_le j))

theorem match_idx (t : Rails U) : MatchIdx s.idx t.idx :=
  MatchIdx.sum (.anti s.down t.down) (.mono s.up t.up) s.between t.between

theorem outside {a b : I → ℚ} (ha : Inside s.gap a)
    (h : MatchIdx a b) (t : Rails U) (hb' : Inside t.gap b) :
    MatchIdx (Sum.elim a s.idx) (Sum.elim b t.idx) := by
  rintro (i|i) (j|j)
  · exact h _ _
  · cases j with
    | inl j => exact iff_of_false (s.lower ha j i).not_gt (t.lower hb' j i).not_gt
    | inr j => exact iff_of_true (s.upper ha i j) (t.upper hb' i j)
  · cases i with
    | inl i => exact iff_of_true (s.lower ha i j) (t.lower hb' i j)
    | inr i => exact iff_of_false (s.upper ha j i).not_gt (t.upper hb' j i).not_gt
  · exact s.match_idx t _ _

theorem surrounds {l u d e : ℚ} (hl : l < d) (hd : d < e) (hu : e < u) :
    ∃ s : Rails (Ioo l u), s.lo 0 < d ∧ e < s.hi 0 := by
  obtain ⟨a, ha, ha'⟩ := falling hl
  obtain ⟨b, hb, hb'⟩ := growing hu
  have hav : Inside (Ioo l u) a := fun i => ⟨(ha' i).1, (ha' i).2.trans (hd.trans hu)⟩
  have hbv : Inside (Ioo l u) b := fun i => ⟨(hl.trans hd).trans (hb' i).1, (hb' i).2⟩
  exact ⟨⟨a, b, ha, hb, (ha' 0).2.trans (hd.trans (hb' 0).1), hav, hbv,
    fun ha hb h k => ⟨ha.1.trans_le h, k.trans_lt hb.2⟩,
    Ioo_subset_Ioo (hav 0).1.le (hbv 0).2.le⟩, (ha' 0).2, (hb' 0).1⟩

def trim (N : ℕ) : Rails U where
  lo n := s.lo (N + n)
  hi n := s.hi (N + n)
  down := fun _ _ h => s.down (Nat.add_lt_add_left h _)
  up := fun _ _ h => s.up (Nat.add_lt_add_left h _)
  sep := s.between _ _
  inLo := fun _ => s.inLo _
  inHi := fun _ => s.inHi _
  mid := by
    intro x h
    by_cases hl : x ≤ s.lo 0
    · exact s.mid' (s.inLo (N + 0)) (s.inLo 0) h.1.le hl
    by_cases hu : s.hi 0 ≤ x
    · exact s.mid' (s.inHi 0) (s.inHi (N + 0)) hu h.2.le
    exact s.mid ⟨lt_of_not_ge hl, lt_of_not_ge hu⟩
  mid' := s.mid'

omit [Graph X] in
theorem trim_le (N) (A : Base X) (P : ℚ → Y) (Q : ℚ → Z) :
    (s.trim N).base A P Q ≤ s.base A P Q := by
  let g : Tails → Tails := Sum.map (N + ·) (N + ·)
  have he : (s.trim N).idx = s.idx ∘ g := by funext i; cases i <;> rfl
  apply Base.add_le (A.le_add _)
  have hm := A.contains_add (s.params P Q)
  simp only [params, Base.contains_pair, Base.contains_array] at hm
  simp only [params, he, Base.contains_pair, Base.contains_array]
  exact ⟨fun i => hm.1 (g i), fun i => hm.2 (g i)⟩

theorem sub_trim (N) : s.gap ⊆ (s.trim N).gap :=
  Ioo_subset_Ioo (s.down.antitone (Nat.zero_le _)) (s.up.monotone (Nat.zero_le _))

end Rails

namespace Joint
variable [Countable I] [Countable J] {a b : I → ℚ} {c d : J → ℚ}

theorem with_tails (h : Joint A U P Q) (s t : Rails U)
    (ha : Inside s.gap a) (hb : Inside t.gap b) (hc : Inside s.gap c) (hd : Inside t.gap d)
    (hab : MatchIdx a b) (hcd : MatchIdx c d) :
    Same A ((P ∘ a, Q ∘ c), s.params P Q) ((P ∘ b, Q ∘ d), t.params P Q) := by
  have he := h ((ha.mono s.mid).sum s.inside) ((hb.mono t.mid).sum t.inside)
    ((hc.mono s.mid).sum s.inside) ((hd.mono t.mid).sum t.inside)
    (s.outside ha hab t hb) (s.outside hc hcd t hd)
  exact he.map (Sub.pair
    (Sub.pair (Sub.family fun i => (Sub.fst _).idx (Sum.inl i))
      (Sub.family fun j => (Sub.snd _).idx (Sum.inl j)))
    (Sub.pair (Sub.family fun i => (Sub.fst _).idx (Sum.inr i))
      (Sub.family fun j => (Sub.snd _).idx (Sum.inr j))))

theorem gap (h : Joint A U P Q) (s : Rails U) : Joint (s.base A P Q) s.gap P Q :=
  fun ha hb hc hd e e' =>
    (h.with_tails s s ha hb hc hd e e').over

end Joint

end Rails

/-! ## The NIP bound for disjoint alternating pairs -/

section ChangesNIP
open Function Set
universe u
variable {X Y Z : Type u} [Graph X] [Block X Y] [Block X Z]
  {A B : Base X} {n k m : ℕ} {U : Set ℚ}
  {P : ℚ → Y} {Q : ℚ → Z} {R : Y → Z → Prop}

abbrev Pairs (n : ℕ) := Fin n × Bool
def place (a : Pairs n) := 2 * a.1.val + a.2.toNat

theorem place_lt (a : Pairs n) : place a < 2 * n := by
  rcases a with ⟨j, _|_⟩ <;> simp [place]; omega

theorem place_inj : Injective (place (n := n)) := by
  rintro ⟨j, _|_⟩ ⟨i, _|_⟩ <;> simp [place] <;> omega

theorem place_before {i j : Fin n} (h : i < j) (a b : Bool) : place (i, a) < place (j, b) := by
  cases a <;> cases b <;> simp [place] <;> omega

theorem place_order {v : ℕ → ℚ} (hv : StrictMono v) {e : Fin n → Fin k}
    (he : StrictMono e) (b : Fin n → Bool) :
    StrictMono (fun i => v (place (e i, b i))) := fun _ _ h => hv (place_before (he h) _ _)

def Twins (A : Base X) (x : Pairs n → Y) :=
  ∀ b : Fin n → Bool, Same A (fun i => x (i, b i)) (fun i => x (i, false))

theorem Twins.congr {x y : Pairs n → Y} (h : Twins A x) (e : Same A x y) : Twins A y := by
  have he (b : Fin n → Bool) : Same A (fun i => x (i, b i)) (fun i => y (i, b i)) :=
    e.map (Sub.family fun i => Sub.atIdx A (i, b i))
  exact fun b => (he b).symm.trans ((h b).trans (he _))

theorem Twins.sub {x : Pairs n → Y} (h : Twins A x) {f : Fin k → Fin n} (hf : Injective f) :
    Twins A (fun a => x (f a.1, a.2)) := by
  classical
  intro b
  let u := extend f b (fun _ => false)
  have hu := (h u).map (Sub.family (f := fun z i => z (f i)) fun i => Sub.atIdx A (f i))
  simpa [u, hf.extend_apply] using hu

theorem Indisc.twins (hp : Indisc A U P) {v : ℕ → ℚ} (hv : StrictMono v) (hu : Inside U v)
    (k : ℕ) : Twins A (fun i : Pairs k => P (v (place i))) := by
  intro b
  exact hp (hu.comp (fun i => place (i, b i))) (hu.comp (fun i => place (i, false)))
    (.mono (place_order hv strictMono_id b) (place_order hv strictMono_id _))

def Osc (R : Y → Z → Prop) (x : Pairs k → Y) (z : Z) :=
  ∀ a, R (x a) z ↔ a.2 = true

theorem Osc.definable (hr : D₂ A R) (k : ℕ) :
    D₂ A (fun (x : Pairs k → Y) z => Osc R x z) :=
  D.all fun a => (hr.comp (((Sub.fst _).idx a).pair (Sub.snd _))).iff (D.const _ _)

variable [Saturated X] [Nonempty X] [Tame X]

theorem bounded_osc (hr : D₂ A R) :
    ∃ n, ∀ k ≥ n, ∀ x : Pairs k → Y, Twins A x → ∀ z, ¬ Osc R x z := by
  classical
  have hd : D₂ A (fun z x => R x z) := hr.comp ((Sub.snd _).pair (Sub.fst _))
  obtain ⟨n, hn⟩ := Tame.bound (r := fun z x => R x z) hd
  refine ⟨n, fun k e x hx z h => hn ⟨fun i => x (Fin.castLE e i, false), fun s => ?_⟩⟩
  let t : Pairs n → Y := fun a => x (Fin.castLE e a.1, a.2)
  have ht : Twins A t := hx.sub (Fin.strictMono_castLE e).injective
  let b (i : Fin n) := decide (i ∈ s)
  obtain ⟨z', hz⟩ := (ht b).extend z
  refine ⟨z', fun i => ?_⟩
  have hb := (hz.map (((Sub.fst _).idx i).pair (Sub.snd _))).apply hr
  exact hb.symm.trans ((h (Fin.castLE e i, b i)).trans (by simp [b]))

theorem bounded_test (A : Base X) {p : Y → Prop} (hp : D B p) :
    ∃ n, ∀ k ≥ n, ∀ x : Pairs k → Y, Twins A x → ¬ ∀ a, p (x a) ↔ a.2 = true := by
  obtain ⟨m, z, R, _, hr, he⟩ := hp.params A
  obtain ⟨n, hn⟩ := bounded_osc (R := R) hr
  exact ⟨n, fun k h x hx ho => hn k h x hx z fun a => (he _).symm.trans (ho a)⟩

end ChangesNIP

/-! ## Simultaneous limit conditions by separate insertions -/

section Attempts
open Function Set Filter
universe u
variable {X Y Z : Type u} [Graph X] [Block X Y] [Block X Z]
  {A B : Base X} {n k m : ℕ} {p : Y → Prop} {q : Z → Prop}
  {x : Pairs n → Y} {z : Pairs n → Z}

/-- If both individual insertions preserve the type of the arrays,
a failed pair of requirements can be recorded in one of them. -/
theorem record_failures (good : ∀ a, p (x a) ∧ q (z a))
    (step : ∀ y v, Same A (x, z) (y, v) → ∀ a : Pairs n,
      (∃ b, ¬ p b ∧ Same A (y, v) (update y a b, v)) ∨
      (∃ c, ¬ q c ∧ Same A (y, v) (y, update v a c))) :
    ∃ y v, Same A (x, z) (y, v) ∧ (∀ i, p (y (i, true)) ∧ q (v (i, true))) ∧
      ∀ i, ¬ p (y (i, false)) ∨ ¬ q (v (i, false)) := by
  classical
  suffices h : ∀ s : Finset (Fin n), ∃ y v, Same A (x, z) (y, v) ∧
      (∀ i, p (y (i, true)) ∧ q (v (i, true))) ∧
      ∀ i ∈ s, ¬ p (y (i, false)) ∨ ¬ q (v (i, false)) by
    obtain ⟨y, v, he, hg, hb⟩ := h Finset.univ
    exact ⟨y, v, he, hg, fun i => hb i (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨x, z, .refl _ _, fun _ => good _, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨y, v, he, hg, hb⟩ := ih
    rcases step y v he (i, false) with ⟨b, hp, h⟩|⟨c, hq, h⟩
    · refine ⟨_, _, he.trans h, fun j => by simpa using hg j, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|e
      · exact .inl (by simpa using hp)
      · have hne : j ≠ i := fun t => hi (t ▸ e)
        simpa [hne] using hb j e
    · refine ⟨_, _, he.trans h, fun j => by simpa using hg j, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|e
      · exact .inr (by simpa using hq)
      · have hne : j ≠ i := fun t => hi (t ▸ e)
        simpa [hne] using hb j e

theorem many_failures (hn : k + m ≤ n)
    (good : ∀ i, p (x (i, true)) ∧ q (z (i, true)))
    (bad : ∀ i, ¬ p (x (i, false)) ∨ ¬ q (z (i, false))) :
    (∃ e : Fin k ↪o Fin n, ∀ a : Pairs k, p (x (e a.1, a.2)) ↔ a.2 = true) ∨
    (∃ e : Fin m ↪o Fin n, ∀ a : Pairs m, q (z (e a.1, a.2)) ↔ a.2 = true) := by
  classical
  let s := Finset.univ.filter (fun i => ¬p (x (i, false)))
  have hcard : s.card + sᶜ.card = n := by
    rw [Finset.card_compl, Nat.add_sub_of_le (Finset.card_le_univ s), Fintype.card_fin]
  by_cases h : k ≤ s.card
  · left
    let e := (ProjectionLimits.finInitialEmbedding h).trans (s.orderEmbOfFin rfl)
    have hf (i) : ¬ p (x (e i, false)) := (Finset.mem_filter.mp (s.orderEmbOfFin_mem rfl _)).2
    refine ⟨e, ?_⟩
    rintro ⟨i, _|_⟩ <;> simp [hf, (good _).1]
  · right
    have hle : m ≤ sᶜ.card := by omega
    let e := (ProjectionLimits.finInitialEmbedding hle).trans (sᶜ.orderEmbOfFin rfl)
    have hf (i) : ¬ q (z (e i, false)) := (bad _).resolve_left
      (fun hp => (Finset.mem_compl.mp (sᶜ.orderEmbOfFin_mem rfl (Fin.castLE hle i)))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩))
    refine ⟨e, ?_⟩
    rintro ⟨i, _|_⟩ <;> simp [hf, (good _).2]

theorem frequent_thin {p : ℕ → Prop} (h : ∀ᶠ i in (hyperfilter ℕ).toFilter, p i) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ i, p (f i) := by
  have large (k : ℕ) : ∃ j, k < j ∧ p j :=
    (((eventually_ge_atTop (k + 1)).filter_mono Nat.hyperfilter_le_atTop).and h).exists
  choose g hg hp using large
  let f : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (g 0) (fun _ i => g i)
  refine ⟨f, strictMono_nat_of_lt_succ (fun n => hg (f n)), fun i => ?_⟩
  cases i with
  | zero => exact hp 0
  | succ i => exact hp (f i)

end Attempts

/-! ## Transporting separate insertions and obtaining both limits -/

section Exchange
open Function Set Filter
universe u
variable {X Y Z W : Type u} [Graph X] [Block X Y] [Block X Z] [Block X W]
  {A B : Base X} {n k m : ℕ} {I : Type} [Countable I] [DecidableEq I]
  {p : Y → Prop} {q : Z → Prop} {R : Y → Z → Prop}

omit [Graph X] in
theorem Sub.update {f : W → I → Y} {g : W → Y} (hf : Sub A f) (i : I) (hg : Sub A g) :
    Sub A (fun x => Function.update (f x) i (g x)) := by
  apply Sub.family
  intro j
  by_cases e : j = i
  · subst j; simpa using hg
  · simpa [e] using hf.idx j

def Double (A : Base X) (R : Y → Z → Prop) (x : I → Y) (z : I → Z) (i : I) :=
  ∃ y v, R y v ∧ Same A (x, z) (update x i y, z) ∧ Same A (x, z) (x, update z i v)

variable [Nonempty X] [Saturated X]
variable {x x' : I → Y} {z z' : I → Z} {i : I}

theorem Double.move (hd : Double A R x z i) (hr : TD₂ A R) (h : Same A (x, z) (x', z')) :
    Double A R x' z' i := by
  obtain ⟨y, v, hy, he, hf⟩ := hd
  obtain ⟨⟨y', v'⟩, hu⟩ := h.extend (y, v)
  refine ⟨y', v', (hu.right.td hr).mp hy, ?_, ?_⟩
  · exact (h.symm.trans he).trans (hu.map
      (((Sub.fst _).first.update i (Sub.snd _).first).pair (Sub.fst _).second))
  · exact (h.symm.trans hf).trans (hu.map
      ((Sub.fst _).first.pair ((Sub.fst _).second.update i (Sub.snd _).second)))

/-- The arrays below are the two lists of candidate blocks. The type
of their union need only allow one insertion at a time. -/
def Exchange (A : Base X) (R : Y → Z → Prop) (a : ℕ → Y) (b : ℕ → Z) :=
  ∀ n (f g : ℕ → ℕ), StrictMono f → StrictMono g →
    let x := fun i : Pairs n => a (f (place i))
    let z := fun i : Pairs n => b (g (place i))
    Twins A x ∧ Twins A z ∧ ∀ i, Double A R x z i

variable [Tame X] {a : ℕ → Y} {b : ℕ → Z}

theorem Exchange.finite (h : Exchange A R a b) (hr : TD₂ A R)
    (hp : D B p) (hq : D B q)
    (he : ∀ᶠ y in (Stream a).toFilter, p y) (hf : ∀ᶠ z in (Stream b).toFilter, q z) :
    ∃ y z, R y z ∧ p y ∧ q z := by
  classical
  obtain ⟨n, hn⟩ := bounded_test A hp
  obtain ⟨m, hm⟩ := bounded_test A hq
  obtain ⟨f, hf', hf''⟩ := frequent_thin (stream_event.mp he)
  obtain ⟨g, hg', hg''⟩ := frequent_thin (stream_event.mp hf)
  obtain ⟨ht, ht', hs⟩ := h (n + m) f g hf' hg'
  by_contra hbad
  have init (u : Pairs (n + m)) : p (a (f (place u))) ∧ q (b (g (place u))) :=
    ⟨hf'' _, hg'' _⟩
  obtain ⟨y, v, hy, hgood, hfail⟩ := record_failures (A := A) init (by
    intro y v hy i
    obtain ⟨w, t, hw, h₁, h₂⟩ := (hs i).move hr hy
    by_cases e : p w
    · exact .inr ⟨t, fun ht => hbad ⟨w, t, hw, e, ht⟩, h₂⟩
    · exact .inl ⟨w, e, h₁⟩)
  rcases many_failures (k := n) (m := m) le_rfl hgood hfail with ⟨e, he'⟩|⟨e, he'⟩
  · exact hn n le_rfl _ ((ht.congr hy.left).sub e.injective) he'
  · exact hm m le_rfl _ ((ht'.congr hy.right).sub e.injective) he'

theorem Exchange.limits (h : Exchange A R a b) (hr : TD₂ A R) (hab : A ≤ B) :
    ∃ y z, R y z ∧ Follows (Stream a) B y ∧ Follows (Stream b) B z := by
  have hy := Follows.typeDef B (Stream a)
  have hz := Follows.typeDef B (Stream b)
  have ht : TD B (fun y => ∃ z, R y z ∧ Follows (Stream b) B z) :=
    TD.ex (F := fun y z => R y z ∧ Follows (Stream b) B z)
      ((hr.mono hab).and (hz.comp (Sub.snd _)))
  suffices he : ∃ y, Follows (Stream a) B y ∧ ∃ z, R y z ∧ Follows (Stream b) B z by
    obtain ⟨y, ha, z, hr', hb⟩ := he
    exact ⟨y, z, hr', ha, hb⟩
  apply hy.intersects ht
  intro d hd hd'
  obtain ⟨y, hy'⟩ := Follows.realize (Stream a) B
  have de := (hy' d hd).mp (hd' y hy')
  have ht' : TD B (fun z => ∃ y, R y z ∧ d y) :=
    TD.ex (F := fun z y => R y z ∧ d y)
      (((hr.mono hab).comp ((Sub.snd _).pair (Sub.fst _))).and (hd.td.comp (Sub.snd _)))
  obtain ⟨v, hv, w, hw, hw'⟩ := hz.intersects ht' (by
    intro e he he'
    obtain ⟨z, hz'⟩ := Follows.realize (Stream b) B
    obtain ⟨u, v, hu, hd'', he''⟩ := h.finite hr hd he de ((hz' _ he).mp (he' _ hz'))
    exact ⟨v, he'', u, hu, hd''⟩)
  exact ⟨w, hw', v, hw, hv⟩

end Exchange

/-! ## Lexicographically ordered blocks of indices -/

section Ranks
open Function Set
variable {I J : Type} {k n : ℕ} {U : Set ℚ}

structure Rank (I : Type) where
  val : I → ℕ
  inj : Injective val
  width : ℕ
  bounded : ∀ i, val i < width

def pairsRank (k : ℕ) : Rank (Pairs k) := ⟨place, place_inj, 2 * k, place_lt⟩
def unitRank : Rank Unit := ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _, 1, by simp⟩

namespace Rank
variable (r : Rank I)

def addr (m : ℕ) (i : I) := (r.width + 1) * m + r.val i

theorem addr_before {m n : ℕ} (h : m < n) (i j : I) : r.addr m i < r.addr n j := by
  have he : (r.width + 1) * (m + 1) ≤ (r.width + 1) * n := Nat.mul_le_mul_left _ h
  have := r.bounded i
  rw [Nat.mul_add, Nat.mul_one] at he
  unfold addr; omega

theorem addr_same (m : ℕ) (i j : I) : r.addr m i < r.addr m j ↔ r.val i < r.val j :=
  Nat.add_lt_add_iff_left

def Sorted (t : I → ℚ) := ∀ i j, t i < t j ↔ r.val i < r.val j

def Ordered (f : Pairs n → I → ℚ) :=
  (∀ i, r.Sorted (f i)) ∧ ∀ ⦃i j⦄, place i < place j → Earlier (f i) (f j)

variable {r} {f g : Pairs n → I → ℚ}

theorem Ordered.match_idx (hf : r.Ordered f) (hg : r.Ordered g) :
    MatchIdx (uncurry f) (uncurry g) := by
  rintro ⟨i, a⟩ ⟨j, b⟩
  rcases lt_trichotomy (place i) (place j) with h|h|h
  · exact iff_of_true (hf.2 h _ _) (hg.2 h _ _)
  · rw [place_inj h]
    exact (hf.1 j a b).trans (hg.1 j a b).symm
  · exact iff_of_false (hf.2 h _ _).not_gt (hg.2 h _ _).not_gt

theorem Ordered.choose (hf : r.Ordered f) (b : Fin n → Bool) :
    MatchIdx (fun j : Fin n × I => f (j.1, b j.1) j.2) (fun j => f (j.1, false) j.2) := by
  rintro ⟨i, a⟩ ⟨j, c⟩
  rcases lt_trichotomy i j with h|h|h
  · exact iff_of_true (hf.2 (place_before h _ _) _ _) (hf.2 (place_before h _ _) _ _)
  · subst j
    exact (hf.1 _ a c).trans (hf.1 _ a c).symm
  · exact iff_of_false (hf.2 (place_before h _ _) _ _).not_gt (hf.2 (place_before h _ _) _ _).not_gt

variable (r)
def chunk (v : ℕ → ℚ) (m : ℕ) (i : I) := v (r.addr m i)

theorem chunk_order {v : ℕ → ℚ} (hv : StrictMono v) {e : ℕ → ℕ} (he : StrictMono e) (n) :
    r.Ordered (fun j : Pairs n => r.chunk v (e (place j))) :=
  ⟨fun _ i j => hv.lt_iff_lt.trans (r.addr_same _ i j),
    fun _ _ h i j => hv (r.addr_before (he h) i j)⟩

/-- Store the earlier blocks, including position j itself, in the
left tail. Later blocks go into the right tail. -/
def filler (s : Rails U) (j i : Pairs n) (a : I) : ℚ :=
  if place i ≤ place j then s.lo ((r.width + 1) * (2 * n) - r.addr (place i) a)
  else s.hi (r.addr (place i) a)

theorem filler_mem (s : Rails U) (j i : Pairs n) (a : I) : ∃ k, r.filler s j i a = s.idx k := by
  unfold filler
  split
  · exact ⟨.inl _, rfl⟩
  · exact ⟨.inr _, rfl⟩

theorem addr_bound (i : Pairs n) (a : I) : r.addr (place i) a < (r.width + 1) * (2 * n) := by
  have he : (r.width + 1) * (place i + 1) ≤ (r.width + 1) * (2 * n) :=
    Nat.mul_le_mul_left _ (place_lt i)
  have := r.bounded a
  rw [Nat.mul_add, Nat.mul_one] at he
  unfold addr; omega

theorem filler_order (s : Rails U) (j : Pairs n) : r.Ordered (r.filler s j) := by
  constructor
  · intro i a b
    have h₁ := r.addr_bound i a
    have h₂ := r.addr_bound i b
    rw [← r.addr_same (place i)]
    unfold filler
    split
    · rw [s.down.lt_iff_gt]; omega
    · exact s.up.lt_iff_lt
  · intro i k h a b
    have h₁ := r.addr_bound i a
    have h₂ := r.addr_bound k b
    have he := r.addr_before h a b
    unfold filler
    split <;> split
    · exact s.down (by omega)
    · exact s.between _ _
    · omega
    · exact s.up he

theorem filler_update (s : Rails U) (j : Pairs n) {t : I → ℚ}
    (ht : r.Sorted t) (hu : Inside s.gap t) : r.Ordered (update (r.filler s j) j t) := by
  have h := r.filler_order s j
  constructor
  · intro i
    by_cases e : i = j
    · subst i; simpa using ht
    · simpa [e] using h.1 i
  · intro i k e
    have hne := ne_of_apply_ne place e.ne
    by_cases ei : i = j
    · subst i
      rw [update_self, update_of_ne hne.symm]
      intro a b
      simp only [filler, ite_eq_right e.not_ge]
      exact s.upper hu _ _
    by_cases ek : k = j
    · subst k
      rw [update_self, update_of_ne ei]
      intro a b
      simp only [filler, ite_eq_left e.le]
      exact s.lower hu _ _
    rw [update_of_ne ei, update_of_ne ek]
    exact h.2 e

end Rank

end Ranks

/-! ## Separate insertions into arrays of ordered blocks -/

section Insert
open Function Set
universe u
variable {X Y Z : Type u} [Graph X] [Block X Y] [Block X Z]
  {A : Base X} {U : Set ℚ} {P : ℚ → Y} {Q : ℚ → Z}
  {I J : Type} [Countable I] [Countable J] {r : Rank I} {t : Rank J}
  {n : ℕ} {a a' : Pairs n → I → ℚ} {b b' : Pairs n → J → ℚ}

def packList (P : ℚ → Y) (a : Pairs n → I → ℚ) (i : Pairs n) := P ∘ a i

omit [Countable I] in
theorem pack_update (P : ℚ → Y) (a : Pairs n → I → ℚ) (j) (c : I → ℚ) :
    packList P (update a j c) = update (packList P a) j (P ∘ c) := by
  funext i
  by_cases h : i = j
  · subst i; simp [packList]
  · simp [h, packList]

theorem Joint.pack (h : Joint A U P Q) (ha : ∀ i, Inside U (a i)) (ha' : ∀ i, Inside U (a' i))
    (hb : ∀ i, Inside U (b i)) (hb' : ∀ i, Inside U (b' i))
    (ea : r.Ordered a) (ea' : r.Ordered a') (eb : t.Ordered b) (eb' : t.Ordered b') :
    Same A (packList P a, packList Q b) (packList P a', packList Q b') := by
  have he := h (a := uncurry a) (b := uncurry a') (c := uncurry b) (d := uncurry b')
    (fun i => ha _ _) (fun i => ha' _ _) (fun i => hb _ _) (fun i => hb' _ _)
    (ea.match_idx ea') (eb.match_idx eb')
  exact he.map (Sub.pair (Sub.family fun i => Sub.family fun j => (Sub.fst _).idx (i, j))
    (Sub.family fun i => Sub.family fun j => (Sub.snd _).idx (i, j)))

theorem Indisc.pack (h : Indisc A U P) (ha : ∀ i, Inside U (a i)) (ea : r.Ordered a) :
    Twins A (packList P a) := by
  intro b
  have he := h (f := fun j : Fin n × I => a (j.1, b j.1) j.2)
    (g := fun j => a (j.1, false) j.2) (fun _ => ha _ _) (fun _ => ha _ _) (ea.choose b)
  exact he.map (Sub.family fun i => Sub.family fun j => Sub.atIdx _ (i, j))

omit [Countable I] in
theorem Rank.filler_in (r : Rank I) (s : Rails U) (j i : Pairs n) : Inside U (r.filler s j i) := by
  intro k
  obtain ⟨l, hl⟩ := r.filler_mem s j i k
  rw [hl]
  exact s.inside _

omit [Graph X] in
theorem Rank.filler_sub (r : Rank I) (s : Rails U) {A : Base X} (j : Pairs n)
    (h : A.Contains (P ∘ s.idx)) : A.Contains (packList P (r.filler s j)) := by
  simp only [Base.contains_array] at h ⊢
  intro i k
  obtain ⟨l, hl⟩ := r.filler_mem s j i k
  unfold packList
  rw [comp_apply, hl]
  exact h l

omit [Countable I] in
theorem Inside.update {c : I → ℚ} (ha : ∀ i, Inside U (a i)) (hc : Inside U c)
    (j i : Pairs n) : Inside U (Function.update a j c i) := by
  by_cases e : i = j
  · subst i; simpa
  · simpa [e] using ha i

theorem Joint.insert_at (h : Joint A U P Q) (s : Rails U)
    {R : (I → Y) → (J → Z) → Prop}
    {u : I → ℚ} {v : J → ℚ} (hu : Inside s.gap u) (hv : Inside s.gap v)
    (eu : r.Sorted u) (ev : t.Sorted v)
    {x : I → Y} {z : J → Z} (hx : Same (s.base A P Q) (P ∘ u) x)
    (hz : Same (s.base A P Q) (Q ∘ v) z) (he : R x z) (j : Pairs n) :
    Double A R (packList P (r.filler s j)) (packList Q (t.filler s j)) j := by
  let E := s.base A P Q
  have hm : E.Contains (s.params P Q) := A.contains_add _
  obtain ⟨hp, hq⟩ := (Base.contains_pair _ _ _).mp hm
  have ha := r.filler_sub s j hp
  have hb := t.filler_sub s j hq
  have oa := r.filler_order s j
  have ob := t.filler_order s j
  have ia := r.filler_in s j
  have ib := t.filler_in s j
  refine ⟨x, z, he, ?_, ?_⟩
  · have hd := h.pack ia (Inside.update ia (hu.mono s.mid) j) ib ib
      oa (r.filler_update s j eu hu) ob ob
    rw [pack_update] at hd
    exact hd.trans ((hx.map (((Sub.const ha).update j (Sub.refl _)).pair (Sub.const hb))).mono
      (A.le_add _))
  · have hd := h.pack ia ia ib (Inside.update ib (hv.mono s.mid) j)
      oa oa ob (t.filler_update s j ev hv)
    rw [pack_update] at hd
    exact hd.trans ((hz.map ((Sub.const ha).pair ((Sub.const hb).update j (Sub.refl _)))).mono
      (A.le_add _))

end Insert

/-! ## Strong base change for a finite block and a point -/

section BaseChange
open Function Set Filter
universe u
variable {X Y Z W : Type u} [Graph X] [Block X Y] [Block X Z] [Block X W]
  {A B : Base X} {U : Set ℚ} {P : ℚ → Y} {Q : ℚ → Z}
  {I J : Type} [Countable I] [Countable J] {r : Rank I} {t : Rank J}
  {n k : ℕ} {a : ℕ → I → ℚ} {b : ℕ → J → ℚ}

def Rank.Series (r : Rank I) (U : Set ℚ) (a : ℕ → I → ℚ) :=
  (∀ i, Inside U (a i)) ∧ ∀ n (e : ℕ → ℕ), StrictMono e →
    r.Ordered (fun i : Pairs n => a (e (place i)))

theorem Follows.mapStream {f : ℕ → Y} {v : Y} (h : Follows (Stream f) A v)
    {g : Y → Z} (hg : Sub A g) : Follows (Stream (g ∘ f)) A (g v) :=
  fun _ hd => h _ (hd.comp hg)

theorem Same.eq_of_event {f : ℕ → Y} {v y : Y} (h : Follows (Stream f) A v)
    (e : ∀ i, Same A y (f i)) : Same A y v :=
  h.td (.typeDef A y) (stream_event.mpr (.of_forall e))

variable [Saturated X] [Nonempty X]

theorem Joint.exchange (h : Joint A U P Q) (s : Rails U)
    (ha : r.Series U a) (hb : t.Series U b)
    {R : (I → Y) → (J → Z) → Prop} (hr : TD₂ A R)
    {u : I → ℚ} {v : J → ℚ} (hu : Inside s.gap u) (hv : Inside s.gap v)
    (eu : r.Sorted u) (ev : t.Sorted v)
    {x : I → Y} {z : J → Z} (hx : Same (s.base A P Q) (P ∘ u) x)
    (hz : Same (s.base A P Q) (Q ∘ v) z) (he : R x z) :
    Exchange A R (fun i => P ∘ a i) (fun i => Q ∘ b i) := by
  intro n f g hf hg
  have oa := ha.2 n f hf
  have ob := hb.2 n g hg
  have ia (i : Pairs n) := ha.1 (f (place i))
  have ib (i : Pairs n) := hb.1 (g (place i))
  refine ⟨Indisc.pack h.left ia oa, Indisc.pack h.right ib ob, fun i => ?_⟩
  exact (h.insert_at s hu hv eu ev hx hz he i).move hr
    (h.pack (r.filler_in s i) ia (t.filler_in s i) ib (r.filler_order s i) oa
      (t.filler_order s i) ob)

def blocks (P : ℚ → Y) (γ : ℕ → ℚ) (k m : ℕ) := P ∘ (pairsRank k).chunk γ m

theorem unit_series {v : ℕ → ℚ} (hv : Inside U v) (he : StrictMono v) :
    unitRank.Series U (fun i (_ : Unit) => v i) := by
  refine ⟨fun i _ => hv _, fun n e h => ⟨?_, ?_⟩⟩
  · intro i a b; simp [unitRank]
  · exact fun _ _ h' _ _ => he (h h')

omit [Saturated X] [Nonempty X] in
theorem Same.single {v z : Z} (h : Same A v z) : Same A (fun _ : Unit => v) (fun _ => z) :=
  h.map (Sub.family fun _ => Sub.refl _)

theorem Joint.base_change [Tame X] (h : Joint A U P Q) (s : Rails U)
    {γ τ : ℕ → ℚ} (hg : Inside s.gap γ) (ht : Inside s.gap τ)
    (eg : StrictMono γ) (et : StrictMono τ)
    {R : Y → Z → Prop} (hr : D₂ A R) (hab : A ≤ B)
    {x : Pairs k → Y} {z : Z} (hx : Same (s.base A P Q) (P ∘ γ ∘ place) x)
    (hz : Same (s.base A P Q) (Q (τ 0)) z) (he : Osc R x z) :
    ∃ y v, Osc R y v ∧ Follows (Stream (blocks P γ k)) B y ∧
      Follows (Stream (Q ∘ τ)) B v := by
  let T (u : Pairs k → Y) (w : Unit → Z) := Osc R u (w ())
  have hT : TD₂ A T :=
    ((Osc.definable hr k).comp ((Sub.fst A).pair ((Sub.snd A).idx ()))).td
  have hs : (pairsRank k).Series U ((pairsRank k).chunk γ) :=
    ⟨fun i j => hg.mono s.mid _, fun _ _ e => (pairsRank k).chunk_order eg e _⟩
  have hb := unit_series (ht.mono s.mid) et
  have hi := h.exchange s hs hb hT (hg.comp place) (v := fun _ => τ 0)
    (fun _ => ht _) (fun _ _ => eg.lt_iff_lt) (fun _ _ => by simp [unitRank])
    hx hz.single (show T x (fun _ => z) from he)
  obtain ⟨u, w, hw, hu, hw'⟩ := hi.limits hT hab
  exact ⟨u, w (), hw, hu, hw'.mapStream (Sub.atIdx _ ())⟩

end BaseChange

end NIPOrders.Cuts
