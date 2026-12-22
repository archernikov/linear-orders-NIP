module

public import NIPOrders.Cuts.Directions

/-!
# Possibilities for the differences of row traces

When changing one bit of a direction fails, `dominance` forces an inclusion
of traces. We relate the actual differences of two rows to the words of
directions. The safety lemma gives a single choice of definable column
neighbourhoods, and `project_heir` handles projections to selected entries.
-/

@[expose] public section
namespace NIPOrders.Cuts

/-! ## Local dominance at a missing flip (Proposition 3.3) -/

section Dominance
open Filter
open scoped Classical
universe u
variable {X Y : Type u} [Graph X] [Block X Y] {A B : Base X} {I : Type}
  {R : X → X → Prop} {S T : Sys I X} {F : Ultrafilter X}
  {x y t : X} {v w : I → Bool} {e : Bool} {P Q : X → Prop}

noncomputable def toggle (v : I → Bool) (i : I) : I → Bool :=
  fun j => if j = i then !v j else v j

@[simp] theorem toggle_self (v : I → Bool) (i : I) : toggle v i i = !v i := by simp [toggle]
theorem toggle_ne (v : I → Bool) {i j : I} (h : j ≠ i) : toggle v i j = v j := by simp [toggle, h]

def Sys.Free (S : Sys I X) (R : X → X → Prop) (i : I) : Prop :=
  ∀ v, S.Dir R v → S.Dir R (toggle v i)

def Dominates (R : X → X → Prop) (P U : X → Prop) (F : Ultrafilter X) (e : Bool) :=
  ∀ z, U z → ∀ x, P x → (R x z ↔ e = true) → ∀ᶠ y in F, (R y z ↔ e = true)

theorem bit_opp {p : Prop} (h : ¬ (p ↔ e = true)) : p ↔ e = false := by
  cases e <;> simp_all

omit [Graph X] in
theorem event_opp {p : X → Prop} (h : ¬ ∀ᶠ y in F, (p y ↔ e = true)) :
    ∀ᶠ y in F, (p y ↔ e = false) :=
  (Ultrafilter.eventually_not.mpr h).mono fun _ h => bit_opp h

theorem Locus.limit (h : Locus A P) (hd : ∀ U, D A U → (∀ x, P x → U x) → ∃ y, U y ∧ Q y) :
    ∃ G : Ultrafilter X, (∀ x, P x → Follows G A x) ∧ ∀ᶠ y in G, Q y := by
  let J := TD.Nbhd A P
  let p (j : J) (x : X) := j.val x ∧ Q x
  have hf : FIP p := by
    intro s
    obtain ⟨y, hu, hy⟩ := hd _ (D.allFinset s (F := fun j => j.val)
      (fun j _ => j.property.1)) (fun x hx j _ => j.property.2 x hx)
    exact ⟨y, fun j hj => ⟨hu j hj, hy⟩⟩
  obtain ⟨G, hG⟩ := hf.ultra
  refine ⟨G, fun x hx => Follows.of_imp fun d hd hdx => ?_, ?_⟩
  · exact (hG ⟨d, hd, fun y hy => h.not_both hd hx hy hdx⟩).mono fun _ h => h.1
  · exact (hG ⟨_, D.truth _, fun _ _ => trivial⟩).mono fun _ h => h.2

variable [Finite I] [Saturated X] [Nonempty X] {s : Stage I R}

namespace Stage.Reflecting

/-- Change the answer at a fixed row using a different order of limits. -/
theorem limit_word (hs : s.Reflecting) (hf : Co s.base s.sys.row F) (hv : s.sys.Word R F v)
    (ht : s.sys.row t)
    (h : ∀ i, ∃ G : Ultrafilter X, (∀ z, s.sys.col i z → Follows G s.base z) ∧
      ∀ᶠ z in G, (R t z ↔ w i = true) ∧ ∀ᶠ y in F, (R y z ↔ v i = false)) :
    s.sys.Dir R w := by
  choose G hg he using h
  have ha (i : I) : ∀ᶠ y in F, ∀ᶠ z in G i, (R y z ↔ v i = true) := by
    obtain ⟨z, hz⟩ := (hs.col i).exists_mem
    apply (hf.based.and (hv i hz)).mono
    intro y hy
    exact (hg i z hz _ ((s.test.comp ((Sub.const hy.1).pair (Sub.refl _))).iff
      (D.const _ _))).mp hy.2
  apply hs.dir_of_cols ht
  apply Sys.Dir.long (w := fun i => !v i)
  refine Sys.dir_of_approx s.reg s.test (s.base.le_add t)
    (fun i => ((D.atLeft (p := R) s.test t).iff (D.const _ _)).td) ?_
  intro T hle hd
  have hrow : ∀ᶠ x in F, T.row x := hf.event hd.row ht (Sys.row_of_le hle ht)
  have hcol (i : I) : ∀ᶠ z in G i, T.col i z ∧ (R t z ↔ w i = true) := by
    obtain ⟨c, hc⟩ := (hs.col i).exists_mem
    exact ((hg i c hc _ (hd.col i)).mp (Sys.col_of_le hle i hc)).and
      ((he i).mono fun _ h => h.1)
  have hsep : ∀ᶠ x in F, ∀ᶠ y in F, T.sep y x := by
    refine hf.based.mono fun x hx => hf.event
      (hd.sep.comp ((Sub.refl _).pair (Sub.const hx))) ht ?_
    exact Sys.sep_of_le hle (s.reg.sep.symm (Sys.sep_base s.long hs.row s.reg.sep hx ht))
  refine Sys.by_filters (F := F) (G := G) (fun _ _ h => hd.avoid.symm h) hrow hcol hsep
    (fun i => ?_) (fun i => ?_)
  · simpa only [Bool.not_eq_true'] using (he i).mono fun _ h => h.2
  · simpa using ha i

theorem standard_limit (hs : s.Reflecting) (hf : Co s.base s.sys.row F)
    (ht : s.sys.row t) (i : I) (e : Bool) :
    ∃ G : Ultrafilter X, (∀ z, s.sys.col i z → Follows G s.base z) ∧
      ∀ᶠ z in G, (R t z ↔ e = true) ∧ ∀ᶠ y in F, (R y z ↔ e = true) := by
  obtain ⟨G, hG, he⟩ := hs.column i e
  refine ⟨G, fun _ h => hG.follows h, (hG.based.and (he ht)).mono fun z hz => ⟨hz.2, ?_⟩⟩
  exact hf.event ((s.test.comp ((Sub.refl _).pair (Sub.const hz.1))).iff (D.const _ _)) ht hz.2

theorem dominance (hs : s.Reflecting) (hf : Co s.base s.sys.row F) (hv : s.sys.Word R F v)
    {i : I} (hm : ¬ s.sys.Dir R (toggle v i)) :
    ∃ U, D s.base U ∧ (∀ z, s.sys.col i z → U z) ∧ Dominates R s.sys.row U F (v i) := by
  obtain ⟨t, ht⟩ := hs.row.exists_mem
  by_contra hn
  suffices s.sys.Dir R (fun j => !toggle v i j) by
    exact hm (by simpa using this.flip)
  apply hs.limit_word hf hv ht
  intro j
  by_cases hji : j = i
  · subst j
    simp only [toggle_self, Bool.not_not]
    apply (hs.col i).limit
    intro U hd hu
    have h : ¬ Dominates R s.sys.row U F (v i) := fun h => hn ⟨U, hd, hu, h⟩
    unfold Dominates at h
    simp only [not_forall] at h
    obtain ⟨z, hz, x, hx, hbit, hbad⟩ := h
    obtain ⟨z', he⟩ := (hs.row.same hx ht).extend z
    have hu' := (he.right.apply hd).mp hz
    have hbit' := (he.apply s.test).symm.trans hbit
    refine ⟨z', hu', hbit', ?_⟩
    apply event_opp
    exact mt (hf.based.invariant (q := fun x z => R x z ↔ v i = true)
      he.right.symm (s.test.iff (D.const _ _))).mp hbad
  · simpa only [toggle_ne v hji, Bool.not_eq_true'] using
      hs.standard_limit hf ht j (!v j)

end Stage.Reflecting

end Dominance

/-! ## Witnesses to differences on column types -/

section Differences
open Filter
universe u
variable {X Y : Type u} [Graph X] [Block X Y] {A B : Base X} {I : Type}
  {R : X → X → Prop} {S T : Sys I X} {F : Ultrafilter X}
  {a b x y t : X} {v w : I → Bool} {e : Bool} {P Q : X → Prop}

def Actual (R : X → X → Prop) (U : X → Prop) (x y : X) (e : Bool) :=
  ∃ z, U z ∧ (R x z ↔ e = true) ∧ (R y z ↔ e = false)

def Sys.Acts (S : Sys I X) (R : X → X → Prop) (x y : X) (w : I → Bool) :=
  ∀ i, Actual R (S.col i) x y (w i)

omit [Graph X] in
theorem Actual.mono (h : Actual R P x y e) (hle : ∀ z, P z → Q z) : Actual R Q x y e := by
  obtain ⟨z, hz, hx, hy⟩ := h
  exact ⟨z, hle z hz, hx, hy⟩

omit [Graph X] in
theorem Actual.swap (h : Actual R P x y e) : Actual R P y x (!e) := by
  obtain ⟨z, hz, hx, hy⟩ := h
  exact ⟨z, hz, by simpa using hy, by simpa using hx⟩

theorem Actual.td [Nonempty X] [Saturated X] (hr : D₂ A R) (hp : TD A P) (e : Bool) :
    TD₂ A (fun x y => Actual R P x y e) := by
  have h : Sub A (fun p : (X × X) × X => p) := Sub.refl _
  exact TD.ex (F := fun a z => P z ∧ (R a.1 z ↔ e = true) ∧ (R a.2 z ↔ e = false))
    ((hp.comp h.second).and (((hr.comp (h.first.first.pair h.second)).iff
      (D.const _ _)).td.and ((hr.comp (h.first.second.pair h.second)).iff (D.const _ _)).td))

theorem Actual.d [Nonempty X] (hr : D₂ A R) (hp : D A P) (e : Bool) :
    D₂ A (fun x y => Actual R P x y e) := by
  have h : Sub A (fun p : (X × X) × X => p) := Sub.refl _
  exact D.ex (F := fun a z => P z ∧ (R a.1 z ↔ e = true) ∧ (R a.2 z ↔ e = false))
    ((hp.comp h.second).and (((hr.comp (h.first.first.pair h.second)).iff
      (D.const _ _)).and ((hr.comp (h.first.second.pair h.second)).iff (D.const _ _))))

variable [Finite I] [Saturated X] [Nonempty X] {s : Stage I R}

namespace Stage.Reflecting

theorem column_at (hs : s.Reflecting) (i : I) (e : Bool) (hab : s.base ≤ B) :
    ∃ z, s.sys.col i z ∧ ∀ a, s.sys.row a → B.Contains a → (R a z ↔ e = true) := by
  obtain ⟨G, hg, hsg⟩ := hs.column i e
  obtain ⟨z, hz⟩ := Follows.realize G B
  exact ⟨z, hg.mem (hs.col i) hab hz,
    fun _ ha ha' => hsg.at_param ((D₂.swap s.test).mono hab) ha ha' hz⟩

theorem actual (hs : s.Reflecting) (hb : s.sys.row b)
    (_hf : Co s.base s.sys.row F) (hw : s.sys.Word R F w)
    (ha : Follows F (s.base.add b) a) : s.sys.Acts R a b w := by
  intro i
  obtain ⟨z, hz, he⟩ := hs.column_at i (!w i) (s.base.le_add b)
  have hbz : R b z ↔ w i = false := by simpa using he b hb (s.base.contains_add b)
  obtain ⟨a', ha'⟩ := Follows.realize F ((s.base.add b).add z)
  have hr := s.test.mono ((s.base.le_add b).trans ((s.base.add b).le_add z))
  have haz := (hw i).at_param hr hz ((s.base.add b).contains_add z) ha'
  have h := (ha'.mono ((s.base.add b).le_add z)).same ha
  exact (h.pair.td (Actual.td s.test (s.reg.col i) (w i))).mp ⟨z, hz, haz, hbz⟩

theorem acts_of_fs (hs : s.Reflecting) (ha : s.sys.row a) (hb : s.sys.row b)
    (h : FS s.base a b) : ∃ w, s.sys.Dir R w ∧ s.sys.Acts R a b w := by
  obtain ⟨F, hf, hF⟩ := h.ultra
  have hp := Co.of_point hf hs.row ha (hF.mono (s.base.le_add b))
  obtain ⟨w, hw⟩ := hf.word s.test hs.col
  exact ⟨w, hs.dir hp hw, hs.actual hb hp hw hF⟩

/-- Even if the row word differs from the prescribed actual bits, a
column in the prescribed slice distinguishes this row from all later
rows in the interleaving. -/
theorem earlier_witness (hs : s.Reflecting) (hb : s.sys.row b)
    (hf : Co s.base s.sys.row F) (_hv : s.sys.Word R F v)
    (ha : Follows F (s.base.add b) a) (hw : s.sys.Acts R a b w)
    (hy : Follows F (s.base.add b) y) (i : I) :
    ∃ z, s.sys.col i z ∧ (R b z ↔ w i = false) ∧ (R y z ↔ v i = false) := by
  by_cases e : w i = v i
  · let C := (s.base.add b).add y
    have hc := (s.base.le_add b).trans ((s.base.add b).le_add y)
    obtain ⟨z, hz, h⟩ := hs.column_at i (!v i) hc
    have hy' := hf.mem hs.row (s.base.le_add b) hy
    exact ⟨z, hz, by simpa [e] using h b hb ((s.base.contains_add b).mono ((s.base.add b).le_add y)),
      by simpa using h y hy' ((s.base.add b).contains_add y)⟩
  · have hh := ha.same hy
    have h : Actual R (s.sys.col i) y b (w i) :=
      (hh.pair.td (Actual.td s.test (s.reg.col i) (w i))).mp (hw i)
    obtain ⟨z, hz, hyz, hbz⟩ := h
    have he : w i = true ↔ v i = false := by revert e; cases w i <;> cases v i <;> decide
    exact ⟨z, hz, hbz, hyz.trans he⟩

end Stage.Reflecting

end Differences

/-! ## Reflecting equality of traces on prescribed slices -/

section Slices
open Filter
universe u
variable {X Y : Type u} [Graph X] [Block X Y] {A B : Base X} {I : Type}
  {R : X → X → Prop} {S T : Sys I X} {F : Ultrafilter X}
  {a b x y t : X} {v w : I → Bool} {e : Bool} {P Q : X → Prop}
  {U : I → X → Prop}

def Agree (R : X → X → Prop) (P : X → Prop) (x y : X) :=
  ∀ z, P z → (R x z ↔ R y z)

omit [Graph X] in
theorem Agree.eqv (R : X → X → Prop) (P : X → Prop) : Equivalence (Agree R P) :=
  ⟨fun _ _ _ => Iff.rfl, fun h _ hz => (h _ hz).symm,
    fun h k _ hz => (h _ hz).trans (k _ hz)⟩

theorem Agree.family [Nonempty X] {V : Y → X → Prop} (hr : D₂ A R) (hv : D₂ A V) :
    D₂ A (fun b (p : X × X) => Agree R (V b) p.1 p.2) := by
  have h : Sub A (fun t : (Y × X × X) × X => t) := Sub.refl _
  exact D.allBlock (F := fun (t : Y × X × X) z => V t.1 z → (R t.2.1 z ↔ R t.2.2 z))
    ((hv.comp (h.first.first.pair h.second)).imp
      ((hr.comp (h.first.second.first.pair h.second)).iff
        (hr.comp (h.first.second.second.pair h.second))))

theorem Agree.d [Nonempty X] (hr : D₂ A R) (hp : D A P) : D₂ A (Agree R P) := by
  have h : Sub A (fun t : (X × X) × X => t) := Sub.refl _
  exact D.allBlock (F := fun t z => P z → (R t.1 z ↔ R t.2 z))
    ((hp.comp h.second).imp ((hr.comp (h.first.first.pair h.second)).iff
      (hr.comp (h.first.second.pair h.second))))

def Slice (R : X → X → Prop) (U : I → X → Prop) (w : I → Bool) (b : X) (i : I) (z : X) :=
  U i z ∧ (R b z ↔ w i = false)

def ApartOn (R : X → X → Prop) (U : I → X → Prop) (w : I → Bool) (b x y : X) :=
  ∀ i, ¬ Agree R (Slice R U w b i) x y

theorem Slice.d (hr : D₂ A R) (hU : ∀ i, D A (U i)) (w : I → Bool) (i : I) :
    D₂ A (fun b z => Slice R U w b i z) :=
  ((hU i).comp (Sub.snd _)).and (hr.iff (D.const _ _))

theorem ApartOn.d [Finite I] [Nonempty X] (hr : D₂ A R) (hU : ∀ i, D A (U i))
    (w : I → Bool) : D₂ A (fun b (a : X × X) => ApartOn R U w b a.1 a.2) :=
  D.all fun i => (Agree.family (V := fun b => Slice R U w b i) hr (Slice.d hr hU w i)).not

theorem ApartOn.sep [Nonempty X] (hr : D₂ A R) (hU : ∀ i, D A (U i))
    (w : I → Bool) (b : X) : Separated (A.add b) (ApartOn R U w b) :=
  Separated.all (f := fun i x y => ¬ Agree R (Slice R U w b i) x y) fun i =>
    Separated.of_equiv (Agree.d (hr.mono (A.le_add b))
      (D.atLeft (p := fun b => Slice R U w b i) (Slice.d hr hU w i) b)) (Agree.eqv _ _)

variable [Finite I] [Saturated X] [Nonempty X] {s : Stage I R}

namespace Stage.Reflecting

theorem apart_long (hs : s.Reflecting) (ha : s.sys.row a) (hb : s.sys.row b)
    (hab : FS s.base a b) (hw : s.sys.Acts R a b w)
    (hd : ∀ i, D s.base (U i)) (hu : ∀ i z, s.sys.col i z → U i z) :
    (s.sys.apart (ApartOn R U w b)).Long R := by
  obtain ⟨F, hf, hF⟩ := hab.ultra
  have hp := Co.of_point hf hs.row ha (hF.mono (s.base.le_add b))
  obtain ⟨v, hv⟩ := hf.word s.test hs.col
  let C := s.base.add b
  let T := (s.sys.apart (ApartOn R U w b)).rows (Follows F C)
  have he : Separated C T.sep :=
    (s.reg.sep.mono (s.base.le_add b)).and (ApartOn.sep s.test hd w b)
  suffices T.Dir R v from this.long.mono (Sys.rows_le ..)
  refine Sys.interleave (S := T) (A := C) (w := v) (fun _ _ h => he.symm h) ?_
    (hs.cols_step (fun _ h => h.1) (fun _ _ => id) (s.base.le_add b))
  intro B hB
  let J := {y : ↥B // T.row y.val}
  choose c hc hc' hcy using fun (y : J) i =>
    hs.earlier_witness hb hp hv hF hw y.property.2 i
  let K := B ⊔ Base.join (fun y : J => B.add (c y))
  have hk : B ≤ K := le_sup_left
  have hsk := (s.base.le_add b).trans (hB.trans hk)
  obtain ⟨x, hx⟩ := Follows.realize F K
  refine ⟨x, ⟨hp.mem hs.row hsk hx, hx.mono (hB.trans hk)⟩, ?_,
    fun i _ hz h => (hv i).at_param (s.test.mono hsk) hz (h.mono hk) hx⟩
  intro y hy hyB
  refine ⟨hs.sep hy.1 (hx.fs_of_mem hf hsk (hyB.mono hk)), fun i hag => ?_⟩
  let j : J := ⟨⟨y, (B.contains_one _).mp hyB⟩, hy⟩
  have hck : K.Contains (c j) := (B.contains_add (c j)).mono
    ((Base.le_join (fun y : J => B.add (c y)) j).trans le_sup_right)
  have hcz : K.Contains (c j i) := (K.contains_array _).mp hck i
  have h₁ := (hv i).at_param (s.test.mono hsk) (hc j i) hcz hx
  have h₂ := hag (c j i) ⟨hu i _ (hc j i), hc' j i⟩
  have h₃ : v i = true ↔ v i = false := h₁.symm.trans (h₂.trans (hcy j i))
  cases h : v i <;> simp [h] at h₃

omit [Saturated X] in
theorem reflect_apart (hs : s.Reflecting) {g : Y → Prop} {d : Y → X → X → Prop}
    (hg : D s.base g) (hd : D₂ s.base (fun b (t : X × X) => d b t.1 t.2))
    {z : Y} (hz : g z) (hsep : ∃ C : Base X, Separated C (d z))
    (hl : (s.sys.apart (d z)).Long R) :
    ∃ u, s.base.Contains u ∧ g u ∧ ∀ a b, s.sys.sep a b → d u a b := by
  obtain ⟨u, hu, hg', _, _, he⟩ := hs.reflect (d := d) (p := fun _ _ => True)
    (q := fun _ _ _ => True) hg (D.truth _) (fun _ => D.truth _) hd hz hsep
    (hl.mono ⟨fun _ h => ⟨h, trivial⟩, fun _ _ h => ⟨h, trivial⟩, fun _ _ => id⟩)
  exact ⟨u, hu, hg', he⟩

theorem varying (hs : s.Reflecting) (ha : s.sys.row a) (hb : s.sys.row b)
    (hab : FS s.base a b) (hw : s.sys.Acts R a b w)
    (hd : ∀ i, D s.base (U i)) (hu : ∀ i z, s.sys.col i z → U i z)
    (hg : D s.base P) (hgb : P b) :
    ∃ u, s.base.Contains u ∧ P u ∧ ∀ i, ∃ z, Slice R U w u i z ∧
      ∀ e : Bool, ∃ x, s.sys.row x ∧ (R x z ↔ e = true) := by
  obtain ⟨u, hu', hg', hsep⟩ := hs.reflect_apart (d := ApartOn R U w) hg (ApartOn.d s.test hd w)
    hgb ⟨_, ApartOn.sep s.test hd w b⟩ (hs.apart_long ha hb hab hw hd hu)
  refine ⟨u, hu', hg', fun i => ?_⟩
  have h := hsep a b (hs.sep hb hab) i
  unfold Agree at h
  simp only [not_forall] at h
  obtain ⟨z, hz, hne⟩ := h
  refine ⟨z, hz, fun e => ?_⟩
  by_cases ht : R a z ↔ e = true
  · exact ⟨a, ha, ht⟩
  · exact ⟨b, hb, by tauto⟩

end Stage.Reflecting

end Slices

/-! ## Replacing the column domains in the interleaving -/

section Mixed
open Filter
universe u
variable {X : Type u} [Graph X] {A B : Base X} {I : Type}
  {R : X → X → Prop} {S T : Sys I X} {F : Ultrafilter X}
  {a b x y t : X} {v w : I → Bool} {e : Bool} {P Q : X → Prop}
  {U : I → X → Prop}

/-- A column admits both answers by row coheirs. -/
def Mixed (A : Base X) (R : X → X → Prop) (P : X → Prop) (z : X) : Prop :=
  ∀ e : Bool, ∃ F, Co A P F ∧ ∀ᶠ x in F, (R x z ↔ e = true)

omit [Graph X] in
theorem Sign.unique {e' : Bool} (h : Sign R F Q e) (h' : Sign R F Q e') (hz : Q x) :
    e = e' := by
  obtain ⟨_, ha, hb⟩ := ((h hz).and (h' hz)).exists
  have he := ha.symm.trans hb
  cases e <;> cases e' <;> simp_all

omit [Graph X] in
theorem Sys.Dir.untoggle {xᵢ : I} (hw : S.Dir R (toggle (fun j => !v j) xᵢ)) :
    S.Dir R (toggle v xᵢ) := by
  have he : (fun j => !toggle (fun j => !v j) xᵢ j) = toggle v xᵢ := by
    funext j; by_cases h : j = xᵢ <;> simp [toggle, h]
  rw [← he]
  exact hw.flip

variable [Finite I] [Saturated X] [Nonempty X] {s : Stage I R}

namespace Stage.Reflecting

theorem dominant_bit (hs : s.Reflecting) {i : I} (hi : ¬ s.sys.Free R i) (e : Bool) :
    ∃ F U, Co s.base s.sys.row F ∧ D s.base U ∧ (∀ z, s.sys.col i z → U z) ∧
      Dominates R s.sys.row U F e := by
  unfold Sys.Free at hi
  simp only [not_forall] at hi
  obtain ⟨v, hv, hm⟩ := hi
  have h : ∃ w, s.sys.Dir R w ∧ ¬ s.sys.Dir R (toggle w i) ∧ w i = e := by
    by_cases h : v i = e
    · exact ⟨v, hv, hm, h⟩
    · exact ⟨_, hv.flip, fun hw => hm hw.untoggle, by

        revert h; cases v i <;> cases e <;> decide⟩
  obtain ⟨w, hw, ht, rfl⟩ := h
  obtain ⟨F, hf, hv⟩ := hs.co hw
  obtain ⟨U, hd, hu, h⟩ := hs.dominance hf hv ht
  exact ⟨F, U, hf, hd, hu, h⟩

theorem mixed_near (hs : s.Reflecting) (i : I) :
    ∃ U, D s.base U ∧ (∀ z, s.sys.col i z → U z) ∧
      (¬ s.sys.Free R i → ∀ z, U z →
        (∀ e : Bool, ∃ x, s.sys.row x ∧ (R x z ↔ e = true)) → Mixed s.base R s.sys.row z) := by
  by_cases hi : s.sys.Free R i
  · exact ⟨_, D.truth _, fun _ _ => trivial, fun h => (h hi).elim⟩
  choose F U hf hd hu hm using hs.dominant_bit hi
  refine ⟨_, D.all hd, fun z hz e => hu e z hz, fun _ z hz he e => ?_⟩
  obtain ⟨x, hx, ht⟩ := he e
  exact ⟨F e, hf e, hm e z (hz e) x hx ht⟩

theorem mixed_col (hs : s.Reflecting) (i : I) (hz : s.sys.col i x) :
    Mixed s.base R s.sys.row x := by
  intro e
  obtain ⟨v, hv⟩ := s.long
  by_cases he : v i = e
  · obtain ⟨F, hf, hw⟩ := hs.co hv
    subst e
    exact ⟨F, hf, hw i hz⟩
  · obtain ⟨F, hf, hw⟩ := hs.co hv.flip
    have h : (!v i) = e := by revert he; cases v i <;> cases e <;> decide
    subst e
    exact ⟨F, hf, hw i hz⟩

/-- Reversing finite satisfiability converts a row coheir into a column
coheir of the required type with the very same bit. -/
theorem mixed_reverse (hs : s.Reflecting) (hx : Mixed s.base R s.sys.row x) (e : Bool) :
    ∃ G, Co s.base (Same s.base x) G ∧ Sign (fun z y => R y z) G s.sys.row e := by
  obtain ⟨F, hf, hbit⟩ := hx e
  obtain ⟨y, hy⟩ := Follows.realize F (s.base.add x)
  have ha := hf.mem hs.row (s.base.le_add x) hy
  have hxy := hs.reverse ha (hy.fs hf.based)
  have he := (hy _ ((D.atRight (p := R) s.test x).iff (D.const _ _))).mpr hbit
  obtain ⟨G, hb, hg⟩ := hxy.ultra
  exact ⟨G, Co.of_point hb (Locus.of_point _ _) (Same.refl _ _) (hg.mono (s.base.le_add y)),
    Sign.of_point hb (D₂.swap s.test) hs.row ha
      ((hg _ ((D.atLeft (p := R) s.test y).iff (D.const _ _))).mp he)⟩

theorem long_mixed (hs : s.Reflecting) (hd : ∀ i, D s.base (U i))
    (hu : ∀ i, ∃ z, U i z ∧ Mixed s.base R s.sys.row z) :
    (Sys.mk s.sys.row U s.sys.sep).Long R := by
  choose c hc hm using hu
  let T := Sys.mk s.sys.row (fun i => Same s.base (c i)) s.sys.sep
  obtain ⟨_, hw⟩ := s.long
  obtain ⟨F, hf, _⟩ := hs.co hw
  obtain ⟨v, hv⟩ := hf.based.word (S := T) s.test (fun i => Locus.of_point _ _)
  suffices T.Dir R v by
    exact this.long.mono ⟨fun _ => id, fun i _ h => (h.apply (hd i)).mp (hc i), fun _ _ => id⟩
  refine Sys.interleave (S := T) (A := s.base) (fun _ _ h => s.reg.sep.symm h) ?_ ?_
  · intro B hB
    obtain ⟨x, hx⟩ := Follows.realize F B
    exact ⟨x, hf.mem hs.row hB hx, fun _ hy h => hs.sep hy (hx.fs_of_mem hf.based hB h),
      fun i _ hz h => (hv i).at_param (s.test.mono hB) hz h hx⟩
  · intro i B hB
    obtain ⟨G, hg, he⟩ := hs.mixed_reverse (hm i) (!v i)
    obtain ⟨z, hz⟩ := Follows.realize G B
    refine ⟨z, hg.mem (Locus.of_point _ _) hB hz, fun _ hy h => ?_⟩
    simpa using he.at_param ((D₂.swap s.test).mono hB) hy h hz

end Stage.Reflecting

end Mixed

/-! ## Compactness for simultaneous definable neighborhoods -/

section Boxes
universe u
variable {X Y Z : Type u} [Graph X] [Block X Y] [Block X Z]
  {A B : Base X} {I : Type} {P : Y → Prop} {Q : I → X → Prop}

structure Box (A : Base X) (Q : I → X → Prop) where
  dom : I → X → Prop
  d : ∀ i, D A (dom i)
  incl : ∀ i z, Q i z → dom i z

namespace Box
instance : Nonempty (Box A Q) := ⟨⟨fun _ _ => True, fun _ => D.truth _, fun _ _ _ => trivial⟩⟩
def both (U V : Box A Q) : Box A Q :=
  ⟨fun i z => U.dom i z ∧ V.dom i z, fun i => (U.d i).and (V.d i),
    fun i z h => ⟨U.incl i z h, V.incl i z h⟩⟩

theorem mem (hQ : ∀ i, TD A (Q i)) (i : I) (z : X)
    (h : ∀ U : Box A Q, U.dom i z) : Q i z := by
  refine hQ i z fun p hp hs => ?_
  exact h ⟨fun j x => j = i → p x, fun j => hp.guard _, fun j x hx e => hs x (e ▸ hx)⟩ rfl

theorem compact [Saturated X] {f : Box A Q → Y → Prop} (hd : ∀ U, TD B (f U))
    (hm : ∀ ⦃U V : Box A Q⦄, (∀ i z, U.dom i z → V.dom i z) → ∀ y, f U y → f V y)
    (h : ∀ U, ∃ y, f U y) : ∃ y, ∀ U, f U y :=
  TD.of_directed hd (fun i j => ⟨both i j, fun y e =>
    ⟨hm (U := both i j) (fun _ _ h => h.1) y e, hm (U := both i j) (fun _ _ h => h.2) y e⟩⟩) h

theorem shrink [Saturated X] (hp : TD A P) (hq : ∀ i, TD A (Q i)) {g : I → Y → X}
    (hg : ∀ i, Sub A (g i)) (h : ¬ ∃ y, P y ∧ ∀ i, Q i (g i y)) :
    ∃ U : Box A Q, ¬ ∃ y, P y ∧ ∀ i, U.dom i (g i y) := by
  by_contra! hn
  obtain ⟨y, hy⟩ := compact (f := fun U y => P y ∧ ∀ i, U.dom i (g i y))
    (fun U => hp.and (TD.all fun i => ((U.d i).comp (hg i)).td))
    (fun _ _ h _ hy => ⟨hy.1, fun i => h i _ (hy.2 i)⟩) hn
  exact h ⟨y, (hy (Classical.arbitrary _)).1, fun i => mem hq i _ (fun U => (hy U).2 i)⟩

end Box

theorem TD.intersects [Saturated X] {T : Y → Prop} (hp : TD A P) (ht : TD A T)
    (h : ∀ p, D A p → (∀ y, P y → p y) → ∃ y, p y ∧ T y) :
    ∃ y, P y ∧ T y := by
  by_contra hn
  obtain ⟨p, hd, he, hf⟩ := hp.separate ht fun y hy h => hn ⟨y, hy, h⟩
  obtain ⟨y, hy, hy'⟩ := h p hd he
  exact hf y hy' hy

theorem constant_of_directed {J K : Type*} [Nonempty J] [Finite K] {p : J → K → Prop}
    (hd : ∀ i j, ∃ k, ∀ t, p k t → p i t ∧ p j t)
    (h : ∀ j, ∃ t, p j t) : ∃ t, ∀ j, p j t := by
  classical
  by_contra! hn
  choose bad hb using hn
  have claim (s : Finset K) : ∃ j, ∀ t ∈ s, ¬ p j t := by
    induction s using Finset.induction_on with
    | empty => exact ⟨Classical.arbitrary _, by simp⟩
    | @insert a s _ ih =>
      obtain ⟨i, hi⟩ := ih
      obtain ⟨j, hj⟩ := hd (bad a) i
      refine ⟨j, fun t ht he => ?_⟩
      rcases Finset.mem_insert.mp ht with rfl|ht
      · exact hb t (hj _ he).1
      · exact hi _ ht (hj _ he).2
  let := Fintype.ofFinite K
  obtain ⟨j, hj⟩ := claim Finset.univ
  obtain ⟨t, ht⟩ := h j
  exact hj t (Finset.mem_univ _) ht

namespace Sys
variable [Finite I] [Saturated X] {R : X → X → Prop} {S : Sys I X}
theorem meet_long_directed {J : Type*} [Nonempty J] {s : J → Sys I X}
    (hr : D₂ A R) (hs : ∀ j, Regular A (s j))
    (hm : ∀ i j, ∃ k, s k ≤ s i ∧ s k ≤ s j) (hd : ∀ j, (s j).Long R) :
    (meet s).Long R := by
  let := Fintype.ofFinite I
  obtain ⟨w, hw⟩ := constant_of_directed (p := fun j w => (s j).Dir R w)
    (fun i j => by
      obtain ⟨k, hk, hl⟩ := hm i j
      exact ⟨k, fun _ h => ⟨h.mono hk, h.mono hl⟩⟩) hd
  exact ⟨w, meet_dir hr hs hm hw⟩

def replace (S : Sys I X) (q : I → X → Prop) : Sys I X := {S with col := q}

theorem compact_cols [Nonempty X] (hs : Regular A S) (hr : D₂ A R) (hp : TD A P)
    {q : Y → I → X → Prop} (hq : ∀ i, TD₂ A (fun y => q y i))
    (h : ∀ p, D A p → (∀ y, P y → p y) → ∀ U : Box A S.col,
        ∃ y, p y ∧ ((S.replace U.dom).cols (q y)).Long R) :
    ∃ y, P y ∧ (S.cols (q y)).Long R := by
  let J := Box A S.col
  let f (U : J) (y : Y) := (S.replace U.dom).cols (q y)
  have reg (U : J) : Regular A (S.replace U.dom) := ⟨hs.row, fun i => (U.d i).td, hs.sep⟩
  have hf (U : J) : Family A (f U) := (reg U).family_cols hq
  have down {U V : J} (h : ∀ i z, U.dom i z → V.dom i z) (y : Y) : f U y ≤ f V y :=
    ⟨fun _ => id, fun i z hz => ⟨h i z hz.1, hz.2⟩, fun _ _ => id⟩
  obtain ⟨y, hy⟩ := Box.compact (f := fun U y => P y ∧ (f U y).Long R)
    (fun U => hp.and ((hf U).long hr))
    (fun _ _ e y hy => ⟨hy.1, hy.2.mono (down e y)⟩)
    (fun U => hp.intersects ((hf U).long hr) fun p hd he => h p hd he U)
  have hr' (U : J) : Regular (A.add y) (f U y) :=
    ((reg U).mono (A.le_add y)).cols (fun i => TD.atLeft (p := fun y => q y i) (hq i) y)
  have hl := meet_long_directed (s := fun U => f U y) (hr.mono (A.le_add y)) hr'
    (fun U V => ⟨U.both V, down (U := U.both V) (fun _ _ h => h.1) y, down (U := U.both V) (fun _ _ h => h.2) y⟩)
    (fun U => (hy U).2)
  let a := Classical.arbitrary J
  exact ⟨y, (hy a).1, hl.mono ⟨fun _ h => h a,
    fun i z hz => ⟨Box.mem hs.col i z fun U => (hz U).1, (hz a).2⟩, fun _ _ h => h a⟩⟩

end Sys

end Boxes

/-! ## All actual words on the column types are directions -/

section ActualWords
open Filter
universe u
variable {X : Type u} [Graph X] {A B : Base X} {I : Type} [Finite I]
  {R : X → X → Prop} {S T : Sys I X} {F : Ultrafilter X}
  {a b x y t : X} {v w : I → Bool} {e : Bool} {P Q : X → Prop}
  {U : I → X → Prop}

omit [Graph X] in
theorem Sys.Dir.restore (hv : S.Dir R v)
    (h : ∀ i, ¬ S.Free R i → v i = w i) : S.Dir R w := by
  classical
  let := Fintype.ofFinite I
  have claim (s : Finset I) : ∃ u, S.Dir R u ∧ (∀ i ∈ s, u i = w i) ∧
      ∀ i, ¬ S.Free R i → u i = w i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨v, hv, by simp, h⟩
    | @insert i s hi ih =>
      obtain ⟨u, hu, he, hf⟩ := ih
      by_cases ht : u i = w i
      · exact ⟨u, hu, by simp only [Finset.forall_mem_insert]; exact ⟨ht, he⟩, hf⟩
      have hx : S.Free R i := Classical.byContradiction fun hn => ht (hf i hn)
      refine ⟨toggle u i, hx u hu, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hj
        · rw [toggle_self]
          revert ht
          cases u j <;> cases w j <;> decide
        exact (toggle_ne u (i := i) (j := j) (fun e => hi (e ▸ hj))).trans (he _ hj)
      · intro j hj
        exact (toggle_ne u (i := i) (j := j) (fun e => hj (e.symm ▸ hx))).trans (hf j hj)
  obtain ⟨u, hu, he, _⟩ := claim Finset.univ
  have e : u = w := funext fun i => he i (Finset.mem_univ _)
  exact e ▸ hu

def Sys.mandatory (S : Sys I X) (R : X → X → Prop) (w : I → Bool)
    (x : X) (i : I) (z : X) := ¬ S.Free R i → (R x z ↔ w i = false)

omit [Finite I] in
theorem Sys.mandatory_d (hr : D₂ A R) (S : Sys I X) (w : I → Bool) (i : I) :
    D₂ A (fun x z => S.mandatory R w x i z) :=
  (hr.iff (D.const _ _)).guard _

variable [Saturated X] [Nonempty X] {s : Stage I R}

namespace Stage.Reflecting

theorem dir_mandatory (hs : s.Reflecting) (hx : s.sys.row x)
    (hl : (s.sys.cols (s.sys.mandatory R w x)).Long R) : s.sys.Dir R w := by
  let p (y : X) := s.base.Contains y ∧ ∀ i z, s.sys.col i z → s.sys.mandatory R w y i z
  have hp : ∀ U, D s.base U → (∀ t, s.sys.row t → U t) → ∃ y, U y ∧ p y := by
    intro U hd hu
    obtain ⟨u, hu', he, _, h⟩ := hs.reflect_lists
      (p := fun _ _ => True) (q := fun i y z => s.sys.mandatory R w y i z)
      hd (D.truth _) (fun i => s.sys.mandatory_d s.test w i) (hu x hx)
      (hl.mono ⟨fun _ h => ⟨h, trivial⟩, fun _ _ => id, fun _ _ h => ⟨h, trivial⟩⟩)
    exact ⟨u, he, hu', h⟩
  obtain ⟨F, hf, hF⟩ := hs.row.limit hp
  have hb : Based s.base F := hF.mono fun _ h => h.1
  obtain ⟨v, hv⟩ := hb.word s.test hs.col
  apply (hs.dir ⟨hb, fun _ h => hf _ h⟩ hv).flip.restore
  intro i hi
  obtain ⟨z, hz⟩ := (hs.col i).exists_mem
  obtain ⟨y, hy, _, he⟩ := ((hv i hz).and hF).exists
  have h : v i = true ↔ w i = false := hy.symm.trans (he i z hz hi)
  change (!v i) = w i
  revert h; cases v i <;> cases w i <;> decide

theorem dir_actual (hs : s.Reflecting) (ha : s.sys.row a) (hb : s.sys.row b)
    (hab : FS s.base a b) (hw : s.sys.Acts R a b w) : s.sys.Dir R w := by
  choose V hdv hv hm using hs.mixed_near
  suffices ∃ x, s.sys.row x ∧ (s.sys.cols (s.sys.mandatory R w x)).Long R by
    obtain ⟨x, hx, hl⟩ := this
    exact hs.dir_mandatory hx hl
  apply Sys.compact_cols s.reg s.test hs.row.td
    (fun i => (s.sys.mandatory_d s.test w i).td)
  intro p hd hp U
  let C := U.both (⟨V, hdv, hv⟩ : Box s.base s.sys.col)
  obtain ⟨u, hu, hp', he⟩ := hs.varying ha hb hab hw C.d C.incl hd (hp b hb)
  let q (i : I) (z : X) := U.dom i z ∧ s.sys.mandatory R w u i z
  have hq (i : I) : D s.base (q i) := (U.d i).and
    ((s.sys.mandatory_d s.test w i).comp ((Sub.const hu).pair (Sub.refl _)))
  refine ⟨u, hp', hs.long_mixed hq (fun i => ?_)⟩
  by_cases hi : s.sys.Free R i
  · obtain ⟨z, hz⟩ := (hs.col i).exists_mem
    exact ⟨z, ⟨U.incl i z hz, fun hn => (hn hi).elim⟩, hs.mixed_col i hz⟩
  · obtain ⟨z, ⟨⟨hz, hz'⟩, hbit⟩, hz''⟩ := he i
    exact ⟨z, ⟨hz, fun _ => hbit⟩, hm i hi z hz' hz''⟩

end Stage.Reflecting

end ActualWords

/-! ## Definable neighborhoods for actual words (Proposition 3.3) -/

section Safe
open Filter
universe u
variable {X : Type u} [Graph X] {A B : Base X} {I J K : Type}
  {R : X → X → Prop} {S T : Sys I X} {a b x y t : X}
  {v w : I → Bool} {e : Bool} {P Q : X → Prop}

def Sys.Proj (S : Sys I X) (R : X → X → Prop) (f : J → I) (u : J → Bool) : Prop :=
  ∃ v, S.Dir R v ∧ v ∘ f = u

omit [Graph X] in
theorem Sys.Proj.flip {f : J → I} {u : J → Bool} (h : S.Proj R f u) :
    S.Proj R f (fun j => !u j) := by
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨_, hw.flip, rfl⟩

omit [Graph X] in
theorem Sys.Proj.sub {f : J → I} {u : J → Bool} (h : S.Proj R f u) (g : K → J) :
    S.Proj R (f ∘ g) (u ∘ g) := by
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨_, hw, rfl⟩

/-- Extend a prescription on distinct coordinates to the full list. -/
theorem extend_bits {f : J → I} (hf : Function.Injective f) {u : J → Bool}
    {p : I → Bool → Prop} (h : ∀ i, ∃ b, p i b) (hu : ∀ j, p (f j) (u j)) :
    ∃ w, (∀ i, p i (w i)) ∧ w ∘ f = u := by
  classical
  choose d hd using h
  let w (i : I) := if he : ∃ j, f j = i then u he.choose else d i
  have he (j : J) : w (f j) = u j := by
    have hx : ∃ k, f k = f j := ⟨j, rfl⟩
    simp only [w, dite_eq_left hx, hf hx.choose_spec]
  refine ⟨w, ?_, funext he⟩
  intro i
  by_cases e : ∃ j, f j = i
  · obtain ⟨j, rfl⟩ := e
    rw [he]
    exact hu j
  · simp [w, e, hd]

namespace Stage
def Safe (s : Stage I R) (C : Box s.base s.sys.col) :=
  ∀ ⦃x y⦄, s.sys.row x → s.sys.row y → FS s.base x y →
    ∀ w, (∀ i, Actual R (C.dom i) x y (w i)) → s.sys.Dir R w

variable [Finite I] [Saturated X] [Nonempty X] {s : Stage I R} {C : Box s.base s.sys.col}

/-- The witnesses are put in a common block before shrinking the
neighborhoods. Only finitely many words have to be excluded. -/
theorem Reflecting.safe (hs : s.Reflecting) : ∃ C, s.Safe C := by
  let := Fintype.ofFinite I
  let Y := X × X × (I → X)
  let bad (t : Y) := s.sys.row t.1 ∧ s.sys.row t.2.1 ∧ FS s.base t.1 t.2.1 ∧
    ∃ w, ¬ s.sys.Dir R w ∧ ∀ i,
      (R t.1 (t.2.2 i) ↔ w i = true) ∧ (R t.2.1 (t.2.2 i) ↔ w i = false)
  have ht : Sub s.base (fun t : Y => t) := Sub.refl _
  have hd : TD s.base bad := by
    have hfs : TD s.base (fun t : X × X => s.sys.row t.2 ∧ FS s.base t.1 t.2) :=
      hs.row.fs_closed
    have hb : TD s.base (fun t : Y => s.sys.row t.1 ∧
        s.sys.row t.2.1 ∧ FS s.base t.1 t.2.1) :=
      (s.reg.row.comp ht.first).and (hfs.comp (ht.first.pair ht.second.first))
    have hbit (w : I → Bool) (i : I) :=
      ((s.test.comp (ht.first.pair (ht.second.second.idx i))).iff
        (D.const _ (w i = true))).and ((s.test.comp
        (ht.second.first.pair (ht.second.second.idx i))).iff (D.const _ (w i = false)))
    have hc := D.any (F := fun w (t : Y) => ¬ s.sys.Dir R w ∧ ∀ i,
      (R t.1 (t.2.2 i) ↔ w i = true) ∧ (R t.2.1 (t.2.2 i) ↔ w i = false))
      fun w => (D.const _ _).and (D.all (hbit w))
    exact (hb.and hc.td).of_iff fun _ => by simp only [bad, and_assoc]
  obtain ⟨C, hC⟩ := Box.shrink hd s.reg.col (g := fun i t => t.2.2 i)
    (fun i => ht.second.second.idx i) (by
      rintro ⟨t, ⟨hx, hy, hfs, w, hn, hw⟩, hz⟩
      exact hn (hs.dir_actual hx hy hfs (fun i => ⟨_, hz i, hw i⟩)))
  refine ⟨C, fun x y hx hy hfs w hw => ?_⟩
  by_contra hn
  choose z hz he using hw
  exact hC ⟨(x, y, z), ⟨hx, hy, hfs, w, hn, he⟩, hz⟩

theorem Safe.project (hc : s.Safe C) (hs : s.Reflecting) {f : J → I}
    (hf : Function.Injective f) (ha : s.sys.row a) (hb : s.sys.row b)
    (h : FS s.base a b) {u : J → Bool} (hu : ∀ j, Actual R (C.dom (f j)) a b (u j)) :
    s.sys.Proj R f u := by
  obtain ⟨v, _, hv⟩ := hs.acts_of_fs ha hb h
  obtain ⟨w, hw, he⟩ := extend_bits hf (p := fun i e => Actual R (C.dom i) a b e)
    (fun i => ⟨v i, (hv i).mono (C.incl i)⟩) hu
  exact ⟨w, hc ha hb h w hw, he⟩

theorem Safe.prescribe (hc : s.Safe C) (hs : s.Reflecting)
    (ha : s.sys.row a) (hb : s.sys.row b) (h : FS s.base a b)
    (p : I → Prop) (w : I → Bool) (hw : ∀ i, p i → Actual R (C.dom i) a b (w i)) :
    ∃ v, s.sys.Dir R v ∧ ∀ i, p i → v i = w i := by
  obtain ⟨v, hv, e⟩ := hc.project hs (f := fun i : Subtype p => i.val) Subtype.val_injective
    ha hb h (u := fun i => w i) (fun i => hw _ i.property)
  exact ⟨v, hv, fun i hi => congrFun e ⟨i, hi⟩⟩

end Stage

end Safe

/-! ## Projected directions and independent row choices -/

section Projection
open Filter
universe u
variable {X Y Z : Type u} [Graph X] [Block X Y] [Block X Z] {A B : Base X} {I J : Type}
  {R : X → X → Prop} {S T : Sys I X} {a b x y t : X}
  {v w : I → Bool} {e : Bool} {P Q : X → Prop}

theorem FS.of_mem {y : Y} (h : A.Contains y) (z : Z) : FS A y z :=
  fun _ _ h' => ⟨y, h, h'⟩

omit [Graph X] in
theorem Base.extend_pair (A : Base X) (y : Y) (z : Z) :
    A.add y ≤ A.add (y, z) ∧ A.add z ≤ A.add (y, z) := by
  obtain ⟨h, k⟩ := ((A.add (y, z)).contains_pair _ _).mp (A.contains_add (y, z))
  exact ⟨add_le (A.le_add _) h, add_le (A.le_add _) k⟩

namespace Stage.Reflecting
variable [Finite I] [Saturated X] [Nonempty X] {s : Stage I R}

/-- Extend an heir to an arbitrary larger countable set, maintaining
the original complete extension. -/
theorem extend_row (hs : s.Reflecting) (ha : s.sys.row a)
    {y : Y} (hy : FS s.base y a) (z : Z) :
    ∃ b, s.sys.row b ∧ Same (s.base.add y) a b ∧ FS s.base (y, z) b := by
  have h := s.base.extend_pair y z
  obtain ⟨b, ⟨hb, he⟩, hf⟩ := hs.pick_row (s.sys.rows_le _)
    (s.base.le_add (y, z)) (s.base.contains_add (y, z))
    ((s.reg.mono (s.base.le_add (y, z))).rows ((Same.typeDef (s.base.add y) a).mono h.1))
    ((hs.row_large ha).mpr hy)
  exact ⟨b, hb, he, hf⟩

theorem project_row (hs : s.Reflecting) {f : J → I} {u : J → Bool}
    (h : s.sys.Proj R f u) {z : J → X} (hz : ∀ i, s.sys.col (f i) (z i))
    (hab : s.base ≤ B) (hm : ∀ j, B.Contains (z j)) :
    ∃ a, s.sys.row a ∧ (∀ j, R a (z j) ↔ u j = true) ∧
      ∀ (c : X), B.Contains c → FS s.base a c := by
  obtain ⟨v, hv, rfl⟩ := h
  obtain ⟨F, hf, hw⟩ := hs.co hv
  obtain ⟨a, ha⟩ := Follows.realize F B
  exact ⟨a, hf.mem hs.row hab ha,
    fun j => (hw _).at_param (s.test.mono hab) (hz j) (hm j) ha,
    fun _ hc => ha.fs_of_mem hf.based hab hc⟩

variable [Finite J] {f : J → I} {u : J → Bool}

theorem project_heir (hs : s.Reflecting) (h : s.sys.Proj R f u)
    {z : J → X} (hz : ∀ i, s.sys.col (f i) (z i)) :
    ∃ a, s.sys.row a ∧ (∀ j, R a (z j) ↔ u j = true) ∧ FS s.base z a := by
  obtain ⟨v, hv, rfl⟩ := h
  obtain ⟨F, hf, hw⟩ := hs.co hv
  obtain ⟨a, ha⟩ := Follows.realize F (s.base.add z)
  have hl := s.base.le_add z
  have hp := hf.mem hs.row hl ha
  exact ⟨a, hp, fun j => (hw _).at_param (s.test.mono hl) (hz j)
    (((s.base.add z).contains_array _).mp (s.base.contains_add z) j) ha,
    hs.reverse hp (ha.fs hf.based)⟩

/-- Every prescribed word occurs at some tuple whose type over the
row is finitely satisfiable in the base. No direction assumption is needed. -/
theorem columns (hs : s.Reflecting) (ha : s.sys.row a) (f : J → I) (u : J → Bool) :
    ∃ z : J → X, (∀ j, s.sys.col (f j) (z j)) ∧
      (∀ j, R a (z j) ↔ u j = true) ∧ FS s.base z a := by
  let Q := s.sys.col ∘ f
  let p (U : Box s.base Q) (z : J → X) :=
    (∀ j, U.dom j (z j)) ∧ (∀ j, R a (z j) ↔ u j = true) ∧ s.sys.row a ∧ FS s.base z a
  have ht (U : Box s.base Q) : TD (s.base.add a) (p U) := by
    have hfs : TD s.base (fun t : (J → X) × X => s.sys.row t.2 ∧ FS s.base t.1 t.2) :=
      hs.row.fs_closed
    have h := D.atLeft (p := R) s.test a
    exact (TD.all fun j => (((U.d j).mono (s.base.le_add a)).comp (Sub.atIdx _ j)).td).and
      ((TD.all fun j => ((h.comp (Sub.atIdx _ j)).iff (D.const _ _)).td).and
        (TD.atRight (p := fun z t => s.sys.row t ∧ FS s.base z t) hfs a))
  have he (U : Box s.base Q) : ∃ z, p U z := by
    have hc (j : J) : ∃ x, s.base.Contains x ∧ U.dom j x ∧ (R a x ↔ u j = true) := by
      obtain ⟨F, hF, hw⟩ := hs.column (f j) (u j)
      obtain ⟨c, hc⟩ := (hs.col (f j)).exists_mem
      exact (hF.based.and ((hF.event (U.d j) hc (U.incl j c hc)).and (hw ha))).exists
    choose z hz hm hb using hc
    exact ⟨z, hm, hb, ha, FS.of_mem ((s.base.contains_array _).mpr hz) a⟩
  obtain ⟨z, hz⟩ := Box.compact ht (fun _ _ h _ hz => ⟨fun i => h i _ (hz.1 i), hz.2⟩) he
  obtain ⟨_, hb, _, hfs⟩ := hz (Classical.arbitrary _)
  exact ⟨z, fun i => Box.mem (fun j => s.reg.col (f j)) i _ (fun U => (hz U).1 i), hb, hfs⟩

theorem project_iff (hs : s.Reflecting) (hf : Function.Injective f) :
    s.sys.Proj R f u ↔ ∀ z : J → X, (∀ j, s.sys.col (f j) (z j)) →
      ∃ a, s.sys.row a ∧ ∀ j, R a (z j) ↔ u j = true := by
  constructor
  · intro h z hz
    obtain ⟨a, ha, hw, _⟩ := hs.project_heir h hz
    exact ⟨a, ha, hw⟩
  · intro h
    obtain ⟨C, hC⟩ := hs.safe
    obtain ⟨a, ha⟩ := hs.row.exists_mem
    obtain ⟨z, hz, hw, he⟩ := hs.columns ha f (fun j => !u j)
    obtain ⟨b, hb, hb'⟩ := h z hz
    obtain ⟨a', ha', hsame, hfs⟩ := hs.extend_row ha he b
    apply hC.project hs hf hb ha' (hfs.left (Sub.snd _))
    intro j
    refine ⟨z j, C.incl _ _ (hz j), hb' j, ?_⟩
    have hh := hsame.pair.apply (s.test.comp ((Sub.fst _).pair ((Sub.snd _).idx j)))
    exact hh.symm.trans (by simpa using hw j)

end Stage.Reflecting

end Projection

end NIPOrders.Cuts
