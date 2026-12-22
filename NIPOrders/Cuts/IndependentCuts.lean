module

public import NIPOrders.Cuts.PersistentWords

/-!
# Raising run counts and prescribing cuts on copies

Increasing run counts on homogeneous sublists permits independent cuts
on copies. Strong shattering identifies the word family at the threshold.
The spacing and forcing lemmas then give `FreeSigns.choices`, which lets
us prescribe cuts while retaining fixed exterior answers.
-/

@[expose] public section
namespace NIPOrders.Cuts

/-! ## Simultaneous alternating runs on homogeneous lists -/

section RunFamily
open Set Function List Filter ProjectionLimits SuffixSections RunProfiles
universe u
variable {X : Type u} [Graph X] {R : X → X → Prop} {I : Type} {d : ℕ}

theorem start_shorter {b c : Bool} {n m : ℕ} (h : n ≤ m)
    (hc : 0 < n → n = m → b = c) : start b n <+ start c m := by
  have hs (k l : ℕ) (e : k ≤ l) (a : Bool) : start a k <+ start a l := by
    induction l, e using Nat.le_induction with
    | base => exact Sublist.refl _
    | succ l _ ih =>
      obtain ⟨x, hx⟩ := start_snoc l a
      rw [hx]
      exact ih.trans (sublist_append_left _ _)
  by_cases e : b = c
  · subst b; exact hs _ _ h c
  by_cases hn : n = 0
  · subst n; exact nil_sublist _
  have hl : n + 1 ≤ m := by
    by_contra! he
    exact e (hc (by omega) (by omega))
  have he : b = !c := by revert e; cases b <;> cases c <;> decide
  rw [he]
  exact (show start (!c) n <+ start c (n + 1) from
    (Sublist.refl _).cons c).trans (hs _ _ hl _)

theorem spread_sub {l l' : List Bool} (h : l <+ l') (n : ℕ) :
    spread n l <+ spread n l' := by
  induction h with
  | slnil => exact Sublist.slnil
  | cons b _ ih =>
    exact ih.trans (sublist_append_right (replicate n b) _)
  | cons_cons b _ ih =>
    exact (Sublist.refl (replicate n b)).append ih

theorem finish_as_start (b : Bool) (n : ℕ) : ∃ a, finish b n = start a n := by
  obtain ⟨a, ha⟩ := exists_finish_eq_start n false
  by_cases e : b = a
  · exact ⟨false, e.symm ▸ ha.symm⟩
  have he : b = !a := by revert e; cases b <;> cases a <;> decide
  rw [he]
  exact ⟨true, by rw [← finish_flip, ← ha, start_flip]; rfl⟩

namespace Profiles
variable {D : Stabilized I}

def runs (D : Stabilized I) (k : I → ℕ) (s : I → Bool) :=
  ∀ n, accepts D (fun i => spread n (start (s i) (k i)))

variable [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem runs.shorten {k l : I → ℕ} {s t : I → Bool}
    (h : runs D k s) (hle : ∀ i, l i ≤ k i)
    (he : ∀ i, 0 < l i → l i = k i → t i = s i) : runs D l t :=
  fun n => (h n).sub fun i => spread_sub (start_shorter (hle i) (he i)) n

theorem SectionLimit.raise (hd : SectionLimit R D) (ht : Threshold R d)
    {k : I → ℕ} {s : I → Bool} (i : I) (hi : k i ≤ d)
    (hall : ∀ t, agreeOff {i} t s → runs D k t) :
    ∃ t, agreeOff {i} t s ∧ runs D (increase {i} k) t := by
  let l := fun j => start (s j) (k j)
  have h : Both (line D i l) (k i) [] := by
    intro b n m
    obtain ⟨a, ha⟩ := finish_as_start b (k i)
    let t (j : I) := if j = i then a else s j
    have he : agreeOff {i} t s := by
      intro j hj; simp [t, show j ≠ i by simpa using hj]
    apply (hall t he (max n m)).sub
    intro j
    simp only [put, append_nil, ha]
    by_cases hj : j = i
    · subst j
      simp only [ite_eq_left rfl, t]
      exact spread_mono (le_max_left ..) _
    · simp only [ite_eq_right hj, t, l]
      exact spread_mono (le_max_right ..) _
  obtain ⟨b, hb⟩ := ht.grow (hd.from_line i l) _ hi h
  obtain ⟨a, ha⟩ := finish_as_start b (k i + 1)
  let t (j : I) := if j = i then a else s j
  refine ⟨t, fun j hj => by simp [t, show j ≠ i by simpa using hj], fun n => ?_⟩
  have hw := hb n n
  apply hw.sub
  intro j
  by_cases hj : j = i
  · subst j; simp [put, increase, t, ha]
  · simp [put, increase, t, hj, l]

def family (hd : SectionLimit R D) (ht : Threshold R d) : Family (ι := I) d where
  occurs := runs D
  shorten := runs.shorten
  raiseOne := hd.raise ht

/-- Complementation of signs, inherited from a list without exterior conditions. -/
def Symmetric (D : Stabilized I) : Prop :=
  ∀ k, ∀ w ∈ D.limit k, (fun i j => !w i j) ∈ D.limit k

omit [Fintype I] [DecidableEq I] in
theorem Symmetric.compl (h : Symmetric D) {k : I → ℕ} {s : I → Bool}
    (he : runs D k s) : runs D k (fun j => !s j) := by
  intro n
  let l (i) := spread n (start (s i) (k i))
  have hc := h _ _ (he n)
  have ha := (accepts_iff _ _).mpr hc
  have e (i : I) : ofFn (fun j => !(l i).get j) = spread n (start (!s i) (k i)) := by
    rw [show (fun j => !(l i).get j) = Bool.not ∘ (l i).get from rfl,
      ← map_ofFn, ofFn_get]
    unfold l
    rw [spread_not, start_flip]
  exact (funext e : (fun i => ofFn (fun j => !(l i).get j)) = _) ▸ ha

theorem SectionLimit.oneRun (hd : SectionLimit R D) (ht : Threshold R d)
    (h : Symmetric D) (hc : Fintype.card I ≤ d + 1) (s : I → Bool) :
    runs D (fun _ => 1) s := by
  have he : ∃ b, runs D (fun _ => 0) b := by
    obtain ⟨w, hw⟩ := D.limit_nonempty (fun _ => 0)
    refine ⟨fun _ => false, fun n => ?_⟩
    apply ((accepts_iff D w).mpr hw).sub
    intro i
    exact nil_sublist _
  have ho := (family hd ht).oneRun_of_card_le he h.compl Finset.univ (by simpa) s
  change runs D (RunProfiles.oneRun Finset.univ) s at ho
  have h₁ : RunProfiles.oneRun (Finset.univ : Finset I) = fun _ => 1 := by
    funext j; simp [RunProfiles.oneRun]
  rwa [h₁] at ho

end Profiles

end RunFamily

/-! ## Cuts in finite projections of simultaneous lists -/

section CutLists
open Set Function List Filter ProjectionLimits SuffixSections RunProfiles
universe u
variable {X : Type u} [Graph X] {R : X → X → Prop} {I : Type}
  {d n r : ℕ}

def First (t : Bool) (m : ℕ) (a : Fin n) : Bool := if a.val < m then t else !t

theorem first_sublist (t : Bool) (m n : ℕ) :
    ofFn (First t m : Fin n → Bool) <+ spread n (start t 2) := by
  let f (i : Fin n) : Fin (n + n) :=
    if i.val < m then i.castAdd n else Fin.natAdd n i
  have hm : StrictMono f := by
    intro i j h
    unfold f
    split <;> split
    · exact h
    · exact (show i.val < n + j.val by omega)
    · omega
    · exact Nat.add_lt_add_left h _
  let c : Fin n → Bool := fun _ => t
  let c' : Fin n → Bool := fun _ => !t
  let w := Sum.elim c c' ∘ (finSumFinEquiv (m := n) (n := n)).symm
  have hw : spread n (start t 2) = ofFn w := by
    unfold w; rw [ofFn_sum]
    simp [spread, start, c, c', ofFn_const]
  have he (i : Fin n) : w (f i) = First t m i := by
    unfold f First
    split
    · rw [← finSumFinEquiv_apply_left]
      simp [w, c]
    · rw [← finSumFinEquiv_apply_right]
      exact congrArg (Sum.elim c c') (finSumFinEquiv.symm_apply_apply (Sum.inr i))
  rw [hw, sublist_iff_exists_fin_orderEmbedding_get_eq]
  let g (i : Fin (ofFn (First t m : Fin n → Bool)).length) : Fin (ofFn w).length :=
    Fin.cast length_ofFn.symm (f (Fin.cast length_ofFn i))
  exact ⟨OrderEmbedding.ofStrictMono g (fun _ _ h => hm h), fun i => by
    rw [get_ofFn, get_ofFn]
    exact (he _).symm⟩

/-- The entries indexed by S support simultaneous cuts. All other
coordinates are constant, with signs chosen in advance. -/
def Rich [DecidableEq I] (V : Set (Uniform I n)) (S : Finset I) (b : I → Bool) :=
  ∃ t : I → Bool, agreeOff S t b ∧ ∀ m : I → ℕ,
    (fun i j => if i ∈ S then First (t i) (m i) j else b i) ∈ V

namespace Profiles
variable [Fintype I] [DecidableEq I] {D : Stabilized I}

theorem SectionLimit.cuts (hd : SectionLimit R D) (ht : Threshold R d)
    (hall : ∀ t, runs D (fun _ => 1) t) (S : Finset I) (hs : S.card ≤ d) (n : ℕ)
    (b : I → Bool) : Rich (D.limit (fun _ => n)) S b := by
  have he : ∃ t, agreeOff S t b ∧ runs D (increase S (fun _ => 1)) t := by
    by_cases h : S.Nonempty
    · exact (family hd ht).raiseMany S (fun _ => 1) b h (by simp) (by simpa)
        (fun t _ => hall t)
    · have hx := Finset.not_nonempty_iff_eq_empty.mp h
      subst S
      refine ⟨b, fun _ _ => rfl, ?_⟩
      have hx : increase ∅ (fun _ : I => 1) = fun _ => 1 := by funext j; simp [increase]
      rw [hx]
      exact hall b
  obtain ⟨t, ht', he'⟩ := he
  refine ⟨t, ht', fun m => (accepts_iff _ _).mp ?_⟩
  apply (he' n).sub
  intro i
  by_cases hi : i ∈ S
  · simpa [increase, hi] using first_sublist (t i) (m i) n
  · simp [increase, hi, ht' i hi, start, ofFn_const]

omit [Fintype I] [DecidableEq I] in
theorem constant_runs (h : ∀ n (t : I → Bool), (fun i (_ : Fin n) => t i) ∈ D.limit (fun _ => n))
    (s : I → Bool) : runs D (fun _ => 1) s := by
  intro n
  have he := (accepts_iff _ _).mpr (h n s)
  simpa [ofFn_const, start] using he

end Profiles

/-- The same thinned lists work for all the prescribed constant signs. -/
theorem rich_sublists (ht : Threshold R d) (S : Finset (Fin r))
    (hs : S.card ≤ d) (hr : r ≤ d + 1)
    (W : (N : ℕ) → Set (Uniform (Fin r) N))
    (hw : ∀ N, Section R (unroll (W N))) (hne : ∀ N, (W N).Nonempty)
    (hall : (∀ N, ∀ w ∈ W N, (fun i j => !w i j) ∈ W N) ∨
      (∀ N (t : Fin r → Bool), (fun i _ => t i) ∈ W N))
    (n : ℕ) : ∃ (N : ℕ) (f : Fin r → (Fin n ↪o Fin N)),
      ∀ b, Rich (project (W N) f) S b := by
  obtain ⟨D, hd⟩ := sample_limit W hne
  have he : Profiles.SectionLimit R D := by
    intro k
    obtain ⟨N, f, hf⟩ := hd k
    rw [← hf]
    exact (hw N).project f
  have hrun : ∀ t, Profiles.runs D (fun _ => 1) t := by
    rcases hall with h|h
    · apply he.oneRun ht _ (by simpa)
      intro k w
      obtain ⟨N, f, hf⟩ := hd k
      rw [← hf]
      rintro ⟨u, hu, rfl⟩
      exact ⟨_, h N u hu, rfl⟩
    · apply Profiles.constant_runs
      intro m t
      obtain ⟨N, f, hf⟩ := hd (fun _ => m)
      rw [← hf]
      exact ⟨_, h N t, rfl⟩
  obtain ⟨N, f, hf⟩ := hd (fun _ => n)
  exact ⟨N, f, fun b => hf.symm ▸ he.cuts ht hrun S hs n b⟩

end CutLists

/-! ## Lists of copies in a common persistent refinement -/

section Copies
open Set Function ProjectionLimits
universe u
variable {X : Type u} [Graph X] {R : X → X → Prop} {I H L : Type}
  {d n r : ℕ} {s : Stage I R}

abbrev Positions (r n : ℕ) := Slots (I := Fin r) (fun _ => n)

def replicateAxis (a : Fin r → I) (n : ℕ) : I ⊕ Positions r n → I :=
  Sum.elim id (fun p => a p.1)

structure Copies (s : Stage I R) (a : Fin r → I) (n : ℕ) where
  idx : Type
  [finite : Finite idx]
  st : Stage idx R
  map : I ⊕ Positions r n → idx
  refine : (s.copy (replicateAxis a n)).Refines st map
  stable : st.Stable map
  reflect : st.Reflecting

attribute [instance] Copies.finite

namespace Copies
variable {a : Fin r → I}

theorem exists_copies [Finite I] [Saturated X] [Nonempty X] (s : Stage I R) (a : Fin r → I)
    (n : ℕ) : Nonempty (Copies s a n) := by
  obtain ⟨J, hJ, t, g, hg, ht, he⟩ := (s.copy (replicateAxis a n)).stable_reflection id
  exact ⟨⟨J, t, g, hg, ht, he⟩⟩

variable (c : Copies s a n)

def old (i : I) := c.map (.inl i)
def axis (i : Fin r) (j : Fin n) := c.map (.inr ⟨i, j⟩)

theorem below : s.Refines c.st c.old :=
  (Stage.copy_rep (g := replicateAxis a n) (f := Sum.inl) (fun _ => rfl) s).trans c.refine

theorem col {i : Fin r} {j : Fin n} {z : X} (hz : c.st.sys.col (c.axis i j) z) :
    s.sys.col (a i) z := Sys.col_of_le c.refine.le (.inr ⟨i, j⟩) hz

/-- Choose an original or any one of its copies as a representative. -/
theorem rep (u : I → I ⊕ Positions r n) (hu : LeftInverse (replicateAxis a n) u) :
    s.Refines c.st (c.map ∘ u) :=
  (Stage.copy_rep hu s).trans c.refine

def words (f : H → I) (b : H → Bool) : Set (Uniform (Fin r) n) :=
  {u | ∃ w, c.st.sys.Dir R w ∧ (∀ j, w (c.old (f j)) = b j) ∧
    ∀ i j, w (c.axis i j) = u i j}

theorem sections [Finite H] {f : H → I} (hf : Injective f) (b : H → Bool) :
    Section R (unroll (c.words f b)) := by
  let g : Positions r n ⊕ H → I ⊕ Positions r n := Sum.elim Sum.inr (Sum.inl ∘ f)
  have hg : Injective g := sum_inj Sum.inr_injective (Sum.inl_injective.comp hf)
    (fun _ _ h => nomatch h)
  let V := {w | c.st.sys.Proj R (c.map ∘ g) w}
  have hr : Robust R V :=
    ⟨c.idx, c.finite, c.st, _, c.refine.inj.comp hg, c.stable.sub g, fun _ => Iff.rfl⟩
  refine ⟨H, inferInstance, b, V, hr, fun u => ?_⟩
  constructor
  · rintro ⟨w, hw, hf', hu⟩
    refine ⟨w, hw, ?_⟩
    funext j
    rcases j with ⟨i, j⟩|j
    · exact hu i j
    · exact hf' j
  · rintro ⟨w, hw, he⟩
    exact ⟨w, hw, fun j => congrFun he (Sum.inr j), fun i j => congrFun he (.inl ⟨i, j⟩)⟩

def openWords := c.words Empty.elim Empty.elim

theorem open_section : Section R (unroll c.openWords) :=
  c.sections (f := (Empty.elim : Empty → I)) (fun i => i.elim) _

theorem open_nonempty : c.openWords.Nonempty := by
  obtain ⟨w, hw⟩ := c.st.long
  exact ⟨_, w, hw, fun i => i.elim, fun _ _ => rfl⟩

theorem open_compl (u) (hu : u ∈ c.openWords) : (fun i j => !u i j) ∈ c.openWords := by
  obtain ⟨w, hw, _, he⟩ := hu
  exact ⟨_, hw.flip, fun i => i.elim, fun i j => congrArg Bool.not (he i j)⟩

/-- Reading a cut in the thinned projection gives a direction of the
whole system, including the bits at exterior entries. -/
theorem read {m : ℕ} {f : H → I} {b : H → Bool} {u : Uniform (Fin r) m}
    {g : Fin r → (Fin m ↪o Fin n)} (h : u ∈ project (c.words f b) g) :
    ∃ w, c.st.sys.Dir R w ∧ (∀ j, w (c.old (f j)) = b j) ∧
      ∀ i j, w (c.axis i (g i j)) = u i j := by
  obtain ⟨v, ⟨w, hw, he, hv⟩, rfl⟩ := h
  exact ⟨w, hw, he, fun i j => hv i (g i j)⟩

end Copies

end Copies

/-! ## Strong shattering and the sharp bound on projections -/

section Strong
open Set Function ProjectionLimits StrongShattering
universe u
variable {X : Type u} [Graph X] [Saturated X] [Nonempty X] {R : X → X → Prop}
  {I L : Type} [Finite I] {d n r : ℕ} {s : Stage I R}

/-- Realize both signs somewhere on each of the lists, in a single direction. -/
theorem Threshold.split_copies (ht : Threshold R d) (s : Stage I R)
    (a : Fin r → I) (hr : r ≤ d) :
    ∃ (N : ℕ) (c : Copies s a N) (w : c.idx → Bool), c.st.sys.Dir R w ∧
      ∀ i e, ∃ j, w (c.axis i j) = e := by
  classical
  let c (n) := Classical.choice (Copies.exists_copies s a n)
  obtain ⟨N, f, hf⟩ := rich_sublists ht Finset.univ (by simpa using hr) (by omega)
    (fun n => (c n).openWords) (fun n => (c n).open_section)
    (fun n => (c n).open_nonempty) (.inl (fun n => (c n).open_compl)) 2
  obtain ⟨t, _, he⟩ := hf (fun _ => false)
  obtain ⟨w, hw, _, hc⟩ := (c N).read (he (fun _ => 1))
  refine ⟨N, c N, w, hw, fun i e => ?_⟩
  by_cases h : t i = e
  · exact ⟨f i 0, by simpa [First] using (hc i 0).trans (by simp [First, h] : _ = e)⟩
  · have h' : (!t i) = e := by revert h; cases t i <;> cases e <;> decide
    exact ⟨f i 1, (hc i 1).trans (by simp [First, h'])⟩

theorem Threshold.strong (ht : Threshold R d) (s : Stage I R)
    {f : L → I} (hf : Injective f) (S : Finset L) (hS : S.card ≤ d) :
    StronglyShatters {w | s.sys.Proj R f w} S := by
  classical
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let a (i : Fin S.card) := f (e.symm i).val
  obtain ⟨N, c, w, hw, hc⟩ := ht.split_copies s a hS
  refine ⟨fun l => w (c.old (f l)), fun t ht => ?_⟩
  have choose_rep (i : I) : ∃ p : I ⊕ Positions S.card N,
      replicateAxis a N p = i ∧ ∀ l, f l = i → w (c.map p) = t l := by
    by_cases he : ∃ l ∈ S, f l = i
    · obtain ⟨l, hl, rfl⟩ := he
      let j := e ⟨l, hl⟩
      obtain ⟨k, hk⟩ := hc j (t l)
      refine ⟨.inr ⟨j, k⟩, ?_, fun l' h => ?_⟩
      · change f (e.symm j).val = _
        simp [j]
      · rw [hf h]
        exact hk
    · refine ⟨.inl i, rfl, fun l h => ?_⟩
      exact (congrArg (fun i => w (c.old i)) h.symm).trans
        (ht l (fun hl => he ⟨l, hl, h⟩)).symm
  choose u hu he using choose_rep
  exact ⟨_, (c.rep u hu).dir hw, funext fun l => he _ _ rfl⟩

theorem Threshold.exact_if (ht : Threshold R d) (s : Stage I R)
    {f : Fin (n + 1) → I} (hf : Injective f)
    (h : ∀ w, s.sys.Proj R f w → BinaryWord.changes w ≤ d) :
    ∀ w, s.sys.Proj R f w ↔ BinaryWord.changes w ≤ d := by
  classical
  let V := Finset.univ.filter (s.sys.Proj R f)
  have hv (w) : w ∈ V ↔ s.sys.Proj R f w := by simp [V]
  have he : (↑V : Set _) = {w | s.sys.Proj R f w} := Set.ext hv
  have hw := words_eq_of_strongShattering (d := d) V
    (fun w hw => (hv _).mpr ((hv _).mp hw).flip)
    (fun S hS => he.symm ▸ ht.strong s hf S hS)
    (fun w hw => h w ((hv w).mp hw))
  intro w
  rw [← hv, hw]
  simp

theorem Threshold.robust_exact (ht : Threshold R d) {V : Set (BinaryWord.Word n)}
    (hv : Robust R V) (hu : ∀ w ∈ V, BinaryWord.changes w ≤ d) :
    V = smallWords d n := by
  obtain ⟨I, hI, s, f, hf, _, he⟩ := hv
  exact Set.ext fun w => (he w).trans (ht.exact_if s hf (fun v e => hu v ((he v).mpr e)) w)

end Strong

/-! ## Changes of a word under thinning and filling -/

section Edges
open BinaryWord Finset Function
variable {d m n : ℕ} {w u v : Word n} {S : Finset (Fin (n + 1))}

theorem edge_iff (w : Word n) (i : Fin n) :
    i ∈ changeEdges w ↔ w i.castSucc ≠ w i.succ := by simp [changeEdges]

theorem run_change {i j : Fin (n + 1)} (h : i ≤ j) (e : w i ≠ w j) :
    runIndex w i < runIndex w j := by
  apply lt_of_le_of_ne (runIndex_mono w h)
  intro he
  exact e (by rw [runIndex_color w i, runIndex_color w j, he])

theorem changes_sub (w : Word n) {g : Fin (m + 1) → Fin (n + 1)} (hg : StrictMono g) :
    changes (w ∘ g) ≤ changes w := by
  have ht (i : Fin (m + 1)) : runIndex (w ∘ g) i ≤ runIndex w (g i) := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      rw [runIndex_step]
      have h := hg (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
      split
      · exact ih.trans (runIndex_mono w h.le)
      · rename_i e
        exact lt_of_le_of_lt ih (run_change h.le e)
  have h := (ht (Fin.last m)).trans (runIndex_mono w (Fin.le_last _))
  simpa using h

/-- Enough room at the beginning, and room for one unprescribed
neighbor on either side between two prescribed positions. -/
structure Spaced (d : ℕ) (S : Finset (Fin (n + 1))) : Prop where
  front : ∀ i ∈ S, d + 1 ≤ i.val
  gaps : ∀ i ∈ S, ∀ j ∈ S, i < j → i.val + 2 < j.val

theorem Spaced.sub (hs : Spaced d S) {T} (he : T ⊆ S) : Spaced d T :=
  ⟨fun i h => hs.front i (he h), fun i h j k => hs.gaps i (he h) j (he k)⟩

/-- Insert the largest remaining prescription. The only new change is
allowed two places before that position. -/
theorem fill (S : Finset (Fin (n + 1))) (hs : Spaced d S) (b : Word n) :
    ∃ w : Word n, (∀ i ∈ S, w i = b i) ∧ changes w ≤ S.card - 1 ∧
      ∀ i ∈ changeEdges w, ∃ j ∈ S, i.val + 2 = j.val := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    · let j := S.max' h
      have hj : j ∈ S := max'_mem _ _
      let T := S.erase j
      have hle : T ⊆ S := erase_subset _ _
      by_cases ht : T.Nonempty
      · obtain ⟨w, hw, hc, he⟩ := ih T (erase_ssubset hj) (hs.sub hle)
        let v (a : Fin (n + 1)) := if a.val + 1 < j.val then w a else b j
        have sub (i : Fin n) (hi : i ∈ changeEdges v) :
            i ∈ changeEdges w ∨ i.val + 2 = j.val := by
          rw [edge_iff] at hi ⊢
          simp only [v, Fin.val_castSucc, Fin.val_succ] at hi
          split at hi <;> split at hi
          · exact .inl hi
          · right; omega
          · omega
          · contradiction
        refine ⟨v, ?_, ?_, ?_⟩
        · intro a ha
          by_cases e : a = j
          · subst a; simp [v]
          · have hlt : a < j := lt_of_le_of_ne (le_max' _ a ha) e
            exact (ite_eq_left (by have := hs.gaps a ha j hj hlt; omega) :
              v a = w a).trans (hw _ (mem_erase.mpr ⟨e, ha⟩))
        · obtain ⟨a, ha⟩ := ht
          have hh := (mem_erase.mp ha).1
          have ha' := hle ha
          have he := hs.gaps _ ha' j hj (lt_of_le_of_ne (le_max' _ _ ha') hh)
          let i : Fin n := ⟨j.val - 2, by omega⟩
          have hsub : changeEdges v ⊆ insert i (changeEdges w) := by
            intro p hp
            rcases sub _ hp with h|h
            · exact mem_insert_of_mem h
            · exact mem_insert.mpr (.inl (Fin.ext (by unfold i; simp; omega)))
          have hb := (card_le_card hsub).trans (card_insert_le _ _)
          rw [changeEdges_card, changeEdges_card] at hb
          have hct : T.card = S.card - 1 := card_erase_of_mem hj
          have hp : 0 < T.card := card_pos.mpr ⟨a, ha⟩
          omega
        · intro i hi
          rcases sub i hi with h|h
          · obtain ⟨k, hk, e⟩ := he i h
            exact ⟨k, hle hk, e⟩
          · exact ⟨j, hj, h⟩
      · have he : ∀ i ∈ S, i = j := fun i hi => Classical.byContradiction
          fun hn => ht ⟨i, mem_erase.mpr ⟨hn, hi⟩⟩
        refine ⟨fun _ => b j, fun i hi => congrArg b (he i hi).symm, ?_, ?_⟩
        · rw [← changeEdges_card]; simp [changeEdges]
        · simp [changeEdges]
    · rw [not_nonempty_iff_eq_empty.mp h]
      refine ⟨fun _ => false, by simp, ?_, ?_⟩
      · rw [← changeEdges_card]; simp [changeEdges]
      · simp [changeEdges]

end Edges

/-! ## Forcing a sparse prescription by the remaining letters -/

section Forcing
open BinaryWord Finset Function
variable {d m n : ℕ} {w u v : Word n} {S : Finset (Fin (n + 1))}

def turn (w : Word n) (i : Fin n) : Word n :=
  fun a => if a.val ≤ i.val then !w a else w a

theorem turn_edges {i : Fin n} (hi : i ∉ changeEdges w) :
    changeEdges (turn w i) = insert i (changeEdges w) := by
  ext a
  rw [edge_iff, mem_insert, edge_iff]
  by_cases e : a = i
  · subst a
    have he := not_ne_iff.mp (mt (edge_iff w i).mpr hi)
    simp [turn, he]
  · have hn : a.val ≠ i.val := fun h => e (Fin.ext h)
    simp only [turn, Fin.val_castSucc, Fin.val_succ, e, false_or]
    split <;> split
    · simp
    · omega
    · omega
    · rfl

theorem unused_edge (hd : d ≤ n) (hw : changes w < d) :
    ∃ i : Fin n, i.val < d ∧ i ∉ changeEdges w := by
  by_contra! hn
  let f (j : Fin d) : ↥(changeEdges w) := ⟨Fin.castLE hd j, hn _ j.isLt⟩
  have h : Injective f := fun _ _ e => (Fin.strictMono_castLE hd).injective (congrArg Subtype.val e)
  have hle := Fintype.card_le_of_injective f h
  simp only [Fintype.card_fin, Fintype.card_coe, changeEdges_card] at hle
  exact hw.not_ge hle

def Forces (d : ℕ) (S : Finset (Fin (n + 1))) (w : Word n) :=
  changes w ≤ d ∧ ∀ v, changes v ≤ d → (∀ j ∉ S, v j = w j) → v = w

theorem Spaced.force (hs : Spaced d S) (hS : S.card ≤ d + 1) (b : Word n) :
    ∃ w, Forces d S w ∧ ∀ i ∈ S, w i = b i := by
  classical
  obtain ⟨u, hu, hle, hg⟩ := fill S hs b
  have hc : changes u ≤ d := by omega
  by_cases hn : S.Nonempty
  · let good (w : Word n) := changes w ≤ d ∧ (∀ i ∈ S, w i = b i) ∧
      ∀ i ∈ changeEdges w, i.castSucc ∉ S ∧ i.succ ∉ S
    have hgood : good u := by
      refine ⟨hc, hu, fun i hi => ?_⟩
      obtain ⟨j, hj, e⟩ := hg _ hi
      constructor
      · intro he
        have := hs.gaps _ he _ hj (by simp only [Fin.lt_def, Fin.val_castSucc]; omega)
        simp only [Fin.val_castSucc] at this
        omega
      · intro he
        have := hs.gaps _ he _ hj (by simp only [Fin.lt_def, Fin.val_succ]; omega)
        simp only [Fin.val_succ] at this
        omega
    let T := Finset.univ.filter good
    obtain ⟨w, hw, hmax⟩ := T.exists_max_image changes ⟨u, mem_filter.mpr ⟨mem_univ _, hgood⟩⟩
    obtain ⟨hwd, hm, he⟩ := (mem_filter.mp hw).2
    have hfull : changes w = d := by
      by_contra e
      obtain ⟨a, ha⟩ := hn
      have := hs.front a ha
      obtain ⟨i, hi, hu⟩ := unused_edge (by omega : d ≤ n) (lt_of_le_of_ne hwd e)
      have ht : changeEdges (turn w i) = insert i (changeEdges w) := turn_edges hu
      have hchange : changes (turn w i) = changes w + 1 := by
        rw [← changeEdges_card, ht, card_insert_of_notMem hu, changeEdges_card]
      have hv : good (turn w i) := by
        refine ⟨by omega, ?_, ?_⟩
        · intro j hj
          have := hs.front j hj
          simp [turn, show ¬ j.val ≤ i.val by omega, hm j hj]
        · intro j hj
          rw [ht] at hj
          rcases mem_insert.mp hj with rfl|hj
          · exact ⟨fun h => by have := hs.front _ h; simp only [Fin.val_castSucc] at this; omega, fun h => by have := hs.front _ h; simp only [Fin.val_succ] at this; omega⟩
          · exact he j hj
      have := hmax (turn w i) (mem_filter.mpr ⟨mem_univ _, hv⟩)
      omega
    refine ⟨w, ⟨hwd, ?_⟩, hm⟩
    intro v hv hag
    have hsub : changeEdges w ⊆ changeEdges v := by
      intro i hi
      obtain ⟨h₁, h₂⟩ := he _ hi
      rw [edge_iff, hag _ h₁, hag _ h₂]
      exact (edge_iff _ _).mp hi
    have heq := eq_of_subset_of_card_le hsub (by rw [changeEdges_card, changeEdges_card, hfull]; exact hv)
    have h₀ : v 0 = w 0 := hag 0 fun h => by have := hs.front _ h; simp only [Fin.val_zero] at this; omega
    exact (firstBitAndChanges n).injective (Prod.ext h₀ heq.symm)
  · refine ⟨u, ⟨hc, fun v _ h => funext fun i => h i (fun hi => hn ⟨i, hi⟩)⟩, hu⟩

theorem force_on {g : Fin m → Fin (n + 1)} (hg : Injective g)
    (hs : Spaced d (univ.image g)) (hm : m ≤ d + 1) (b : Fin m → Bool) :
    ∃ w, Forces d (univ.image g) w ∧ w ∘ g = b := by
  obtain ⟨w, hw, he⟩ := hs.force (by simpa [Finset.card_image_of_injective _ hg] using hm)
    (extend g b (fun _ => false))
  exact ⟨w, hw, funext fun i => (he _ (mem_image_of_mem g (mem_univ i))).trans
    (hg.extend_apply _ _ _)⟩

end Forcing

/-! ## Lifting prescribed signs to all copies of an entry -/

section Pins
open Set Function BinaryWord
universe u
variable {X : Type u} [Graph X] {R : X → X → Prop} {I H : Type}
  {d n r N : ℕ} {s : Stage I R} {l : Fin (n + 1) → I} {f : H → I} {b : H → Bool}

structure Pinned (s : Stage I R) (l : Fin (n + 1) → I) (f : H → I) (b : H → Bool)
    (d : ℕ) : Prop where
  inj : Injective (Sum.elim l f)
  stable : s.Stable (Sum.elim l f)
  exact : ∀ w, s.sys.Proj R (Sum.elim l f) (Sum.elim w b) ↔ changes w ≤ d

namespace Pinned
variable (hp : Pinned s l f b d)
include hp

theorem left : Injective l :=
  fun i j h => Sum.inl.inj (hp.inj (a₁ := Sum.inl i) (a₂ := Sum.inl j) h)

theorem right : Injective f :=
  fun i j h => Sum.inr.inj (hp.inj (a₁ := Sum.inr i) (a₂ := Sum.inr j) h)

theorem disjoint (i j) : l i ≠ f j :=
  fun h => nomatch hp.inj (a₁ := Sum.inl i) (a₂ := Sum.inr j) h

theorem force {g : Fin r → Fin (n + 1)} (hg : Injective g)
    (hs : Spaced d (Finset.univ.image g)) (hr : r ≤ d + 1)
    (c : Copies s (l ∘ g) N) (t : Fin r → Bool) : (fun i _ => t i) ∈ c.words f b := by
  classical
  obtain ⟨w, ⟨hw, hlock⟩, he⟩ := force_on hg hs hr t
  obtain ⟨v, hv, hve⟩ := (hp.stable.eq c.below).mpr ((hp.exact w).mpr hw)
  have hvb (j) : v (c.old (f j)) = b j := congrFun hve (.inr j)
  have hvw (j) : v (c.old (l j)) = w j := congrFun hve (.inl j)
  refine ⟨v, hv, hvb, fun i j => ?_⟩
  let u (a : I) : I ⊕ Positions r N :=
    if a = l (g i) then .inr ⟨i, j⟩ else .inl a
  have hu : LeftInverse (replicateAxis (l ∘ g) N) u := by
    intro a
    unfold u
    split
    · exact Eq.symm (by assumption)
    · rfl
  let w' (k) := v (c.map (u (l k)))
  have hw' : changes w' ≤ d := by
    apply (hp.exact w').mp
    refine ⟨_, (c.rep u hu).dir hv, ?_⟩
    funext q
    rcases q with k|k
    · rfl
    · change v (c.map (u (f k))) = b k
      rw [show u (f k) = .inl (f k) from ite_eq_right (hp.disjoint _ k).symm]
      exact hvb k
  have he' : w' = w := by
    apply hlock _ hw'
    intro k hk
    have h : l k ≠ l (g i) := fun h => hk (hp.left h ▸ Finset.mem_image_of_mem g (Finset.mem_univ i))
    unfold w'
    rw [show u (l k) = .inl (l k) from ite_eq_right h]
    exact hvw k
  have h := (congrFun he' (g i)).trans (congrFun he i)
  simpa [w', u, Copies.axis] using h

end Pinned

/-- Either there are no pins, or every constant prescription is possible. -/
def FreeSigns (s : Stage I R) (a : Fin r → I) (f : H → I) (b : H → Bool) :=
  IsEmpty H ∨ ∀ (N) (c : Copies s a N) (t : Fin r → Bool), (fun i _ => t i) ∈ c.words f b

end Pins

/-! ## Simultaneous choices of initial segments with common columns -/

section Axes
open Function ProjectionLimits
universe u
variable {X : Type u} [Graph X] {R : X → X → Prop} {I H : Type}
  {d n m N : ℕ} {s : Stage I R} {a : Fin (d + 1) → I} {f : H → I} {b : H → Bool}

def switch (η : Bool) (e : Bool) : Bool := if η then !e else e

@[simp] theorem switch_false (b) : switch false b = b := rfl
@[simp] theorem switch_true (b) : switch true b = !b := rfl

theorem FreeSigns.rich [Finite I] [Finite H] [Saturated X] [Nonempty X]
    (ht : Threshold R d) (hf : Injective f) (h : FreeSigns s a f b) (n : ℕ) :
    ∃ (N : ℕ) (c : Copies s a N) (e : Fin (d + 1) → Fin n ↪o Fin N)
        (t : Bool → Fin d → Bool), ∀ η (p : Fin d → ℕ),
      ∃ w, c.st.sys.Dir R w ∧ (∀ i, w (c.old (f i)) = switch η (b i)) ∧
        (∀ i : Fin d, ∀ j, w (c.axis i.castSucc (e i.castSucc j)) = First (t η i) (p i) j) ∧
        (∀ j, w (c.axis (Fin.last d) (e (Fin.last d) j)) = false) := by
  classical
  let c (n) := Classical.choice (Copies.exists_copies s a n)
  let S := Finset.univ.erase (Fin.last d)
  let W n := (c n).words f b
  have hn (n) : (W n).Nonempty := by
    rcases h with h|h
    · obtain ⟨w, hw⟩ := (c n).st.long
      exact ⟨_, w, hw, fun i => isEmptyElim i, fun _ _ => rfl⟩
    · exact ⟨_, h n (c n) (fun _ => false)⟩
  have hall : (∀ n, ∀ w ∈ W n, (fun i j => !w i j) ∈ W n) ∨
      ∀ n (t : Fin (d + 1) → Bool), (fun i _ => t i) ∈ W n := by
    rcases h with h|h
    · left
      rintro n _ ⟨w, hw, _, rfl'⟩
      exact ⟨_, hw.flip, fun i => isEmptyElim i, fun i j => congrArg Bool.not (rfl' i j)⟩
    · exact .inr fun n => h n (c n)
  obtain ⟨N, e, he⟩ := rich_sublists ht S (by simp [S]) le_rfl W
    (fun n => (c n).sections hf b) hn hall n
  choose t _ ht' using fun η => he (fun _ => η)
  refine ⟨N, c N, e, fun η i => switch η (t η i.castSucc), fun η p => ?_⟩
  obtain ⟨w, hw, hb, ha⟩ := (c N).read (ht' η (Fin.lastCases 0 p))
  refine ⟨fun j => switch η (w j), by cases η; exact hw; exact hw.flip,
    fun i => congrArg (switch η) (hb i), ?_, ?_⟩
  · intro i j
    dsimp only
    rw [ha]
    have hne := Fin.castSucc_ne_last i
    simp [S, hne, First]
    split <;> cases η <;> simp
  · intro j
    dsimp only
    rw [ha]
    cases η <;> simp [S]

theorem mono_box {C : Type} [Finite C] [Nonempty C] (d n : ℕ) :
    ∃ m, ∀ F : (Fin d → Fin m) → C, ∃ (e : Fin d → Fin n ↪o Fin m) (c : C),
      ∀ p : Fin d → Fin n, F (fun i => e i (p i)) = c := by
  obtain ⟨sizes, h⟩ := finiteProductRamsey_increasing (C := C) d (fun _ => 1) (fun _ => n)
  let m := Finset.univ.sup sizes
  let g (i : Fin d) : Fin (sizes i) ↪o Fin m := finInitialEmbedding (Finset.le_sup (Finset.mem_univ i))
  refine ⟨m, fun F => ?_⟩
  obtain ⟨e, c, he, hc⟩ := h (fun p => F (fun i => g i (p i 0)))
  exact ⟨fun i => (OrderEmbedding.ofStrictMono _ (he i)).trans (g i), c, fun p =>
    hc (fun i _ => p i) fun _ _ _ h => by omega⟩

end Axes

/-! ## Thinning segment lengths while keeping whole directions -/

section Choices
open Function
universe u
variable {X : Type u} [Graph X] {R : X → X → Prop} {I H : Type}
  {d n m N : ℕ} {s : Stage I R} {a : Fin (d + 1) → I} {f : H → I} {b : H → Bool}

abbrev Pt (d n : ℕ) := Fin d → Fin n

structure CutPlan (c : Copies s a N) (f : H → I) (b : H → Bool) (n : ℕ) where
  ix : Fin d → Fin n → Fin N
  last : Fin N
  old : Bool → I → Bool
  signs : Bool → Fin d → Bool
  w : Bool → Pt d n → c.idx → Bool
  dir : ∀ η p, c.st.sys.Dir R (w η p)
  pins : ∀ η p i, w η p (c.old (f i)) = switch η (b i)
  bits : ∀ η p i j, w η p (c.axis i.castSucc (ix i j)) = First (signs η i) (p i).val j
  tail : ∀ η p, w η p (c.axis (Fin.last d) last) = false
  agree : ∀ η p i, w η p (c.old i) = old η i

theorem FreeSigns.choices [Finite I] [Finite H] [Saturated X] [Nonempty X]
    (ht : Threshold R d) (hf : Injective f) (h : FreeSigns s a f b) (n : ℕ) :
    ∃ (N : ℕ) (c : Copies s a N), Nonempty (CutPlan c f b n) := by
  classical
  obtain ⟨m, hm⟩ := mono_box (C := Bool → I → Bool) d n
  obtain ⟨N, c, e, t, hcut⟩ := h.rich ht hf (m + 1)
  choose w hw hb hs hl using hcut
  let u (p : Pt d m) (i : Fin d) := (p i).val
  obtain ⟨g, b', he⟩ := hm (fun p η i => w η (u p) (c.old i))
  let k (p : Pt d n) (i : Fin d) := g i (p i)
  refine ⟨N, c, ⟨⟨fun i j => e i.castSucc (g i j).castSucc, e (Fin.last d) 0, b', t,
    fun η p => w η (u (k p)), fun _ _ => hw _ _, fun _ _ => hb _ _, ?_,
    fun _ _ => hl _ _ _, ?_⟩⟩⟩
  · intro η p i j
    rw [hs]
    have he : (g i j).val < (g i (p i)).val ↔ j.val < (p i).val :=
      (g i).lt_iff_lt
    simp only [First, u, k, Fin.val_castSucc, he]
  · exact fun η p i => congrFun (congrFun (he p) η) i

end Choices

end NIPOrders.Cuts
