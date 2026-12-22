module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Nat.Find
public import Mathlib.Order.Fin.Basic

@[expose] public section

/-!
# Alternating words

The finite word argument in Section 4.4 of *Independent cuts and linear orders*.
-/

namespace NIPOrders

namespace BinaryWord

abbrev Word (n : ℕ) := Fin (n + 1) → Bool

def flip {n : ℕ} (w : Word n) (i : Fin (n + 1)) : Word n :=
  fun j => if j = i then !(w j) else w j

def complement {n : ℕ} (w : Word n) : Word n := fun i => !(w i)

theorem flip_flip {n : ℕ} (w : Word n) (i : Fin (n + 1)) :
    flip (flip w i) i = w := by
  funext j
  by_cases h : j = i <;> simp [flip, h]

def equalNeighbors {n : ℕ} (w : Word n) : Finset (Fin n) :=
  Finset.univ.filter fun i => w i.castSucc = w i.succ

def changes {n : ℕ} (w : Word n) : ℕ := n - (equalNeighbors w).card

def alternating {n : ℕ} (w : Word n) : Prop :=
  ∀ i : Fin n, w i.castSucc ≠ w i.succ

theorem alternating_iff {n : ℕ} (w : Word n) :
    alternating w ↔ equalNeighbors w = ∅ := by
  simp [alternating, equalNeighbors, Finset.filter_eq_empty_iff]

private theorem not_eq_iff_ne (a b : Bool) : (!a) = b ↔ a ≠ b := by
  cases a <;> cases b <;> decide

private theorem eq_not_iff_ne (a b : Bool) : a = (!b) ↔ a ≠ b := by
  cases a <;> cases b <;> decide

private theorem flip_at_equalNeighbors {n : ℕ} {w : Word n} {i : Fin n}
    (hi : i ∈ equalNeighbors w) :
    i ∉ equalNeighbors (flip w i.castSucc) := by
  have hne : i.succ ≠ i.castSucc := by
    intro h
    have := congrArg Fin.val h
    simp at this
  simp [equalNeighbors] at hi
  simp [equalNeighbors, flip, hne, hi]

private theorem flip_away_equalNeighbors {n : ℕ} (w : Word n) (i j : Fin n)
    (hne : j ≠ i) (hprev : j.succ ≠ i.castSucc) :
    j ∈ equalNeighbors (flip w i.castSucc) ↔ j ∈ equalNeighbors w := by
  simp [equalNeighbors, flip, hne, hprev]

private theorem flip_at_predecessor {n : ℕ} (w : Word n) (i j : Fin n)
    (hprev : j.succ = i.castSucc) :
    j ∈ equalNeighbors (flip w i.castSucc) ↔ j ∉ equalNeighbors w := by
  have hne : j ≠ i := by
    intro h
    subst j
    have h1 := congrArg Fin.val hprev
    simp at h1
  simp [equalNeighbors, flip, hne, hprev, eq_not_iff_ne]

private def defectWeight {n : ℕ} (w : Word n) : ℕ :=
  ∑ i ∈ equalNeighbors w, (i.val + 1)

/-- Flipping the first bit of the leftmost equal neighboring pair lowers the sum
of the positions of equal pairs. It moves the pair left or deletes it. -/
private theorem flip_smallest_defect {n : ℕ} (w : Word n)
    (hn : (equalNeighbors w).Nonempty) :
    ∃ i, defectWeight (flip w i) < defectWeight w ∧ changes w ≤ changes (flip w i) := by
  classical
  let e := (equalNeighbors w).min' hn
  have he : e ∈ equalNeighbors w := Finset.min'_mem _ _
  have hmin (j : Fin n) (hj : j < e) : j ∉ equalNeighbors w := by
    intro hj'
    exact (not_lt_of_ge (Finset.min'_le _ _ hj')) hj
  refine ⟨e.castSucc, ?_⟩
  by_cases hz : e.val = 0
  · have hs : equalNeighbors (flip w e.castSucc) = (equalNeighbors w).erase e := by
      ext j
      by_cases hje : j = e
      · subst j
        simp [flip_at_equalNeighbors he]
      · have hprev : j.succ ≠ e.castSucc := by
          intro h
          have h1 := congrArg Fin.val h
          simp at h1
          omega
        simp [Finset.mem_erase, hje, flip_away_equalNeighbors _ _ _ hje hprev]
    unfold changes defectWeight
    rw [hs, Finset.card_erase_of_mem he]
    have hsum := Finset.sum_erase_add (s := equalNeighbors w)
      (f := fun i : Fin n => i.val + 1) he
    omega
  · let pred : Fin n := ⟨e.val - 1, by omega⟩
    have hp : pred < e := by
      change e.val - 1 < e.val
      omega
    have hpe : pred.succ = e.castSucc := by
      apply Fin.ext
      change e.val - 1 + 1 = e.val
      omega
    have hpred : pred ∉ equalNeighbors w := hmin pred hp
    have hpredErase : pred ∉ (equalNeighbors w).erase e :=
      fun h => hpred (Finset.mem_erase.mp h).2
    have hs : equalNeighbors (flip w e.castSucc) =
        insert pred ((equalNeighbors w).erase e) := by
      ext j
      by_cases hje : j = e
      · subst j
        simp [flip_at_equalNeighbors he, ne_of_gt hp]
      · by_cases hjp : j = pred
        · subst j
          simp [flip_at_predecessor _ _ _ hpe, hpred]
        · have hprev : j.succ ≠ e.castSucc := by
            intro h
            exact hjp (Fin.ext (by simpa using congrArg Fin.val (h.trans hpe.symm)))
          simp [Finset.mem_erase, hje, hjp, flip_away_equalNeighbors _ _ _ hje hprev]
    unfold changes defectWeight
    rw [hs, Finset.card_insert_of_notMem hpredErase, Finset.card_erase_of_mem he,
      Finset.sum_insert hpredErase]
    have hsum := Finset.sum_erase_add (s := equalNeighbors w)
      (f := fun i : Fin n => i.val + 1) he
    have hcard : 0 < (equalNeighbors w).card := Finset.card_pos.mpr hn
    change e.val - 1 + 1 + _ < _ ∧ _
    omega

private theorem exists_alternating_of_flip {n d : ℕ} (P : Word n → Prop)
    (hflip : ∀ w, P w → d < changes w → ∀ i, d < changes (flip w i) → P (flip w i))
    (w : Word n) (hw : P w) (hd : d < changes w) : ∃ a, P a ∧ alternating a := by
  generalize h : defectWeight w = m
  induction m using Nat.strong_induction_on generalizing w with
  | h m ih =>
    by_cases h0 : equalNeighbors w = ∅
    · exact ⟨w, hw, (alternating_iff w).2 h0⟩
    · obtain ⟨i, hlt, hle⟩ := flip_smallest_defect w (Finset.nonempty_iff_ne_empty.2 h0)
      rw [h] at hlt
      have hhigh := lt_of_lt_of_le hd hle
      exact ih _ hlt _ (hflip w hw hd i hhigh) hhigh rfl

/-- An alternating binary word is determined by its first letter. -/
theorem alternating_eq_of_first {n : ℕ} {w w' : Word n}
    (hw : alternating w) (hw' : alternating w') (h : w 0 = w' 0) : w = w' := by
  funext i
  suffices ∀ j : ℕ, ∀ k : Fin (n + 1), k.val = j → w k = w' k by exact this i.val i rfl
  intro j
  induction j with
  | zero =>
    intro i hj
    have : i = 0 := Fin.ext hj
    simpa [this] using h
  | succ j ih =>
    intro i hj
    have hi : i.val < n + 1 := i.isLt
    have hjn : j < n := by omega
    let k : Fin n := ⟨j, hjn⟩
    have hk : k.succ = i := Fin.ext (by simpa [k] using hj.symm)
    have hprev : w k.castSucc = w' k.castSucc := ih _ rfl
    rw [← hk]
    have ha := (eq_not_iff_ne (w k.succ) (w k.castSucc)).2 (hw k).symm
    have hb := (eq_not_iff_ne (w' k.succ) (w' k.castSucc)).2 (hw' k).symm
    rw [ha, hb, hprev]

theorem alternating_complement {n : ℕ} {w : Word n} (hw : alternating w) :
    alternating (complement w) := by
  intro i h
  apply hw i
  simpa [complement] using congrArg Bool.not h

/-- In a complement-closed family of words, closure under flipping a single
letter between words with more than d changes forces every high-change word
to occur, provided that at least one such word occurs. -/
theorem mem_of_changes_gt {n d : ℕ} (V : Set (Word n))
    (hcompl : ∀ w ∈ V, complement w ∈ V)
    (hflip : ∀ w ∈ V, d < changes w → ∀ i, d < changes (flip w i) → flip w i ∈ V)
    (hlarge : ∃ w ∈ V, d < changes w) :
    ∀ w : Word n, d < changes w → w ∈ V := by
  classical
  have hall : ∀ w, alternating w → w ∈ V := by
    obtain ⟨b, hb, hd⟩ := hlarge
    obtain ⟨a, ha, haa⟩ := exists_alternating_of_flip (· ∈ V) hflip b hb hd
    intro w hw
    by_cases he : a 0 = w 0
    · rwa [← alternating_eq_of_first haa hw he]
    · have hce : complement a 0 = w 0 := (not_eq_iff_ne _ _).2 he
      simpa only [alternating_eq_of_first (alternating_complement haa) hw hce] using hcompl a ha
  intro w hd
  by_contra h
  have hflip' (b : Word n) (hb : b ∉ V) (hdb : d < changes b)
      (i : Fin (n + 1)) (hdi : d < changes (flip b i)) : flip b i ∉ V := by
    intro hi
    have hh := hflip (flip b i) hi hdi i (by simpa only [flip_flip] using hdb)
    rw [flip_flip] at hh
    exact hb hh
  obtain ⟨a, ha, haa⟩ := exists_alternating_of_flip (· ∉ V) hflip' w h hd
  exact ha (hall a haa)


/-- The edges at which the truth value changes. -/
def changeEdges {n : ℕ} (w : Word n) : Finset (Fin n) :=
  Finset.univ.filter fun i => w i.castSucc ≠ w i.succ

@[simp] theorem changeEdges_card {n : ℕ} (w : Word n) :
    (changeEdges w).card = changes w := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun i => w i.castSucc = w i.succ)
  change (equalNeighbors w).card + (changeEdges w).card = _ at h
  simp at h
  unfold changes
  omega

/-- The index of the constant run containing a specified position. -/
def runIndex {n : ℕ} (w : Word n) (i : Fin (n + 1)) : ℕ :=
  ((changeEdges w).filter (fun j => j.val < i.val)).card

@[simp] theorem runIndex_zero {n : ℕ} (w : Word n) : runIndex w 0 = 0 := by simp [runIndex]

@[simp] theorem runIndex_last {n : ℕ} (w : Word n) :
    runIndex w (Fin.last n) = changes w := by
  simp [runIndex]

theorem runIndex_mono {n : ℕ} (w : Word n) : Monotone (runIndex w) := by
  intro i j hij
  apply Finset.card_le_card
  intro k hk
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hk
  exact Finset.mem_filter.mpr ⟨h1, lt_of_lt_of_le h2 hij⟩

theorem runIndex_step {n : ℕ} (w : Word n) (i : Fin n) :
    runIndex w i.succ =
      runIndex w i.castSucc + if w i.castSucc = w i.succ then 0 else 1 := by
  have hj (j : Fin n) : j.val < i.succ.val ↔ j.val < i.castSucc.val ∨ j = i := by
    simp only [Fin.val_succ, Fin.val_castSucc, ← Fin.val_inj (a := j) (b := i)]
    omega
  unfold runIndex
  by_cases h : w i.castSucc = w i.succ
  · have he : (changeEdges w).filter (fun j => j.val < i.succ.val) =
        (changeEdges w).filter (fun j => j.val < i.castSucc.val) := by
      ext j
      simp only [Finset.mem_filter, hj]
      exact ⟨fun ⟨hm, hh⟩ => ⟨hm, hh.elim id (fun hh => by
        subst j
        simp [changeEdges, h] at hm)⟩, fun ⟨hm, hh⟩ => ⟨hm, Or.inl hh⟩⟩
    rw [he]
    simp [h]
  · have he : (changeEdges w).filter (fun j => j.val < i.succ.val) =
        insert i ((changeEdges w).filter (fun j => j.val < i.castSucc.val)) := by
      ext j
      by_cases hji : j = i
      · subst j
        simp [changeEdges, h]
      · simp only [Finset.mem_filter, hj, Finset.mem_insert, hji, or_false, false_or]
    rw [he, Finset.card_insert_of_notMem]
    · simp [h]
    · simp

theorem exists_runIndex_eq {n : ℕ} (w : Word n) {r : ℕ} (hr : r ≤ changes w) :
    ∃ i, runIndex w i = r := by
  suffices H : ∀ j : ℕ, ∀ i : Fin (n + 1), i.val = j → r ≤ runIndex w i →
      ∃ i, runIndex w i = r by
    exact H n (Fin.last n) rfl (by simpa using hr)
  intro j
  induction j with
  | zero =>
    intro i hi hr'
    have he : i = 0 := Fin.ext hi
    subst i
    exact ⟨0, by simpa [eq_comm] using hr'⟩
  | succ j ih =>
    intro i hi hr'
    by_cases hEq : runIndex w i = r
    · exact ⟨i, hEq⟩
    · have hj : j < n := by have := i.isLt; omega
      let e : Fin n := ⟨j, hj⟩
      have hei : e.succ = i := Fin.ext (by simpa [e] using hi.symm)
      have hstep := runIndex_step w e
      rw [hei] at hstep
      have hr'' : r ≤ runIndex w e.castSucc := by split at hstep <;> omega
      exact ih _ rfl hr''

theorem runIndex_color {n : ℕ} (w : Word n) (i : Fin (n + 1)) :
    w i = if runIndex w i % 2 = 0 then w 0 else !(w 0) := by
  suffices H : ∀ j : ℕ, ∀ i : Fin (n + 1), i.val = j →
      w i = if runIndex w i % 2 = 0 then w 0 else !(w 0) by
    exact H i.val i rfl
  intro j
  induction j with
  | zero =>
    intro i hi
    have he : i = 0 := Fin.ext hi
    simp [he]
  | succ j ih =>
    intro i hi
    have hj : j < n := by have := i.isLt; omega
    let e : Fin n := ⟨j, hj⟩
    have hei : e.succ = i := Fin.ext (by simpa [e] using hi.symm)
    have hprev := ih e.castSucc rfl
    have hstep := runIndex_step w e
    rw [← hei]
    by_cases he : w e.castSucc = w e.succ
    · simpa [he, hstep] using hprev
    · have hn := (eq_not_iff_ne _ _).2 (Ne.symm he)
      rw [hn, hprev, hstep]
      simp only [he, ite_false]
      by_cases hpar : runIndex w e.castSucc % 2 = 0
      · have h : (runIndex w e.castSucc + 1) % 2 ≠ 0 := by omega
        simp [hpar, h]
      · have h : (runIndex w e.castSucc + 1) % 2 = 0 := by omega
        simp [hpar, h]

/-- Every position lies on an alternating subword of any length up to the
number of runs. The subword can use consecutive run indices. -/
theorem exists_alternating_subword_through {n d : ℕ} (w : Word n)
    (h : d ≤ changes w) (i : Fin (n + 1)) :
    ∃ g : Fin (d + 1) → Fin (n + 1), StrictMono g ∧ i ∈ Set.range g ∧
      alternating (w ∘ g) := by
  classical
  let r := runIndex w i
  have hr : r ≤ changes w := by simpa [r] using runIndex_mono w (Fin.le_last i)
  let start := min r (changes w - d)
  have hstart : start ≤ r := min_le_left _ _
  have hend : start + d ≤ changes w := by
    have := min_le_right r (changes w - d)
    omega
  have hwithin : r ≤ start + d := by
    obtain he | he := min_choice r (changes w - d)
    · change start = r at he
      omega
    · change start = changes w - d at he
      omega
  let atPosition : Fin (d + 1) := ⟨r - start, by omega⟩
  have hrpos : start + atPosition.val = r := by
    change start + (r - start) = r
    omega
  have hreal (j : Fin (d + 1)) : ∃ k, runIndex w k = start + j.val := by
    have hj := j.isLt
    exact exists_runIndex_eq w (by omega)
  let g (j : Fin (d + 1)) := if j = atPosition then i else Classical.choose (hreal j)
  have hrun (j : Fin (d + 1)) : runIndex w (g j) = start + j.val := by
    by_cases hj : j = atPosition
    · subst j
      simp [g, hrpos, r]
    · simpa [g, hj] using Classical.choose_spec (hreal j)
  refine ⟨g, ?_, ⟨atPosition, by simp [g]⟩, ?_⟩
  · intro j k hjk
    by_contra hnot
    have hx := runIndex_mono w (le_of_not_gt hnot)
    rw [hrun, hrun] at hx
    exact (not_le_of_gt (Nat.add_lt_add_left hjk start)) hx
  · intro j
    change w (g j.castSucc) ≠ w (g j.succ)
    rw [runIndex_color w (g j.castSucc), runIndex_color w (g j.succ), hrun, hrun]
    simp only [Fin.val_castSucc, Fin.val_succ, ← Nat.add_assoc]
    by_cases hpar : (start + j.val) % 2 = 0
    · have hn : (start + j.val + 1) % 2 ≠ 0 := by omega
      simp only [hpar, hn, ite_true, ite_false]
      cases w 0 <;> decide
    · have hp : (start + j.val + 1) % 2 = 0 := by omega
      simp only [hp, hpar, ite_true, ite_false]
      cases w 0 <;> decide


def wordByEdges {n : ℕ} (e : Finset (Fin n)) (b : Bool) : ℕ → Bool
  | 0 => b
  | j + 1 => if ∃ i ∈ e, i.val = j then !(wordByEdges e b j) else wordByEdges e b j

theorem wordByEdges_at_step {n : ℕ} (e : Finset (Fin n)) (b : Bool) (i : Fin n) :
    wordByEdges e b (i.val + 1) =
      if i ∈ e then !(wordByEdges e b i.val) else wordByEdges e b i.val := by
  rw [wordByEdges]
  have h : (∃ j ∈ e, j.val = i.val) ↔ i ∈ e := by
    constructor
    · intro ⟨j, hj, he⟩
      exact Fin.ext he ▸ hj
    · exact fun hi => ⟨i, hi, rfl⟩
  simp [h]

theorem changeEdges_wordByEdges {n : ℕ} (e : Finset (Fin n)) (b : Bool) :
    changeEdges (fun i : Fin (n + 1) => wordByEdges e b i.val) = e := by
  ext i
  simp only [changeEdges, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc,
    Fin.val_succ, wordByEdges_at_step]
  by_cases hi : i ∈ e
  · simp [hi]
  · simp [hi]

theorem wordByEdges_changeEdges {n : ℕ} (w : Word n) (i : Fin (n + 1)) :
    wordByEdges (changeEdges w) (w 0) i.val = w i := by
  suffices H : ∀ j : ℕ, ∀ i : Fin (n + 1), i.val = j →
      wordByEdges (changeEdges w) (w 0) j = w i by exact H i.val i rfl
  intro j
  induction j with
  | zero =>
    intro i hi
    have he : i = 0 := Fin.ext hi
    simp [he, wordByEdges]
  | succ j ih =>
    intro i hi
    have hj : j < n := by have := i.isLt; omega
    let e : Fin n := ⟨j, hj⟩
    have he : e.succ = i := Fin.ext (by simpa [e] using hi.symm)
    change wordByEdges _ _ (e.val + 1) = _
    rw [← he, wordByEdges_at_step, ih e.castSucc rfl]
    simp only [changeEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases w_eq : w e.castSucc = w e.succ
    · simp [w_eq]
    · simpa only [ite_eq_left w_eq] using (not_eq_iff_ne _ _).2 w_eq

/-- A word is determined by its first bit and the set of changes. -/
def firstBitAndChanges (n : ℕ) : Word n ≃ Bool × Finset (Fin n) where
  toFun w := (w 0, changeEdges w)
  invFun w i := wordByEdges w.2 w.1 i.val
  left_inv w := funext (wordByEdges_changeEdges w)
  right_inv := fun (b, e) => Prod.ext rfl (changeEdges_wordByEdges e b)

end BinaryWord

end NIPOrders

namespace NIPOrders

namespace RunProfiles

open Finset

variable {ι : Type*} [DecidableEq ι]

/-- Increase the prescribed length on each of the selected axes. -/
def increase (S : Finset ι) (k : ι → ℕ) : ι → ℕ :=
  fun i => if i ∈ S then k i + 1 else k i

/-- Two sign assignments agree at all the frozen axes. -/
def agreeOff (S : Finset ι) (s t : ι → Bool) : Prop :=
  ∀ i ∉ S, s i = t i

/-- Occurrence of lists of alternating runs, with a bound on the first length
at which a section on one axis can fail to admit a longer prescription. -/
structure Family (d : ℕ) where
  occurs : (ι → ℕ) → (ι → Bool) → Prop
  shorten {k l : ι → ℕ} {s t : ι → Bool} :
    occurs k s → (∀ i, l i ≤ k i) →
    (∀ i, 0 < l i → l i = k i → t i = s i) → occurs l t
  raiseOne {k : ι → ℕ} {s : ι → Bool} (i : ι) :
    k i ≤ d → (∀ t, agreeOff {i} t s → occurs k t) →
    ∃ t, agreeOff {i} t s ∧ occurs (increase {i} k) t

variable {d : ℕ}

omit [DecidableEq ι] in
private theorem agreesOff_subset {S T : Finset ι} (h : S ⊆ T) {s t : ι → Bool}
    (he : agreeOff S s t) : agreeOff T s t :=
  fun i hi => he i (fun hs => hi (h hs))

private theorem update_agreeOff (s : ι → Bool) (i : ι) (b : Bool) :
    agreeOff {i} (Function.update s i b) s := by
  intro j hj
  simp [Function.update_of_ne, show j ≠ i by simpa using hj]

omit [DecidableEq ι] in
private theorem exists_small_arg {S : Finset ι} (hS : S.Nonempty) (k : ι → ℕ) :
    ∃ i ∈ S, ∀ j ∈ S, k i ≤ k j := by
  have hImage := hS.image k
  let m := (S.image k).min' hImage
  obtain ⟨i, hi, hki⟩ := mem_image.mp (min'_mem _ hImage)
  exact ⟨i, hi, fun j hj => hki.le.trans (min'_le _ _ (mem_image_of_mem k hj))⟩

omit [DecidableEq ι] in
private theorem mem_lt_budget {S : Finset ι} {i : ι} (hi : i ∈ S) (k : ι → ℕ) :
    k i ≤ ∑ j ∈ S, k j :=
  single_le_sum (f := k) (fun _ _ => Nat.zero_le _) hi

private theorem bool_eq_of_ne {a b c : Bool} (h : a ≠ c) (h' : b ≠ c) : a = b := by
  cases c <;> cases a <;> cases b <;> simp_all

/-- The raising lemma for simultaneous alternating runs, in the form used
in Lemma 4.3 of *Independent cuts and linear orders*. -/
theorem Family.raiseMany (F : Family (ι := ι) d) (S : Finset ι) (k : ι → ℕ)
    (b : ι → Bool) (hne : S.Nonempty) (hpos : ∀ i ∈ S, 0 < k i)
    (hbudget : (∑ i ∈ S, k i) ≤ d)
    (hall : ∀ t, agreeOff S t b → F.occurs k t) :
    ∃ t, agreeOff S t b ∧ F.occurs (increase S k) t := by
  classical
  suffices aux : ∀ weight S k b, (∃ m ∈ S, S.card * (d + 1) + k m ≤ weight) →
      (∀ i ∈ S, 0 < k i) → (∑ i ∈ S, k i) ≤ d →
      (∀ t, agreeOff S t b → F.occurs k t) →
      ∃ t, agreeOff S t b ∧ F.occurs (increase S k) t by
    obtain ⟨m, hm⟩ := hne
    exact aux _ S k b ⟨m, hm, Nat.le_refl _⟩ hpos hbudget hall
  clear S k b hne hpos hbudget hall
  intro weight
  induction weight using Nat.strong_induction_on with
  | h weight ih =>
    intro S k b hweight hpos hbudget hall
    obtain ⟨m₀, hm₀, hweight⟩ := hweight
    obtain ⟨m, hm, hmin⟩ := exists_small_arg ⟨m₀, hm₀⟩ k
    have hweight' : S.card * (d + 1) + k m ≤ weight :=
      (Nat.add_le_add_left (hmin m₀ hm₀) _).trans hweight
    by_cases hsingle : S = {m}
    · subst S
      exact F.raiseOne m ((mem_lt_budget hm k).trans hbudget) hall
    let T := S.erase m
    have hT : T ⊆ S := erase_subset _ _
    have hmT : m ∉ T := notMem_erase _ _
    have hTcard : T.card < S.card := card_lt_card (erase_ssubset hm)
    have hTne : T.Nonempty := by
      by_contra! h
      have h' : S.erase m = ∅ := h
      exact hsingle (by simpa [h'] using (insert_erase hm).symm)
    have hsmall {A : Finset ι} {l : ι → ℕ} {i : ι} (hi : i ∈ A)
        (hc : A.card < S.card) (hSum : (∑ j ∈ A, l j) ≤ d) :
        A.card * (d + 1) + l i < weight := by
      have hdiff : (A.card + 1) * (d + 1) ≤ S.card * (d + 1) :=
        Nat.mul_le_mul_right _ hc
      have hd := (mem_lt_budget hi l).trans hSum
      rw [Nat.add_mul, Nat.one_mul] at hdiff
      omega
    let l := increase T k
    have hlm : l m = k m := ite_eq_right hmT
    have hcases (e : Bool) : ∃ t, agreeOff S t b ∧ t m = e ∧ F.occurs l t := by
      obtain ⟨i, hi⟩ := hTne
      have hbT : (∑ j ∈ T, k j) ≤ d :=
        (sum_le_sum_of_subset hT).trans hbudget
      obtain ⟨t, ht, htl⟩ := ih _ (hsmall hi hTcard hbT) T k (Function.update b m e)
        ⟨i, hi, Nat.le_refl _⟩ (fun j hj => hpos j (hT hj)) hbT
        (fun t ht => hall t (fun j hj => (ht j (fun h => hj (hT h))).trans
          (update_agreeOff b m e j (by simp [show j ≠ m from fun he => hj (he.symm ▸ hm)]))))
      refine ⟨t, ?_, ?_, htl⟩
      · intro j hj
        exact (ht j (fun h => hj (hT h))).trans
          (update_agreeOff b m e j (by simp [show j ≠ m from fun he => hj (he.symm ▸ hm)]))
      · simpa using ht m hmT
    obtain ⟨u, hu, hum, hur⟩ := hcases false
    obtain ⟨v, hv, hvm, hvr⟩ := hcases true
    have huv : u m ≠ v m := by simp [hum, hvm]
    by_contra hGoal
    have hdiff_signs {u v : ι → Bool} (hu : agreeOff S u b) (hv : agreeOff S v b)
        (hur : F.occurs l u) (hvr : F.occurs l v) (hdm : u m ≠ v m) :
        ∀ j ∈ S, u j ≠ v j := by
      intro i hi he
      let A := S.filter fun j => u j ≠ v j
      have hmA : m ∈ A := mem_filter.mpr ⟨hm, hdm⟩
      have hAS : A ⊆ S := filter_subset _ _
      have hAcard : A.card < S.card :=
        card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hAS, by
          intro h
          have hiA : i ∈ A := h.symm ▸ hi
          exact (mem_filter.mp hiA).2 he⟩)
      let p : ι → ℕ := fun j => if j ∈ A then k j else l j
      have hpb : (∑ j ∈ A, p j) ≤ d := by
        have hsum : (∑ j ∈ A, p j) = ∑ j ∈ A, k j :=
          sum_congr rfl (fun j hj => ite_eq_left hj)
        rw [hsum]
        exact (sum_le_sum_of_subset hAS).trans hbudget
      have hp_pos : ∀ j ∈ A, 0 < p j := by
        intro j hj
        simpa [p, hj] using hpos j (hAS hj)
      have hpl : ∀ j, p j ≤ l j := by
        intro j
        by_cases hj : j ∈ A <;> simp [p, hj]
        by_cases hjT : j ∈ T <;> simp [l, increase, hjT]
      have ha_all (t : ι → Bool) (ht : agreeOff A t u) : F.occurs p t := by
        have hn (j) (hj : j ≠ m) (hjA : j ∈ A) : p j < l j := by
          have hjT : j ∈ T := mem_erase.mpr ⟨hj, hAS hjA⟩
          simp [p, hjA, l, increase, hjT]
        by_cases htm : t m = u m
        · refine F.shorten hur hpl (fun j _ heq => ?_)
          by_cases hj : j ∈ A
          · by_cases hjm : j = m
            · simpa [hjm] using htm
            · exact ((hn j hjm hj).ne heq).elim
          · exact ht j hj
        · refine F.shorten hvr hpl (fun j _ heq => ?_)
          by_cases hj : j ∈ A
          · by_cases hjm : j = m
            · subst j
              exact bool_eq_of_ne htm (Ne.symm hdm)
            · exact ((hn j hjm hj).ne heq).elim
          · refine (ht j hj).trans ?_
            by_cases hjS : j ∈ S
            · by_contra h
              exact hj (mem_filter.mpr ⟨hjS, h⟩)
            · exact (hu j hjS).trans (hv j hjS).symm
      obtain ⟨t, ht, htr⟩ := ih _ (hsmall hmA hAcard hpb) A p u
        ⟨m, hmA, Nat.le_refl _⟩ hp_pos hpb ha_all
      apply hGoal
      refine ⟨t, fun j hj => (ht j (fun h => hj (hAS h))).trans (hu j hj), ?_⟩
      have heq : increase A p = increase S k := by
        funext j
        by_cases hjA : j ∈ A
        · simp [increase, p, hjA, hAS hjA]
        · by_cases hjm : j = m
          · subst j
            exact (hjA hmA).elim
          · simp [increase, p, hjA, l, T, hjm]
      rwa [heq] at htr
    obtain ⟨i, hiT⟩ := hTne
    have hi : i ∈ S := hT hiT
    have him : i ≠ m := (mem_erase.mp hiT).1
    have hfull (t : ι → Bool) (ht : agreeOff S t b) (htr : F.occurs l t) :
        t m = u m → t i = u i := by
      intro htm
      have htv : t m ≠ v m := htm ▸ huv
      exact bool_eq_of_ne (hdiff_signs ht hv htr hvr htv i hi)
        (hdiff_signs hu hv hur hvr huv i hi)
    let p : ι → ℕ := fun j => if j = i then l i else if j = m then k m - 1 else k j
    let A := if k m = 1 then T else S
    have hAS : A ⊆ S := by
      by_cases he : k m = 1 <;> simp [A, he, hT]
    have hiA : i ∈ A := by
      by_cases he : k m = 1 <;> simp [A, he, hi, hiT]
    have hposA (j) (hj : j ∈ A) : 0 < p j := by
      by_cases hji : j = i
      · simp [p, hji, l, increase, hiT]
      · by_cases hjm : j = m
        · subst j
          have hne1 : k m ≠ 1 := by
            intro h
            exact hmT (by simpa [A, h] using hj)
          have hpositive := hpos m hm
          simp [p, hji]
          omega
        · simpa [p, hji, hjm] using hpos j (hAS hj)
    have hpl : ∀ j, p j ≤ l j := by
      intro j
      by_cases hji : j = i
      · simp [hji, p]
      · by_cases hjm : j = m
        · simp [hjm, Ne.symm him, p, hlm]
        · simpa [p, hji, hjm, l, increase] using
            (show k j ≤ if j ∈ T then k j + 1 else k j by split <;> omega)
    -- The sum is unchanged: the increase at i pays for the decrease at m.
    have hsumS : (∑ j ∈ S, p j) = ∑ j ∈ S, k j := by
      have hpSumI := sum_erase_add (s := S) (f := p) hi
      have hkSumI := sum_erase_add (s := S) (f := k) hi
      have hmS : m ∈ S.erase i := mem_erase.mpr ⟨Ne.symm him, hm⟩
      have hpSumM := sum_erase_add (s := S.erase i) (f := p) hmS
      have hkSumM := sum_erase_add (s := S.erase i) (f := k) hmS
      have heq : (∑ j ∈ (S.erase i).erase m, p j) = ∑ j ∈ (S.erase i).erase m, k j := by
        refine sum_congr rfl (fun j hj => ?_)
        have hji := (mem_erase.mp (mem_erase.mp hj).2).1
        have hjm := (mem_erase.mp hj).1
        simp [p, hji, hjm]
      have hpi : p i = k i + 1 := by simp [p, l, increase, hiT]
      have hpm : p m = k m - 1 := by simp [p, Ne.symm him]
      have hpositive := hpos m hm
      omega
    have hbudgetA : (∑ j ∈ A, p j) ≤ d :=
      (sum_le_sum_of_subset hAS).trans (hsumS ▸ hbudget)
    have hweightA : ∃ j ∈ A, A.card * (d + 1) + p j < weight := by
      by_cases he : k m = 1
      · have hcard : A.card < S.card := by simpa [A, he] using hTcard
        exact ⟨i, hiA, hsmall hiA hcard hbudgetA⟩
      · have hmA : m ∈ A := by simp [A, he, hm]
        have hpm : p m = k m - 1 := by simp [p, Ne.symm him]
        have hpositive := hpos m hm
        refine ⟨m, hmA, ?_⟩
        simp only [A, he, ite_false, hpm]
        omega
    have hpall (t : ι → Bool) (ht : agreeOff A t b) : F.occurs p t := by
      have hamp (s : ι → Bool) (hs : agreeOff S s b) (hsr : F.occurs l s)
          (hsi : t i = s i) : F.occurs p t := by
        apply F.shorten hsr hpl
        intro j hjpos heq
        by_cases hji : j = i
        · simpa [hji] using hsi
        · by_cases hjT : j ∈ T
          · have hjm := (mem_erase.mp hjT).1
            simp [p, hji, hjm, l, increase, hjT] at heq
          · by_cases hjm : j = m
            · simp [p, hjm, Ne.symm him, hlm] at heq
              have := hpos m hm
              omega
            · have hjS : j ∉ S := fun hj => hjT (mem_erase.mpr ⟨hjm, hj⟩)
              exact (ht j (fun h => hjS (hAS h))).trans (hs j hjS).symm
      by_cases he : t i = u i
      · exact hamp u hu hur he
      · exact hamp v hv hvr (bool_eq_of_ne he (Ne.symm (hdiff_signs hu hv hur hvr huv i hi)))
    obtain ⟨j, hjA, hjweight⟩ := hweightA
    obtain ⟨t, ht, htr⟩ := ih _ hjweight A p b ⟨j, hjA, Nat.le_refl _⟩
      hposA hbudgetA hpall
    -- A length-one prescription at m can always be recovered if m was omitted.
    have hrecover : ∃ r, agreeOff S r b ∧ F.occurs (increase {i} l) r := by
      by_cases he : k m = 1
      · have hAeq : A = T := ite_eq_left he
        have hzero : increase A p m = 0 := by simp [increase, p, Ne.symm him, hAeq, hmT, he]
        have hforall (s : ι → Bool) (hs : agreeOff {m} s t) : F.occurs (increase A p) s :=
          F.shorten htr (fun _ => le_rfl) (fun j hpos _ =>
            hs j (by simpa using show j ≠ m from fun e => by subst j; omega))
        obtain ⟨r, hr, hrr⟩ := F.raiseOne m (by simp [hzero]) hforall
        refine ⟨r, fun j hj => (hr j (by simp [show j ≠ m from fun he => hj (he.symm ▸ hm)])).trans
          (ht j (fun h => hj (hAS h))), ?_⟩
        have heq : increase {m} (increase A p) = increase {i} l := by
          funext j
          by_cases hji : j = i
          · subst j
            simp [increase, p, him, hiT, hAeq]
          · by_cases hjm : j = m
            · subst j
              calc
                increase {m} (increase A p) m = 1 := by
                  simp only [increase, mem_singleton, ite_true] at hzero ⊢
                  omega
                _ = increase {i} l m := by simp [increase, Ne.symm him, hlm, he]
            · simp [increase, p, hji, hjm, hAeq, l]
        rwa [heq] at hrr
      · have hAeq : A = S := ite_eq_right he
        refine ⟨t, agreesOff_subset hAS ht, ?_⟩
        have heq : increase A p = increase {i} l := by
          funext j
          by_cases hji : j = i
          · subst j
            simp [increase, p, hi, hAeq]
          · by_cases hjm : j = m
            · subst j
              have hpositive := hpos m hm
              simp [increase, p, Ne.symm him, hm, hlm, hAeq]
              omega
            · simp [increase, p, hji, hjm, hAeq, l, T]
        rwa [heq] at htr
    obtain ⟨r, hr, hrr⟩ := hrecover
    have hsh (s : ι → Bool) (hs : agreeOff {i} s r) : F.occurs l s := by
      apply F.shorten hrr
      · intro j
        simp [increase]
        split <;> omega
      · intro j _ heq
        apply hs
        by_contra hj
        simp [increase, hj] at heq
    let r' := Function.update r i (!r i)
    have hr' : agreeOff {i} r' r := update_agreeOff _ _ _
    have hlr := hsh r (fun _ _ => rfl)
    have hlr' := hsh r' hr'
    have herr' : agreeOff S r' b :=
      fun j hj => (hr' j (by simp [show j ≠ i from fun he => hj (he.symm ▸ hi)])).trans (hr j hj)
    have hr'm : r' m = r m := hr' m (by simp [Ne.symm him])
    have hr'i : r' i = !r i := Function.update_self _ _ _
    by_cases he : r m = u m
    · have hs := (hfull r hr hlr he).trans (hfull r' herr' hlr' (hr'm.trans he)).symm
      cases hri : r i <;> simp [hr'i, hri] at hs
    · have hrvm : r m = v m := bool_eq_of_ne he (Ne.symm huv)
      have hr'vm : r' m = v m := hr'm.trans hrvm
      have hr_ui := hdiff_signs hr hu hlr hur he i hi
      have hr'_ui := hdiff_signs herr' hu hlr' hur
        (show r' m ≠ u m from hr'vm ▸ (Ne.symm huv)) i hi
      have hs := bool_eq_of_ne hr_ui hr'_ui
      cases hri : r i <;> simp [hr'i, hri] at hs


/-- The length profile with one required run on each selected axis. -/
def oneRun (S : Finset ι) : ι → ℕ := fun i => if i ∈ S then 1 else 0

/-- Complementation and the raising lemma give arbitrary signs on any
$d+1$ axes. -/
theorem Family.oneRun_of_card_le (F : Family (ι := ι) d)
    (hzero : ∃ b, F.occurs (fun _ => 0) b)
    (hcompl : ∀ {k b}, F.occurs k b → F.occurs k (fun i => !b i))
    (S : Finset ι) (hS : S.card ≤ d + 1) (b : ι → Bool) :
    F.occurs (oneRun S) b := by
  classical
  revert b
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨s, hs⟩ := hzero
    intro b
    exact F.shorten hs (by simp [oneRun]) (by simp [oneRun])
  | @insert m T hmT ih =>
    intro b
    have hT : T.card ≤ d := by
      rw [card_insert_of_notMem hmT] at hS
      omega
    let l := increase T (oneRun T)
    have hl : ∃ s, F.occurs l s := by
      by_cases hne : T.Nonempty
      · obtain ⟨s, _, hs⟩ := F.raiseMany T (oneRun T) b hne
          (by intro j hj; simp [oneRun, hj])
          (by simpa only [oneRun, sum_congr rfl (fun j hj => ite_eq_left (t := 1) (e := 0) hj), sum_const, Nat.nsmul_eq_mul, mul_one] using hT) (fun s _ => ih (by omega) s)
        exact ⟨s, hs⟩
      · have he : T = ∅ := not_nonempty_iff_eq_empty.mp hne
        have hlz : l = (fun _ => 0) := by funext j; simp [l, increase, oneRun, he]
        exact hlz.symm ▸ hzero
    obtain ⟨s, hs⟩ := hl
    have hlm : l m = 0 := by simp [l, oneRun, increase, hmT]
    have hfree (t : ι → Bool) (ht : agreeOff {m} t s) : F.occurs l t := by
      apply F.shorten hs (fun _ => le_rfl)
      intro j hj _
      apply ht
      by_cases h : j = m
      · subst j
        simp [hlm] at hj
      · simpa
    obtain ⟨t, ht, htr⟩ := F.raiseOne m (by simp [hlm]) hfree
    have hI (j : ι) :
        increase {m} l j = if j = m then 1 else if j ∈ T then 2 else 0 := by
      by_cases hjm : j = m
      · simp [hjm, increase, hlm]
      · by_cases hjT : j ∈ T <;> simp [increase, l, oneRun, hjm, hjT]
    have hshort (j : ι) : oneRun (insert m T) j ≤ increase {m} l j := by
      simp [hI, oneRun, mem_insert]
      split <;> simp_all
      split <;> simp_all
    have hchoose {t : ι → Bool} (htr : F.occurs (increase {m} l) t) (hbm : b m = t m) :
        F.occurs (oneRun (insert m T)) b := by
      apply F.shorten htr hshort
      intro j hj he
      by_cases hjm : j = m
      · simpa [hjm] using hbm
      · by_cases hjT : j ∈ T
        · simp [hI, oneRun, hjm, hjT] at he
        · simp [oneRun, hjm, hjT] at hj
    by_cases he : b m = t m
    · exact hchoose htr he
    · exact hchoose (hcompl htr) ((BinaryWord.eq_not_iff_ne _ _).2 he)


section IntervalRuns

variable {α : Type*} [LinearOrder α]

def sign (b : Bool) (i : ℕ) : Bool := if i % 2 = 0 then b else !b

/-- A sequence of pairwise separated open intervals with alternating values. -/
def HasRuns (f : α → Bool) (n : ℕ) (b : Bool) : Prop :=
  ∃ a c : Fin n → α, (∀ i, a i < c i) ∧ (∀ i j, i < j → c i < a j) ∧
    ∀ i x, a i < x → x < c i → f x = sign b i.val

theorem hasRuns_zero (f : α → Bool) (b : Bool) : HasRuns f 0 b := by
  refine ⟨Fin.elim0, Fin.elim0, ?_, ?_, ?_⟩ <;> intro i <;> exact Fin.elim0 i

theorem HasRuns.shorten {f : α → Bool} {l k : ℕ} {t s : Bool}
    (h : HasRuns f k s) (hle : l ≤ k) (he : 0 < l → l = k → t = s) :
    HasRuns f l t := by
  by_cases hz : l = 0
  · subst l
    exact hasRuns_zero f t
  obtain ⟨a, c, hgap, hpair, hval⟩ := h
  let delta := if t = s then 0 else 1
  have hbound : l + delta ≤ k := by
    by_cases hh : t = s
    · simpa [delta, hh] using hle
    · have hlt : l < k := lt_of_le_of_ne hle (fun h => hh (he (Nat.pos_of_ne_zero hz) h))
      simpa [delta, hh] using Nat.succ_le_of_lt hlt
  let j (i : Fin l) : Fin k := ⟨i.val + delta, by have := i.isLt; omega⟩
  refine ⟨a ∘ j, c ∘ j, fun i => hgap _, fun i i' hij => hpair _ _ ?_, ?_⟩
  · exact Nat.add_lt_add_right hij _
  · intro i x ha hc
    refine (hval (j i) x ha hc).trans ?_
    change sign s (i.val + delta) = sign t i.val
    by_cases hts : t = s
    · simp [delta, hts]
    have hd : delta = 1 := ite_eq_right hts
    rw [hd]
    by_cases hpar : i.val % 2 = 0
    · have hn : (i.val + 1) % 2 ≠ 0 := by omega
      simpa [sign, hpar, hn] using (BinaryWord.eq_not_iff_ne s t).2 (Ne.symm hts)
    · have hy : (i.val + 1) % 2 = 0 := by omega
      simpa [sign, hpar, hy] using (BinaryWord.eq_not_iff_ne s t).2 (Ne.symm hts)

theorem HasRuns.complement {f : α → Bool} {k : ℕ} {b : Bool} (h : HasRuns f k b) :
    HasRuns (fun x => !f x) k (!b) := by
  obtain ⟨a, c, ha, hc, hval⟩ := h
  refine ⟨a, c, ha, hc, fun i x h1 h2 => ?_⟩
  change (!f x) = sign (!b) i.val
  rw [hval i x h1 h2]
  simp [sign]
  split <;> simp

/-- Simultaneous interval prescriptions in a family of colorings. -/
def Occurs (C : Set (ι → α → Bool)) (k : ι → ℕ) (s : ι → Bool) : Prop :=
  ∃ f ∈ C, ∀ i, HasRuns (f i) (k i) (s i)

omit [DecidableEq ι] in
theorem Occurs.shorten {C : Set (ι → α → Bool)} {k l : ι → ℕ} {s t : ι → Bool}
    (h : Occurs C k s) (hkl : ∀ i, l i ≤ k i)
    (he : ∀ i, 0 < l i → l i = k i → t i = s i) : Occurs C l t := by
  obtain ⟨f, hf, hr⟩ := h
  exact ⟨f, hf, fun i => (hr i).shorten (hkl i) (he i)⟩

/-- A frozen prescription on all other axes for which both signs can occur
at length n on one axis, and there is no prescription of length n+1. -/
def LimitingLength (C : Set (ι → α → Bool)) (n : ℕ) :=
  ∃ i k s, k i = n ∧ (∀ t, agreeOff {i} t s → Occurs C k t) ∧
    ¬ ∃ t, agreeOff {i} t s ∧ Occurs C (increase {i} k) t

/-- If no section limits the number of runs at length at most d, the actual
occurrence predicate is a family to which the simultaneous raising lemma applies. -/
def intervalFamily (C : Set (ι → α → Bool)) (d : ℕ)
    (hmin : ∀ n ≤ d, ¬ LimitingLength C n) : Family (ι := ι) d where
  occurs := Occurs C
  shorten := Occurs.shorten
  raiseOne {k s} i hki h := by
    by_contra hfail
    exact hmin _ hki ⟨i, k, s, rfl, h, hfail⟩

/-- Arbitrary signs on d+1 axes for a complement-closed family of colorings,
provided no section limits the number of runs at length at most d. -/
theorem oneRun_of_no_limitingLength (C : Set (ι → α → Bool)) (d : ℕ)
    (hmin : ∀ n ≤ d, ¬ LimitingLength C n) (hne : C.Nonempty)
    (hcompl : ∀ f ∈ C, (fun i x => !f i x) ∈ C)
    (S : Finset ι) (hS : S.card ≤ d + 1) (b : ι → Bool) : Occurs C (oneRun S) b := by
  apply (intervalFamily C d hmin).oneRun_of_card_le (S := S) (b := b) (hS := hS)
  · obtain ⟨f, hf⟩ := hne
    exact ⟨fun _ => false, f, hf, fun _ => hasRuns_zero _ _⟩
  · intro k s h
    obtain ⟨f, hf, hr⟩ := h
    exact ⟨_, hcompl f hf, fun i => (hr i).complement⟩


/-- On any axis on which the lengths of interval prescriptions are bounded,
a complement-closed nonempty family gives a limiting section. -/
theorem exists_limitingLength (C : Set (ι → α → Bool)) (hne : C.Nonempty)
    (hcompl : ∀ f ∈ C, (fun i x => !f i x) ∈ C)
    (i : ι) (bound : ℕ) (hbound : ∀ f ∈ C, ∀ b, ¬ HasRuns (f i) bound b) :
    ∃ n, LimitingLength C n := by
  classical
  let Impossible (n : ℕ) : Prop := ¬ ∃ f ∈ C, ∃ b, HasRuns (f i) n b
  have hex : ∃ n, Impossible n := ⟨bound, fun ⟨f, hf, b, hb⟩ => hbound f hf b hb⟩
  let m := Nat.find hex
  have hm : Impossible m := Nat.find_spec hex
  have hmpos : 0 < m := by
    by_contra! h
    have hzero : m = 0 := by omega
    obtain ⟨f, hf⟩ := hne
    exact hm ⟨f, hf, false, hzero.symm ▸ hasRuns_zero _ _⟩
  have hlt : m - 1 < m := by omega
  have hnot : ¬ Impossible (m - 1) := Nat.find_min hex hlt
  obtain ⟨f, hf, b, hb⟩ : ∃ f ∈ C, ∃ b, HasRuns (f i) (m - 1) b := not_not.mp hnot
  let k (j : ι) : ℕ := if j = i then m - 1 else 0
  have hki : k i = m - 1 := by simp [k]
  refine ⟨m - 1, i, k, fun _ => false, hki, ?_, ?_⟩
  · intro t _
    by_cases hti : t i = b
    · refine ⟨f, hf, fun j => ?_⟩
      by_cases hji : j = i
      · subst j
        simpa [hki, hti] using hb
      · simpa [k, hji] using hasRuns_zero (f j) (t j)
    · refine ⟨_, hcompl f hf, fun j => ?_⟩
      by_cases hji : j = i
      · subst j
        simpa [hki, (BinaryWord.eq_not_iff_ne _ _).2 hti] using hb.complement
      · simpa [k, hji] using hasRuns_zero (fun x => !f j x) (t j)
  · intro ⟨t, _, g, hg, hr⟩
    apply hm
    refine ⟨g, hg, t i, ?_⟩
    have hk : increase {i} k i = m := by simp [increase, hki]; omega
    exact hk ▸ hr i

/-- At length zero the sign is immaterial. If every coloring is constant
on some open interval on each axis, zero cannot be a limiting length. -/
theorem not_limitingLength_zero (C : Set (ι → α → Bool))
    (hconst : ∀ f ∈ C, ∀ i, ∃ b, HasRuns (f i) 1 b) : ¬ LimitingLength C 0 := by
  intro ⟨i, k, s, hki, hall, hfail⟩
  obtain ⟨f, hf, hr⟩ := hall s (fun _ _ => rfl)
  obtain ⟨b, hb⟩ := hconst f hf i
  apply hfail
  refine ⟨Function.update s i b, update_agreeOff _ _ _, f, hf, fun j => ?_⟩
  by_cases hji : j = i
  · subst j
    simpa [increase, hki] using hb
  · simpa [increase, hji, Function.update_of_ne] using hr j

/-- At the least limiting length h, every sign pattern on at most h axes
occurs simultaneously. -/
theorem oneRun_of_least_limitingLength (C : Set (ι → α → Bool)) (hne : C.Nonempty)
    (hcompl : ∀ f ∈ C, (fun i x => !f i x) ∈ C) {h : ℕ}
    (hpos : 0 < h) (hmin : ∀ n < h, ¬ LimitingLength C n)
    (S : Finset ι) (hS : S.card ≤ h) (b : ι → Bool) : Occurs C (oneRun S) b := by
  apply oneRun_of_no_limitingLength C (h - 1) (fun n hn => hmin n (by omega)) hne hcompl
  omega

end IntervalRuns

end RunProfiles

end NIPOrders

namespace NIPOrders

namespace StrongShattering

open Finset

/-- A set is strongly shattered if one can fix all coordinates off the set
and realize every assignment on the set. -/
def StronglyShatters {ι : Type*} (V : Set (ι → Bool)) (S : Finset ι) : Prop :=
  ∃ b : ι → Bool, ∀ t : ι → Bool, (∀ i ∉ S, t i = b i) → t ∈ V

noncomputable def stronglyShattered {n : ℕ} (V : Finset (Fin n → Bool)) :
    Finset (Finset (Fin n)) := by
  classical
  exact univ.filter (StronglyShatters (↑V : Set _))

@[simp] theorem mem_stronglyShattered {n : ℕ} {V : Finset (Fin n → Bool)} {S : Finset (Fin n)} :
    S ∈ stronglyShattered V ↔ StronglyShatters (↑V : Set _) S := by
  classical
  simp [stronglyShattered]

noncomputable def tailFamily {n : ℕ} (V : Finset (Fin (n + 1) → Bool))
    (b : Bool) : Finset (Fin n → Bool) := by
  classical
  exact (V.filter fun w => w 0 = b).image Fin.tail

@[simp] private theorem mem_tailFamily {n : ℕ} {V : Finset (Fin (n + 1) → Bool)}
    {b : Bool} {w : Fin n → Bool} : w ∈ tailFamily V b ↔ Fin.cons b w ∈ V := by
  classical
  constructor
  · intro h
    obtain ⟨v, hv, rfl⟩ := mem_image.mp h
    obtain ⟨hV, hb⟩ := mem_filter.mp hv
    simpa [← hb] using hV
  · intro h
    exact mem_image.mpr ⟨Fin.cons b w, mem_filter.mpr ⟨h, by simp⟩, by simp⟩

private def tailSet {n : ℕ} (S : Finset (Fin (n + 1))) : Finset (Fin n) :=
  univ.filter fun i => i.succ ∈ S

@[simp] private theorem mem_tailSet {n : ℕ} {S : Finset (Fin (n + 1))} {i : Fin n} :
    i ∈ tailSet S ↔ i.succ ∈ S := by simp [tailSet]

private theorem eq_of_tailSet_eq {n : ℕ} {S T : Finset (Fin (n + 1))}
    (h : tailSet S = tailSet T) (h0 : (0 : Fin (n + 1)) ∈ S ↔ 0 ∈ T) : S = T := by
  ext i
  refine Fin.cases h0 (fun j => ?_) i
  simpa only [← mem_tailSet] using (show j ∈ tailSet S ↔ j ∈ tailSet T by rw [h])

private theorem strong_projection {n : ℕ} {V : Finset (Fin (n + 1) → Bool)}
    {S : Finset (Fin (n + 1))} (h : S ∈ stronglyShattered V) :
    tailSet S ∈ stronglyShattered (tailFamily V false ∪ tailFamily V true) := by
  classical
  obtain ⟨b, hb⟩ := mem_stronglyShattered.mp h
  apply mem_stronglyShattered.mpr
  refine ⟨Fin.tail b, fun t ht => ?_⟩
  have hcons : Fin.cons (b 0) t ∈ V := by
    apply hb
    intro i hi
    refine Fin.cases ?_ (fun j hj => ?_) i hi
    · simp
    · simpa only [Fin.cons_succ, Fin.tail] using ht j (by simpa using hj)
  rw [mem_coe, mem_union, mem_tailFamily, mem_tailFamily]
  cases hb0 : b 0 <;> simp [hb0] at hcons <;> tauto

private theorem strong_both {n : ℕ} {V : Finset (Fin (n + 1) → Bool)}
    {S : Finset (Fin (n + 1))} (h : S ∈ stronglyShattered V)
    (h0 : 0 ∈ S) :
    tailSet S ∈ stronglyShattered (tailFamily V false ∩ tailFamily V true) := by
  classical
  obtain ⟨b, hb⟩ := mem_stronglyShattered.mp h
  apply mem_stronglyShattered.mpr
  refine ⟨Fin.tail b, fun t ht => ?_⟩
  have hcons (bit : Bool) : Fin.cons bit t ∈ V := by
    apply hb
    intro i hi
    refine Fin.cases ?_ (fun j hj => ?_) i hi
    · exact fun h => (h h0).elim
    · simpa only [Fin.cons_succ, Fin.tail] using ht j (by simpa using hj)
  simpa only [mem_coe, mem_inter, mem_tailFamily] using And.intro (hcons false) (hcons true)

/-- The lower inequality in the shattering sandwich theorem. -/
theorem card_stronglyShattered_le {n : ℕ} (V : Finset (Fin n → Bool)) :
    (stronglyShattered V).card ≤ V.card := by
  classical
  induction n with
  | zero =>
    by_cases h : V.Nonempty
    · calc
        (stronglyShattered V).card ≤ 1 := Finset.card_le_one.mpr (fun S _ T _ =>
          Subsingleton.elim S T)
        _ ≤ V.card := card_pos.mpr h
    · have hv : V = ∅ := not_nonempty_iff_eq_empty.mp h
      subst V
      have he : stronglyShattered (∅ : Finset (Fin 0 → Bool)) = ∅ := by
        ext S
        simp only [notMem_empty, iff_false, mem_stronglyShattered]
        intro ⟨b, hb⟩
        have := hb b (fun _ _ => rfl)
        simp at this
      simp [he]
  | succ n ih =>
    let A := tailFamily V false
    let B := tailFamily V true
    let W := stronglyShattered V
    have hA : (W.filter fun S => (0 : Fin (n + 1)) ∉ S).card ≤
        (stronglyShattered (A ∪ B)).card := by
      apply card_le_card_of_injOn tailSet
      · intro S hS
        exact strong_projection (mem_filter.mp hS).1
      · intro S hS T hT hST
        have hS0 := (mem_filter.mp hS).2
        have hT0 := (mem_filter.mp hT).2
        exact eq_of_tailSet_eq hST (iff_of_false hS0 hT0)
    have hB : (W.filter fun S => (0 : Fin (n + 1)) ∈ S).card ≤
        (stronglyShattered (A ∩ B)).card := by
      apply card_le_card_of_injOn tailSet
      · intro S hS
        obtain ⟨h1, h2⟩ := mem_filter.mp hS
        exact strong_both h1 h2
      · intro S hS T hT hST
        have hS0 := (mem_filter.mp hS).2
        have hT0 := (mem_filter.mp hT).2
        exact eq_of_tailSet_eq hST (iff_of_true hS0 hT0)
    have hW := card_filter_add_card_filter_not (s := W)
      (p := fun S => (0 : Fin (n + 1)) ∈ S)
    have hV := card_filter_add_card_filter_not (s := V)
      (p := fun w => w 0 = false)
    have hcardTail (b : Bool) :
        (tailFamily V b).card = (V.filter fun w => w 0 = b).card := by
      apply card_image_of_injOn
      intro u hu v hv ht
      have hu0 := (mem_filter.mp hu).2
      have hv0 := (mem_filter.mp hv).2
      rw [← Fin.cons_self_tail u, ← Fin.cons_self_tail v, ht, hu0, hv0]
    have hcardFalse := hcardTail false
    have hcardTrue := hcardTail true
    have he : (V.filter fun w => ¬ w 0 = false) = V.filter (fun w => w 0 = true) := by
      ext w
      simp
    rw [he, ← hcardFalse, ← hcardTrue] at hV
    change A.card + B.card = V.card at hV
    have hu := card_union_add_card_inter A B
    have hi := ih (A ∪ B)
    have hj := ih (A ∩ B)
    change W.card ≤ V.card
    omega


private theorem mem_succ_mapped {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    i.succ ∈ S.map (Fin.succEmb n) ↔ i ∈ S := by
  constructor
  · intro h
    obtain ⟨j, hj, hj'⟩ := mem_map.mp h
    exact (Fin.succEmb n).injective hj' ▸ hj
  · exact fun h => mem_map.mpr ⟨i, h, rfl⟩

private theorem cons_subcube {n : ℕ} {V : Finset (Fin (n + 1) → Bool)} {S : Finset (Fin n)}
    {b : Fin (n + 1) → Bool}
    (hb : ∀ t, (∀ j ∉ S.map (Fin.succEmb n), t j = b j) → t ∈ V) :
    ∀ t : Fin n → Bool, (∀ j ∉ S, t j = b j.succ) → Fin.cons (b 0) t ∈ V := by
  intro t ht
  apply hb
  intro j
  refine Fin.cases (by simp) (fun j hj => ?_) j
  simpa only [Fin.cons_succ] using ht j (fun h => hj ((mem_succ_mapped S j).mpr h))

/-- Strong shattering remains on the remaining coordinates after fixing the
first coordinate to zero, provided that the family is closed under complement. -/
theorem strong_tail_zero {n : ℕ} {V : Finset (Fin (n + 1) → Bool)} {S : Finset (Fin n)}
    (hcompl : ∀ w ∈ V, (fun i => !w i) ∈ V)
    (hs : StronglyShatters (↑V : Set _) (S.map (Fin.succEmb n))) :
    StronglyShatters (↑(tailFamily V false) : Set _) S := by
  obtain ⟨b, hb⟩ := hs
  by_cases h0 : b 0 = false
  · refine ⟨fun i => b i.succ, fun t ht => ?_⟩
    simpa only [mem_coe, mem_tailFamily, h0] using cons_subcube hb t ht
  · have ht0 : b 0 = true := Bool.eq_true_of_not_eq_false h0
    refine ⟨fun i => !b i.succ, fun t ht => ?_⟩
    have h := cons_subcube hb (fun i => !t i) (fun i hi => by simp [ht i hi])
    have h' := hcompl _ h
    have he : (fun i => !(Fin.cons (α := fun _ : Fin (n + 1) => Bool) (b 0) (fun j => !t j) i)) = Fin.cons false t := by
      funext i
      refine Fin.cases (by simp [ht0]) (fun j => ?_) i
      simp
    rw [he] at h'
    simpa only [mem_coe, mem_tailFamily] using h'

private theorem card_subsets_le_size (n d : ℕ) :
    (univ.filter (fun S : Finset (Fin n) => S.card ≤ d)).card =
      ∑ j ∈ range (d + 1), n.choose j := by
  classical
  have he : (univ.filter (fun S : Finset (Fin n) => S.card ≤ d)) =
      (range (d + 1)).biUnion (fun j => (univ : Finset (Fin n)).powersetCard j) := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_range, mem_powersetCard,
      subset_univ]
    exact ⟨fun h => ⟨S.card, by omega, rfl⟩, fun ⟨j, hj, he⟩ => by omega⟩
  rw [he, card_biUnion]
  · simp
  · intro a _ b _ h
    apply disjoint_left.mpr
    intro S ha hb
    exact h ((mem_powersetCard.mp ha).2.symm.trans (mem_powersetCard.mp hb).2)

private theorem tail_card_double {n : ℕ} (V : Finset (Fin (n + 1) → Bool))
    (hcompl : ∀ w ∈ V, (fun i => !w i) ∈ V) : V.card = 2 * (tailFamily V false).card := by
  classical
  let A := V.filter fun w => w 0 = false
  let B := V.filter fun w => w 0 = true
  have hsum := card_filter_add_card_filter_not (s := V) (p := fun w => w 0 = false)
  have he : (V.filter fun w => ¬ w 0 = false) = B := by ext w; simp [B]
  rw [he] at hsum
  change A.card + B.card = V.card at hsum
  have himage : A.image (fun w i => !w i) = B := by
    ext w
    simp only [A, B, mem_filter, mem_image]
    constructor
    · intro ⟨u, ⟨hu, hu0⟩, he⟩
      subst w
      exact ⟨hcompl _ hu, by simp [hu0]⟩
    · intro ⟨hw, hw0⟩
      exact ⟨fun i => !w i, ⟨hcompl _ hw, by simp [hw0]⟩, by funext i; simp⟩
  have hAB : A.card = B.card := by
    rw [← himage, card_image_of_injective]
    intro a b h
    funext i
    simpa using congrArg Bool.not (congrFun h i)
  have htail : (tailFamily V false).card = A.card := by
    apply card_image_of_injOn
    intro u hu v hv ht
    have hu0 := (mem_filter.mp hu).2
    have hv0 := (mem_filter.mp hv).2
    rw [← Fin.cons_self_tail u, ← Fin.cons_self_tail v, ht, hu0, hv0]
  omega

/-- The lower bound for the number of directions, once every coordinate
set of size at most d has been shown to be strongly shattered. -/
theorem sharp_lower_of_strongShattering {n d : ℕ} (V : Finset (Fin (n + 1) → Bool))
    (hcompl : ∀ w ∈ V, (fun i => !w i) ∈ V)
    (hS : ∀ S : Finset (Fin (n + 1)), S.card ≤ d → StronglyShatters (↑V : Set _) S) :
    2 * (∑ j ∈ range (d + 1), n.choose j) ≤ V.card := by
  classical
  have hsub : (univ.filter (fun S : Finset (Fin n) => S.card ≤ d)) ⊆
      stronglyShattered (tailFamily V false) := by
    intro S h
    have hcard : (S.map (Fin.succEmb n)).card ≤ d := by simpa using (mem_filter.mp h).2
    exact mem_stronglyShattered.mpr (strong_tail_zero hcompl (hS _ hcard))
  have hb := card_le_card hsub
  rw [card_subsets_le_size] at hb
  have htail := card_stronglyShattered_le (tailFamily V false)
  rw [tail_card_double V hcompl]
  omega


/-- The number of binary words with at most d changes. -/
theorem card_words_with_at_most_changes (n d : ℕ) :
    (univ.filter (fun w : BinaryWord.Word n => BinaryWord.changes w ≤ d)).card =
      2 * (∑ j ∈ range (d + 1), n.choose j) := by
  classical
  let V := univ.filter (fun w : BinaryWord.Word n => BinaryWord.changes w ≤ d)
  let D := univ.filter (fun S : Finset (Fin n) => S.card ≤ d)
  let e := BinaryWord.firstBitAndChanges n
  have he : V.image e = (univ : Finset Bool) ×ˢ D := by
    ext x
    rw [mem_image, mem_product]
    simp only [V, D, mem_filter, mem_univ, true_and]
    constructor
    · intro ⟨w, hw, h⟩
      have : x.2 = BinaryWord.changeEdges w := congrArg Prod.snd h.symm
      simpa [this] using hw
    · intro hx
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      have : BinaryWord.changeEdges (e.symm x) = x.2 :=
        congrArg Prod.snd (e.apply_symm_apply x)
      simpa only [← BinaryWord.changeEdges_card, this] using hx
  have hcard := congrArg Finset.card he
  rw [card_image_of_injective _ e.injective, card_product] at hcard
  have hD : D.card = ∑ j ∈ range (d + 1), n.choose j := card_subsets_le_size n d
  simpa [V, hD] using hcard

/-- If the words with more than d changes are omitted, strong shattering of
all coordinate sets of size at most d forces equality with the standard
family of words with at most d changes. -/
theorem words_eq_of_strongShattering {n d : ℕ} (V : Finset (BinaryWord.Word n))
    (hcompl : ∀ w ∈ V, BinaryWord.complement w ∈ V)
    (hS : ∀ S : Finset (Fin (n + 1)), S.card ≤ d → StronglyShatters (↑V : Set _) S)
    (hallow : ∀ w ∈ V, BinaryWord.changes w ≤ d) :
    V = univ.filter (fun w : BinaryWord.Word n => BinaryWord.changes w ≤ d) := by
  apply eq_of_subset_of_card_le
  · intro w hw
    simpa using hallow w hw
  · rw [card_words_with_at_most_changes]
    exact sharp_lower_of_strongShattering V hcompl hS

end StrongShattering

end NIPOrders

namespace NIPOrders

namespace SuffixSections

open List

/-- An alternating word beginning in the indicated bit. -/
def start (b : Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => b :: start (!b) n

/-- An alternating word ending in the indicated bit. -/
def finish (b : Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => finish (!b) n ++ [b]

/-- Replace each letter by a constant block of the given length. -/
def spread (n : ℕ) (w : List Bool) : List Bool :=
  w.flatMap (fun b => replicate n b)

@[simp] theorem length_start (n : ℕ) (b : Bool) : (start b n).length = n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp [start, ih]

@[simp] theorem length_finish (n : ℕ) (b : Bool) : (finish b n).length = n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp [finish, ih]

theorem spread_mono {m n : ℕ} (h : m ≤ n) (w : List Bool) :
    spread m w <+ spread n w := by
  induction w with
  | nil => exact List.Sublist.slnil
  | cons b w ih =>
    have hr : replicate m b <+ replicate n b := replicate_sublist_iff.mpr (by simpa using h)
    simpa [spread] using hr.append ih

@[simp] theorem spread_append (n : ℕ) (v w : List Bool) :
    spread n (v ++ w) = spread n v ++ spread n w := by simp [spread]

@[simp] theorem spread_singleton (n : ℕ) (b : Bool) :
    spread n [b] = replicate n b := by simp [spread]

@[simp] theorem spread_zero (w : List Bool) : spread 0 w = [] := by
  induction w <;> simp_all [spread]

@[simp] theorem spread_one (w : List Bool) : spread 1 w = w := by
  induction w <;> simp_all [spread]

/-- A language of finite projections that is closed under taking subwords. -/
structure Language where
  word : List Bool → Prop
  close {u v : List Bool} : u <+ v → word v → word u

/-- The word before the frozen suffix can be repeated to arbitrary lengths
in each of its consecutive constant blocks. -/
def Thick (W : Language) (u s : List Bool) : Prop :=
  ∀ n, W.word (spread n u ++ s)

def Both (W : Language) (n : ℕ) (s : List Bool) : Prop :=
  ∀ b, Thick W (finish b n) s

private theorem Language.thick_prefix_le {W : Language} {u s : List Bool}
    (h : Thick W u s) (N m : ℕ) (hm : m ≤ N) (t : List Bool) (ht : t <+ s) :
    W.word (spread m u ++ t) :=
  W.close ((spread_mono hm u).append ht) (h N)

private theorem append_replicates_same_sublist (p q : List Bool) (a : Bool)
    (k n : ℕ) :
    spread n (p ++ [a]) ++ replicate k a ++ q <+
      spread (n + k) (p ++ [a]) ++ q := by
  simp only [spread_append, spread_singleton, append_assoc]
  rw [← append_assoc (replicate n a), ← replicate_add]
  exact (spread_mono (by omega) p).append (Sublist.refl _)

/-- Repeating a final letter still leaves room for a frozen block of that
same letter. -/
theorem Thick.extend_final_block {W : Language} {p q : List Bool} {a : Bool}
    (h : Thick W (p ++ [a]) q) (k : ℕ) :
    Thick W (p ++ [a]) (replicate k a ++ q) := by
  intro n
  rw [← append_assoc]
  exact W.close (append_replicates_same_sublist p q a k n) (h (n + k))

theorem same_letters (b : Bool) (n : ℕ) (w : List Bool)
    (hw : n ≤ w.count b) : replicate n b <+ w := replicate_sublist_iff.mpr hw

theorem count_false_true (w : List Bool) :
    w.count false + w.count true = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp <;> omega

private theorem forbid_at_larger_repetition {W : Language} {u s : List Bool}
    {m n : ℕ} (h : ¬ W.word (spread m u ++ s)) (hle : m ≤ n) :
    ¬ W.word (spread n u ++ s) :=
  fun hn => h (W.close ((spread_mono hle u).append (Sublist.refl _)) hn)

/-- If neither alternating word of length h+1 is thick, the lengths of
suffixes preserving both alternating words of length h are bounded. -/
theorem suffix_bound (W : Language) (h : ℕ) (s : List Bool)
    (hfail : ∀ b, ¬ Thick W (finish b (h + 1)) s) :
    ∃ B, ∀ q, Both W h (q ++ s) → q.length ≤ B := by
  classical
  have hf : ∃ n, ¬ W.word (spread n (finish false (h + 1)) ++ s) := by
    by_contra! hh
    exact hfail false hh
  have ht : ∃ n, ¬ W.word (spread n (finish true (h + 1)) ++ s) := by
    by_contra! hh
    exact hfail true hh
  obtain ⟨n, hn⟩ := hf
  obtain ⟨m, hm⟩ := ht
  let N := max n m
  have hfN := forbid_at_larger_repetition hn (le_max_left n m)
  have htN := forbid_at_larger_repetition hm (le_max_right n m)
  refine ⟨2 * N, fun q hq => ?_⟩
  have hb (b : Bool) (hbc : N ≤ q.count b) :
      W.word (spread N (finish b (h + 1)) ++ s) := by
    rw [finish, spread_append, spread_singleton, List.append_assoc]
    exact W.close ((Sublist.refl _).append ((same_letters b N q hbc).append (Sublist.refl _)))
      (hq (!b) N)
  by_contra! hqL
  have : q.count false + q.count true = q.length := count_false_true q
  by_cases hqf : N ≤ q.count false
  · exact hfN (hb _ hqf)
  · exact htN (hb _ (by omega))


theorem start_flip (n : ℕ) (b : Bool) :
    (start b n).map Bool.not = start (!b) n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp [start, ih]

theorem finish_flip (n : ℕ) (b : Bool) :
    (finish b n).map Bool.not = finish (!b) n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp [finish, ih]

theorem start_snoc (n : ℕ) (b : Bool) :
    ∃ a, start b (n + 1) = start b n ++ [a] := by
  induction n generalizing b with
  | zero => exact ⟨b, rfl⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih (!b)
    exact ⟨a, by change b :: (start (!b) (n + 1)) = b :: (start (!b) n ++ [a]); rw [ha]⟩

theorem finish_append_start (j k : ℕ) (b : Bool) :
    ∃ a, finish (!b) j ++ start b k = finish a (j + k) := by
  induction k generalizing j b with
  | zero => exact ⟨!b, by simp [start]⟩
  | succ k ih =>
    obtain ⟨a, ha⟩ := ih (j + 1) (!b)
    simp only [Bool.not_not, finish] at ha
    exact ⟨a, by simpa only [start, append_assoc, singleton_append,
      Nat.add_right_comm j 1 k, Nat.add_assoc] using ha⟩

private theorem finish_split (j k : ℕ) (b : Bool) :
    ∃ a, finish b (j + k) = finish (!a) j ++ start a k := by
  obtain ⟨c, hc⟩ := finish_append_start j k false
  by_cases hb : b = c
  · exact ⟨false, hb.symm ▸ hc.symm⟩
  · have hb' : b = !c := (BinaryWord.eq_not_iff_ne _ _).2 hb
    rw [hb']
    refine ⟨true, ?_⟩
    have hflip := congrArg (List.map Bool.not) hc
    simpa [start_flip, finish_flip] using hflip.symm

private theorem Thick.shrink_suffix {W : Language} {p u v : List Bool}
    (h : Thick W p v) (huv : u <+ v) : Thick W p u :=
  fun n => W.close ((Sublist.refl _).append huv) (h n)

private theorem Thick.merge_suffix {W : Language} {p q s : List Bool} {b : Bool} {m : ℕ}
    (h : Thick W ((p ++ [b]) ++ q) s) (hm : 0 < m) :
    Thick W (p ++ [b]) (replicate m b ++ q ++ s) := by
  intro n
  have hyp := h (n + m)
  rw [spread_append, append_assoc] at hyp
  rw [append_assoc]
  refine W.close ?_ hyp
  have hq : q <+ spread (n + m) q := by
    simpa using spread_mono (show 1 ≤ n + m by omega) q
  have hp := append_replicates_same_sublist p ([] : List Bool) b m n
  simp only [append_nil] at hp
  simpa only [append_assoc] using hp.append (hq.append (Sublist.refl s))

private theorem Thick.grow_fixed {W : Language} {p q : List Bool} {b : Bool} {m : ℕ}
    (h : Thick W (p ++ [b]) (replicate m b ++ q)) :
    Thick W p (replicate (m + 1) b ++ q) := by
  intro n
  have hyp := h (n + 1)
  simp only [spread_append, spread_singleton, append_assoc] at hyp ⊢
  rw [← append_assoc (replicate (n + 1) b), ← replicate_add] at hyp
  have hRep : replicate (m + 1) b <+ replicate (n + 1 + m) b :=
    replicate_sublist_iff.mpr (by simpa using show m + 1 ≤ n + 1 + m by omega)
  exact W.close ((spread_mono (by omega) p).append (hRep.append (Sublist.refl _))) hyp

/-- Fix both phases at length h and take a suffix maximal by inclusion in
length. No longer suffix still permits both phases. -/
theorem exists_longest_suffix (W : Language) (h : ℕ) (s : List Bool)
    (hboth : Both W h s) (hfail : ∀ b, ¬ Thick W (finish b (h + 1)) s) :
    ∃ q, Both W h (q ++ s) ∧
      ∀ q' : List Bool, q ≠ q' → q.length < q'.length → ¬ Both W h (q' ++ s) := by
  classical
  obtain ⟨B, hB⟩ := suffix_bound W h s hfail
  let P (k : ℕ) : Prop := ∃ q, q.length = k ∧ Both W h (q ++ s)
  have h0 : P 0 := ⟨[], rfl, hboth⟩
  obtain ⟨q, hqL, hq⟩ := Nat.findGreatest_spec (P := P) (m := 0) (n := B) (by omega) h0
  refine ⟨q, hq, fun q' _ hlt hq' => ?_⟩
  have := Nat.le_findGreatest (P := P) (hB _ hq') ⟨q', rfl, hq'⟩
  omega

/-- Mixed prescription with j initial runs repeated and the remaining
letters occurring once, in a word of length h+1. -/
def Mixed (W : Language) (h j : ℕ) (s : List Bool) : Prop :=
  ∃ b, Thick W (finish (!b) j) (start b (h + 1 - j) ++ s)

theorem not_alternating_after_longest_suffix (W : Language) {h : ℕ} (hpos : 0 < h)
    {s q : List Bool} (hboth : Both W h (q ++ s))
    (hmax : ∀ q' : List Bool, q.length < q'.length → ¬ Both W h (q' ++ s))
    (hmin : ∀ j < h, ∀ s, Both W j s → ∃ b, Thick W (finish b (j + 1)) s) :
    ∀ b, ¬ W.word (finish b (h + 1) ++ (q ++ s)) := by
  classical
  let P (j : ℕ) := Mixed W h j (q ++ s)
  intro b hb
  have h0 : P 0 := by
    obtain ⟨a, ha⟩ := finish_split 0 (h + 1) b
    have hal : finish b (h + 1) = start a (h + 1) := by
      rw [Nat.zero_add] at ha
      exact ha
    refine ⟨a, fun n => ?_⟩
    change W.word (start a (h + 1 - 0) ++ (q ++ s))
    rw [Nat.sub_zero, ← hal]
    exact hb
  let j := Nat.findGreatest P (h + 1)
  have hjle : j ≤ h + 1 := Nat.findGreatest_le _
  obtain ⟨a, ha⟩ := Nat.findGreatest_spec (P := P) (m := 0) (n := h + 1)
    (Nat.zero_le _) h0
  change Thick W (finish (!a) j) (start a (h + 1 - j) ++ (q ++ s)) at ha
  have hjlt : j < h := by
    by_contra! hjge
    have hjle' : j ≤ h := by
      by_contra! he
      have hj_eq : j = h + 1 := by omega
      have ha' : Thick W (finish (!a) (h + 1)) (q ++ s) := by
        simpa [hj_eq, start] using ha
      have hshort : Thick W (finish a h) (((!a) :: q) ++ s) := by
        intro n
        have hyp := ha' (n + 1)
        rw [finish, spread_append, spread_singleton, append_assoc] at hyp
        have hbits : replicate 1 (!a) <+ replicate (n + 1) (!a) :=
          replicate_sublist_iff.mpr (by simp)
        have hsub := (spread_mono (show n ≤ n + 1 by omega) (finish a h)).append
          (hbits.append (Sublist.refl (q ++ s)))
        apply W.close _ hyp
        simpa only [replicate_succ, replicate_zero, nil_append, cons_append, append_assoc, Bool.not_not] using hsub
      have hsame : Thick W (finish (!a) h) (((!a) :: q) ++ s) := by
        obtain ⟨k, hk⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
        have hthick := hboth (!a)
        rw [hk, finish] at hthick ⊢
        simpa [cons_append] using hthick.extend_final_block 1
      apply hmax ((!a) :: q) (by simp)
      intro c
      by_cases hca : c = a
      · simpa [hca] using hshort
      · have hca' : c = !a := (BinaryWord.eq_not_iff_ne _ _).2 hca
        simpa [hca'] using hsame
    have hje : j = h := by omega
    have hshort : Thick W (finish (!a) h) ((a :: q) ++ s) := by
      have he : h + 1 - j = 1 := by omega
      simpa [hje, he, start, cons_append] using ha
    have hsame : Thick W (finish a h) ((a :: q) ++ s) := by
      obtain ⟨k, hk⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
      have hthick := hboth a
      rw [hk, finish] at hthick ⊢
      simpa [cons_append] using hthick.extend_final_block 1
    apply hmax (a :: q) (by simp)
    intro c
    by_cases hca : c = a
    · simpa [hca] using hsame
    · have hca' : c = !a := (BinaryWord.eq_not_iff_ne _ _).2 hca
      simpa [hca'] using hshort
  have hnext : ¬ P (j + 1) := by
    intro hj
    have := Nat.le_findGreatest (P := P) (n := h + 1) (m := j + 1)
      (by omega) hj
    change j + 1 ≤ j at this
    omega
  let p := finish (!a) j
  let tail := start (!a) (h - j)
  have hsplit : h + 1 - j = h - j + 1 := by omega
  have hp1 : Thick W p (replicate 1 a ++ (tail ++ (q ++ s))) := by
    simpa [p, tail, hsplit, start] using ha
  let Q (m : ℕ) := Thick W p (replicate m a ++ (tail ++ (q ++ s)))
  have hQmono {r m : ℕ} (hrm : r ≤ m) (hq : Q m) : Q r :=
    hq.shrink_suffix ((replicate_sublist_iff.mpr (by simpa using hrm)).append (Sublist.refl _))
  have hfQ : ∃ M, ¬ Q M := by
    by_contra! hforall
    apply hnext
    have he : h + 1 - (j + 1) = h - j := by omega
    refine ⟨!a, ?_⟩
    intro n
    simpa [Bool.not_not, finish, spread_append, append_assoc, he, tail, p] using hforall n n
  obtain ⟨B, hB⟩ := hfQ
  have hB1 : 1 ≤ B := by
    by_contra! hb'
    have he : B = 0 := by omega
    exact hB (hQmono (by omega) hp1)
  let m := Nat.findGreatest Q B
  have hmQ : Q m := Nat.findGreatest_spec (P := Q) (m := 1) (n := B) hB1 hp1
  have hmpos : 0 < m := Nat.le_findGreatest hB1 hp1
  have hm1 : ¬ Q (m + 1) := by
    intro hQ
    by_cases hmb : m + 1 ≤ B
    · have hh := Nat.le_findGreatest hmb hQ
      change m + 1 ≤ m at hh
      omega
    · exact hB (hQmono (by omega) hQ)
  let S := replicate m a ++ (tail ++ (q ++ s))
  have hsmallBoth : Both W j S := by
    intro e
    by_cases he : e = !a
    · exact he.symm ▸ hmQ
    · have hea : e = a := by cases a <;> cases e <;> simp_all
      rw [hea]
      by_cases hj0 : j = 0
      · simpa [Q, S, p, hj0, finish] using hmQ
      · have hj' : j + (h - j) = h := by omega
        obtain ⟨e, heq⟩ := finish_append_start j (h - j) (!a)
        rw [Bool.not_not, hj'] at heq
        have hmerged : Thick W (finish a j ++ tail) (q ++ s) := by
          change Thick W (finish a j ++ start (!a) (h - j)) (q ++ s)
          rw [heq]
          exact hboth e
        obtain ⟨k, hk⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        rw [hk, finish] at hmerged ⊢
        simpa only [S, append_assoc] using hmerged.merge_suffix hmpos
  obtain ⟨e, he⟩ := hmin j hjlt S hsmallBoth
  by_cases hea : e = a
  · rw [hea, finish] at he
    exact hm1 he.grow_fixed
  · have hea' : e = !a := (BinaryWord.eq_not_iff_ne _ _).2 hea
    rw [hea'] at he
    apply hnext
    refine ⟨a, he.shrink_suffix ?_⟩
    have hsub : replicate 1 a <+ replicate m a := replicate_sublist_iff.mpr (by simpa using Nat.succ_le_of_lt hmpos)
    have hj' : h + 1 - (j + 1) = h - j := by omega
    obtain ⟨k, hk⟩ : ∃ k, h - j = k + 1 := ⟨h - j - 1, by omega⟩
    have hpref : start (!a) k <+ tail := by
      obtain ⟨z, hz⟩ := start_snoc k (!a)
      change start (!a) k <+ start (!a) (h - j)
      rw [hk, hz]
      exact sublist_append_left _ _
    rw [hj', hk, start]
    have htotal := hsub.append (hpref.append (Sublist.refl (q ++ s)))
    simpa only [S, replicate_succ, replicate_zero, cons_append, nil_append] using htotal


/-- A first failure of simultaneous thick initial signs at length h can
be refined by a suffix to exclude all alternating point words of length h+1,
while preserving both thick initial signs at length h. -/
theorem exists_section_excluding_alternation (W : Language) {h : ℕ} (hpos : 0 < h)
    {s : List Bool} (hboth : Both W h s)
    (hfail : ∀ b, ¬ Thick W (finish b (h + 1)) s)
    (hmin : ∀ j < h, ∀ s, Both W j s → ∃ b, Thick W (finish b (j + 1)) s) :
    ∃ q, Both W h (q ++ s) ∧ ∀ b, ¬ W.word (finish b (h + 1) ++ (q ++ s)) := by
  obtain ⟨q, hq, hmax⟩ := exists_longest_suffix W h s hboth hfail
  exact ⟨q, hq, not_alternating_after_longest_suffix W hpos hq
    (fun q' hlt => hmax q' (fun he => by subst q'; exact (lt_irrefl _) hlt) hlt) hmin⟩


private theorem sublist_ofFn_of_strictMono {α : Type*} {n : ℕ} {l : List α}
    (w : Fin n → α) (g : Fin n → Fin l.length) (hg : StrictMono g)
    (he : ∀ i, w i = l[(g i).val]'(g i).isLt) : ofFn w <+ l := by
  induction n generalizing l with
  | zero => simp
  | succ n ih =>
    let p := (g 0).val + 1
    have hp : p ≤ l.length := Nat.succ_le_of_lt (g 0).isLt
    have hpg (i : Fin n) : p ≤ (g i.succ).val := Nat.succ_le_of_lt (hg (Fin.succ_pos i))
    let g' (i : Fin n) : Fin (l.drop p).length :=
      ⟨(g i.succ).val - p, by
        rw [List.length_drop]
        have := (g i.succ).isLt
        have := hpg i
        omega⟩
    have hg' : StrictMono g' := by
      intro i j hij
      have hlt : (g i.succ).val < (g j.succ).val := hg (by simpa using hij)
      have := hpg i
      have := hpg j
      change (g i.succ).val - p < (g j.succ).val - p
      omega
    have he' (i : Fin n) : w i.succ = (l.drop p)[(g' i).val]'(g' i).isLt := by
      rw [he, List.getElem_drop]
      have hi := hpg i
      congr 1
      change (g i.succ).val = p + ((g i.succ).val - p)
      omega
    have hfirst : [w 0] <+ l.take p := by
      apply singleton_sublist.mpr
      have h0 : (g 0).val < (l.take p).length := by
        rw [List.length_take]
        have := (g 0).isLt
        change (g 0).val < min ((g 0).val + 1) l.length
        omega
      have hm : (l.take p)[(g 0).val]'h0 ∈ l.take p := List.getElem_mem _
      rw [List.getElem_take] at hm
      simpa only [he 0] using hm
    have H := hfirst.append (ih (fun i => w i.succ) g' hg' he')
    simpa only [take_append_drop, ofFn_succ, singleton_append] using H

private theorem sign_succ (b : Bool) (i : ℕ) : RunProfiles.sign b (i + 1) = RunProfiles.sign (!b) i := by
  unfold RunProfiles.sign
  by_cases h : i % 2 = 0
  · have hn : (i + 1) % 2 ≠ 0 := by omega
    simp [h, hn]
  · have hn : (i + 1) % 2 = 0 := by omega
    simp [h, hn]

theorem start_eq_ofFn_sign (b : Bool) (h : ℕ) :
    start b h = ofFn (fun i : Fin h => RunProfiles.sign b i.val) := by
  induction h generalizing b with
  | zero => simp [start]
  | succ h ih =>
    rw [start, ofFn_succ, ih]
    simp only [Fin.val_zero, RunProfiles.sign, Nat.zero_mod, ite_true, Fin.val_succ]
    congr 1
    apply congrArg ofFn
    funext i
    exact (sign_succ b i.val).symm

theorem spread_start_eq_ofFn (b : Bool) (h N : ℕ) :
    spread N (start b h) = ofFn (fun i : Fin (h * N) => RunProfiles.sign b (i.val / N)) := by
  by_cases hN : N = 0
  · simp [hN]
  rw [start_eq_ofFn_sign, ofFn_mul]
  simp only [spread, List.flatMap, map_ofFn, ← ofFn_const]
  congr 1
  apply congrArg ofFn
  funext i
  apply congrArg ofFn
  funext j
  have hn : 0 < N := Nat.pos_of_ne_zero hN
  have he : (i.val * N + j.val) / N = i.val := by
    rw [Nat.mul_comm i.val N, Nat.add_comm, Nat.add_mul_div_left _ _ hn,
      Nat.div_eq_of_lt j.isLt, Nat.zero_add]
  simp [he]

/-- A word with at most h runs is a subword of the h alternating letters
starting with the same bit, after sufficiently many repetitions. -/
theorem sublist_of_spread_start {n h : ℕ} (w : BinaryWord.Word n) (hchanges : BinaryWord.changes w < h) :
    ofFn w <+ spread (n + 1) (start (w 0) h) := by
  rw [spread_start_eq_ofFn]
  let N := n + 1
  let g (i : Fin (n + 1)) : Fin (h * N) :=
    ⟨BinaryWord.runIndex w i * N + i.val, by
      have hi : BinaryWord.runIndex w i ≤ BinaryWord.changes w := by
        simpa using BinaryWord.runIndex_mono w (Fin.le_last i)
      have hbound := Nat.mul_le_mul_right N (show BinaryWord.runIndex w i + 1 ≤ h by omega)
      rw [Nat.add_mul, Nat.one_mul] at hbound
      have := i.isLt
      omega⟩
  refine sublist_ofFn_of_strictMono w
    (fun i => ⟨(g i).val, by simpa only [length_ofFn] using (g i).isLt⟩) ?_ ?_
  · intro i j hij
    have hx := Nat.mul_le_mul_right N (BinaryWord.runIndex_mono w hij.le)
    change BinaryWord.runIndex w i * N + i.val < BinaryWord.runIndex w j * N + j.val
    change i.val < j.val at hij
    omega
  · intro i
    simp only [List.getElem_ofFn]
    have he : (g i).val / (n + 1) = BinaryWord.runIndex w i := by
      change (BinaryWord.runIndex w i * (n + 1) + i.val) / (n + 1) = _
      rw [Nat.mul_comm (BinaryWord.runIndex w i) (n + 1), Nat.add_comm,
        Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt i.isLt, Nat.zero_add]
    rw [he]
    exact BinaryWord.runIndex_color w i

theorem exists_finish_eq_start (h : ℕ) (b : Bool) :
    ∃ a, start b h = finish a h := by
  simpa only [finish, nil_append, Nat.zero_add] using finish_append_start 0 h b

theorem ofFn_alternating_eq_start {n : ℕ} {w : BinaryWord.Word n}
    (haw : BinaryWord.alternating w) : ofFn w = start (w 0) (n + 1) := by
  rw [start_eq_ofFn_sign]
  congr 1
  apply BinaryWord.alternating_eq_of_first haw
  · intro i
    have hsign : RunProfiles.sign (w 0) i.succ.val =
        !(RunProfiles.sign (w 0) i.castSucc.val) := by
      change RunProfiles.sign (w 0) (i.val + 1) = _
      rw [sign_succ]
      simp only [Fin.val_castSucc, RunProfiles.sign]
      split <;> simp
    change RunProfiles.sign (w 0) i.castSucc.val ≠ RunProfiles.sign (w 0) i.succ.val
    rw [hsign]
    cases RunProfiles.sign (w 0) i.castSucc.val <;> decide
  · simp [RunProfiles.sign]

/-- In a longest suffix section the permitted words are exactly those
having fewer than h changes. -/
theorem word_iff_changes_lt (W : Language) {h : ℕ} {s : List Bool}
    (hboth : Both W h s) (hfail : ∀ b, ¬ W.word (finish b (h + 1) ++ s))
    {n : ℕ} (w : BinaryWord.Word n) :
    W.word (ofFn w ++ s) ↔ BinaryWord.changes w < h := by
  constructor
  · intro hw
    by_contra! hge
    obtain ⟨g, hg, _, hAlt⟩ := BinaryWord.exists_alternating_subword_through w hge 0
    have hs : ofFn (w ∘ g) <+ ofFn w := by
      apply sublist_ofFn_of_strictMono (g := fun i => ⟨(g i).val, by simp⟩)
      · exact hg
      · intro i; simp only [Function.comp_apply, List.getElem_ofFn, Fin.eta]
    have hW := W.close (hs.append (Sublist.refl s)) hw
    rw [ofFn_alternating_eq_start hAlt] at hW
    obtain ⟨b, hb⟩ := exists_finish_eq_start (h + 1) ((w ∘ g) 0)
    rw [hb] at hW
    exact hfail b hW
  · intro hw
    obtain ⟨b, hb⟩ := exists_finish_eq_start h (w 0)
    have hsub := sublist_of_spread_start w hw
    rw [hb] at hsub
    exact W.close (hsub.append (Sublist.refl s)) (hboth b (n + 1))


/-- The section required in Lemma 4.2, written as a hereditary language
with a frozen suffix. -/
theorem exists_section_iff_changes_lt (W : Language) {h : ℕ} (hpos : 0 < h)
    {s : List Bool} (hboth : Both W h s)
    (hfail : ∀ b, ¬ Thick W (finish b (h + 1)) s)
    (hmin : ∀ j < h, ∀ s, Both W j s → ∃ b, Thick W (finish b (j + 1)) s) :
    ∃ q, ∀ n (w : BinaryWord.Word n),
      W.word (ofFn w ++ (q ++ s)) ↔ BinaryWord.changes w < h := by
  obtain ⟨q, hqBoth, hqFail⟩ := exists_section_excluding_alternation W hpos hboth hfail hmin
  exact ⟨q, fun _ w => word_iff_changes_lt W hqBoth hqFail w⟩

end SuffixSections

end NIPOrders
