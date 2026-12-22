module

public import NIPOrders.Ramsey
public import NIPOrders.Local.Definability

/-!
# An adjacent interchange detected by a finite trace

Thin the rows of a half-graph so that the possible column traces on
increasing lists of the chosen length are constant. All initial segments
occur. A missing trace minimizing the sum of its indices becomes possible
after moving a single positive answer one step to the left.
-/

@[expose] public section
namespace NIPOrders.Local
open Function Set
universe u v
variable {X : Type u} {Y : Type v} {d : ℕ}

def initial (d n : ℕ) : Finset (Fin d) := Finset.univ.filter fun i => i.val < n

@[simp] theorem mem_initial {i : Fin d} {n : ℕ} : i ∈ initial d n ↔ i.val < n := by
  simp [initial]

private theorem initial_of_closed (S : Finset (Fin d))
    (h : ∀ p q : Fin d, p.val + 1 = q.val → q ∈ S → p ∈ S) :
    ∃ n, S = initial d n := by
  have down (p q : Fin d) (hle : p ≤ q) (hq : q ∈ S) : p ∈ S := by
    suffices ∀ n : ℕ, q.val = p.val + n → q ∈ S → p ∈ S from
      this (q.val - p.val) (by omega) hq
    clear hle hq
    intro n
    induction n generalizing q with
    | zero =>
      intro e
      rw [show q = p from Fin.ext (by omega : q.val = p.val)]
      exact id
    | succ n ih =>
      intro e he
      let r : Fin d := ⟨p.val + n, by omega⟩
      exact ih r rfl (h r q e.symm he)
  by_cases hs : S.Nonempty
  · refine ⟨(S.max' hs).val + 1, ?_⟩
    ext i
    rw [mem_initial, Nat.lt_succ_iff]
    exact ⟨fun h => S.le_max' i h, fun h => down _ _ h (S.max'_mem hs)⟩
  · exact ⟨0, by ext i; simp [show i ∉ S from fun hi => hs ⟨i, hi⟩]⟩

theorem adjacent (P : Set (Finset (Fin d))) (hi : ∀ n, initial d n ∈ P)
    (hm : ∃ s, s ∉ P) :
    ∃ (s : Finset (Fin d)) (p q : Fin d), p.val + 1 = q.val ∧ p ∉ s ∧ q ∈ s ∧
      s ∉ P ∧ insert p (s.erase q) ∈ P := by
  classical
  let W := Finset.univ.filter fun s => s ∉ P
  let weight (s : Finset (Fin d)) := ∑ i ∈ s, i.val
  obtain ⟨s, hs, hmin⟩ := W.exists_min_image weight (by simpa [W, Finset.Nonempty] using hm)
  have hs' := (Finset.mem_filter.mp hs).2
  have hall : ∃ p q : Fin d, p.val + 1 = q.val ∧ p ∉ s ∧ q ∈ s := by
    by_contra hn
    obtain ⟨n, rfl⟩ := initial_of_closed s (fun p q e hq =>
      Classical.byContradiction fun hp => hn ⟨p, q, e, hp, hq⟩)
    exact hs' (hi n)
  obtain ⟨p, q, e, hp, hq⟩ := hall
  refine ⟨s, p, q, e, hp, hq, hs', ?_⟩
  by_contra hn
  have hle := hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
  unfold weight at hle
  rw [Finset.sum_insert (by simp [hp]), ← Finset.add_sum_erase s Fin.val hq] at hle
  omega

def traceAt (R : X → Y → Prop) (x : Fin d → X) (s : Finset (Fin d)) :=
  ∃ y, ∀ i, R (x i) y ↔ i ∈ s

def replaceTwo (p q : Fin d) (c : Fin d → X) (x y : X) (i : Fin d) :=
  if i = p then x else if i = q then y else c i

def testPair (R : X → Y → Prop) (s : Finset (Fin d)) (p q : Fin d)
    (c : Fin d → X) (x y : X) :=
  traceAt R (replaceTwo p q c x y) (insert p (s.erase q))

theorem testPair.reverse {R : X → Y → Prop} {s : Finset (Fin d)} {p q : Fin d}
    {c : Fin d → X} {x y : X} (hp : p ∉ s) (hq : q ∈ s) (h : testPair R s p q c y x) :
    traceAt R (replaceTwo p q c x y) s := by
  obtain ⟨z, hz⟩ := h
  have hne : q ≠ p := fun e => hp (e ▸ hq)
  refine ⟨z, fun i => ?_⟩
  by_cases hi : i = p
  · subst i; simpa [replaceTwo, hne, hp] using hz q
  by_cases hj : i = q
  · subst i; simpa [replaceTwo, hne, hq] using hz p
  simpa [replaceTwo, hi, hj] using hz i

theorem testPair.irrefl {R : X → Y → Prop} {s : Finset (Fin d)} {p q : Fin d}
    {c : Fin d → X} {x : X} (hne : q ≠ p) : ¬ testPair R s p q c x x := by
  rintro ⟨z, hz⟩
  have h : R x z := by simpa [replaceTwo] using hz p
  simpa [replaceTwo, hne, h] using hz q

end NIPOrders.Local
