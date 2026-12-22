module

public import NIPOrders.Local.Patterns

/-! # Reducing to a binary relation on the rows -/
@[expose] public section
namespace NIPOrders.Local
open Function Set
universe u v
variable {X : Type u} {Y : Type v} {d : ℕ} {R : X → Y → Prop}

private theorem increasing_pair {p q : Fin d} (e : p.val + 1 = q.val)
    {N : ℕ} {i j : Fin N} (h : i < j) :
    StrictMono (replaceTwo p q (fun t => if t < p then t.val else t.val + N)
      (p.val + i.val) (p.val + j.val)) := by
  intro a b hab
  simp only [replaceTwo]
  split_ifs <;> omega

/-- The common trace family on increasing sublists of a half-graph
contains all initial segments and omits a trace by NIP. -/
theorem constant_traces {a : ℕ → X} {b : ℕ → Y} (h : ∀ i j, R (a i) (b j) ↔ i < j)
    (hn : ¬ Shatters (fun y x => R x y) d) :
    ∃ (x : ℕ → X) (P : Set (Finset (Fin d))),
      (∀ t : Fin d → ℕ, StrictMono t → ∀ s, traceAt R (x ∘ t) s ↔ s ∈ P) ∧
        (∀ n, initial d n ∈ P) ∧ ∃ s, s ∉ P := by
  classical
  let color (t : Fin d → ℕ) := {s | traceAt R (a ∘ t) s}
  obtain ⟨g, P, hg, he⟩ := infiniteRamsey_increasing d color
  have eq (t : Fin d → ℕ) (ht : StrictMono t) (s) :
      traceAt R ((a ∘ g) ∘ t) s ↔ s ∈ P :=
    Set.ext_iff.mp (he t ht) s
  have ht : StrictMono (Fin.val : Fin d → ℕ) := fun _ _ h => h
  refine ⟨a ∘ g, P, eq, fun n => (eq _ ht _).mp ?_, ?_⟩
  · refine ⟨b (g n), fun i => ?_⟩
    simp only [comp_apply, h, mem_initial, hg.lt_iff_lt]
  · by_contra! hall
    refine hn ⟨a ∘ g ∘ Fin.val, fun s => ?_⟩
    obtain ⟨y, hy⟩ := (eq _ ht _).mpr (hall s.toFinset)
    exact ⟨y, fun i => (hy i).trans (Set.mem_toFinset)⟩

/-- The positions and prescription are fixed independently of the length.
Only the finitely many surrounding rows may still depend on it. -/
theorem finite_tests {a : ℕ → X} {b : ℕ → Y} (h : ∀ i j, R (a i) (b j) ↔ i < j)
    (hn : ¬ Shatters (fun y x => R x y) d) :
    ∃ (s : Finset (Fin d)) (p q : Fin d), ∀ N, ∃ (c : Fin d → X) (z : Fin N → X),
      ∀ i j, testPair R s p q c (z i) (z j) ↔ i < j := by
  obtain ⟨x, P, he, hi, hm⟩ := constant_traces h hn
  obtain ⟨s, p, q, e, hp, hq, hno, hyes⟩ := adjacent P hi hm
  refine ⟨s, p, q, fun N => ?_⟩
  let f (t : Fin d) := if t < p then t.val else t.val + N
  let g (i : Fin N) := p.val + i.val
  let c := x ∘ f
  let z := x ∘ g
  have good (i j : Fin N) (hij : i < j) (w) :
      traceAt R (replaceTwo p q c (z i) (z j)) w ↔ w ∈ P := by
    have eq : replaceTwo p q c (z i) (z j) =
        x ∘ replaceTwo p q f (g i) (g j) := by
      funext t
      unfold replaceTwo
      simp only [comp_apply, c, z]
      split_ifs <;> rfl
    rw [eq]
    exact he _ (increasing_pair e hij) _
  refine ⟨c, z, fun i j => ⟨fun h' => ?_, fun hij => (good i j hij _).mpr hyes⟩⟩
  rcases lt_trichotomy i j with hij|rfl|hji
  · exact hij
  · exact (testPair.irrefl (by omega) h').elim
  · exact (hno ((good j i hji _).mp (testPair.reverse hp hq h'))).elim

end NIPOrders.Local
