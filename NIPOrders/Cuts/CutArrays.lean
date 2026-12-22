module

public import NIPOrders.Cuts.Lists

/-!
# Independent cuts on rational sequences

From a single diagonal with a cut through the middle of every list,
mutual indiscernibility gives any finite restriction of any tuple of
cuts, with the same orientations. Countable saturation realizes the
whole prescription on the given rational sequences.
-/

@[expose] public section
namespace NIPOrders.Cuts
open BinaryWord Function Set
universe u
variable {X : Type u} [Graph X] {I J : Type} {R : X → X → Prop}
  {s : Stage I R} {t : Stage J R} {d n k : ℕ}

/-- The orientations are fixed before specifying any cuts. A row of
the original system realizes the whole tuple of cuts simultaneously. -/
def IndependentCuts (P : X → Prop) (R : X → X → Prop) (C : Fin k → ℚ → X) :=
  ∃ b : Fin k → Bool, ∀ U : Fin k → Set ℚ, (∀ i, IsLowerSet (U i)) →
    ∃ x, P x ∧ ∀ i z, R x (C i z) ↔ (z ∈ U i ↔ b i = false)

variable [Saturated X] [Nonempty X] {C : Fin k → ℚ → X}

/-- A common orientation at a pair of separated infinite intervals
suffices. The finite sample of each interval may be chosen independently. -/
theorem Mutual.independent (hm : Mutual s.base univ C) {x : X} (hx : s.sys.row x)
    {b : Fin k → Bool} {l r : ℕ → ℚ} (hl : StrictMono l) (hr : StrictMono r)
    (hlr : Earlier l r)
    (left : ∀ i j, R x (C i (l j)) ↔ b i = false)
    (right : ∀ i j, R x (C i (r j)) ↔ b i = true) :
    IndependentCuts s.sys.row R C := by
  classical
  refine ⟨b, fun U hu => ?_⟩
  let P (z : ℚ) (y : X) := s.sys.row y ∧ ∀ i, R y (C i z) ↔ (z ∈ U i ↔ b i = false)
  have e := s.base.le_add C
  have hc := (s.base.add C).contains_array C |>.mp (s.base.contains_add C)
  have hd (z) : TD (s.base.add C) (P z) := by
    refine (s.reg.row.mono e).and (TD.all fun i => D.td (D.iff ?_ (D.const _ _)))
    exact (s.test.mono e).comp ((Sub.refl _).pair
      (Sub.const (((s.base.add C).contains_array _).mp (hc i) z)))
  have fp : FIP P := by
    intro t
    let g := (t.orderIsoOfFin rfl).symm
    let f (i : Fin k) (u : ↥t) :=
      if u.val ∈ U i then l (g u).val else r (g u).val
    have mono (i) : StrictMono (f i) := by
      intro u v h
      have hg : (g u).val < (g v).val := g.strictMono h
      unfold f
      split_ifs with h₁ h₂ h₃
      · exact hl hg
      · exact hlr _ _
      · exact (h₁ (hu i (show u.val ≤ v.val from le_of_lt h) h₃)).elim
      · exact hr hg
    have hsame : Same s.base (fun i => C i ∘ f i) (fun i => C i ∘ (Subtype.val : ↥t → ℚ)) :=
      hm (fun _ _ => trivial) (fun _ _ => trivial) (fun i _ _ => (mono i).lt_iff_lt)
    obtain ⟨y, he⟩ := hsame.extendLeft x
    refine ⟨y, fun z hz => ⟨(he.left.td s.reg.row).mp hx, fun i => ?_⟩⟩
    let u : ↥t := ⟨z, hz⟩
    have hrel : R x (C i (f i u)) ↔ R y (C i z) :=
      he.apply (s.test.comp ((Sub.fst _).pair (((Sub.snd _).idx i).idx u)))
    apply hrel.symm.trans
    by_cases h : z ∈ U i
    · simpa [f, u, h] using left i (g u).val
    · simpa [f, u, h] using right i (g u).val
  obtain ⟨y, hy⟩ := TD.realize hd fp
  exact ⟨y, (hy 0).1, fun i z => (hy z).2 i⟩

/-- The independent cuts assertion in Theorem 4.1(3). -/
theorem Threshold.independent [Finite I] (ht : Threshold R d) (s : Stage I R)
    (a : Fin (d + 1) → I) :
    ∃ C : Fin (d + 1) → ℚ → X, Mutual s.base univ C ∧
      (∀ i z, s.sys.col (a i) (C i z)) ∧ IndependentCuts s.sys.row R C := by
  have hs : FreeSigns s a (Empty.elim : Empty → I) Empty.elim := .inl inferInstance
  obtain ⟨z, C, hm, h⟩ := hs.extract_tables ht (fun i => i.elim)
  obtain ⟨τ, hτ, _⟩ := ordered_streams (show (0 : ℚ) < 1 from zero_lt_one)
  let p : Fin (d + 1) → Fin 1 → Fin 3 := fun _ _ => 1
  have hp (i) : StrictMono (p i) := fun _ _ hij => by omega
  obtain ⟨w, b, g, hg, he⟩ := h.bands hτ s.reg s.test false hp
  have hC : Mutual s.base univ C := hm.base_mono (s.base.le_add z)
  exact ⟨C, hC, h.col, hC.independent (s := s) (b := b) (hg.1 0).1
    (hτ.grows 0) (hτ.grows 2) (hτ.before (by decide))
    (fun i j => (he j).2 i 0 0 (by decide))
    (fun i j => (he j).1 i 0 2 (by decide))⟩

end NIPOrders.Cuts
