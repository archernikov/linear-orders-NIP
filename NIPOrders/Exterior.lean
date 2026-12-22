module

public import NIPOrders.Interleaving

/-!
# Removing the exterior conditions

The proof in Section 4.4 compares four rows of two sections. The two
within-section comparisons use the missing flip. The two cross-section
comparisons use the omitted alternations with the exterior signs fixed.
-/

namespace NIPOrders

@[expose] public section

section ActualBits

variable {X Z : Type*} {R : X → Z → Prop}

/-- An actual zero gives a proper reverse difference between the traces. -/
theorem actualBit_false_iff {x y : X} :
    ActualBit R x y false ↔ ¬ ∀ c, R y c → R x c := by
  classical
  simp [ActualBit, not_forall, and_comm]

/-- An actual one gives a proper positive difference between the traces. -/
theorem actualBit_true_iff {x y : X} :
    ActualBit R x y true ↔ ¬ ∀ c, R x c → R y c := by
  classical
  simp [ActualBit, not_forall, not_imp]

/-- Strict inclusion means there is an actual zero but no actual one. -/
theorem strictTraceInclusion_iff_actual {x y : X} :
    StrictTraceInclusion R x y ↔ ActualBit R x y false ∧ ¬ ActualBit R x y true := by
  classical
  rw [StrictTraceInclusion, actualBit_false_iff, actualBit_true_iff, not_not, and_comm]

/-- A strict bit for the first pair and an allowed bit of the same sign
for the second pair give an actual bit for the outer pair. This is the
comparison rule at the start of Section 5. -/
theorem actual_of_strict_and_allowed {x y z : X} {e : Bool}
    (hstrict : if e then StrictTraceInclusion R y x else StrictTraceInclusion R x y)
    (hallow : if e then ¬ StrictTraceInclusion R y z else ¬ StrictTraceInclusion R z y) :
    ActualBit R x z e := by
  classical
  cases e
  · simp only [Bool.false_eq_true, ite_false] at hstrict hallow
    rw [actualBit_false_iff]
    intro h
    exact hallow ⟨fun c hc => hstrict.1 _ (h _ hc),
      fun hyz => hstrict.2 (fun c hc => h _ (hyz _ hc))⟩
  · simp only [ite_true] at hstrict hallow
    rw [actualBit_true_iff]
    intro h
    exact hallow ⟨fun c hc => h _ (hstrict.1 _ hc),
      fun hzy => hstrict.2 (fun c hc => hzy _ (h _ hc))⟩

end ActualBits

section Exterior

variable {I X : Type*} {Z : I → Type*} {R : ∀ i, X → Z i → Prop}
variable {independent : X → X → Prop} {V : (I → Bool) → Prop}

/-- On independent pairs there is a difference at every position, and a word
made of actual differences is a direction. -/
structure WordTransfer (R : ∀ i, X → Z i → Prop)
    (independent : X → X → Prop) (V : (I → Bool) → Prop) : Prop where
  differs : ∀ ⦃x y⦄, independent x y → ∀ i, ∃ e, ActualBit (R i) x y e
  transfer : ∀ ⦃x y word⦄, independent x y → (∀ i, ActualBit (R i) x y (word i)) → V word

/-- Every partial assignment of actual bits on an independent pair
extends to a direction. -/
theorem WordTransfer.extend_actual_bits
    (htransfer : WordTransfer R independent V) {x y : X} (hind : independent x y)
    (S : I → Prop) (w : I → Bool) (hw : ∀ i, S i → ActualBit (R i) x y (w i)) :
    ∃ v, V v ∧ ∀ i, S i → v i = w i := by
  classical
  choose t ht using htransfer.differs hind
  let v (i : I) := if S i then w i else t i
  refine ⟨v, htransfer.transfer hind ?_, fun i hi => by simp [v, hi]⟩
  intro i
  by_cases hi : S i
  · simpa [v, hi] using hw i hi
  · simpa [v, hi] using ht i

/-- Moving the first row with its anchor difference fixed converts the
allowed bits at the other positions to actual bits. Thus the prescribed
word on those positions and the anchor extends to a direction. -/
theorem exists_direction_of_anchored_movement
    (htransfer : WordTransfer R independent V)
    {x y x' : X} {g : I} (hind : independent x' y)
    (S : I → Prop) (w : I → Bool)
    (hanchor : ActualBit (R g) x' y (w g))
    (hmove : ∀ i, S i → i ≠ g →
      if w i then StrictTraceInclusion (R i) x x' else StrictTraceInclusion (R i) x' x)
    (hallowed : ∀ i, S i → i ≠ g →
      if w i then ¬ StrictTraceInclusion (R i) x y else ¬ StrictTraceInclusion (R i) y x) :
    ∃ v, V v ∧ ∀ i, S i ∨ i = g → v i = w i := by
  classical
  apply htransfer.extend_actual_bits hind
  intro i hi
  by_cases hg : i = g
  · exact hg ▸ hanchor
  · have hs : S i := hi.resolve_right hg
    exact actual_of_strict_and_allowed (hmove i hs hg) (hallowed i hs hg)

/-- Rows in the same section are strictly ordered when the prescribed flip
is missing. The set `rest` represents the other positions of the list. -/
theorem section_strict_of_missing_flip
    (htransfer : WordTransfer R independent V)
    {g : I} {x y : X} (hind : independent x y)
    (rest : I → Prop) (hg : ¬ rest g) (w : I → Bool)
    (hbits : ∀ i, rest i → ActualBit (R i) x y (w i))
    (hmissing : ∀ v, V v → v g = false → (∀ i, rest i → v i = w i) → False) :
    StrictTraceInclusion (R g) y x := by
  classical
  have hzero : ¬ ActualBit (R g) x y false := by
    intro hact
    let S := fun i => i = g ∨ rest i
    let u := fun i => if i = g then false else w i
    have hu : ∀ i, S i → ActualBit (R i) x y (u i) := by
      intro i hi
      rcases hi with rfl | hi
      · simpa [u] using hact
      · have hne : i ≠ g := fun he => hg (he ▸ hi)
        simpa [u, hne] using hbits i hi
    obtain ⟨v, hv, hpres⟩ := htransfer.extend_actual_bits hind S u hu
    refine hmissing v hv ?_ ?_
    · simpa [u] using hpres g (Or.inl rfl)
    · intro i hi
      have hne : i ≠ g := fun he => hg (he ▸ hi)
      simpa [u, hne] using hpres i (Or.inr hi)
  obtain ⟨e, he⟩ := htransfer.differs hind g
  cases e
  · exact (hzero he).elim
  · exact ⟨Classical.not_not.mp (hzero ∘ actualBit_false_iff.mpr), actualBit_true_iff.mp he⟩

/-- In the cross comparison, a failure of inclusion supplies the bit at the
remaining position and completes the forbidden alternating direction. -/
theorem section_cross_inclusion_of_omitted_alternation
    (htransfer : WordTransfer R independent V)
    {g : I} {x y : X} (hind : independent x y)
    (A H : I → Prop) (hgA : ¬ A g) (hgH : ¬ H g)
    (hdisjoint : ∀ i, A i → ¬ H i)
    (w s : I → Bool)
    (hA : ∀ i, A i → ActualBit (R i) x y (w i))
    (hH : ∀ i, H i → ActualBit (R i) x y (s i))
    (homit : ∀ v, V v → v g = true → (∀ i, A i → v i = w i) →
      (∀ i, H i → v i = s i) → False) :
    ∀ c, R g x c → R g y c := by
  classical
  have hone : ¬ ActualBit (R g) x y true := by
    intro hact
    let S := fun i => i = g ∨ A i ∨ H i
    let u := fun i => if i = g then true else if A i then w i else s i
    have hneA {i} (hi : A i) : i ≠ g := fun he => hgA (he ▸ hi)
    have hneH {i} (hi : H i) : i ≠ g := fun he => hgH (he ▸ hi)
    have hnA {i} (hi : H i) : ¬ A i := fun hai => hdisjoint i hai hi
    have hu : ∀ i, S i → ActualBit (R i) x y (u i) := by
      intro i hi
      rcases hi with rfl | hi | hi
      · simpa [u] using hact
      · simpa [u, hneA hi, hi] using hA i hi
      · simpa [u, hneH hi, hnA hi] using hH i hi
    obtain ⟨v, hv, hpres⟩ := htransfer.extend_actual_bits hind S u hu
    refine homit v hv ?_ ?_ ?_
    · simpa [u] using hpres g (Or.inl rfl)
    · intro i hi
      simpa [u, hneA hi, hi] using hpres i (Or.inr (Or.inl hi))
    · intro i hi
      simpa [u, hneH hi, hnA hi] using hpres i (Or.inr (Or.inr hi))
  exact Classical.not_not.mp (hone ∘ actualBit_true_iff.mpr)

/-- The two strict comparisons and two trace inclusions in Section 4.4
create a cycle of strict inclusions. -/
theorem no_section_trace_cycle {g : I} {y z : Bool → X}
    (hwithin : ∀ ε, StrictTraceInclusion (R g) (z ε) (y ε))
    (hcross : ∀ ε c, R g (y (!ε)) c → R g (z ε) c) :
    False := by
  have hstep (ε : Bool) : StrictTraceInclusion (R g) (y (!ε)) (y ε) :=
    ⟨fun c hc => (hwithin ε).1 _ (hcross ε _ hc),
      fun h => (hwithin ε).2 (fun c hc => hcross ε _ (h _ hc))⟩
  exact irrefl (y false) (_root_.trans (hstep true) (hstep false))

/-- The trace-inclusion cycle removes the exterior conditions. The data
`actualWithin`, `actualCrossA`, and `actualCrossH` record the differences
provided by the common columns in the two sections. The forbidden partial
directions express the missing flip and the excluded alternating words. -/
theorem contradiction_of_missing_section_flip
    (htransfer : WordTransfer R independent V)
    {g : I} {y z : Bool → X} (rest A H : I → Prop)
    (hg : ¬ rest g) (hArest : ∀ i, A i → rest i) (hgH : ¬ H g)
    (hdisjoint : ∀ i, A i → ¬ H i)
    (w : I → Bool) (s : Bool → I → Bool)
    (hindWithin : ∀ ε, independent (y ε) (z ε))
    (hindCross : ∀ ε, independent (y (!ε)) (z ε))
    (actualWithin : ∀ ε i, rest i → ActualBit (R i) (y ε) (z ε) (w i))
    (actualCrossA : ∀ ε i, A i → ActualBit (R i) (y (!ε)) (z ε) (w i))
    (actualCrossH : ∀ ε i, H i → ActualBit (R i) (y (!ε)) (z ε) (s (!ε) i))
    (hmissing : ∀ v, V v → v g = false → (∀ i, rest i → v i = w i) → False)
    (homit : ∀ ε v, V v → v g = true → (∀ i, A i → v i = w i) →
      (∀ i, H i → v i = s ε i) → False) :
    False := by
  apply no_section_trace_cycle (g := g) (y := y) (z := z)
  · intro ε
    exact section_strict_of_missing_flip htransfer (hindWithin ε) rest hg w
      (actualWithin ε) hmissing
  · intro ε
    exact section_cross_inclusion_of_omitted_alternation htransfer (hindCross ε) A H
      (fun ha => hg (hArest _ ha)) hgH hdisjoint w (s (!ε))
      (actualCrossA ε) (actualCrossH ε) (homit (!ε))

/-- The actual bits in the four comparisons come from the columns of the
two sections. At the selected and exterior positions those columns agree.
The two sections have opposite exterior words. -/
theorem contradiction_of_common_columns
    (htransfer : WordTransfer R independent V)
    {g : I} {y z : Bool → X} (rest A H : I → Prop)
    (hg : ¬ rest g) (hArest : ∀ i, A i → rest i) (hgH : ¬ H g)
    (hdisjoint : ∀ i, A i → ¬ H i)
    (w : I → Bool) (s : Bool → I → Bool) (c : Bool → ∀ i, Z i)
    (hindWithin : ∀ ε, independent (y ε) (z ε))
    (hindCross : ∀ ε, independent (y (!ε)) (z ε))
    (hcommon : ∀ ε i, A i ∨ H i → c ε i = c (!ε) i)
    (hY : ∀ ε i, rest i → (R i (y ε) (c ε i) ↔ w i = true))
    (hZ : ∀ ε i, rest i → (R i (z ε) (c ε i) ↔ w i = false))
    (hYext : ∀ ε i, H i → (R i (y ε) (c ε i) ↔ s ε i = true))
    (hZext : ∀ ε i, H i → (R i (z ε) (c ε i) ↔ s ε i = true))
    (hext : ∀ ε i, H i → s ε i = !s (!ε) i)
    (hmissing : ∀ v, V v → v g = false → (∀ i, rest i → v i = w i) → False)
    (homit : ∀ ε v, V v → v g = true → (∀ i, A i → v i = w i) →
      (∀ i, H i → v i = s ε i) → False) :
    False := by
  apply contradiction_of_missing_section_flip htransfer rest A H hg hArest hgH
    hdisjoint w s hindWithin hindCross ?_ ?_ ?_ hmissing homit
  · intro ε i hi
    exact ⟨c ε i, hY ε i hi, hZ ε i hi⟩
  · intro ε i hi
    refine ⟨c (!ε) i, hY (!ε) i (hArest i hi), ?_⟩
    rw [← hcommon ε i (Or.inl hi)]
    exact hZ ε i (hArest i hi)
  · intro ε i hi
    refine ⟨c (!ε) i, hYext (!ε) i hi, ?_⟩
    rw [← hcommon ε i (Or.inr hi)]
    simpa [hext ε i hi] using hZext ε i hi

end Exterior

end
end NIPOrders
