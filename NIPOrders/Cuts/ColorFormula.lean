module

public import NIPOrders.Cuts.Movement

/-!
# Definable neighbourhoods of the two endpoint types

The movement condition involves only finitely many prescriptions. Write
it as a formula in the two endpoints and the row. Separation of disjoint
type-definable sets then enlarges the product of the endpoint types to a
definable rectangle on which every edge still has a color.
-/

@[expose] public section
namespace NIPOrders.Cuts
open Function Set TraceComparison
universe u
variable {X : Type u} [Graph X] {A : Base X}
  {R : X → X → Prop} {I : Type} {n m : ℕ} {s : Stage I R}
  {c : Fin (n + 1) → X} {z v : X}

/-- A definable relation containing a product of two type-definable sets
also contains a product of definable neighbourhoods. -/
theorem TD.rectangle [Nonempty X] [Saturated X] {P Q : X → Prop} (hp : TD A P)
    (hq : TD A Q) (hr : D₂ A R) (h : ∀ x y, P x → Q y → R x y) :
    ∃ U V, D A U ∧ D A V ∧ (∀ x, P x → U x) ∧ (∀ y, Q y → V y) ∧
      ∀ x y, U x → V y → R x y := by
  have bad : TD A (fun x => ∃ y, Q y ∧ ¬ R x y) :=
    TD.ex (F := fun x y => Q y ∧ ¬ R x y) ((hq.comp (Sub.snd _)).and hr.not.td)
  obtain ⟨U, hu, hpu, hu'⟩ := hp.separate bad (by
    rintro x hx ⟨y, hy, hn⟩
    exact hn (h x y hx hy))
  let V (y : X) := ∀ x, U x → R x y
  have hv : D A V :=
    D.allBlock (F := fun y x => U x → R x y)
      ((hu.comp (Sub.snd _)).imp (D₂.swap hr))
  exact ⟨U, V, hu, hv, hpu, fun y hy x hx =>
    Classical.byContradiction fun hn => hu' x ⟨y, hy, hn⟩ hx, fun x y hx hy => hy x hx⟩

namespace Frame
variable (F : Frame s n m)

/-- An endpoint that cannot distinguish equivalent rows. -/
def Good (z : X) := ∀ p : X × X, F.L.eqv p.1 p.2 → (R p.1 z ↔ R p.2 z)

theorem good_d [Nonempty X] : D s.base F.Good := by
  have t : Sub s.base (fun t : X × (X × X) => t) := Sub.refl _
  exact D.allBlock (F := fun z (p : X × X) => F.L.eqv p.1 p.2 → (R p.1 z ↔ R p.2 z))
    ((F.L.defined.comp t.second).imp ((s.test.comp (t.second.first.pair t.first)).iff
      (s.test.comp (t.second.second.pair t.first))))

/-- The movement condition with the row domain written explicitly. -/
def Mobile (c : Fin (n + 1) → X) (i : Fin (n + 1)) (z v a : X) :=
  ∀ (H : Finset (Fin (n + 4))) (bits : Fin (n + 4) → Bool), H.card ≤ n + 2 →
    ∃ y, F.L.dom y ∧ Ends R z v y ∧
      (∀ g ∈ H, Retain R (F.C g) (bits g) a y) ∧
      ∀ j ∈ Finset.univ.erase i, fixedPosition j ∈ H →
        (R y (c j) ↔ bits (fixedPosition j) = true)

theorem mobile_d [Nonempty X] (c : Fin (n + 1) → X) (i : Fin (n + 1)) :
    D (s.base.add c) (fun t : (X × X) × X => F.Mobile c i t.1.1 t.1.2 t.2) := by
  let A := s.base.add c
  have e := s.base.le_add c
  have hr := s.test.mono e
  have hm := (Base.contains_array _ _).mp (s.base.contains_add c)
  have t : Sub A (fun t : ((X × X) × X) × X => t) := Sub.refl _
  unfold Mobile
  refine D.all fun H => D.all fun bits => D.guard ?_ _
  refine D.ex (F := fun (p : (X × X) × X) y =>
    F.L.dom y ∧ Ends R p.1.1 p.1.2 y ∧
      (∀ g ∈ H, Retain R (F.C g) (bits g) p.2 y) ∧
      ∀ j ∈ Finset.univ.erase i, fixedPosition j ∈ H →
        (R y (c j) ↔ bits (fixedPosition j) = true)) ?_
  refine ((F.L.rows.mono e).comp t.second).and (D.and ?_ (D.and ?_ ?_))
  · exact (hr.comp (t.second.pair t.first.first.first)).not.and
      (hr.comp (t.second.pair t.first.first.second))
  · exact D.allFinset H fun g _ =>
      (Retain.d hr ((F.defined g).mono e) (bits g)).comp (t.first.second.pair t.second)
  · exact D.allFinset _ fun j _ =>
      ((hr.comp (t.second.pair (Sub.const (hm j)))).iff (D.const _ _)).guard _

variable (hc : F.Fixed c)

theorem mobile_iff (i : Fin (n + 1)) (a : F.Row) :
    F.Mobile c i z v a.val ↔ (F.comparison hc).CanMove z v (Finset.univ.erase i) a := by
  refine forall_congr' fun H => forall_congr' fun w => imp_congr_right fun _ => ?_
  constructor
  · rintro ⟨y, hy, hend, hr, ha⟩
    let b : F.Row := ⟨y, hy⟩
    refine ⟨b, (F.endpoints hc b).mpr hend, fun g hg => (F.retains hc g _ a b).mpr (hr g hg),
      fun j hj h => (F.answer hc b (c j) _).mpr (ha j hj h)⟩
  · rintro ⟨b, hend, hr, ha⟩
    exact ⟨b.val, b.property, (F.endpoints hc b).mp hend,
      fun g hg => (F.retains hc g _ a b).mp (hr g hg),
      fun j hj h => (F.answer hc b (c j) _).mp (ha j hj h)⟩

def Colored (hc : F.Fixed c) (z v : X) :=
  ∃ i a, (F.comparison hc).ColoredWitness sectionWord i z v a

theorem colored_d [Nonempty X] : D₂ (s.base.add c) (F.Colored hc) := by
  let p (i : Fin (n + 1)) (t : X × X) (a : X) :=
    F.L.dom a ∧ (SectionAt R c a ∧ Ends R t.1 t.2 a) ∧ F.Mobile c i t.1 t.2 a
  have e := s.base.le_add c
  have hr := s.test.mono e
  have t : Sub (s.base.add c) (fun t : (X × X) × X => t) := Sub.refl _
  have hp (i) : D (s.base.add c) (fun y => ∃ a, p i y a) :=
    D.ex (F := p i) (((F.L.rows.mono e).comp t.second).and
      ((((sectionAt_d hr n).comp ((Sub.const (s.base.contains_add c)).pair t.second)).and
        ((hr.comp (t.second.pair t.first.first)).not.and
          (hr.comp (t.second.pair t.first.second)))).and (F.mobile_d c i)))
  apply (D.any hp).of_iff
  intro y
  constructor
  · rintro ⟨i, a, ha, hw, hm⟩
    let b : F.Row := ⟨a, ha⟩
    exact ⟨i, b, (F.witness hc b).mpr hw, (F.mobile_iff hc i b).mp hm⟩
  · rintro ⟨i, b, hw, hm⟩
    exact ⟨i, b.val, b.property, (F.witness hc b).mp hw, (F.mobile_iff hc i b).mpr hm⟩

end Frame
end NIPOrders.Cuts
