module

public import NIPOrders.Statement
public import Mathlib.Data.Fintype.EquivFin

/-! The quotient in the definition of an interpreted linear order. -/

namespace NIPOrders
@[expose] public section

universe u
variable {X : Type u} {D : Set X} {r : X → X → Prop}

/-- The equivalence relation associated with a linear quasi-order. -/
def LinearQuasiOrderOn.toSetoid (h : LinearQuasiOrderOn D r) : Setoid ↥D where
  r a b := r a.val b.val ∧ r b.val a.val
  iseqv := {
    refl := fun a => ⟨h.refl a.property, h.refl a.property⟩
    symm := fun hab => ⟨hab.2, hab.1⟩
    trans := fun {a b c} hab hbc =>
      ⟨h.trans a.property b.property c.property hab.1 hbc.1,
        h.trans c.property b.property a.property hbc.2 hab.2⟩ }

/-- The domain of the interpreted order. -/
abbrev LinearQuasiOrderOn.OrderQuotient (h : LinearQuasiOrderOn D r) :=
  Quotient h.toSetoid

/-- The order on the quotient, induced by the quasi-order on representatives. -/
def LinearQuasiOrderOn.quotientLE (h : LinearQuasiOrderOn D r) (a b : h.OrderQuotient) : Prop :=
  Quotient.liftOn₂ a b (fun x y => r x.val y.val) (by
    intro a b c d hac hbd
    change (r a.val c.val ∧ r c.val a.val) at hac
    change (r b.val d.val ∧ r d.val b.val) at hbd
    apply propext
    constructor
    · intro hab
      exact h.trans c.property b.property d.property
        (h.trans c.property a.property b.property hac.2 hab) hbd.1
    · intro hcd
      exact h.trans a.property d.property b.property
        (h.trans a.property c.property d.property hac.1 hcd) hbd.2)

/-- The interpretation is a linear order in the usual antisymmetric sense. -/
@[instance_reducible]
noncomputable def LinearQuasiOrderOn.quotientOrder (h : LinearQuasiOrderOn D r) :
    LinearOrder h.OrderQuotient where
  le := h.quotientLE
  le_refl := by
    intro a
    induction a using Quotient.inductionOn with
    | _ x => exact h.refl x.property
  le_trans := by
    intro a b c
    induction a using Quotient.inductionOn with
    | _ x =>
      induction b using Quotient.inductionOn with
      | _ y =>
        induction c using Quotient.inductionOn with
        | _ z => exact h.trans x.property y.property z.property
  le_antisymm := by
    intro a b
    induction a using Quotient.inductionOn with
    | _ x =>
      induction b using Quotient.inductionOn with
      | _ y => exact fun hxy hyx => Quotient.sound ⟨hxy, hyx⟩
  le_total := by
    intro a b
    induction a using Quotient.inductionOn with
    | _ x =>
      induction b using Quotient.inductionOn with
      | _ y => exact h.total x.property y.property
  toDecidableLE := Classical.decRel _

/-- Quotient comparison is computed on representatives. -/
theorem LinearQuasiOrderOn.mk_le_mk (h : LinearQuasiOrderOn D r) (x y : ↥D) :
    letI := h.quotientOrder
    (Quotient.mk h.toSetoid x ≤ Quotient.mk h.toSetoid y) ↔ r x.val y.val :=
  Iff.rfl

/-- A strict chain of representatives gives infinitely many quotient classes. -/
theorem LinearQuasiOrderOn.infinite_quotient_of_chain (h : LinearQuasiOrderOn D r)
    (a : ℕ → ↥D) (ha : ∀ i j, i < j → StrictPart r (a i).val (a j).val) :
    Infinite h.OrderQuotient := by
  let f : ℕ → h.OrderQuotient := fun i => Quotient.mk _ (a i)
  apply Infinite.of_injective f
  intro i j hij
  have hr : r (a i).val (a j).val ∧ r (a j).val (a i).val := Quotient.exact hij
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact False.elim ((ha i j hlt).2 hr.2)
  · exact heq
  · exact False.elim ((ha j i hgt).2 hr.1)

end
end NIPOrders
