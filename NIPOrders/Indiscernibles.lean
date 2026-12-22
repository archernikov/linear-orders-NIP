module
public import NIPOrders.Statement

/-! Alternation bounds for NIP formulas on indiscernible sequences. -/

namespace NIPOrders
@[expose] public section

open FirstOrder FirstOrder.Language

universe u v w w₁ w₂

/-- Finite prescriptions of values have the same consistency on any two
increasing sublists of the same length. -/
def HomogeneousTraces {X : Type w₁} {Y : Type w₂}
    (R : X → Y → Prop) (a : ℕ → Y) : Prop :=
  ∀ (n : ℕ) (s t : Fin n → ℕ), StrictMono s → StrictMono t →
    ∀ b : Set (Fin n),
      (∃ x, ∀ i, R x (a (s i)) ↔ i ∈ b) ↔ (∃ x, ∀ i, R x (a (t i)) ↔ i ∈ b)

/-- Indiscernibility of a tuple sequence in the given language. Adding
constant symbols gives the corresponding notion over parameters. -/
def IndiscernibleTuples {L : Language.{u,v}} {M : Type w} [L.Structure M]
    {β : Type*} (a : ℕ → β → M) : Prop :=
  ∀ (n : ℕ) (s t : Fin n → ℕ), StrictMono s → StrictMono t →
    ∀ φ : L.Formula (Fin n × β),
      φ.Realize (fun q => a (s q.1) q.2) ↔ φ.Realize (fun q => a (t q.1) q.2)

/-- Project an indiscernible tuple sequence onto any fixed coordinates. -/
theorem IndiscernibleTuples.project {L : Language.{u,v}} {M : Type w} [L.Structure M]
    {β γ : Type*} {a : ℕ → β → M} (h : IndiscernibleTuples (L := L) a) (f : γ → β) :
    IndiscernibleTuples (L := L) (fun i => a i ∘ f) := by
  intro n s t hs ht φ
  exact (Formula.realize_relabel.symm.trans (h n s t hs ht (φ.relabel (Prod.map id f)))).trans
    Formula.realize_relabel

section Formulas

variable {L : Language.{u,v}} {M : Type w} [L.Structure M]
variable {α β : Type*} [Finite α]

/-- Ask whether some row realizes the indicated prescription on the columns. -/
noncomputable def prescriptionFormula (φ : L.Formula (α ⊕ β)) (n : ℕ)
    (b : Set (Fin n)) : L.Formula (Fin n × β) := by
  classical
  let atColumn (i : Fin n) := φ.relabel (Sum.elim Sum.inr (fun j => Sum.inl (i, j)))
  let test (i : Fin n) := if i ∈ b then atColumn i else (atColumn i).not
  exact Formula.iExs α (BoundedFormula.iInf test)

theorem realize_prescriptionFormula (φ : L.Formula (α ⊕ β)) {n : ℕ}
    (b : Set (Fin n)) (d : Fin n → β → M) :
    (prescriptionFormula φ n b).Realize (fun ij => d ij.1 ij.2) ↔
      ∃ x, ∀ i, Holds φ x (d i) ↔ i ∈ b := by
  classical
  unfold prescriptionFormula
  rw [Formula.realize_iExs]
  apply exists_congr fun x => ?_
  change (BoundedFormula.iInf _).Realize (Sum.elim (fun ij : Fin n × β => d ij.1 ij.2) x)
      Fin.elim0 ↔ _
  rw [BoundedFormula.realize_iInf]
  apply forall_congr' fun i => ?_
  have hcomp :
      Sum.elim (fun ij : Fin n × β => d ij.1 ij.2) x ∘
        Sum.elim Sum.inr (fun j => Sum.inl (i,j)) = Sum.elim x (d i) := by
    funext k
    cases k <;> rfl
  let test := φ.relabel (Sum.elim Sum.inr (fun j => Sum.inl (i, j)))
  let assign := Sum.elim (fun ij : Fin n × β => d ij.1 ij.2) x
  change (if i ∈ b then test else test.not).Realize assign ↔ (Holds φ x (d i) ↔ i ∈ b)
  have htest : test.Realize assign ↔ Holds φ x (d i) := by
    simp only [test, assign, Formula.realize_relabel, hcomp, Holds]
  by_cases hi : i ∈ b
  · simpa only [hi, ite_true, iff_true] using htest
  · simp only [hi, ite_false, Formula.realize_not, htest, iff_false]

/-- An indiscernible column sequence has homogeneous traces for every
formula with finitely many row variables. -/
theorem IndiscernibleTuples.homogeneousTraces {a : ℕ → β → M}
    (h : IndiscernibleTuples (L := L) a) (φ : L.Formula (α ⊕ β)) :
    HomogeneousTraces (Holds φ) a := by
  intro n s t hs ht b
  exact (realize_prescriptionFormula φ b (fun i => a (s i))).symm.trans
    ((h n s t hs ht (prescriptionFormula φ n b)).trans
      (realize_prescriptionFormula φ b (fun i => a (t i))))

end Formulas

/-- If a row changes value across n successive disjoint pairs in a
homogeneous column sequence, some n-column list is shattered. -/
theorem shatters_of_changes_on_pairs {X : Type w₁} {Y : Type w₂}
    {R : X → Y → Prop} {a : ℕ → Y} (h : HomogeneousTraces R a)
    {n : ℕ} (s t : Fin n → ℕ) (hst : ∀ i, s i < t i)
    (hsep : ∀ i j, i < j → t i < s j)
    (x : X) (hx : ∀ i, R x (a (s i)) ↔ ¬ R x (a (t i))) :
    Shatters R n := by
  classical
  refine ⟨fun i => a (s i), fun b => ?_⟩
  let chosen i := if (R x (a (s i)) ↔ i ∈ b) then s i else t i
  have hlin : StrictMono chosen := by
    intro i j hij
    have h₁ := hst i
    have h₂ := hst j
    have h₃ := hsep i j hij
    dsimp [chosen]
    split <;> split <;> omega
  have hs : StrictMono s := fun i j hij => lt_trans (hst i) (hsep i j hij)
  apply (h n chosen s hlin hs b).mp
  refine ⟨x, fun i => ?_⟩
  by_cases hmatch : R x (a (s i)) ↔ i ∈ b
  · simpa only [chosen, ite_eq_left hmatch] using hmatch
  · have hchoose : chosen i = t i := by simp [chosen, hmatch]
    rw [hchoose]
    have hd := hx i
    tauto

/-- A failure to shatter n columns bounds sign changes across any n
successive disjoint pairs in a homogeneous column sequence. -/
theorem not_changes_on_pairs_of_not_shatters {X : Type w₁} {Y : Type w₂}
    {R : X → Y → Prop} {a : ℕ → Y} (h : HomogeneousTraces R a) {n : ℕ}
    (hn : ¬ Shatters R n) (s t : Fin n → ℕ) (hst : ∀ i, s i < t i)
    (hsep : ∀ i j, i < j → t i < s j) (x : X) :
    ¬ ∀ i, R x (a (s i)) ↔ ¬ R x (a (t i)) :=
  fun hx => hn (shatters_of_changes_on_pairs h s t hst hsep x hx)

end
end NIPOrders
