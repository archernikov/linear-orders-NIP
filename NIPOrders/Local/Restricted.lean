module

public import NIPOrders.Local.Induced

/-! # Saturation and NIP pass to the induced structure on a quotient -/

@[expose] public section
namespace NIPOrders
open FirstOrder FirstOrder.Language Set Function
universe u v w
variable {L : Language.{u, v}} {T : L.Theory} {M : Type w} [L.Structure M]
  {A : Set M} {l k m n : ℕ} {B : Set (Fin l → M)} {D : Set (Fin k → M)}

open Cuts
namespace Local.Induced

variable {X : Type w} {q : ↥D → X} [Graph X]

theorem saturated [Nonempty M] (h : Induced L A B D q) (hs : CountablySaturated L M) :
    Saturated X := by
  classical
  constructor
  intro C Y _ p hd hf
  let I := Ix X Y
  let J := I × Fin k
  let f (i : I) (j : Fin k) : J := (i, j)
  choose rep hrep using h.onto
  choose P hP he using fun n => h.lift (hd n) f
  let V : ℕ ⊕ I → Set (J → M) := Sum.elim (fun n => {y | P n y}) (fun i => {y | y ∘ f i ∈ D})
  have hv (i) : (univ : Set M).Definable L (V i) := by
    rcases i with i|i
    · exact hP i
    · exact (h.dom.forget h.codes).preimage_comp (f i)
  obtain ⟨y, hy⟩ := hs.realize V hv (by
    intro s
    obtain ⟨x, hx⟩ := hf s.toLeft
    let y : J → M := fun t => (rep (vec x t.1)).val t.2
    refine ⟨y, ?_⟩
    rintro (i|i) hi
    · exact (he i x (rep ∘ vec x) y (fun _ => (hrep _).symm) (fun _ => rfl)).mp (hx i (by simpa using hi))
    · exact (rep (vec x i)).property)
  let a (i : I) : ↥D := ⟨y ∘ f i, hy (.inr i)⟩
  let x : Y := Block.unpack.symm (q ∘ a)
  refine ⟨x, fun i => (he i x a y ?_ (fun _ => rfl)).mpr (hy (.inl i))⟩
  intro i
  unfold vec x
  rw [Equiv.apply_symm_apply]
  rfl

/-- A test checks finitely many coordinates even when its arguments
are countable sequences. Only those coordinates have to be encoded. -/
theorem tame (M : T.ModelType.{u, v, w}) {D : Set (Fin k → M)}
    {X : Type w} {q : ↥D → X} [Graph X] [Nonempty X] {A : Set M} {B : Set (Fin l → M)}
    (h : Induced L A B D q)
    (hn : NIP.{u, v, w} T) : Tame X := by
  classical
  constructor
  intro Y Z _ _ C r hd
  obtain ⟨a, ha⟩ := hd
  let I := ↥C ⊕ Ix X Y ⊕ Ix X Z
  let S : Set I := a.support
  let : Finite S := a.finite_support.to_subtype
  let J := Option ↥S
  let := Fintype.ofFinite J
  let n := Fintype.card (J × Fin k)
  let e := Fintype.equivFin (J × Fin k)
  choose rep hrep using h.onto
  let init := Classical.arbitrary X
  let g (i : I) : J := if hi : i ∈ S then some ⟨i, hi⟩ else none
  let get (x : I → X) (j : J) := j.elim init (fun i => x i.val)
  have key (x : I → X) : a.eval x ↔ (a.rename g).eval (get x) := by
    rw [Test.eval_rename]
    exact a.eval_congr fun i hi => by simp [get, g, show i ∈ S from hi]
  let f (j : J) (t : Fin k) : Fin n ⊕ Fin n :=
    match j with
    | some ⟨.inr (.inr _), _⟩ => .inr (e (j, t))
    | _ => .inl (e (j, t))
  let val (x : I → X) (i : Fin n) : M := (rep (get x (e.symm i).1)).val (e.symm i).2
  let row (y : Y) := val (Sum.elim Subtype.val (Sum.elim (vec y) (fun _ => init)))
  let col (z : Z) := val (Sum.elim Subtype.val (Sum.elim (fun _ => init) (vec z)))
  obtain ⟨P, hP, hp⟩ := h.translate (a.rename g) f
  let R (a b : Fin n → M) := P (Sum.elim a b)
  have hg : (univ : Set M).Definable L (RelationGraph R) :=
    hP.of_iff (fun t => by simp [R, Sum.elim_comp_inl_inr])
  have he (y : Y) (z : Z) : r y z ↔ R (row y) (col z) := by
    let t := Sum.elim (Subtype.val : ↥C → X) (Sum.elim (vec y) (vec z))
    have eq : get t = q ∘ (rep ∘ get t) := funext fun _ => (hrep _).symm
    apply (ha (y, z)).trans
    apply (key t).trans
    rw [eq]
    apply hp
    intro j
    funext l
    rcases j with _|⟨i|i|i, hi⟩ <;> simp [f, row, col, val, t] <;> rfl
  obtain ⟨B, _, hb⟩ := Set.definable_iff_finitely_definable.mp hg
  obtain ⟨l, hl⟩ := hn.not_shatters_definable M hb
  refine ⟨l, fun ⟨b, hb⟩ => hl ⟨col ∘ b, fun s => ?_⟩⟩
  obtain ⟨y, hy⟩ := hb s
  exact ⟨row y, fun i => (he y _).symm.trans (hy i)⟩

end Local.Induced
end NIPOrders
