module

public import NIPOrders.Local.Restricted
public import NIPOrders.Local.HomeOrder

/-!
# Transferring the order with parameters from the quotient

An order in the binary reduct is defined over a countable base, but its
defining test uses only finitely many of those parameters. Combine them
with the parameters of the original binary relation, and translate the
whole family with every parameter still free.
-/

@[expose] public section
namespace NIPOrders
open FirstOrder FirstOrder.Language Set Function
universe u v w
variable {L : Language.{u, v}} {T : L.Theory} {M : Type w} [L.Structure M]
  {A : Set M} {l k m n : ℕ} {B : Set (Fin l → M)} {D : Set (Fin k → M)} {X : Type w} {q : ↥D → X}

open Cuts

namespace Local.Induced

theorem family [Graph X] (h : Induced L A B D q) {C : Base X}
    {r : X → X → Prop} (hr : D₂ C r) :
    ∃ (n : ℕ) (p : Fin n → X) (R : (Fin n → X) → X → X → Prop),
      FamilyOver L A B D q R ∧ R p = r := by
  classical
  obtain ⟨d, c, G, hG, hgc⟩ := h.rel
  obtain ⟨a, ha⟩ := hr
  let I := ↥C ⊕ Ix X X ⊕ Ix X X
  let S := (Sum.inl : ↥C → I) ⁻¹' a.support
  let : Finite S := (a.finite_support.preimage Sum.inl_injective.injOn).to_subtype
  let := Fintype.ofFinite ↥S
  let n := Fintype.card (Fin d ⊕ ↥S)
  let e : (Fin d ⊕ ↥S) ≃ Fin n := Fintype.equivFin _
  let p := Sum.elim (q ∘ c) (fun i : ↥S => i.val.val) ∘ e.symm
  let args {Y : Type w} (t : Fin n → Y) (x y : Y) : I → Y :=
    Sum.elim (fun i => if hi : i ∈ S then t (e (.inr ⟨i, hi⟩)) else x)
      (Sum.elim (fun _ => x) (fun _ => y))
  let R (t : Fin n → X) (x y : X) :=
    evalWith (G (t ∘ e ∘ Sum.inl)) a (args t x y)
  refine ⟨n, p, R, ?_, ?_⟩
  · let J := (Fin n × Fin k) ⊕ Fin k ⊕ Fin k
    let f (i : Fin d) (l : Fin k) : J := .inl (e (.inl i), l)
    let g : I → Fin k → J :=
      Sum.elim (fun i l => if hi : i ∈ S then .inl (e (.inr ⟨i, hi⟩), l) else .inr (.inl l))
        (Sum.elim (fun _ l => .inr (.inl l)) (fun _ l => .inr (.inr l)))
    obtain ⟨P, hp, he⟩ := translate_family h.toPresentationOver hG a f g
    refine ⟨_, hp, fun t x y => ?_⟩
    have eq : args (q ∘ t) (q x) (q y) = q ∘ args t x y := by
      funext i
      rcases i with i|i|i
      · simp only [args, comp_apply, Sum.elim_inl]
        split_ifs <;> rfl
      · rfl
      · rfl
    unfold R
    rw [eq]
    apply he (t ∘ e ∘ Sum.inl) (args t x y)
    · exact fun _ => rfl
    · rintro (i|i|i)
      · funext l
        simp only [args, g, comp_apply, Sum.elim_inl]
        split_ifs <;> rfl
      · rfl
      · rfl
  · have hp : p ∘ e ∘ Sum.inl = q ∘ c := by
      funext i
      simp [p]
    funext x y
    unfold R
    rw [hp, hgc]
    apply propext
    apply Iff.trans _ (ha (x, y)).symm
    apply a.eval_congr
    rintro (i|i|i) hi
    · have hi' : i ∈ S := hi
      simp [args, hi', p, assign]
    · rfl
    · rfl

theorem order (M : T.ModelType.{u, v, w}) {D : Set (Fin k → M)}
    {X : Type w} {q : ↥D → X} [Graph X] [Nonempty X] {A : Set M} {B : Set (Fin l → M)}
    (h : Induced L A B D q) (hn : NIP.{u, v, w} T) (hs : CountablySaturated L M)
    (hop : HasOrderProperty (edge : X → X → Prop)) :
    ∃ (n : ℕ) (p : Fin n → X) (R : (Fin n → X) → X → X → Prop),
      FamilyOver L A B D q R ∧ LinearQuasiOrderOn univ (R p) ∧
      ∃ a : ℕ → X, ∀ i j, i < j → StrictPart (R p) (a i) (a j) := by
  let : Saturated X := h.saturated hs
  let : Tame X := h.tame M hn
  obtain ⟨C, r, hr, ho, hc⟩ := home_order hop
  obtain ⟨n, p, R, hR, rfl⟩ := h.family hr
  exact ⟨n, p, R, hR, ho, hc⟩

end Local.Induced
end NIPOrders
