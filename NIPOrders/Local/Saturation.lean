module

public import NIPOrders.Compactness
public import NIPOrders.Cuts.Types

/-!
# Countable saturation in the original language

We use the realization of a countable family of formulas with parameters
in countably many variables. This property is verified directly for the
ultrapower used in the theory-level statement.
-/

@[expose] public section
namespace NIPOrders
open FirstOrder FirstOrder.Language Set Function
universe u v w
variable {L : Language.{u, v}} {T : L.Theory} {M : Type w} [L.Structure M]
  {A B : Set M} {k m l n : ℕ} {D : Set (Fin k → M)}

open Filter

theorem CountablySaturated.realize [Nonempty M] (hs : CountablySaturated L M)
    {I J : Type*} [Countable I] [Countable J] (p : I → Set (J → M))
    (hd : ∀ i, (univ : Set M).Definable L (p i))
    (h : ∀ s : Finset I, ∃ a, ∀ i ∈ s, a ∈ p i) :
    ∃ a, ∀ i, a ∈ p i := by
  classical
  cases isEmpty_or_nonempty I with
  | inl _ => exact ⟨Classical.arbitrary _, fun i => isEmptyElim i⟩
  | inr _ =>
    obtain ⟨g, hg⟩ := exists_surjective_nat I
    obtain ⟨f, hf⟩ := Countable.exists_injective_nat J
    obtain ⟨a, ha⟩ := hs (fun i => (fun x => x ∘ f) ⁻¹' p (g i))
      (fun i => (hd _).preimage_comp f) (by
        intro s
        obtain ⟨a, ha⟩ := h (s.image g)
        let b : ℕ → M := Classical.arbitrary _
        refine ⟨extend f a b, fun i hi => ?_⟩
        change extend f a b ∘ f ∈ p (g i)
        rw [show extend f a b ∘ f = a from funext (hf.extend_apply a b)]
        exact ha _ (Finset.mem_image_of_mem _ hi))
    exact ⟨a ∘ f, fun i => by obtain ⟨n, rfl⟩ := hg i; exact ha n⟩

private theorem diagonal_realization {Y : Type*} [Nonempty Y] (q : ℕ → ℕ → Y → Prop)
    (h : ∀ k, ∀ᶠ n in (hyperfilter ℕ).toFilter, ∃ y, ∀ j < k, q j n y) :
    ∃ y : ℕ → Y, ∀ j, ∀ᶠ n in (hyperfilter ℕ).toFilter, q j n (y n) := by
  classical
  let ok (n k : ℕ) := ∃ y, ∀ j < k, q j n y
  let len (n : ℕ) := Nat.findGreatest (ok n) n
  have hlen (n : ℕ) : ok n (len n) :=
    Nat.findGreatest_spec (Nat.zero_le n) ⟨Classical.arbitrary Y, fun _ hj => by omega⟩
  choose y hy using hlen
  refine ⟨y, fun j => ?_⟩
  have ht : ∀ᶠ n in (hyperfilter ℕ).toFilter, j + 1 ≤ n :=
    (eventually_ge_atTop (j + 1)).filter_mono Nat.hyperfilter_le_atTop
  filter_upwards [ht, h (j + 1)] with n hn hq using
    hy n j (Nat.le_findGreatest (P := ok n) hn hq)

theorem countablySaturated_omegaPower [Nonempty M] :
    CountablySaturated L (OmegaPower M) := by
  classical
  intro p hd h
  choose φ hφ using fun i => Set.definable_iff_exists_formula_sum.mp (hd i)
  choose rep hr using fun x : OmegaPower M => Quotient.exists_rep
    (s := (hyperfilter ℕ).toFilter.productSetoid (fun _ => M)) x
  let par (n : ℕ) (x : ↥(univ : Set (OmegaPower M))) := rep x.val n
  let q (j n : ℕ) (y : ℕ → M) := Holds (φ j) (par n) y
  let lift (g : ℕ → ℕ → M) (i : ℕ) : OmegaPower M := fun n => g n i
  have eq : (fun i => ((fun n => par n i) : OmegaPower M)) = Subtype.val :=
    funext fun i => hr _
  have tr (j : ℕ) (g : ℕ → ℕ → M) :
      lift g ∈ p j ↔ ∀ᶠ n in (hyperfilter ℕ).toFilter, q j n (g n) := by
    rw [hφ]
    have hr' := omega_holds (φ j) par g
    rw [eq] at hr'
    exact hr'
  obtain ⟨g, hg⟩ := diagonal_realization q (by
    intro k
    obtain ⟨a, ha⟩ := h (Finset.range k)
    let g (n i : ℕ) := rep (a i) n
    have e : lift g = a := funext fun _ => hr _
    have hall : ∀ᶠ n in (hyperfilter ℕ).toFilter, ∀ i : Fin k, q i.val n (g n) :=
      eventually_all.mpr (fun i => (tr _ g).mp (e ▸ ha i (Finset.mem_range.mpr i.isLt)))
    exact hall.mono fun n hn => ⟨_, fun j hj => hn ⟨j, hj⟩⟩)
  exact ⟨lift g, fun j => (tr _ _).mpr (hg j)⟩

end NIPOrders
