module

public import NIPOrders.Alternation
public import NIPOrders.Ramsey
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.Order.Filter.Finite
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Order

@[expose] public section

/-!
# Limits of homogeneous projections

The stages are finite families of binary assignments. The only homogeneity
input is eventual stabilization for each finite tuple of lengths, independent
of the locations of the sublists. Compactness of the product of discrete
two-point spaces then gives a closed family of colorings with exactly these
projections.
-/

namespace NIPOrders

namespace ProjectionLimits

open scoped Topology
open Filter

variable {I : Type*}

abbrev Word (k : I → ℕ) := ∀ i, Fin (k i) → Bool

def project {k l : I → ℕ} (W : Set (Word l))
    (e : ∀ i, Fin (k i) ↪o Fin (l i)) : Set (Word k) :=
  (fun w i j => w i (e i j)) '' W

theorem project_project {k l m : I → ℕ} (W : Set (Word m))
    (e : ∀ i, Fin (k i) ↪o Fin (l i)) (f : ∀ i, Fin (l i) ↪o Fin (m i)) :
    project (project W f) e = project W (fun i => (e i).trans (f i)) := by
  ext w
  simp only [project, Set.mem_image]
  constructor
  · rintro ⟨u, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨v, hv, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨(fun i j => u i (f i j)), ⟨u, hu, rfl⟩, rfl⟩

def finInitialEmbedding {k N : ℕ} (h : k ≤ N) : Fin k ↪o Fin N :=
  Fin.castLEOrderEmb h


/-- Eventual homogeneity with respect to a proper filter of stages
concentrating on large lengths. -/
structure Stabilized (I : Type*) where
  stage : (N : ℕ) → Set (Word (I := I) (fun _ => N))
  limit : (k : I → ℕ) → Set (Word k)
  nonemptyStage : ∀ N : ℕ, (stage N).Nonempty
  sampling : Filter ℕ
  sampling_neBot : sampling.NeBot
  sampling_le_atTop : sampling ≤ atTop
  stable : ∀ k : I → ℕ, ∀ᶠ N in sampling, ∀ e : ∀ i, Fin (k i) ↪o Fin N,
    project (stage N) e = limit k

variable [Fintype I]

theorem profile_bounded (k : I → ℕ) : ∃ N, ∀ i, k i ≤ N :=
  ⟨Finset.univ.sup k, fun _ => Finset.le_sup (Finset.mem_univ _)⟩

/-- Finite stage families are homogeneous when, at each fixed finite profile
of lengths, the choice of indices eventually does not affect the projection.
A hyperfilter selects one of the finitely many projection families for each
profile, without needing to pass to an explicit diagonal subsequence. -/
noncomputable def stabilize (W : (N : ℕ) → Set (Word (I := I) (fun _ => N)))
    (hne : ∀ N, (W N).Nonempty)
    (hhom : ∀ k : I → ℕ, ∀ᶠ N in atTop,
      ∀ e f : ∀ i, Fin (k i) ↪o Fin N, project (W N) e = project (W N) f) :
    Stabilized I := by
  classical
  let base (k : I → ℕ) (N : ℕ) : Set (Word k) :=
    if h : ∀ i, k i ≤ N then project (W N) (fun i => finInitialEmbedding (h i)) else ∅
  let F := (hyperfilter ℕ).toFilter
  let V (k : I → ℕ) : Set (Word k) := {b | ∀ᶠ N in F, b ∈ base k N}
  refine ⟨W, V, hne, F, inferInstance, Nat.hyperfilter_le_atTop, fun k => ?_⟩
  have hlimit : ∀ᶠ N in F, base k N = V k := by
    have htest : ∀ᶠ N in F, ∀ b : Word k, b ∈ base k N ↔ b ∈ V k := by
      rw [Filter.eventually_all]
      intro b
      by_cases hb : b ∈ V k
      · exact (show ∀ᶠ N in F, b ∈ base k N from hb).mono fun _ h => iff_of_true h hb
      · have hn : ∀ᶠ N in F, b ∉ base k N := Ultrafilter.eventually_not.mpr hb
        exact hn.mono fun _ h => iff_of_false h hb
    exact htest.mono fun _ h => Set.ext h
  obtain ⟨S, hS⟩ := profile_bounded k
  have hlarge : ∀ᶠ N in F, S ≤ N :=
    (eventually_ge_atTop S).filter_mono Nat.hyperfilter_le_atTop
  filter_upwards [hlimit, hlarge, (hhom k).filter_mono Nat.hyperfilter_le_atTop] with N hlim hN hproj e
  have hk (i : I) : k i ≤ N := (hS i).trans hN
  rw [← hlim]
  simp only [base, dite_eq_left hk]
  exact hproj e (fun i => finInitialEmbedding (hk i))

/-- Stabilization at any two finite tuples of lengths forces compatibility,
including surjectivity, under projection to arbitrary sublists. -/
theorem Stabilized.project_limit (D : Stabilized I) {k l : I → ℕ}
    (e : ∀ i, Fin (k i) ↪o Fin (l i)) : project (D.limit l) e = D.limit k := by
  let : D.sampling.NeBot := D.sampling_neBot
  obtain ⟨S, hS⟩ := profile_bounded l
  have hlarge := (eventually_ge_atTop S).filter_mono D.sampling_le_atTop
  obtain ⟨N, hNl, hNk, hN⟩ := ((D.stable l).and ((D.stable k).and hlarge)).exists
  let f (i : I) : Fin (l i) ↪o Fin N := finInitialEmbedding ((hS i).trans hN)
  rw [← hNl f, project_project]
  exact hNk _

theorem Stabilized.limit_nonempty (D : Stabilized I) (k : I → ℕ) : (D.limit k).Nonempty := by
  let : D.sampling.NeBot := D.sampling_neBot
  obtain ⟨S, hS⟩ := profile_bounded k
  have hlarge := (eventually_ge_atTop S).filter_mono D.sampling_le_atTop
  obtain ⟨N, hNB, hN⟩ := ((D.stable k).and hlarge).exists
  rw [← hNB (fun i => finInitialEmbedding ((hS i).trans hN))]
  exact (D.nonemptyStage N).image _

variable {α : Type*} [LinearOrder α]

abbrev Window (I α : Type*) := I → Finset α

noncomputable def Window.numbering (A : Window I α) (i : I) :
    Fin (A i).card ≃o ↥(A i) :=
  (A i).orderIsoOfFin rfl

abbrev windowLength (A : Window I α) (i : I) := (A i).card

abbrev Coloring (I α : Type*) := I → α → Bool

/-- The finite trace on the increasing enumeration of each window. -/
noncomputable def snapshot (A : Window I α) (f : Coloring I α) : Word (windowLength A) :=
  fun i j => f i (A.numbering i j).val

noncomputable def extendWord {A : Window I α} (w : Word (windowLength A)) : Coloring I α :=
  fun i a => if ha : a ∈ A i then w i ((A.numbering i).symm ⟨a, ha⟩) else false

omit [Fintype I] in
theorem snapshot_extendWord {A : Window I α} (w : Word (windowLength A)) :
    snapshot A (extendWord w) = w := by
  funext i j
  unfold snapshot extendWord
  rw [dite_eq_left (Finset.mem_coe.mp (A.numbering i j).property)]
  change w i ((A.numbering i).symm (A.numbering i j)) = w i j
  rw [OrderIso.symm_apply_apply]
  
noncomputable def Window.embed {A B : Window I α} (h : ∀ i, A i ⊆ B i) (i : I) :
    Fin (A i).card ↪o Fin (B i).card :=
  (A.numbering i).toOrderEmbedding.trans
    ((OrderEmbedding.ofMapLEIff (fun a : ↥(A i) => (⟨a.val, h i a.property⟩ : ↥(B i)))
      (fun _ _ => Iff.rfl)).trans (B.numbering i).symm.toOrderEmbedding)

omit [Fintype I] in
theorem snapshot_restrict {A B : Window I α} (h : ∀ i, A i ⊆ B i) (f : Coloring I α) :
    (fun i j => snapshot B f i (Window.embed h i j)) = snapshot A f := by
  funext i j
  simp [snapshot, Window.embed]

/-- The colorings satisfying the limit profile on every finite window. -/
def colorings (D : Stabilized I) : Set (Coloring I α) :=
  {f | ∀ A : Window I α, snapshot A f ∈ D.limit (windowLength A)}

omit [Fintype I] in
theorem continuous_snapshot (A : Window I α) :
    Continuous (snapshot A : Coloring I α → Word (windowLength A)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (continuous_apply (A.numbering i j).val).comp (continuous_apply i)

/-- The family obtained after stabilization is closed in the product topology. -/
theorem isClosed_colorings (D : Stabilized I) : IsClosed (colorings D : Set (Coloring I α)) := by
  have he : (colorings D : Set (Coloring I α)) =
      ⋂ A : Window I α, snapshot A ⁻¹' D.limit (windowLength A) := by
    ext f
    simp [colorings]
  rw [he]
  exact isClosed_iInter (fun A => (isClosed_discrete _).preimage (continuous_snapshot A))

/-- Every allowed finite projection occurs in the closed coloring family,
on the very window on which its signs are prescribed. -/
theorem exists_coloring_of_mem_limit (D : Stabilized I) (A : Window I α)
    (w : Word (windowLength A)) (hw : w ∈ D.limit (windowLength A)) :
    ∃ f ∈ colorings D, snapshot A f = w := by
  classical
  let cylinder (B : Window I α) : Set (Coloring I α) :=
    (snapshot A ⁻¹' {w}) ∩ (snapshot B ⁻¹' D.limit (windowLength B))
  have hcl (B : Window I α) : IsClosed (cylinder B) :=
    (isClosed_discrete _).preimage (continuous_snapshot A) |>.inter
      ((isClosed_discrete _).preimage (continuous_snapshot B))
  have hmono {B C : Window I α} (hBC : ∀ i, B i ⊆ C i) : cylinder C ⊆ cylinder B := by
    intro f hf
    refine ⟨hf.1, ?_⟩
    rw [← D.project_limit (Window.embed hBC)]
    exact ⟨snapshot C f, hf.2, snapshot_restrict hBC f⟩
  have hdir : Directed (· ⊇ ·) cylinder :=
    fun B C =>
      ⟨fun i => B i ∪ C i, hmono (fun i => Finset.subset_union_left),
        hmono (fun i => Finset.subset_union_right)⟩
  have hne (B : Window I α) : (cylinder B).Nonempty := by
    let C : Window I α := fun i => A i ∪ B i
    have hAC : ∀ i, A i ⊆ C i := fun i => Finset.subset_union_left
    have hBC : ∀ i, B i ⊆ C i := fun i => Finset.subset_union_right
    rw [← D.project_limit (Window.embed hAC)] at hw
    obtain ⟨v, hv, hve⟩ := hw
    refine ⟨extendWord v, hmono hBC ⟨?_, ?_⟩⟩
    · apply Set.mem_singleton_iff.mpr
      rw [← snapshot_restrict hAC, snapshot_extendWord]
      exact hve
    · change snapshot C (extendWord v) ∈ D.limit _
      rwa [snapshot_extendWord]
  obtain ⟨f, hf⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    cylinder hdir hne (fun B => (hcl B).isCompact) hcl
  simp only [Set.mem_iInter] at hf
  exact ⟨f, fun B => (hf B).2, (hf A).1⟩

theorem snapshot_image_colorings (D : Stabilized I) (A : Window I α) :
    snapshot A '' colorings D = D.limit (windowLength A) := by
  ext w
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact hf A
  · intro hw
    exact exists_coloring_of_mem_limit D A w hw


/-- The hereditary language of words on one axis of a family of colorings.
The other axes can already have been restricted by prescribed signs. -/
def wordLanguage (C : Set (Coloring I α)) (i : I) : SuffixSections.Language where
  word w := ∃ f ∈ C, ∃ e : Fin w.length ↪o α, ∀ j, f i (e j) = w.get j
  close {u v} h huv := by
    obtain ⟨f, hf, e, he⟩ := huv
    obtain ⟨b, hb⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp h
    exact ⟨f, hf, b.trans e, fun j => (he (b j)).trans (hb j).symm⟩

/-- A subset cut out by a frozen finite assignment in the closed coloring
family remains closed. -/
theorem isClosed_section (C : Set (Coloring I α)) (hC : IsClosed C)
    (A : Window I α) (w : Word (windowLength A)) :
    IsClosed (C ∩ (snapshot A ⁻¹' {w})) :=
  hC.inter ((isClosed_discrete _).preimage (continuous_snapshot A))

/-- Prescribing a finite assignment on chosen axes commutes with passage to
larger windows, by lifting the assignment to the joint window. -/
theorem mem_section_projection_iff (D : Stabilized I) (A B : Window I α)
    (u : Word (windowLength A)) (v : Word (windowLength B)) :
    v ∈ snapshot B '' (colorings D ∩ (snapshot A ⁻¹' {u})) ↔
      ∃ w ∈ D.limit (windowLength (fun i => A i ∪ B i)),
        (fun i j => w i (Window.embed (fun i => Finset.subset_union_left
            (s₁ := A i) (s₂ := B i)) i j)) = u ∧
        (fun i j => w i (Window.embed (fun i => Finset.subset_union_right
            (s₁ := A i) (s₂ := B i)) i j)) = v := by
  classical
  let AB : Window I α := fun i => A i ∪ B i
  have hA : ∀ i, A i ⊆ AB i := fun _ => Finset.subset_union_left
  have hB : ∀ i, B i ⊆ AB i := fun _ => Finset.subset_union_right
  constructor
  · rintro ⟨f, ⟨hf, hu⟩, hv⟩
    exact ⟨snapshot AB f, hf AB, (snapshot_restrict hA f).trans hu,
      (snapshot_restrict hB f).trans hv⟩
  · rintro ⟨w, hw, hu, hv⟩
    obtain ⟨f, hf, he⟩ := exists_coloring_of_mem_limit D AB w hw
    refine ⟨f, ⟨hf, ?_⟩, ?_⟩
    · exact (snapshot_restrict hA f).symm.trans (he ▸ hu)
    · exact (snapshot_restrict hB f).symm.trans (he ▸ hv)



section ProductRamsey

variable {r : ℕ}

/-- Product Ramsey for all profiles of sublist lengths up to M, with the
family of traces allowed to vary with the source length N. Shorter samples
are padded on the right inside lists of length 2M. -/
theorem thin_finite_families
    (W : (N : ℕ) → Set (Word (I := Fin r) (fun _ => N))) (M : ℕ) :
    ∃ (N : ℕ) (f : Fin r → (Fin M ↪o Fin N)),
      ∀ k : Fin r → ℕ, (∀ i, k i ≤ M) →
        ∀ e g : ∀ i, Fin (k i) ↪o Fin M,
          project (project (W N) f) e = project (project (W N) f) g := by
  classical
  obtain ⟨sizes, hRamsey⟩ := finiteProductRamsey_increasing
    (C := Set (Word (I := Fin r) (fun _ => M))) r (fun _ => M) (fun _ => M + M)
  let N := Finset.univ.sup sizes
  let enlarge (i : Fin r) : Fin (sizes i) ↪o Fin N :=
    finInitialEmbedding (Finset.le_sup (Finset.mem_univ i))
  let color (p : ∀ i, Fin M → Fin (sizes i)) :
      Set (Word (I := Fin r) (fun _ => M)) :=
    if hp : ∀ i, StrictMono (p i) then
      project (W N) (fun i => (OrderEmbedding.ofStrictMono (p i) (hp i)).trans (enlarge i))
    else ∅
  obtain ⟨fFull, c, hf, hc⟩ := hRamsey color
  let keep : Fin M ↪o Fin (M + M) := finInitialEmbedding (Nat.le_add_right _ _)
  let embedFull (i : Fin r) : Fin (M + M) ↪o Fin N :=
    (OrderEmbedding.ofStrictMono (fFull i) (hf i)).trans (enlarge i)
  let f (i : Fin r) : Fin M ↪o Fin N := keep.trans (embedFull i)
  refine ⟨N, f, fun k hk u v => ?_⟩
  have hC (e : ∀ i, Fin (k i) ↪o Fin M) :
      project (project (W N) f) e =
        project c (fun i => finInitialEmbedding (hk i)) := by
    let pad (i : Fin r) (a : Fin M) : Fin (M + M) :=
      if ha : a.val < k i then keep (e i ⟨a.val, ha⟩)
      else ⟨M + a.val, by have := a.isLt; omega⟩
    have hp (i : Fin r) : StrictMono (pad i) := by
      intro a b hab
      have ha := a.isLt
      have hb := b.isLt
      unfold pad
      split <;> split
      next ha' hb' => exact keep.strictMono ((e i).strictMono (show
        (⟨a.val, ha'⟩ : Fin (k i)) < ⟨b.val, hb'⟩ from hab))
      next ha' hb' =>
        change (e i ⟨a.val, ha'⟩).val < M + b.val
        exact ((e i _).isLt).trans_le (Nat.le_add_right M _)
      next ha' hb' => exfalso; omega
      next ha' hb' => exact Nat.add_lt_add_left hab M
    have hraw (i : Fin r) : StrictMono (fFull i ∘ pad i) := (hf i).comp (hp i)
    have hh := hc pad hp
    simp only [color, dite_eq_left hraw] at hh
    rw [project_project, ← hh, project_project]
    congr 1
    funext i
    apply DFunLike.ext
    intro j
    have hj : (finInitialEmbedding (hk i) j).val < k i := j.isLt
    change (f i) (e i j) = enlarge i (fFull i (pad i (finInitialEmbedding (hk i) j)))
    rw [show pad i (finInitialEmbedding (hk i) j) = keep (e i j) by
      simp only [pad, dite_eq_left hj]
      rfl]
    rfl
  exact (hC u).trans (hC v).symm

/-- First thin each finite family using product Ramsey, then take the
ultrafilter limit. No preliminary homogeneity assumption is needed. -/
noncomputable def homogeneous_limit
    (W : (N : ℕ) → Set (Word (I := Fin r) (fun _ => N))) (hW : ∀ N, (W N).Nonempty) :
    Stabilized (Fin r) := by
  classical
  choose N f hf using thin_finite_families W
  let V (M : ℕ) := project (W (N M)) (f M)
  apply stabilize V
  · exact fun M => (hW (N M)).image _
  · intro k
    obtain ⟨B, hB⟩ := profile_bounded k
    exact (eventually_ge_atTop B).mono (fun M hM e g => hf M k
      (fun i => (hB i).trans hM) e g)

end ProductRamsey

end ProjectionLimits

end NIPOrders
