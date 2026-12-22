module

public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

/-!
# Simultaneous half-graph directions

A system has domains of rows and columns, one test per column domain,
and a condition requiring distinct classes of rows. Refinements may add
entries and restrict the common row and column domains. This development
does not require definability or assumptions on the ambient theory.
-/

namespace NIPOrders

namespace DirectionSystems

universe u v w

structure System (I : Type u) (X : Type v) (Y : Type w) where
  rows : Set X
  cols : I → Set Y
  test : I → X → Y → Prop
  apart : X → X → Prop

variable {I J K : Type u} {X : Type v} {Y : Type w}

/-- A finite simultaneous half-graph, with the diagonal left unspecified. -/
structure HalfGraph (S : System I X Y) (n : ℕ) (b : I → Bool) where
  row : Fin n → X
  col : I → Fin n → Y
  mem_rows : ∀ a, row a ∈ S.rows
  mem_cols : ∀ i a, col i a ∈ S.cols i
  separated : ∀ a a', a ≠ a' → S.apart (row a) (row a')
  above : ∀ i a a', a < a' → (S.test i (row a) (col i a') ↔ b i = true)
  below : ∀ i a a', a' < a → (S.test i (row a) (col i a') ↔ b i = false)

def Direction (S : System I X Y) (b : I → Bool) : Prop :=
  ∀ n, Nonempty (HalfGraph S n b)

def InfiniteLength (S : System I X Y) : Prop :=
  ∀ n, ∃ b, Nonempty (HalfGraph S n b)

/-- Restriction to an increasing sublist of rows and columns. -/
def HalfGraph.reindex {S : System I X Y} {n m : ℕ} {b : I → Bool}
    (h : HalfGraph S n b) (f : Fin m → Fin n) (hf : StrictMono f) : HalfGraph S m b where
  row a := h.row (f a)
  col i a := h.col i (f a)
  mem_rows a := h.mem_rows (f a)
  mem_cols i a := h.mem_cols i (f a)
  separated _a _a' hne := h.separated _ _ (fun he => hne (hf.injective he))
  above i _a _a' ht := h.above i _ _ (hf ht)
  below i _a _a' ht := h.below i _ _ (hf ht)

/-- Reversing the row and column lists complements each direction bit. -/
def HalfGraph.reverse {S : System I X Y} {n : ℕ} {b : I → Bool}
    (h : HalfGraph S n b) : HalfGraph S n (fun i => !b i) where
  row a := h.row a.rev
  col i a := h.col i a.rev
  mem_rows a := h.mem_rows _
  mem_cols i a := h.mem_cols i _
  separated _a _a' hne := h.separated _ _ (fun he => hne (Fin.rev_injective he))
  above i a a' ht := by
    have he : a'.rev < a.rev := Fin.rev_lt_rev.mpr ht
    simpa using h.below i a.rev a'.rev he
  below i a a' ht := by
    have he : a.rev < a'.rev := Fin.rev_lt_rev.mpr ht
    simpa using h.above i a.rev a'.rev he

theorem Direction.complement {S : System I X Y} {b : I → Bool} (h : Direction S b) :
    Direction S (fun i => !b i) :=
  fun n => (h n).map HalfGraph.reverse

theorem exists_direction_of_infiniteLength [Fintype I] {S : System I X Y}
    (h : InfiniteLength S) : ∃ b, Direction S b := by
  classical
  by_contra! hnone
  have hcounter : ∀ b : I → Bool, ∃ n, ¬ Nonempty (HalfGraph S n b) := by
    simpa [Direction] using hnone
  choose n hn using hcounter
  let N := Finset.univ.sup n
  obtain ⟨b, ⟨w⟩⟩ := h N
  have hb : n b ≤ N := Finset.le_sup (Finset.mem_univ b)
  exact hn _ ⟨w.reindex (Fin.castLE hb) (fun _ _ hlt => hlt)⟩

/-- Copy or discard entries using any index map. -/
def System.copy (S : System I X Y) (f : J → I) : System J X Y where
  rows := S.rows
  cols := S.cols ∘ f
  test := fun j => S.test (f j)
  apart := S.apart

def HalfGraph.copy {S : System I X Y} {n : ℕ} {b : I → Bool} (h : HalfGraph S n b)
    (f : J → I) : HalfGraph (S.copy f) n (b ∘ f) where
  row := h.row
  col j := h.col (f j)
  mem_rows := h.mem_rows
  mem_cols j := h.mem_cols (f j)
  separated := h.separated
  above j := h.above (f j)
  below j := h.below (f j)

theorem Direction.copy {S : System I X Y} {b : I → Bool} (h : Direction S b) (f : J → I) :
    Direction (S.copy f) (b ∘ f) := fun n => (h n).map (HalfGraph.copy · f)

theorem InfiniteLength.copy {S : System I X Y} (h : InfiniteLength S) (f : J → I) :
    InfiniteLength (S.copy f) := by
  intro n
  obtain ⟨b, ⟨w⟩⟩ := h n
  exact ⟨b ∘ f, ⟨w.copy f⟩⟩

/-- A refinement contains all the old entries and may impose additional
row separation requirements. -/
structure Refines (S : System I X Y) (T : System J X Y) (f : I → J) : Prop where
  rows : T.rows ⊆ S.rows
  cols : ∀ i, T.cols (f i) ⊆ S.cols i
  test : ∀ i x y, T.test (f i) x y ↔ S.test i x y
  apart : ∀ ⦃x x'⦄, T.apart x x' → S.apart x x'

theorem Refines.refl (S : System I X Y) : Refines S S id :=
  ⟨fun _ h => h, fun _ _ h => h, fun _ _ _ => Iff.rfl, fun ⦃_ _⦄ h => h⟩

theorem Refines.trans {S : System I X Y} {T : System J X Y} {U : System K X Y}
    {f : I → J} {g : J → K} (h : Refines S T f) (h' : Refines T U g) :
    Refines S U (g ∘ f) where
  rows := h'.rows.trans h.rows
  cols i := (h'.cols (f i)).trans (h.cols i)
  test i x y := (h'.test (f i) x y).trans (h.test i x y)
  apart := fun ⦃_ _⦄ hx => h.apart (h'.apart hx)

def HalfGraph.forget {S : System I X Y} {T : System J X Y} {f : I → J}
    {n : ℕ} {b : J → Bool} (h : HalfGraph T n b) (hST : Refines S T f) :
    HalfGraph S n (b ∘ f) where
  row := h.row
  col i := h.col (f i)
  mem_rows a := hST.rows (h.mem_rows a)
  mem_cols i a := hST.cols i (h.mem_cols (f i) a)
  separated a a' haa := hST.apart (h.separated a a' haa)
  above i a a' ha := (hST.test i _ _).symm.trans (h.above (f i) a a' ha)
  below i a a' ha := (hST.test i _ _).symm.trans (h.below (f i) a a' ha)

theorem Direction.forget {S : System I X Y} {T : System J X Y} {f : I → J}
    {b : J → Bool} (h : Direction T b) (hST : Refines S T f) : Direction S (b ∘ f) :=
  fun n => (h n).map (HalfGraph.forget · hST)

/-- Directions projected from all entries of the refined system to the
designated finite list. -/
noncomputable def projected [Fintype I] (T : System J X Y) (f : I → J) :
    Finset (I → Bool) := by
  classical
  exact Finset.univ.filter (fun b => ∃ v, Direction T v ∧ v ∘ f = b)

theorem mem_projected [Fintype I] {T : System J X Y} {f : I → J} {b : I → Bool} :
    b ∈ projected T f ↔ ∃ v, Direction T v ∧ v ∘ f = b := by
  classical
  simp [projected]

theorem projected_antitone [Fintype I] {T : System J X Y} {U : System K X Y}
    {f : I → J} {g : J → K} (hTU : Refines T U g) : projected U (g ∘ f) ⊆ projected T f := by
  intro b hb
  obtain ⟨v, hv, he⟩ := mem_projected.mp hb
  exact mem_projected.mpr ⟨v ∘ g, hv.forget hTU, he⟩


theorem projected_complement [Fintype I] {T : System J X Y} {f : I → J} {b : I → Bool}
    (h : b ∈ projected T f) : (fun i => !b i) ∈ projected T f := by
  obtain ⟨v, hv, he⟩ := mem_projected.mp h
  refine mem_projected.mpr ⟨fun j => !v j, hv.complement, ?_⟩
  funext i
  rw [← he]
  rfl

/-- After minimizing the number of directions on the designated finite
list, no further admissible refinement admitting a direction shrinks
that projection. The class of admissible systems can, for example,
restrict the row and column domains to be definable. The index set of
the refinement can include arbitrary additional entries. -/
theorem exists_persistent_refinement [Fintype I] (S : System I X Y)
    (admissible : (J : Type u) → System J X Y → Prop)
    (hS : admissible I S) (hSdir : ∃ b, Direction S b) :
    ∃ (J : Type u) (T : System J X Y) (f : I → J),
      Refines S T f ∧ admissible J T ∧ (∃ b, Direction T b) ∧
      ∀ (K : Type u) (U : System K X Y) (g : J → K),
        Refines T U g → admissible K U → (∃ b, Direction U b) →
          projected U (g ∘ f) = projected T f := by
  classical
  let P m : Prop :=
    ∃ (J : Type u) (T : System J X Y) (f : I → J),
      Refines S T f ∧ admissible J T ∧ (∃ b, Direction T b) ∧ (projected T f).card = m
  have hp : ∃ m, P m := ⟨_, I, S, id, Refines.refl S, hS, hSdir, rfl⟩
  obtain ⟨J, T, f, hST, hT, hdir, hm⟩ := Nat.find_spec hp
  refine ⟨J, T, f, hST, hT, hdir, fun K U g hTU hU hd => ?_⟩
  have hcard := Nat.find_min' hp
    (show P (projected U (g ∘ f)).card from ⟨K, U, g ∘ f, hST.trans hTU, hU, hd, rfl⟩)
  exact Finset.eq_of_subset_of_card_le (projected_antitone hTU) (hm ▸ hcard)

end DirectionSystems

end NIPOrders
