module

public import NIPOrders.Matchings
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Extension.Linear
public import Mathlib.Tactic.FinCases

/-!
# Comparing witnesses to inclusion of traces

This file supplies the set-theoretic arguments in Sections 5–6 of
*Independent cuts and linear orders*. The hypotheses on changing witnesses
and allowed orientations are stated as properties of binary relations.
-/

@[expose] public section

namespace NIPOrders

universe u v w

/-- The fibers of a bipartite relation, with the first argument fixed,
are linearly ordered by inclusion. -/
def NestedFibers {A : Type u} {B : Type v} (F : A → B → Prop) : Prop :=
  ∀ a a', (∀ b, F a b → F a' b) ∨ (∀ b, F a' b → F a b)

/-- A witness to an edge consists of a lower and an upper incidence at
the same point. There can be several points and several colors for an edge. -/
def Edge {A : Type u} {B : Type v} {X : Type w} {d : ℕ}
    (lower : Fin d → A → X → Prop) (upper : Fin d → B → X → Prop)
    (a : A) (b : B) : Prop :=
  ∃ i x, lower i a x ∧ upper i b x

/-- If every nonedge orders all pairs of its incident witnesses of each color,
then the complement of the edge relation is an intersection of nested factors. -/
theorem nested_factors_of_separated_witnesses
    {A : Type u} {B : Type v} {X : Type w} {d : ℕ}
    {lower : Fin d → A → X → Prop} {upper : Fin d → B → X → Prop}
    {r : X → X → Prop} [IsStrictOrder X r]
    (hsep : ∀ {i a b x y}, ¬ Edge lower upper a b →
      lower i a x → upper i b y → r x y) :
    ∃ F : Fin d → A → B → Prop, (∀ i, NestedFibers (F i)) ∧
      ∀ a b, (¬ Edge lower upper a b) ↔ ∀ i, F i a b := by
  classical
  let s : X → X → Prop := fun x y => x = y ∨ r x y
  let : IsPartialOrder X s :=
    { refl := fun _ => Or.inl rfl
      trans := by
        intro x y z hxy hyz
        rcases hxy with rfl | hxy
        · exact hyz
        rcases hyz with rfl | hyz
        · exact Or.inr hxy
        exact Or.inr (_root_.trans hxy hyz)
      antisymm := by
        intro x y hxy hyx
        rcases hxy with hxy | hxy
        · exact hxy
        rcases hyx with hyx | hyx
        · exact hyx.symm
        exact (irrefl x (_root_.trans hxy hyx)).elim }
  obtain ⟨leOrd, hOrd, hext⟩ := extend_partialOrder s
  let : IsLinearOrder X leOrd := hOrd
  let ltOrd : X → X → Prop := fun x y => leOrd x y ∧ ¬ leOrd y x
  have hlt : ∀ {x y}, r x y → ltOrd x y := by
    intro x y h
    refine ⟨hext x y (Or.inr h), fun hrev => ?_⟩
    have heq : x = y := antisymm (hext x y (Or.inr h)) hrev
    exact irrefl y (heq ▸ h)
  let F : Fin d → A → B → Prop := fun i a b =>
    ∀ x y, lower i a x → upper i b y → ltOrd x y
  refine ⟨F, ?_, ?_⟩
  · intro i a a'
    by_contra! h
    obtain ⟨⟨b, hb, hb'⟩, ⟨b', ha', ha⟩⟩ := h
    simp only [F, ltOrd, not_forall] at hb' ha
    obtain ⟨x', y, hx', hy, hc'⟩ := hb'
    obtain ⟨x, y', hx, hy', hc⟩ := ha
    have hxy := hb x y hx hy
    have hxy' := ha' x' y' hx' hy'
    have hfail : ∀ {t s}, ¬ ltOrd t s → leOrd s t := by
      intro t s hts
      rcases total_of leOrd t s with hlt | hge
      · by_contra hn
        exact hts ⟨hlt, hn⟩
      · exact hge
    exact hxy.2 (_root_.trans (hfail hc') (_root_.trans hxy'.1 (hfail hc)))
  · intro a b
    constructor
    · intro h i x y hx hy
      exact hlt (hsep h hx hy)
    · rintro h ⟨i, x, hx, hy⟩
      exact (h i x x hx hy).2 (refl x)

/-- An intersection of `d` relations with nested fibers has no induced
matching of size `d + 1` in its complement. -/
theorem not_inducedMatching_of_nested_factors
    {A : Type u} {B : Type v} {d : ℕ} {F : Fin d → A → B → Prop}
    (hnested : ∀ i, NestedFibers (F i)) :
    ¬ HasInducedMatching (fun a b => ¬ ∀ i, F i a b) (d + 1) := by
  classical
  rintro ⟨a, b, hab⟩
  have hdiag : ∀ i, ∃ c, ¬ F c (a i) (b i) := by
    intro i
    exact not_forall.mp ((hab i i).mpr rfl)
  choose c hc using hdiag
  have hinj : Function.Injective c := by
    intro i j hij
    by_contra hne
    have hcross (i j) (hne : i ≠ j) : ∀ k, F k (a i) (b j) := by
      by_contra h
      exact hne ((hab i j).mp h)
    rcases hnested (c i) (a i) (a j) with h | h
    · exact hc j (hij ▸ h (b j) (hcross i j hne (c i)))
    · exact hc i (h (b i) (hcross j i (Ne.symm hne) (c i)))
  have := Fintype.card_le_of_injective c hinj
  simp only [Fintype.card_fin] at this
  exact Nat.not_succ_le_self d this

/-- The bound on induced matchings follows directly from strict separation
of witnesses of the same color on nonedges. -/
theorem not_inducedMatching_of_separated_witnesses
    {A : Type u} {B : Type v} {X : Type w} {d : ℕ}
    {lower : Fin d → A → X → Prop} {upper : Fin d → B → X → Prop}
    {r : X → X → Prop} [IsStrictOrder X r]
    (hsep : ∀ {i a b x y}, ¬ Edge lower upper a b →
      lower i a x → upper i b y → r x y) :
    ¬ HasInducedMatching (Edge lower upper) (d + 1) := by
  obtain ⟨F, hF, hsame⟩ := nested_factors_of_separated_witnesses hsep
  have heq : Edge lower upper = fun a b => ¬ ∀ i, F i a b := by
    classical
    funext a b
    exact propext (not_not.symm.trans (not_congr (hsame a b)))
  rw [heq]
  exact not_inducedMatching_of_nested_factors hF

section TraceComparison

variable {X : Type u} {Z : Type v} {n : ℕ}

/-- Position of a fixed column. The last three positions are reserved for
the left variable column, the order of comparison, and the right variable column. -/
def fixedPosition (i : Fin (n + 1)) : Fin (n + 4) := i.castAdd 3

/-- Position of the left variable column. -/
def leftPosition (n : ℕ) : Fin (n + 4) := ⟨n + 1, by omega⟩

/-- Position of the order of comparison. -/
def middlePosition (n : ℕ) : Fin (n + 4) := ⟨n + 2, by omega⟩

/-- Position of the right variable column. -/
def rightPosition (n : ℕ) : Fin (n + 4) := ⟨n + 3, by omega⟩

/-- The alternating word of length `n + 3` ending in zero. -/
def alternatingBit (i : Fin (n + 3)) : Bool :=
  decide ((n + 2 - i.val) % 2 = 1)

/-- The row and column data of the comparison. The family of row domains may
be restricted before forming this structure, by taking `X` to be a subtype. -/
structure TraceComparison (n : ℕ) (X : Type u) (Z : Type v) where
  test : X → Z → Bool
  domains : Fin (n + 4) → Set Z
  fixed : Fin (n + 1) → Z
  fixed_mem : ∀ i, fixed i ∈ domains (fixedPosition i)
  equivalent : X → X → Prop
  test_eq_of_equivalent :
    ∀ {x y}, equivalent x y → ∀ ⦃g z⦄, z ∈ domains g → test x z = test y z

namespace TraceComparison

variable (S : TraceComparison n X Z)

/-- At one position every column giving bit `e` at `x` gives that bit at `y`. -/
def Retains (g : Fin (n + 4)) (e : Bool) (x y : X) : Prop :=
  ∀ c ∈ S.domains g, S.test x c = e → S.test y c = e

theorem retains_trans {g e x y z}
    (hxy : S.Retains g e x y) (hyz : S.Retains g e y z) :
    S.Retains g e x z :=
  fun c hc h => hyz c hc (hxy c hc h)

/-- Strict inclusion of positive traces on the column domain at `g`. -/
def StrictTrace (g : Fin (n + 4)) (x y : X) : Prop :=
  S.Retains g true x y ∧ ¬ S.Retains g true y x

instance strictTrace_isStrictOrder (g : Fin (n + 4)) :
    IsStrictOrder X (S.StrictTrace g) where
  irrefl _ h := h.2 h.1
  trans _ _ _ hxy hyz :=
    ⟨S.retains_trans hxy.1 hyz.1, fun h => hxy.2 (S.retains_trans hyz.1 h)⟩

theorem retains_false_iff {g x y} :
    S.Retains g false x y ↔ S.Retains g true y x := by
  constructor <;> intro h c hc hbit <;>
    cases hb : S.test _ c <;> simp_all [Retains]

/-- A bit is allowed if the opposite strict inclusion does not hold. -/
def Allows (g : Fin (n + 4)) (e : Bool) (x y : X) : Prop :=
  if e then ¬ S.StrictTrace g x y else ¬ S.StrictTrace g y x

theorem allows_of_test {g e x y c} (hc : c ∈ S.domains g)
    (hx : S.test x c = e) (hy : S.test y c = !e) :
    S.Allows g e x y := by
  cases e
  · intro h
    exact Bool.noConfusion (hx.symm.trans (h.1 c hc hy))
  · intro h
    exact Bool.noConfusion (hy.symm.trans (h.1 c hc hx))

/-- The consequence of (5.1) used in the comparison. Inequivalent rows
cannot allow the alternating word at any `n + 3` increasing positions. -/
def NoAlternation : Prop :=
  ∀ {x y}, ¬ S.equivalent x y →
    ∀ f : Fin (n + 3) → Fin (n + 4), StrictMono f →
      ¬ ∀ j, S.Allows (f j) (alternatingBit j) x y

/-- A local form of the bound for pairs distinguished by a given
column. The column can lie in a smaller type-definable domain. -/
def NoAlternationAt (z : Z) : Prop :=
  ∀ {x y}, S.test x z ≠ S.test y z →
    ∀ f : Fin (n + 3) → Fin (n + 4), StrictMono f →
      ¬ ∀ j, S.Allows (f j) (alternatingBit j) x y

theorem noAlternationAt_of_mem (h : S.NoAlternation) {g z} (hz : z ∈ S.domains g) :
    S.NoAlternationAt z :=
  fun e => h (fun he => e (S.test_eq_of_equivalent he hz))

/-- The row gives zero at the left column and one at the right column. -/
def HasEndpoints (z v : Z) (x : X) : Prop :=
  S.test x z = false ∧ S.test x v = true

/-- The condition of Proposition 6.4, for any number of fixed positions.
Each prescription uses at most `n + 2` positions. -/
def CanMove (z v : Z) (I : Finset (Fin (n + 1))) (u : X) : Prop :=
  ∀ (H : Finset (Fin (n + 4))) (bits : Fin (n + 4) → Bool), H.card ≤ n + 2 →
    ∃ y, S.HasEndpoints z v y ∧
      (∀ g ∈ H, S.Retains g (bits g) u y) ∧
      ∀ j ∈ I, fixedPosition j ∈ H → S.test y (S.fixed j) = bits (fixedPosition j)

/-- A witness to the failure of inclusion, within the section with the
prescribed bits at the fixed columns. -/
def Witness (word : Fin (n + 1) → Bool) (z v : Z) (u : X) : Prop :=
  (∀ i, S.test u (S.fixed i) = word i) ∧ S.HasEndpoints z v u

/-- A witness of color `i` has the movement property at all fixed
positions other than `i`. -/
def ColoredWitness (word : Fin (n + 1) → Bool) (i : Fin (n + 1))
    (z v : Z) (u : X) : Prop :=
  S.Witness word z v u ∧ S.CanMove z v (Finset.univ.erase i) u

private theorem omit_fixedPosition (i : Fin (n + 1)) (j : Fin n) :
    (fixedPosition i).succAbove (j.castAdd 3) = fixedPosition (i.succAbove j) := by
  apply Fin.ext
  have heq : (j.castAdd 3).castSucc < fixedPosition i ↔ j.castSucc < i := Iff.rfl
  by_cases h : j.castSucc < i
  · simp only [Fin.succAbove_of_castSucc_lt _ _ h,
      Fin.succAbove_of_castSucc_lt _ _ (heq.mpr h)]
    rfl
  · simp only [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h),
      Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt (mt heq.mp h))]
    rfl

private theorem omit_tailPosition (i : Fin (n + 1)) (j : Fin 3) :
    ((fixedPosition i).succAbove (Fin.natAdd n j)).val = n + j.val + 1 := by
  rw [Fin.succAbove_of_le_castSucc]
  · rfl
  · change i.val ≤ n + j.val
    have := i.isLt
    omega

private def prefixBit (i : Fin (n + 1)) (g : Fin (n + 4)) : Bool :=
  decide ((n + 2 - (g.val - if i.val < g.val then 1 else 0)) % 2 = 1)

private theorem prefixBit_eq (i : Fin (n + 1)) (j : Fin n) :
    prefixBit i (fixedPosition (i.succAbove j)) = alternatingBit (j.castAdd 3) := by
  by_cases h : j.castSucc < i
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    have : ¬ i.val < j.val := Nat.not_lt_of_ge h.le
    simp [prefixBit, alternatingBit, fixedPosition, this]
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
    have : i.val < j.val + 1 := Nat.lt_succ_of_le (le_of_not_gt h)
    simp [prefixBit, alternatingBit, fixedPosition, this]

private theorem fixedPosition_lt_left (i : Fin (n + 1)) :
    fixedPosition i < leftPosition n := i.isLt

private theorem left_lt_middle : leftPosition n < middlePosition n := Nat.lt_succ_self _
private theorem middle_lt_right : middlePosition n < rightPosition n := Nat.lt_succ_self _

private theorem card_erase_two {g h : Fin (n + 4)} (hgh : g ≠ h) :
    ((Finset.univ.erase g).erase h).card = n + 2 := by
  rw [Finset.card_erase_of_mem (by simp [hgh.symm]), Finset.card_erase_of_mem (by simp)]
  simp [Fintype.card_fin]

/-- The two prescriptions of (6.1), followed by the prohibited alternating word
at the retained columns and the three last positions. This proves (6.2). -/
theorem separation_of_colored_witnesses_at
    {word : Fin (n + 1) → Bool} {i z z' v v' u u'}
    (hAlt : S.NoAlternationAt z)
    (hz : z ∈ S.domains (leftPosition n)) (hv' : v' ∈ S.domains (rightPosition n))
    (hu : S.ColoredWitness word i z v u) (hu' : S.ColoredWitness word i z' v' u')
    (hcross : ¬ ∃ x, S.Witness word z v' x) :
    S.StrictTrace (middlePosition n) u u' := by
  classical
  let a := leftPosition n
  let h := middlePosition n
  let b := rightPosition n
  have hah : a < h := left_lt_middle
  have hhb : h < b := middle_lt_right
  have hab := hah.trans hhb
  have ha i : fixedPosition i < a := fixedPosition_lt_left i
  let H := (Finset.univ.erase (fixedPosition i)).erase a
  let H' := (Finset.univ.erase (fixedPosition i)).erase b
  let bits := fun g => if g = h then true else if g = b then false else prefixBit i g
  let bits' := fun g => if g = a then true else if g = h then false else !prefixBit i g
  have hcard : H.card ≤ n + 2 := (card_erase_two (ha i).ne).le
  have hcard' : H'.card ≤ n + 2 := (card_erase_two ((ha i).trans hab).ne).le
  obtain ⟨y, hy, hre, hfixed⟩ := hu.2 H bits hcard
  obtain ⟨y', hy', hre', hfixed'⟩ := hu'.2 H' bits' hcard'
  have hu_v' : S.test u v' = false := by
    cases hx : S.test u v'
    · rfl
    · exact (hcross ⟨u, hu.1.1, hu.1.2.1, hx⟩).elim
  have hu'_z : S.test u' z = true := by
    cases hx : S.test u' z
    · exact (hcross ⟨u', hu'.1.1, hx, hu'.1.2.2⟩).elim
    · rfl
  have hbH : b ∈ H := by simp [H, hab.ne.symm, ((ha i).trans hab).ne.symm]
  have haH' : a ∈ H' := by simp [H', hab.ne, (ha i).ne.symm]
  have hhH : h ∈ H := by simp [H, hah.ne.symm, ((ha i).trans hah).ne.symm]
  have hhH' : h ∈ H' := by simp [H', hhb.ne, ((ha i).trans hah).ne.symm]
  have hbits_b : bits b = false := by simp [bits, hhb.ne.symm]
  have hbits'_a : bits' a = true := by simp [bits']
  have hbits_h : bits h = true := by simp [bits]
  have hbits'_h : bits' h = false := by simp [bits', hah.ne.symm]
  have hy_v' : S.test y v' = false := by
    have hm := hre b hbH
    rw [hbits_b] at hm
    exact hm v' hv' hu_v'
  have hy'_z : S.test y' z = true := by
    have hm := hre' a haH'
    rw [hbits'_a] at hm
    exact hm z hz hu'_z
  have hret : S.Retains h true u y := hbits_h ▸ hre h hhH
  have hret' : S.Retains h true y' u' := S.retains_false_iff.mp (hbits'_h ▸ hre' h hhH')
  have hne : S.test y z ≠ S.test y' z := by rw [hy.1, hy'_z]; decide
  have hyy' : S.StrictTrace h y y' := by
    by_contra hn
    apply hAlt hne (fixedPosition i).succAbove (Fin.strictMono_succAbove _)
    intro j
    induction j using Fin.addCases with
    | left j =>
      rw [omit_fixedPosition]
      let m := i.succAbove j
      have hm : m ∈ Finset.univ.erase i := by simp [m, Fin.succAbove_ne]
      have hmf : fixedPosition m ≠ fixedPosition i := by
        intro he
        exact Fin.succAbove_ne i j (Fin.ext (congrArg (fun k : Fin (n + 4) => k.val) he))
      have hm₁ : fixedPosition m ∈ H := by simp [H, hmf, (ha m).ne]
      have hm₂ : fixedPosition m ∈ H' := by simp [H', hmf, ((ha m).trans hab).ne]
      apply S.allows_of_test (S.fixed_mem m)
      · simpa only [bits, ite_eq_right ((ha m).trans hah).ne, ite_eq_right ((ha m).trans hab).ne,
          prefixBit_eq, m] using hfixed m hm hm₁
      · simpa only [bits', ite_eq_right (ha m).ne, ite_eq_right ((ha m).trans hah).ne,
          prefixBit_eq, m] using hfixed' m hm hm₂
    | right j =>
      have hval := omit_tailPosition i j
      fin_cases j
      · have hpos : (fixedPosition i).succAbove (Fin.natAdd n (0 : Fin 3)) = a := Fin.ext hval
        have hc : alternatingBit (Fin.natAdd n (0 : Fin 3)) = false := by
          unfold alternatingBit
          change decide ((n + 2 - (n + 0)) % 2 = 1) = false
          rw [show n + 2 - (n + 0) = 2 by omega]
          rfl
        change S.Allows ((fixedPosition i).succAbove (Fin.natAdd n (0 : Fin 3)))
          (alternatingBit (Fin.natAdd n (0 : Fin 3))) y y'
        rw [hpos, hc]
        exact S.allows_of_test hz hy.1 hy'_z
      · have hpos : (fixedPosition i).succAbove (Fin.natAdd n (1 : Fin 3)) = h := Fin.ext hval
        have hc : alternatingBit (Fin.natAdd n (1 : Fin 3)) = true := by
          unfold alternatingBit
          change decide ((n + 2 - (n + 1)) % 2 = 1) = true
          rw [show n + 2 - (n + 1) = 1 by omega]
          rfl
        change S.Allows ((fixedPosition i).succAbove (Fin.natAdd n (1 : Fin 3)))
          (alternatingBit (Fin.natAdd n (1 : Fin 3))) y y'
        rw [hpos, hc]
        exact hn
      · have hpos : (fixedPosition i).succAbove (Fin.natAdd n (2 : Fin 3)) = b := Fin.ext hval
        have hc : alternatingBit (Fin.natAdd n (2 : Fin 3)) = false := by simp [alternatingBit]
        change S.Allows ((fixedPosition i).succAbove (Fin.natAdd n (2 : Fin 3)))
          (alternatingBit (Fin.natAdd n (2 : Fin 3))) y y'
        rw [hpos, hc]
        exact S.allows_of_test hv' hy_v' hy'.2
  refine ⟨S.retains_trans hret (S.retains_trans hyy'.1 hret'), fun hrev => ?_⟩
  exact hyy'.2 (S.retains_trans hret' (S.retains_trans hrev hret))

theorem separation_of_colored_witnesses
    (hAlt : S.NoAlternation)
    {word : Fin (n + 1) → Bool} {i z z' v v' u u'}
    (hz : z ∈ S.domains (leftPosition n)) (hv' : v' ∈ S.domains (rightPosition n))
    (hu : S.ColoredWitness word i z v u) (hu' : S.ColoredWitness word i z' v' u')
    (hcross : ¬ ∃ x, S.Witness word z v' x) :
    S.StrictTrace (middlePosition n) u u' :=
  S.separation_of_colored_witnesses_at (S.noAlternationAt_of_mem hAlt hz) hz hv' hu hu' hcross

/-- The two rows separated at a fixed column can be replaced by a common upper
bound for each prescription. If that upper bound still has the old movement
property, the row in the section gains the fixed column where the two differed. -/
theorem move_insert {z v : Z} {I : Finset (Fin (n + 1))} {j s t}
    (hdiff : S.test s (S.fixed j) ≠ S.test t (S.fixed j))
    (hbound : ∀ (H : Finset (Fin (n + 4))) (bits : Fin (n + 4) → Bool),
      H.card ≤ n + 2 →
      ∃ x, S.CanMove z v I x ∧
        ∀ g ∈ H, S.Retains g (bits g) s x ∧ S.Retains g (bits g) t x) :
    S.CanMove z v (insert j I) s := by
  classical
  intro H bits hcard
  obtain ⟨x, hmove, hretain⟩ := hbound H bits hcard
  obtain ⟨y, hy, hret, hfixed⟩ := hmove H bits hcard
  refine ⟨y, hy, fun g hg => S.retains_trans (hretain g hg).1 (hret g hg), ?_⟩
  intro k hk hkg
  rcases Finset.mem_insert.mp hk with rfl | hk
  · have hx : S.test x (S.fixed k) = bits (fixedPosition k) := by
      have hbit : S.test s (S.fixed k) = bits (fixedPosition k) ∨
          S.test t (S.fixed k) = bits (fixedPosition k) := by
        cases hs : S.test s (S.fixed k) <;> cases ht : S.test t (S.fixed k) <;>
          cases hb : bits (fixedPosition k) <;> simp_all
      rcases hbit with hb | hb
      · exact (hretain _ hkg).1 _ (S.fixed_mem k) hb
      · exact (hretain _ hkg).2 _ (S.fixed_mem k) hb
    exact hret _ hkg _ (S.fixed_mem k) hx
  · exact hfixed k hk hkg

/-- The finite induction in Proposition 6.4. Its hypothesis supplies the two
rows and their common upper bounds at each step. -/
theorem exists_coloredWitness {word : Fin (n + 1) → Bool} {z v : Z}
    (hex : ∃ u, S.Witness word z v u)
    (hstep : ∀ (I : Finset (Fin (n + 1))) u, I.card < n →
      S.Witness word z v u → S.CanMove z v I u →
      ∃ j ∉ I, ∃ s t, S.Witness word z v s ∧ S.test s (S.fixed j) ≠ S.test t (S.fixed j) ∧
        ∀ (H : Finset (Fin (n + 4))) (bits : Fin (n + 4) → Bool), H.card ≤ n + 2 →
          ∃ x, S.CanMove z v I x ∧
            ∀ g ∈ H, S.Retains g (bits g) s x ∧ S.Retains g (bits g) t x) :
    ∃ i u, S.ColoredWitness word i z v u := by
  classical
  have hind (k : ℕ) (hk : k ≤ n) :
      ∃ (I : Finset (Fin (n + 1))) (u : X), I.card = k ∧
        S.Witness word z v u ∧ S.CanMove z v I u := by
    induction k with
    | zero =>
      obtain ⟨u, hu⟩ := hex
      refine ⟨∅, u, rfl, hu, fun H bits _ => ⟨u, hu.2, ?_, ?_⟩⟩
      · exact fun _ _ _ _ h => h
      · simp
    | succ k ih =>
      obtain ⟨I, u, hI, hu, hmove⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨j, hj, s, t, hs, hdiff, hbound⟩ :=
        hstep I u (hI ▸ Nat.lt_of_succ_le hk) hu hmove
      refine ⟨insert j I, s, ?_, hs, S.move_insert hdiff hbound⟩
      rw [Finset.card_insert_of_notMem hj, hI]
  obtain ⟨I, u, hI, hu, hmove⟩ := hind n le_rfl
  have hex : ∃ j, j ∉ I := by
    by_contra! h
    have heq : I = Finset.univ := Finset.eq_univ_of_forall h
    simp [heq] at hI
  obtain ⟨j, hj⟩ := hex
  have hsub : I ⊆ Finset.univ.erase j := fun k hk =>
    Finset.mem_erase.mpr ⟨fun heq => hj (heq ▸ hk), Finset.mem_univ k⟩
  have hcard : I.card = (Finset.univ.erase j).card := by
    rw [hI, Finset.card_erase_of_mem (Finset.mem_univ j)]
    simp
  have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
  exact ⟨j, u, hu, heq ▸ hmove⟩

/-- Failure of inclusion between column traces on rows with the fixed word. -/
def FailsInclusion (word : Fin (n + 1) → Bool) (z v : Z) : Prop :=
  ∃ x, S.Witness word z v x

/-- The inclusion relation of Theorem 6.2 factors into at most `n + 1`
relations with nested fibers. Columns range over their respective domains. -/
theorem traceInclusion_factors (word : Fin (n + 1) → Bool)
    (hAlt : S.NoAlternation)
    (hcolor : ∀ z ∈ S.domains (leftPosition n), ∀ v ∈ S.domains (rightPosition n),
      S.FailsInclusion word z v → ∃ i x, S.ColoredWitness word i z v x) :
    ∃ F : Fin (n + 1) → S.domains (leftPosition n) → S.domains (rightPosition n) → Prop,
      (∀ i, NestedFibers (F i)) ∧
      ∀ z v, (¬ S.FailsInclusion word z.1 v.1) ↔ ∀ i, F i z v := by
  let L := S.domains (leftPosition n)
  let U := S.domains (rightPosition n)
  let lower : Fin (n + 1) → L → X → Prop :=
    fun i z u => ∃ v : U, S.ColoredWitness word i z.1 v.1 u
  let upper : Fin (n + 1) → U → X → Prop :=
    fun i v u => ∃ z : L, S.ColoredWitness word i z.1 v.1 u
  have heq (z : L) (v : U) : Edge lower upper z v ↔ S.FailsInclusion word z.1 v.1 := by
    constructor
    · rintro ⟨i, u, ⟨v', hv'⟩, ⟨z', hz'⟩⟩
      exact ⟨u, hv'.1.1, hv'.1.2.1, hz'.1.2.2⟩
    · intro h
      obtain ⟨i, u, hu⟩ := hcolor z z.2 v v.2 h
      exact ⟨i, u, ⟨v, hu⟩, ⟨z, hu⟩⟩
  have hsep {i : Fin (n + 1)} {z : L} {v : U} {u u' : X}
      (hne : ¬ Edge lower upper z v) (hl : lower i z u) (hr : upper i v u') :
      S.StrictTrace (middlePosition n) u u' := by
    obtain ⟨v', hv'⟩ := hl
    obtain ⟨z', hz'⟩ := hr
    exact S.separation_of_colored_witnesses hAlt z.2 v.2 hv' hz' (fun h => hne ((heq z v).mpr h))
  obtain ⟨F, hnested, hF⟩ := nested_factors_of_separated_witnesses hsep
  exact ⟨F, hnested, fun z v => (not_congr (heq z v)).symm.trans (hF z v)⟩

/-- The negation of the inclusion relation has no induced matching of
size `n + 2`. -/
theorem traceInclusion_not_inducedMatching (word : Fin (n + 1) → Bool)
    (hAlt : S.NoAlternation)
    (hcolor : ∀ z ∈ S.domains (leftPosition n), ∀ v ∈ S.domains (rightPosition n),
      S.FailsInclusion word z v → ∃ i x, S.ColoredWitness word i z v x) :
    ¬ HasInducedMatching
      (fun (z : S.domains (leftPosition n)) (v : S.domains (rightPosition n)) =>
        S.FailsInclusion word z.1 v.1) (n + 2) := by
  classical
  obtain ⟨F, hnested, hF⟩ := S.traceInclusion_factors word hAlt hcolor
  have heq (z : S.domains (leftPosition n)) (v : S.domains (rightPosition n)) :
      S.FailsInclusion word z.1 v.1 ↔ ¬ ∀ i, F i z v :=
    not_not.symm.trans (not_congr (hF z v))
  rintro ⟨a, b, hm⟩
  apply not_inducedMatching_of_nested_factors hnested
  exact ⟨a, b, fun i j => (heq (a i) (b j)).symm.trans (hm i j)⟩

/-- The alternating word on the fixed positions ending in one. Appending zero
at the left column and one at the right column gives the full alternating word
used to define an edge. -/
def sectionWord (j : Fin (n + 1)) : Bool :=
  !alternatingBit (j.castAdd 2)

/-- On the fixed columns and two endpoints, the two opposite alternating
assignments are incompatible as realized assignments. -/
theorem opposed_witnesses_disjoint_at
    {z v x y} (hAlt : S.NoAlternationAt z) (hz : z ∈ S.domains (leftPosition n)) (hv : v ∈ S.domains (rightPosition n))
    (hx : S.Witness sectionWord z v x)
    (hy : (∀ i, S.test y (S.fixed i) = !sectionWord i) ∧ S.test y z = true ∧ S.test y v = false) :
    False := by
  have hne : S.test y z ≠ S.test x z := by rw [hy.2.1, hx.2.1]; decide
  apply hAlt hne (middlePosition n).succAbove (Fin.strictMono_succAbove _)
  intro j
  refine Fin.addCases (m := n + 1) (n := 2) ?_ ?_ j
  · intro j
    have hl : (j.castAdd 2).castSucc < middlePosition n :=
      (fixedPosition_lt_left j).trans left_lt_middle
    rw [Fin.succAbove_of_castSucc_lt _ _ hl]
    change S.Allows (fixedPosition j) (alternatingBit (j.castAdd 2)) y x
    apply S.allows_of_test (S.fixed_mem j)
    · simpa [sectionWord] using hy.1 j
    · exact hx.1 j
  · intro j
    fin_cases j
    · change S.Allows ((middlePosition n).succAbove (Fin.natAdd (n + 1) (0 : Fin 2)))
        (alternatingBit (n := n) (Fin.natAdd (n + 1) (0 : Fin 2))) y x
      have hh : (Fin.natAdd (n + 1) (0 : Fin 2)).castSucc < middlePosition n :=
        left_lt_middle
      rw [Fin.succAbove_of_castSucc_lt _ _ hh]
      have hc : alternatingBit (n := n) (Fin.natAdd (n + 1) (0 : Fin 2)) = true := by
        unfold alternatingBit
        change decide ((n + 2 - (n + 1 + 0)) % 2 = 1) = true
        rw [show n + 2 - (n + 1 + 0) = 1 by omega]
        rfl
      rw [hc]
      exact S.allows_of_test hz hy.2.1 hx.2.1
    · change S.Allows ((middlePosition n).succAbove (Fin.natAdd (n + 1) (1 : Fin 2)))
        (alternatingBit (n := n) (Fin.natAdd (n + 1) (1 : Fin 2))) y x
      have hh : middlePosition n ≤ (Fin.natAdd (n + 1) (1 : Fin 2)).castSucc :=
        le_rfl
      rw [Fin.succAbove_of_le_castSucc _ _ hh]
      have hc : alternatingBit (n := n) (Fin.natAdd (n + 1) (1 : Fin 2)) = false := by
        simp [alternatingBit, Nat.add_assoc]
      rw [hc]
      exact S.allows_of_test hv hy.2.2 hx.2.2

theorem opposed_witnesses_disjoint
    (hAlt : S.NoAlternation)
    {z v x y} (hz : z ∈ S.domains (leftPosition n)) (hv : v ∈ S.domains (rightPosition n))
    (hx : S.Witness sectionWord z v x)
    (hy : (∀ i, S.test y (S.fixed i) = !sectionWord i) ∧ S.test y z = true ∧ S.test y v = false) :
    False :=
  S.opposed_witnesses_disjoint_at (S.noAlternationAt_of_mem hAlt hz) hz hv hx hy

end TraceComparison

end TraceComparison

end NIPOrders
