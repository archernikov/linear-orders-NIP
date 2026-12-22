module

public import NIPOrders.Cuts.IndependentCuts

/-!
# Simultaneous cut tables and pure columns

Interleave groups of rows to realize a finite table for the prescribed
cuts. The table survives restriction of the columns. Reflection transports
formulas on products to refinements and gives finite satisfiability in
both directions between a row and a column.
-/

@[expose] public section
namespace NIPOrders.Cuts

/-! ## Interleaving a finite group of rows at every step -/

section Rows
universe u
variable {X : Type u} [Graph X] [Saturated X] [Nonempty X] {R : X → X → Prop}
  {J P K : Type} [Finite J] [Finite P] [Finite K]
  {s : Stage J R} {B : Base X} {F : P → Ultrafilter X} {w : P → J → Bool}

theorem Stage.Reflecting.groups (hs : s.Reflecting) (hB : s.base ≤ B)
    (hf : ∀ p, Co s.base s.sys.row (F p)) (hw : ∀ p, s.sys.Word R (F p) (w p))
    (q : K → J) (v : K → Bool) (n : ℕ) :
    ∃ (x : P → Fin n → X) (z : K → Fin n → X),
      (∀ p i, s.sys.row (x p i) ∧ Follows (F p) B (x p i)) ∧
      (∀ k i, s.sys.col (q k) (z k i)) ∧
      (∀ p p' i j, i ≠ j → s.sys.sep (x p i) (x p' j)) ∧
      (∀ p k i j, j < i → (R (x p i) (z k j) ↔ w p (q k) = true)) ∧
      (∀ p k i j, i < j → (R (x p i) (z k j) ↔ v k = false)) := by
  induction n with
  | zero => exact ⟨fun _ => Fin.elim0, fun _ => Fin.elim0, fun _ i => i.elim0,
      fun _ i => i.elim0, fun _ _ i => i.elim0, fun _ _ i => i.elim0, fun _ _ i => i.elim0⟩
  | succ n ih =>
    obtain ⟨x, z, hx, hz, hsep, hbelow, habove⟩ := ih
    let C := B.add (x, z)
    have hC : B ≤ C := B.le_add _
    have h := hB.trans hC
    have hm : C.Contains (x, z) := B.contains_add _
    simp only [Base.contains_pair, Base.contains_array] at hm
    choose y hy using fun p => Follows.realize (F p) C
    choose G hg hg' using fun k => hs.column (q k) (!v k)
    choose u hu using fun k => Follows.realize (G k) C
    have hy' (p) := (hf p).mem hs.row h (hy p)
    have hs' (p p' i) := hs.sep (hx p' i).1 ((hy p).fs_of_mem (hf p).based h (hm.1 p' i))
    refine ⟨fun p => Fin.snoc (x p) (y p), fun k => Fin.snoc (z k) (u k), ?_, ?_, ?_, ?_, ?_⟩
    · intro p i
      cases i using Fin.lastCases with
      | last => simpa using And.intro (hy' p) ((hy p).mono hC)
      | cast i => simpa using hx p i
    · intro k i
      cases i using Fin.lastCases with
      | last => simpa using (hg k).mem (hs.col (q k)) h (hu k)
      | cast i => simpa using hz k i
    · intro p p' i j e
      cases i using Fin.lastCases <;> cases j using Fin.lastCases
      · exact (e rfl).elim
      · simpa using hs' p p' _
      · simpa using s.reg.sep.symm (hs' p' p _)
      · simpa using hsep p p' _ _ (fun t => e (congrArg Fin.castSucc t))
    · intro p k i j e
      cases i using Fin.lastCases <;> cases j using Fin.lastCases
      · exact (lt_irrefl _ e).elim
      · rename_i j
        simpa using (hw p (q k)).at_param (s.test.mono h) (hz k j) (hm.2 k j) (hy p)
      · exact ((Fin.le_last _).not_gt e).elim
      · simpa using hbelow p k _ _ (Fin.castSucc_lt_castSucc_iff.mp e)
    · intro p k i j e
      cases i using Fin.lastCases <;> cases j using Fin.lastCases
      · exact (lt_irrefl _ e).elim
      · exact ((Fin.le_last _).not_gt e).elim
      · rename_i i
        simpa using (hg' k).at_param ((D₂.swap s.test).mono h) (hx p i).1 (hm.1 p i) (hu k)
      · simpa using habove p k _ _ (Fin.castSucc_lt_castSucc_iff.mp e)

end Rows

/-!
## Finite tables of simultaneous cuts

Each diagonal is witnessed separately. In its description every
occurrence of a principal column involves just that column and the
chosen rows. The remaining columns are auxiliary.
-/

section Table
open Function
universe u
variable {X : Type u} {R : X → X → Prop} {I H : Type}
  {d n m k r : ℕ} {S : Sys I X} {a : Fin r → I} {f : H → I} {b : H → Bool}

abbrev Lists (r n : ℕ) (X : Type u) := Fin r → Fin n → X

def Pins (R : X → X → Prop) (h : H → X) (b : H → Bool) (η : Bool) (x : X) :=
  ∀ i, R x (h i) ↔ switch η (b i) = true

def Reads (R : X → X → Prop) (x : Fin m → X) (C : Lists r n X)
    (p : Fin r → Fin m → Fin n) (t : Fin r → Bool) : Prop :=
  (∀ i j u, p i j < u → (R (x j) (C i u) ↔ t i = true)) ∧
  (∀ i j u, u < p i j → (R (x j) (C i u) ↔ t i = false))

def Diagonal (S : Sys I X) (R : X → X → Prop) (h : H → X) (b : H → Bool)
    (C : Lists r n X) (η : Bool) (p : Fin r → Fin m → Fin n) :=
  ∃ (w : I → Bool) (t : Fin r → Bool) (g : Sys.Grid I X m),
    (S.rows (Pins R h b η)).Pattern R w g ∧ Reads R g.1 C p t

def Table (S : Sys I X) (R : X → X → Prop) (a : Fin r → I) (f : H → I)
    (b : H → Bool) (h : H → X) (C : Lists r n X) : Prop :=
  (∀ i, S.col (f i) (h i)) ∧ (∀ i j, S.col (a i) (C i j)) ∧
  ∀ (m : ℕ) (η : Bool) (p : Fin r → Fin m → Fin n), (∀ i, StrictMono (p i)) →
    Diagonal S R h b C η p

theorem Table.sub {h : H → X} {C : Lists r n X} (ht : Table S R a f b h C)
    {e : Fin r → Fin k → Fin n} (he : ∀ i, StrictMono (e i)) :
    Table S R a f b h (fun i j => C i (e i j)) := by
  refine ⟨ht.1, fun i j => ht.2.1 i _, fun m η p hp => ?_⟩
  obtain ⟨w, t, g, hg, hl, hr⟩ := ht.2.2 m η (fun i => e i ∘ p i)
    (fun i => (he i).comp (hp i))
  exact ⟨w, t, g, hg, fun i j u hu => hl i j _ (he i hu),
    fun i j u hu => hr i j _ (he i hu)⟩

variable [Graph X] [Finite I] [Finite H] {A : Base X}

theorem Pins.definable (hr : D₂ A R) (b : H → Bool) (η : Bool) :
    D₂ A (fun h x => Pins R h b η x) :=
  D.all fun i => (hr.comp ((Sub.snd A).pair ((Sub.fst A).idx i))).iff (D.const A _)

theorem Table.td [Saturated X] [Nonempty X] (hs : S.Regular A) (hr : D₂ A R)
    (a : Fin r → I) (f : H → I) (b : H → Bool) (n : ℕ) :
    TD₂ A (fun h (C : Lists r n X) => Table S R a f b h C) := by
  let := Fintype.ofFinite I
  refine (TD.all fun i => (hs.col (f i)).comp ((Sub.fst A).idx i)).and
    ((TD.all fun i => TD.all fun j => (hs.col (a i)).comp (((Sub.snd A).idx i).idx j)).and ?_)
  refine TD.all fun m => TD.all fun η => TD.all fun p => TD.guard ?_ _
  unfold Diagonal
  refine TD.any fun w => TD.any fun t => TD.ex ?_
  let Y := ((H → X) × Lists r n X) × Sys.Grid I X m
  have g : Sub A (fun y : Y => y.2) := Sub.snd A
  have C : Sub A (fun y : Y => y.1.2) := (Sub.fst A).second
  have rel (i j u) := hr.comp ((g.first.idx j).pair ((C.idx i).idx u))
  have hf := hs.family_rows (p := fun h => Pins R h b η) (Pins.definable hr b η).td
  exact ((hf.pattern hr w m).comp ((Sub.fst A).first.pair g)).and
    ((TD.all fun i => TD.all fun j => TD.all fun u =>
      ((rel i j u).iff (D.const _ _)).td.guard _).and
      (TD.all fun i => TD.all fun j => TD.all fun u =>
      ((rel i j u).iff (D.const _ _)).td.guard _))

end Table

/-! ## Taking a diagonal through a table -/

section Diagonal
open Function
universe u
variable {X : Type u} {R : X → X → Prop} {I H : Type}
  {n r : ℕ} {S : Sys I X} {a : Fin r → I} {f : H → I} {b : H → Bool}
  {h : H → X} {C : Lists r n X} {q : I → X → Prop}

theorem Table.draw (ht : Table S R a f b h C)
    (hq : ∀ i, (∀ z, S.col i z → q i z) ∨ ∃ j, a j = i ∧ ∀ k, q i (C j k))
    (η : Bool) :
    ∃ w, Nonempty (((S.rows (Pins R h b η)).cols q).Draw R w n) := by
  classical
  obtain ⟨v, t, g, ⟨hr, hc, hs, h₁, h₂⟩, h₃, h₄⟩ := ht.2.2 n η (fun _ => id) (fun _ => strictMono_id)
  have choose (i : I) : ∃ (w : Bool) (c : Fin n → X),
      (∀ j, S.col i (c j) ∧ q i (c j)) ∧
      (∀ j k, j < k → (R (g.1 j) (c k) ↔ w = true)) ∧
      (∀ j k, k < j → (R (g.1 j) (c k) ↔ w = false)) := by
    rcases hq i with hi|⟨j, rfl, hj⟩
    · exact ⟨v i, g.2 i, fun j => ⟨hc i j, hi _ (hc i j)⟩, h₁ i, h₂ i⟩
    · exact ⟨t j, C j, fun k => ⟨ht.2.1 j k, hj k⟩, h₃ j, h₄ j⟩
  choose w z hz h₅ h₆ using choose
  exact ⟨w, ⟨g.1, z, hr, hz, hs, h₅, h₆⟩⟩

def guardAxes (a : Fin r → I) (P : Fin r → X → Prop) (i : I) (z : X) :=
  ∀ j, a j = i → P j z

theorem Table.guard [Finite I] (ha : Injective a)
    {P : Fin r → X → Prop} (ht : ∀ n, ∃ C : Lists r n X, Table S R a f b h C ∧
      ∀ i j, P i (C i j)) (η : Bool) :
    ((S.rows (Pins R h b η)).cols (guardAxes a P)).Long R := by
  classical
  refine Sys.long_of_all fun m => ?_
  obtain ⟨C, hC, hP⟩ := ht m
  apply hC.draw _ η
  intro i
  by_cases e : ∃ j, a j = i
  · obtain ⟨j, rfl⟩ := e
    exact Or.inr ⟨j, rfl, fun k j' h => by rw [ha h]; exact hP _ _⟩
  · exact Or.inl fun _ _ j h => (e ⟨j, h⟩).elim

end Diagonal

/-! ## Realizing cut tables with prescribed initial columns -/

section Tables
open Function
universe u
variable {X : Type u} [Graph X] [Nonempty X] [Saturated X] {R : X → X → Prop}
  {I H : Type} [Finite I] [Finite H] {d n N : ℕ} {s : Stage I R}
  {a : Fin (d + 1) → I} {f : H → I} {b : H → Bool} {c : Copies s a N}

theorem CutPlan.table (l : CutPlan c f b n)
    {h : H → X} (hh : ∀ i, c.st.sys.col (c.old (f i)) (h i))
    {U : Lists d n X} (hu : ∀ i j, c.st.sys.col (c.axis i.castSucc (l.ix i j)) (U i j)) :
    ∃ C : Lists (d + 1) n X, Table s.sys R a f b h C ∧ ∀ i, C i.castSucc = U i := by
  classical
  let P := Bool × Pt d n
  let K := Option (Bool × I)
  let q : K → c.idx := fun x => Option.elim x (c.axis (Fin.last d) l.last) (fun e => c.old e.2)
  let v : K → Bool := fun x => Option.elim x false (fun e => l.old e.1 e.2)
  let w (p : P) := l.w p.1 p.2
  let B := c.st.base.add (h, U)
  have hB : c.st.base ≤ B := c.st.base.le_add _
  have hm : B.Contains (h, U) := c.st.base.contains_add _
  simp only [Base.contains_pair, Base.contains_array] at hm
  choose F hf hw using fun p : P => c.reflect.co (show c.st.sys.Dir R (w p) from l.dir _ _)
  obtain ⟨x, z, hx, hz, hsep, hlo, hhi⟩ := c.reflect.groups hB hf hw q v n
  let C : Lists (d + 1) n X := Fin.lastCases (z none) U
  have hc (i : Fin d) : C i.castSucc = U i := by simp [C]
  have he : C (Fin.last d) = z none := by simp [C]
  refine ⟨C, ⟨fun i => Sys.col_of_le c.below.le (f i) (hh i), ?_, ?_⟩, hc⟩
  · intro i j
    cases i using Fin.lastCases with
    | last => rw [he]; exact c.col (hz none j)
    | cast i => rw [hc]; exact c.col (hu i j)
  · intro m η p hp
    let r (j : Fin m) : P := (η, fun i => p i.castSucc j)
    let g := p (Fin.last d)
    have hg : StrictMono g := hp _
    let y (j) := x (r j) (g j)
    let u (i : I) (j) := z (some (η, i)) (g j)
    let t : Fin (d + 1) → Bool := Fin.lastCases true (fun i => !l.signs η i)
    have hy (j) := (hx (r j) (g j)).2
    refine ⟨fun i => !l.old η i, t, (y, u), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro j
      refine ⟨Sys.row_of_le c.below.le (hx _ _).1, fun i => ?_⟩
      have hb := (hw (r j) (c.old (f i))).at_param (c.st.test.mono hB) (hh i)
        (hm.1 i) (hy j)
      simpa only [y, w, r, l.pins] using hb
    · exact fun i j => Sys.col_of_le c.below.le i (hz (some (η, i)) _)
    · exact fun j k e => Sys.sep_of_le c.below.le (hsep _ _ _ _ (hg.injective.ne e))
    · intro i j k e
      simpa [u, y, v] using hhi (r j) (some (η, i)) _ _ (hg e)
    · intro i j k e
      simpa [u, y, q, w, r, l.agree] using hlo (r j) (some (η, i)) _ _ (hg e)
    · intro i j k e
      cases i using Fin.lastCases with
      | last =>
        simpa [t, he, y, v] using hhi (r j) none (g j) k e
      | cast i =>
        have hb := (hw (r j) _).at_param (c.st.test.mono hB) (hu i k) (hm.2 i k) (hy j)
        have hn : ¬ k.val < (p i.castSucc j).val := e.asymm
        simpa [y, w, r, l.bits, hc, t, First, hn] using hb
    · intro i j k e
      cases i using Fin.lastCases with
      | last =>
        simpa [t, he, y, q, w, r, l.tail] using hlo (r j) none (g j) k e
      | cast i =>
        have hb := (hw (r j) _).at_param (c.st.test.mono hB) (hu i k) (hm.2 i k) (hy j)
        have hn : k.val < (p i.castSucc j).val := e
        simpa [y, w, r, l.bits, hc, t, First, hn] using hb

theorem FreeSigns.table (ht : Threshold R d) (hf : Injective f)
    (h : FreeSigns s a f b) (n : ℕ) :
    ∃ (z : H → X) (C : Lists (d + 1) n X), Table s.sys R a f b z C := by
  obtain ⟨N, c, ⟨l⟩⟩ := h.choices ht hf n
  choose z hz using fun i => (c.reflect.col (c.old (f i))).exists_mem
  choose U hu using fun (i : Fin d) j => (c.reflect.col (c.axis i.castSucc (l.ix i j))).exists_mem
  obtain ⟨C, hC, _⟩ := l.table hz hu
  exact ⟨z, C, hC⟩

end Tables

/-! ## Preservation of product types under arbitrary regular refinements -/

section Products
open Function
universe u
variable {X : Type u} [Graph X] [Nonempty X] [Saturated X] {R : X → X → Prop}
  {I L : Type} [Finite I] [Finite L] {s : Stage I R} {B : Base X} {T : Sys I X}
  {a : L → I} {x : X} {z : L → X} {P : X × (L → X) → Prop}

namespace Stage.Reflecting

omit [Saturated X] in
theorem product_def (hs : s.Reflecting) (ht : T.Def B)
    (hl : (s.sys.cut T.row T.col (fun _ _ => True)).Long R)
    (hp : D s.base P) (hx : s.sys.row x) (hz : ∀ i, s.sys.col (a i) (z i)) (he : P (x, z)) :
    ∃ y, P y ∧ T.row y.1 ∧ ∀ i, T.col (a i) (y.2 i) := by
  have hd (j : Option I) : D B (T.axis j) := by
    cases j with
    | none => exact ht.row
    | some i => exact ht.col i
  obtain ⟨m, b, q, _, hq, h⟩ := common_params (Y := fun _ : Option I => X) (p := T.axis) hd s.base
  let g (u : Fin m → X) := ∃ y : X × (L → X),
    P y ∧ q none y.1 u ∧ ∀ i, q (some (a i)) (y.2 i) u
  have hg : D s.base g := D.ex (F := fun u (y : X × (L → X)) =>
      P y ∧ q none y.1 u ∧ ∀ i, q (some (a i)) (y.2 i) u)
    ((hp.comp (Sub.snd _)).and (((hq none).comp ((Sub.snd _).first.pair (Sub.fst _))).and
      (D.all fun i => (hq _).comp (((Sub.snd _).second.idx i).pair (Sub.fst _)))))
  by_contra! hn
  have hn' : ¬g b := by
    rintro ⟨y, hy, hr, hc⟩
    obtain ⟨i, hi⟩ := hn y hy ((h none _).mpr hr)
    exact hi ((h (some (a i)) _).mpr (hc i))
  have hlong : (s.sys.cut (fun y => q none y b) (fun i y => q (some i) y b)
      (fun _ _ => True)).Long R :=
    hl.mono ⟨fun _ hy => ⟨hy.1, (h none _).mp hy.2⟩,
      fun i _ hy => ⟨hy.1, (h (some i) _).mp hy.2⟩, fun _ _ => id⟩
  obtain ⟨u, _, hu, hr, hc⟩ := hs.reflect_lists (p := fun u y => q none y u)
    (q := fun i u y => q (some i) y u) hg.not ((hq none).comp ((Sub.snd _).pair (Sub.fst _)))
    (fun i => (hq (some i)).comp ((Sub.snd _).pair (Sub.fst _))) hn' hlong
  exact hu ⟨(x, z), he, hr _ hx, fun i => hc _ _ (hz i)⟩

theorem product (hs : s.Reflecting) (hab : s.base ≤ B) (ht : T.Regular B)
    (hle : T ≤ s.sys) (hl : T.Long R)
    (hp : D s.base P) (hx : s.sys.row x) (hz : ∀ i, s.sys.col (a i) (z i)) (he : P (x, z)) :
    ∃ y, P y ∧ T.row y.1 ∧ ∀ i, T.col (a i) (y.2 i) := by
  let p (j : Sys.Approx B T) (y : X × (L → X)) :=
    P y ∧ j.val.row y.1 ∧ ∀ i, j.val.col (a i) (y.2 i)
  have hd (j) : TD B (p j) :=
    (hp.mono hab).td.and ((j.property.2.row.td.comp (Sub.fst _)).and
      (TD.all fun i => (j.property.2.col (a i)).td.comp ((Sub.snd _).idx i)))
  have hm (i j) : ∃ k, ∀ y, p k y → p i y ∧ p j y := by
    obtain ⟨k, hi, hj⟩ := Sys.Approx.directed i j
    exact ⟨k, fun _ h => ⟨⟨h.1, Sys.row_of_le hi h.2.1, fun u => Sys.col_of_le hi _ (h.2.2 u)⟩,
      ⟨h.1, Sys.row_of_le hj h.2.1, fun u => Sys.col_of_le hj _ (h.2.2 u)⟩⟩⟩
  have hn (j) : ∃ y, p j y :=
    hs.product_def j.property.2 (hl.mono
      ⟨fun _ h => ⟨Sys.row_of_le hle h, Sys.row_of_le j.property.1 h⟩,
       fun i _ h => ⟨Sys.col_of_le hle i h, Sys.col_of_le j.property.1 i h⟩,
       fun _ _ h => ⟨Sys.sep_of_le hle h, trivial⟩⟩) hp hx hz he
  obtain ⟨y, hy⟩ := TD.of_directed hd hm hn
  exact ⟨y, (hy (Classical.arbitrary _)).1, Sys.row_of_le ht.of_approx (fun j => (hy j).2.1),
    fun i => Sys.col_of_le ht.of_approx _ (fun j => (hy j).2.2 i)⟩

end Stage.Reflecting

end Products

/-! ## Choosing the first columns to meet a row formula -/

section PureColumns
open Function
universe u
variable {X : Type u} [Graph X] [Nonempty X] [Saturated X] {R : X → X → Prop}
  {I J : Type} [Finite I] [Finite J] {s : Stage I R} {t : Stage J R} {i : I}
  {x z : X} {p : X → X → Prop} {d n N : ℕ}

theorem Stage.Reflecting.product_one (hs : s.Reflecting) {g : I → J}
    (ht : s.Refines t g) (hr : t.Reflecting)
    (hp : D₂ s.base p) (hx : s.sys.row x) (hz : s.sys.col i z) (he : p x z)
    {u : X} (hu : t.sys.row u) : ∃ c, t.sys.col (g i) c ∧ p u c := by
  have h := hs.product ht.base (t.reg.copy g) ht.le (t.long.copy g)
    (P := fun y : X × (Unit → X) => p y.1 (y.2 ()))
    (hp.comp ((Sub.fst _).pair ((Sub.snd _).idx ()))) hx
    (a := fun _ => i) (z := fun _ => z) (fun _ => hz) he
  obtain ⟨⟨v, c⟩, hv, hv', hc⟩ := h
  have hd : TD t.base (fun y => ∃ a, t.sys.col (g i) a ∧ p y a) :=
    TD.ex (F := fun y a => t.sys.col (g i) a ∧ p y a)
      (((t.reg.col _).comp (Sub.snd _)).and (hp.mono ht.base).td)
  exact ((hr.row.same hv' hu).td hd).mp ⟨c (), hc (), hv⟩

theorem Copies.satisfy (hs : s.Reflecting) (c : Copies s (fun _ : Fin (d + 1) => i) N)
    (hp : D₂ s.base p) (hx : s.sys.row x) (hz : s.sys.col i z) (he : p x z)
    {u : X} (hu : c.st.sys.row u) (j : Fin (d + 1)) (k : Fin N) :
    ∃ y, c.st.sys.col (c.axis j k) y ∧ p u y := by
  classical
  let g (e : I) : I ⊕ Positions (d + 1) N := if e = i then .inr ⟨j, k⟩ else .inl e
  have hg : LeftInverse (replicateAxis (fun _ : Fin (d + 1) => i) N) g := by
    intro e; unfold g; split
    · exact Eq.symm (by assumption)
    · rfl
  simpa [g, Copies.axis] using hs.product_one (c.rep _ hg) c.reflect hp hx hz he hu

def testCol (i : I) (p : X → X → Prop) (u : X) (j : I) (c : X) :=
  j = i → p u c

theorem Stage.Reflecting.pure_draw (hs : s.Reflecting)
    (ht : Threshold R d) (hd : 0 < d)
    (hp : D₂ s.base p) (hx : s.sys.row x) (hz : s.sys.col i z) (he : p x z) (n : ℕ) :
    ∃ u, s.sys.row u ∧ ∃ w, Nonempty ((s.sys.cols (testCol i p u)).Draw R w n) := by
  classical
  let a (_ : Fin (d + 1)) := i
  have hf : FreeSigns s a (Empty.elim : Empty → I) Empty.elim := .inl inferInstance
  obtain ⟨N, c, ⟨l⟩⟩ := hf.choices ht (fun j => j.elim) n
  obtain ⟨u, hu⟩ := c.reflect.row.exists_mem
  choose U hU hP using fun (j : Fin d) k =>
    c.satisfy hs hp hx hz he hu j.castSucc (l.ix j k)
  obtain ⟨C, hC, hc⟩ := l.table (h := Empty.elim) (fun k => k.elim) hU
  have hq (j) : (∀ z, s.sys.col j z → testCol i p u j z) ∨
      ∃ k, a k = j ∧ ∀ t, testCol i p u j (C k t) := by
    by_cases e : j = i
    · subst j
      let k := (⟨0, hd⟩ : Fin d)
      exact .inr ⟨k.castSucc, rfl, fun t _ => hc k ▸ hP k t⟩
    · exact .inl fun _ _ h => (e h).elim
  obtain ⟨w, hw⟩ := hC.draw hq false
  exact ⟨u, Sys.row_of_le c.below.le hu, w, Sys.draw_le
    (S := s.sys.cols (testCol i p u)) (T := (s.sys.rows
    (Pins R (Empty.elim : Empty → X) Empty.elim false)).cols (testCol i p u))
    ⟨fun _ h => h.1, fun _ _ => id, fun _ _ => id⟩ hw le_rfl⟩

end PureColumns

/-! ## Finite satisfiability for all pairs of a row and a column -/

section Purity
universe u
variable {X : Type u} [Graph X] [Nonempty X] [Saturated X] {R : X → X → Prop}
  {I : Type} [Finite I] {s : Stage I R} {i : I}
  {x z : X} {p : X → X → Prop} {d : ℕ}

namespace Stage.Reflecting

theorem pure_pair (hs : s.Reflecting) (ht : Threshold R d) (hd : 0 < d)
    (hp : D₂ s.base p) (hx : s.sys.row x) (hz : s.sys.col i z) (he : p x z) :
    ∃ y c, s.sys.row y ∧ s.sys.col i c ∧ p y c ∧ FS s.base y c := by
  let := Fintype.ofFinite I
  let f := fun u => s.sys.cols (testCol i p u)
  have hf : Sys.Family s.base f := s.reg.family_cols (q := testCol i p)
    (fun j => (hp.guard (j = i)).td)
  have ht' (n) : TD s.base (fun u => s.sys.row u ∧ ∃ w, Nonempty ((f u).Draw R w n)) :=
    s.reg.row.and (TD.any fun w => hf.draw s.test w n)
  obtain ⟨u, hu⟩ := TD.of_decreasing ht' (by
    rintro n m e v ⟨hv, w, hw⟩
    exact ⟨hv, w, Sys.draw_restrict hw e⟩) (hs.pure_draw ht hd hp hx hz he)
  have hl : (f u).Long R := Sys.long_of_all (fun n => (hu n).2)
  have hr := (s.reg.mono (s.base.le_add u)).cols (q := testCol i p u)
    (fun j => ((D.atLeft (p := p) hp u).guard (j = i)).td)
  obtain ⟨c, hc, hfs⟩ := hs.pick_col i (s.sys.cols_le _) (s.base.le_add u)
    (s.base.contains_add u) hr hl
  exact ⟨u, c, (hu 0).1, hc.1, hc.2 rfl, hfs⟩

theorem pure (hs : s.Reflecting) (ht : Threshold R d) (hd : 0 < d)
    (hx : s.sys.row x) (hz : s.sys.col i z) : FS s.base x z ∧ FS s.base z x := by
  suffices h : FS s.base x z from ⟨h, hs.reverse hx h⟩
  refine ((hs.col i).fs_closed (x, z) ?_).2
  intro q hq h
  by_contra hn
  obtain ⟨u, c, _, hc, he, hfs⟩ := hs.pure_pair ht hd (p := fun x z => ¬ q (x, z)) hq.not hx hz hn
  exact he (h (u, c) ⟨hc, hfs⟩)

end Stage.Reflecting

end Purity

end NIPOrders.Cuts
