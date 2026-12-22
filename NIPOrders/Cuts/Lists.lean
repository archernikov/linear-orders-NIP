module

public import NIPOrders.Cuts.Control

/-!
# The sharp direction bound and weak orthogonality

This chapter assembles consequences of the threshold construction in
Theorem 4.1. The least length of a missing direction is also the least
length at which weak orthogonality can fail. Short lists are padded by
new copies of a column and then projected back by reflection.
-/

@[expose] public section
namespace NIPOrders.Cuts
open BinaryWord Function Set
universe u
variable {X : Type u} [Graph X] {I J : Type} {R : X → X → Prop}
  {s : Stage I R} {t : Stage J R} {d n k : ℕ}

/-- Weak orthogonality means that all choices of representatives of the
given column types have the same joint type. -/
def Stage.Orthogonal (s : Stage I R) (a : Fin k → I) :=
  ∀ x y : Fin k → X, (∀ i, s.sys.col (a i) (x i)) →
    (∀ i, s.sys.col (a i) (y i)) → Same s.base x y

variable [Finite I] [Nonempty X] [Saturated X]

/-- The factor of two comes from symmetry under complementation. -/
theorem Threshold.lower_bound (ht : Threshold R d) (s : Stage I R)
    {a : Fin (n + 1) → I} (ha : Injective a) :
    2 * (∑ j ∈ Finset.range (d + 1), n.choose j) ≤ {w | s.sys.Proj R a w}.ncard := by
  classical
  let V := Finset.univ.filter (s.sys.Proj R a)
  have hv (w) : w ∈ V ↔ s.sys.Proj R a w := by simp [V]
  have he : (↑V : Set _) = {w | s.sys.Proj R a w} := Set.ext hv
  rw [← he, Set.ncard_coe_finset]
  exact StrongShattering.sharp_lower_of_strongShattering V
    (fun w hw => (hv _).mpr ((hv _).mp hw).flip)
    (fun S hS => he.symm ▸ ht.strong s ha S hS)

theorem Threshold.all_short (ht : Threshold R d) (s : Stage I R)
    {a : Fin k → I} (ha : Injective a) (hk : k ≤ d + 1) :
    ∀ w, s.sys.Proj R a w := by
  cases k with
  | zero =>
    obtain ⟨v, hv⟩ := s.long
    exact fun _ => ⟨v, hv, funext fun i => i.elim0⟩
  | succ n =>
    have le (w : Word n) : changes w ≤ d :=
      (Nat.sub_le n _).trans (Nat.le_of_succ_le_succ hk)
    exact fun w => (ht.exact_if s ha (fun v _ => le v) w).mpr (le w)

/-- If one tuple of columns admits an assignment then all tuples of
the same type admit it. Each assignment is possible somewhere. -/
theorem Stage.Reflecting.full_of_orthogonal (hs : s.Reflecting)
    {a : Fin k → I} (ha : Injective a) (ho : s.Orthogonal a) (w : Fin k → Bool) :
    s.sys.Proj R a w := by
  apply (hs.project_iff ha).mpr
  intro y hy
  obtain ⟨b, hb⟩ := hs.row.exists_mem
  obtain ⟨x, hx, hw, _⟩ := hs.columns hb a w
  obtain ⟨c, hc⟩ := (ho x y hx hy).extendLeft b
  refine ⟨c, (hc.left.td s.reg.row).mp hb, fun i => ?_⟩
  have he : R b (x i) ↔ R c (y i) :=
    hc.apply (s.test.comp ((Sub.fst _).pair ((Sub.snd _).idx i)))
  exact he.symm.trans (hw i)

/-- Pass joint completeness from an extended list in a refining system
to the original list. -/
theorem Stage.Reflecting.descend [Finite J] (hs : s.Reflecting)
    {g : I → J} (ht : s.Refines t g)
    {a : Fin k → I} {b : Fin n → J} {f : Fin k → Fin n} (hf : Injective f)
    (he : ∀ i, b (f i) = g (a i)) (ho : t.Orthogonal b) : s.Orthogonal a := by
  classical
  intro x y hx hy P hp
  obtain ⟨r, hr⟩ := hs.row.exists_mem
  have lift (v : Fin k → X) (hv : ∀ i, s.sys.col (a i) (v i)) :
      ∃ u : Fin n → X, (∀ i, t.sys.col (b i) (u i)) ∧ (P (u ∘ f) ↔ P v) := by
    obtain ⟨⟨_, z⟩, hz, _, hcol⟩ := hs.product ht.base (t.reg.copy g) ht.le (t.long.copy g)
      (P := fun p => P p.2 ↔ P v) ((hp.comp (Sub.snd _)).iff (D.const _ _))
      hr hv Iff.rfl
    have aux (j : Fin n) : ∃ u, t.sys.col (b j) u ∧ ∀ i, f i = j → u = z i := by
      by_cases h : ∃ i, f i = j
      · obtain ⟨i, rfl⟩ := h
        exact ⟨z i, by rw [he]; exact hcol i, fun l hl => congrArg z (hf hl).symm⟩
      · obtain ⟨u, hu⟩ := t.long.axis (some (b j))
        exact ⟨u, hu, fun i hi => (h ⟨i, hi⟩).elim⟩
    choose u hu hu' using aux
    have eq : u ∘ f = z := funext fun i => hu' _ i rfl
    exact ⟨u, hu, eq.symm ▸ hz⟩
  obtain ⟨u, hu, hu'⟩ := lift x hx
  obtain ⟨v, hv, hv'⟩ := lift y hy
  have hf' : Sub t.base (fun x : Fin n → X => x ∘ f) :=
    Sub.family fun i => Sub.atIdx _ (f i)
  have e := (((ho u v hu hv).map hf').mono ht.base).apply hp
  exact hu'.symm.trans (e.trans hv')

/-- Every list of at most `d + 1` entries has a complete product. -/
theorem Stage.Reflecting.orthogonal [Tame X] (hs : s.Reflecting) (ht : Threshold R d)
    {a : Fin k → I} (ha : Injective a) (hk : k ≤ d + 1) : s.Orthogonal a := by
  classical
  cases k with
  | zero =>
    intro x y _ _
    rw [show x = y from funext fun i => i.elim0]
  | succ k =>
    let r : I ⊕ Fin (d + 1) → I := Sum.elim id (fun _ => a 0)
    let f := Fin.castLE hk
    let b (i : Fin (d + 1)) : I ⊕ Fin (d + 1) :=
      if h : i.val < k + 1 then .inl (a ⟨i.val, h⟩) else .inr i
    have hb : Injective b := by
      intro i j eq
      unfold b at eq
      split_ifs at eq
      · exact Fin.ext (congrArg (Fin.val (n := k + 1)) (ha (Sum.inl.inj eq)))
      · exact Sum.inr.inj eq
    have he (i) : b (f i) = Sum.inl (a i) := by simp [b, f]; omega
    obtain ⟨t, h, hr⟩ := (s.copy r).exists_reflecting
    have hle := (Stage.copy_rep (g := r) (f := Sum.inl) (fun _ => rfl) s).trans
      (Stage.Refines.of_le h)
    exact hs.descend hle (Fin.strictMono_castLE hk).injective he
      (fun _ _ hx hy => hr.product_complete ht hb hx hy)

omit [Finite I] in
theorem Threshold.shatters [Tame X] (ht : Threshold R d) : Shatters R (d + 1) := by
  by_contra hn
  apply (ht.lists d).bounded hn
  exact Set.eq_univ_of_forall fun w => Nat.sub_le d (equalNeighbors w).card

omit [Finite I] in
/-- A single list of length `d + 2` witnesses both failures. -/
theorem Threshold.first_failure [Tame X] (ht : Threshold R d) :
    ∃ (I : Type) (_ : Finite I) (s : Stage I R) (a : Fin (d + 2) → I),
      s.Reflecting ∧ Injective a ∧ (∃ w, ¬ s.sys.Proj R a w) ∧ ¬ s.Orthogonal a := by
  obtain ⟨I, hI, s, a, h⟩ := ht.tight (d + 1)
  let w : Word (d + 1) := fun i => decide (i.val % 2 = 0)
  have hw : alternating w := by
    intro i
    simp [w]
    omega
  have hn (hp : s.sys.Proj R a w) : False :=
    (Nat.lt_succ_self d).not_ge ((changes_alt hw).symm.trans_le ((h.exact w).mp hp))
  exact ⟨I, hI, s, a, h.reflect, h.inj, ⟨w, hn⟩,
    fun ho => hn (h.reflect.full_of_orthogonal h.inj ho w)⟩

end NIPOrders.Cuts
