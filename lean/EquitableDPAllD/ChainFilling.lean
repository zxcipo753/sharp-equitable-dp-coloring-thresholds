module

public import EquitableDPAllD.ChainAlgebra

@[expose] public section

noncomputable section

namespace EquitableDPAllD.Filling

variable {E F H W : Type} [AddCommGroup H] [AddCommGroup W]

-- Evaluate an oriented boundary without choosing a total order on slots.
def bd : List E → (List E → H) → H
  | [], _ => 0
  | x :: l, c => c l - bd l (fun t => c (x :: t))

theorem square (l : List E) (c : List E → H) : bd l (fun t => bd t c) = 0 := by
  induction l generalizing c with
  | nil => rfl
  | cons x l ih =>
    have sub : ∀ (s : List E) (f g : List E → H),
        bd s (fun t => f t - g t) = bd s f - bd s g := by
      intro s f g
      induction s generalizing f g with
      | nil => simp [bd]
      | cons y s hs =>
        rw [bd, bd, bd, hs (fun t => f (y :: t)) (fun t => g (y :: t))]
        abel
    change bd l c - bd l (fun t => c t - bd t (fun s => c (x :: s))) = 0
    rw [sub l c (fun t => bd t (fun s => c (x :: s))), ih, sub_zero, sub_self]

theorem natural (A : H →+ W) (l : List E) (c : List E → H) :
    A (bd l c) = bd l (fun t => A (c t)) := by
  induction l generalizing c with
  | nil => exact map_zero _
  | cons x l ih => rw [bd, map_sub, ih, bd]

theorem reindex (p : E → F) (l : List E) (c : List F → H) :
    bd (l.map p) c = bd l (fun t => c (t.map p)) := by
  induction l generalizing c with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, bd, ih, bd]
    simp only [List.map_cons]

theorem congr_bd {l : List E} (hl : l.Nodup) {c b : List E → H}
    (h : ∀ t : List E, t.Nodup → t ⊆ l → t.length + 1 = l.length → c t = b t) :
    bd l c = bd l b := by
  induction l generalizing c b with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp hl
    rw [bd, bd, h l hn (List.subset_cons_self _ _) rfl]
    congr 1
    apply ih hn
    intro t ht hs he
    exact h _ (List.nodup_cons.mpr ⟨fun hm => hx (hs hm), ht⟩)
      (List.cons_subset_cons x hs) (by simp only [List.length_cons, he])

theorem bd_mem [Module ℝ H] {l : List E} (hl : l.Nodup) {c : List E → H}
    (S : Submodule ℝ H)
    (h : ∀ t : List E, t.Nodup → t ⊆ l → t.length + 1 = l.length → c t ∈ S) :
    bd l c ∈ S := by
  induction l generalizing c with
  | nil => exact S.zero_mem
  | cons x l ih =>
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp hl
    exact S.sub_mem (h _ hn (List.subset_cons_self _ _) rfl)
      (ih hn fun t ht hs he => h _ (List.nodup_cons.mpr ⟨fun hm => hx (hs hm), ht⟩)
        (List.cons_subset_cons x hs) (by simp only [List.length_cons, he]))

def Alternates (c : List E → H) : Prop :=
  ∀ (l : List E) (x y : E) (r : List E),
    c (l ++ x :: y :: r) = -c (l ++ y :: x :: r)

theorem prepend {c : List E → H} (hc : Alternates c) (a : E) :
    Alternates (fun t => c (a :: t)) :=
  fun l x y r => hc (a :: l) x y r

theorem bd_negative (l : List E) {c b : List E → H} (h : ∀ t, c t = -b t) :
    bd l c = -bd l b := by
  induction l generalizing c b with
  | nil => simp [bd]
  | cons x l ih =>
    rw [bd, bd, h, ih (b := fun t => b (x :: t)) (fun t => h (x :: t))]
    abel

theorem bd_alternates {c : List E → H} (hc : Alternates c) :
    Alternates (fun t => bd t c) := by
  intro l x y r
  induction l generalizing c with
  | nil =>
    have h : bd r (fun t => c (x :: y :: t)) = -bd r (fun t => c (y :: x :: t)) :=
      bd_negative r (fun t => hc [] x y t)
    simp only [List.nil_append, bd, h]
    abel
  | cons a l ih =>
    simp only [List.cons_append, bd, hc l x y r, ih (prepend hc a)]
    abel

variable [DecidableEq E]

theorem map_swap_fixed {x y : E} {l : List E} (hx : x ∉ l) (hy : y ∉ l) :
    l.map (Equiv.swap x y) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mem_cons, not_or] at hx hy
    rw [List.map_cons, Equiv.swap_apply_of_ne_of_ne (Ne.symm hx.1) (Ne.symm hy.1), ih hx.2 hy.2]

theorem swap_front {x y : E} {l : List E} {c : List E → H}
    (hc : Alternates c) (hl : l.Nodup) (hx : x ∉ l) (hy : y ∈ l) :
    c (y :: l.map (Equiv.swap x y)) = -c (x :: l) := by
  induction l generalizing c with
  | nil => simp at hy
  | cons a l ih =>
    obtain ⟨ha, hn⟩ := List.nodup_cons.mp hl
    simp only [List.mem_cons, not_or] at hx
    rcases List.mem_cons.mp hy with h | h
    · subst a
      rw [List.map_cons, Equiv.swap_apply_right, map_swap_fixed hx.2 ha]
      exact hc [] y x l
    · have hay : a ≠ y := fun e => ha (e.symm ▸ h)
      rw [List.map_cons, Equiv.swap_apply_of_ne_of_ne (Ne.symm hx.1) hay]
      have h₁ : c (y :: a :: l.map (Equiv.swap x y)) =
          -c (a :: y :: l.map (Equiv.swap x y)) := hc [] _ _ _
      have h₂ : c (a :: y :: l.map (Equiv.swap x y)) = -c (a :: x :: l) :=
        ih (prepend hc a) hn hx.2 h
      have h₃ : c (a :: x :: l) = -c (x :: a :: l) := hc [] _ _ _
      rw [h₁, h₂, neg_neg, h₃]

theorem swap_sign {x y : E} (hne : x ≠ y) {l : List E} {c : List E → H}
    (hc : Alternates c) (hl : l.Nodup) (hx : x ∈ l) (hy : y ∈ l) :
    c (l.map (Equiv.swap x y)) = -c l := by
  induction l generalizing c with
  | nil => simp at hx
  | cons a l ih =>
    obtain ⟨ha, hn⟩ := List.nodup_cons.mp hl
    by_cases he : a = x
    · subst a
      rw [List.map_cons, Equiv.swap_apply_left]
      exact swap_front hc hn ha ((List.mem_cons.mp hy).resolve_left hne.symm)
    by_cases he' : a = y
    · subst a
      rw [Equiv.swap_comm, List.map_cons, Equiv.swap_apply_left]
      exact swap_front hc hn ha ((List.mem_cons.mp hx).resolve_left hne)
    rw [List.map_cons, Equiv.swap_apply_of_ne_of_ne he he']
    exact ih (prepend hc a) hn ((List.mem_cons.mp hx).resolve_left (fun h => he h.symm))
      ((List.mem_cons.mp hy).resolve_left (fun h => he' h.symm))

variable [Module ℝ H]

-- All degrees live in a common real vector space. X T n is the subspace
-- carried by T in degree n, and φ l is the coefficient of the ordered slots l.
structure Diagram (E H : Type) [DecidableEq E] [AddCommGroup H] [Module ℝ H] where
  Γ : Subgroup (Equiv.Perm E)
  R : Representation ℝ Γ H
  d : H →ₗ[ℝ] H
  dR : ∀ g v, d (R g v) = R g (d v)
  X : Finset E → ℕ → Submodule ℝ H
  mono : ∀ {S T n}, S ⊆ T → X S n ≤ X T n
  transport : ∀ (g : Γ) (l : List E) (n : ℕ) (v : H), v ∈ X l.toFinset n →
    R g v ∈ X (l.map g.val).toFinset n
  unit : H
  unit_mem : unit ∈ X ∅ 0
  unit_fixed : ∀ g, R g unit = unit
  unit_cycle : d unit = 0
  φ : List E → H →ₗ[ℝ] ℝ
  augment : φ [] unit = 1
  support : ∀ (l : List E) (T : Finset E) (n : ℕ) (v : H),
    v ∈ X T n → ¬ l.toFinset ⊆ T → φ l v = 0
  top : ∀ (x : E) (l : List E) (v : H), (x :: l).Nodup →
    v ∈ X (x :: l).toFinset (l.length + 1) → φ (x :: l) v = φ l (d v)

namespace Diagram

variable (A : Diagram E H)

def Vanishing : Prop :=
  ∀ (T : Finset E) (n : ℕ), T.card = n + 1 →
  ∀ z ∈ A.X T n, A.d z = 0 →
    (∀ (x y : E), x ∈ T → y ∈ T → x ≠ y → ∀ h : Equiv.swap x y ∈ A.Γ,
      A.R ⟨Equiv.swap x y, h⟩ z = -z) →
    ∃ w ∈ A.X T (n + 1), A.d w = z

def Equivariant (c : List E → H) : Prop :=
  ∀ (g : A.Γ) (l : List E), c (l.map g.val) = A.R g (c l)

theorem bd_equivariant {c : List E → H} (hc : A.Equivariant c) :
    A.Equivariant (fun t => bd t c) := by
  intro g l
  change bd (l.map g.val) c = (A.R g).toAddMonoidHom (bd l c)
  rw [reindex, natural]
  exact congrArg (bd l) (funext (hc g))

-- Make an arbitrary choice odd before averaging over the full group.
open scoped Classical in
def pick (S : Submodule ℝ H) (z : H) : H :=
  if h : ∃ w ∈ S, A.d w = z then h.choose else 0

theorem pick_spec {S : Submodule ℝ H} {z : H} (h : ∃ w ∈ S, A.d w = z) :
    A.pick S z ∈ S ∧ A.d (A.pick S z) = z := by
  unfold pick
  rw [dite_eq_left h]
  exact h.choose_spec

def oddLift (S : Submodule ℝ H) (z : H) : H :=
  (2 : ℝ)⁻¹ • (A.pick S z - A.pick S (-z))

theorem oddLift_neg (S : Submodule ℝ H) (z : H) :
    A.oddLift S (-z) = -A.oddLift S z := by
  rw [oddLift, oddLift, neg_neg, ← smul_neg, neg_sub]

theorem lift_spec {S : Submodule ℝ H} {z : H} (h : ∃ w ∈ S, A.d w = z) :
    A.oddLift S z ∈ S ∧ A.d (A.oddLift S z) = z := by
  obtain ⟨hu, he⟩ := A.pick_spec h
  have h' : ∃ w ∈ S, A.d w = -z :=
    ⟨-A.pick S z, S.neg_mem hu, by rw [map_neg, he]⟩
  obtain ⟨hu', he'⟩ := A.pick_spec h'
  refine ⟨S.smul_mem _ (S.sub_mem hu hu'), ?_⟩
  rw [oddLift, map_smul, map_sub, he, he', sub_neg_eq_add, ← two_smul ℝ z,
    inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

def liftList (n : ℕ) (c : List E → H) (l : List E) : H :=
  A.oddLift (A.X l.toFinset (n + 1)) (bd l c)

theorem lift_alternates {c : List E → H} (hc : Alternates c) (n : ℕ) :
    Alternates (A.liftList n c) := by
  intro l x y r
  have ht : (l ++ x :: y :: r).toFinset = (l ++ y :: x :: r).toFinset := by
    ext a
    simp only [List.mem_toFinset, List.mem_append, List.mem_cons]
    tauto
  unfold liftList
  have hbd := bd_alternates hc l x y r
  dsimp only at hbd
  rw [ht, hbd, oddLift_neg]

open scoped Classical

variable [Fintype E]

def average (w : List E → H) (l : List E) : H :=
  (Fintype.card A.Γ : ℝ)⁻¹ • ∑ g : A.Γ, A.R g⁻¹ (w (l.map g.val))

theorem average_equivariant (w : List E → H) : A.Equivariant (A.average w) := by
  intro g l
  unfold average
  rw [map_smul, map_sum]
  congr 1
  refine Fintype.sum_bijective (· * g) (Group.mulRight_bijective g) _ _ fun i => ?_
  rw [List.map_map, ← Module.End.mul_apply, ← map_mul, mul_inv_rev, mul_inv_cancel_left]; rfl

theorem average_alternates {w : List E → H} (hw : Alternates w) :
    Alternates (A.average w) := by
  intro l x y r
  unfold average
  rw [← smul_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  rw [List.map_append, List.map_append, List.map_cons, List.map_cons, List.map_cons,
    List.map_cons, hw, map_neg]

theorem average_spec {w b : List E → H} (hb : A.Equivariant b) (n : ℕ)
    (hw : ∀ l : List E, l.Nodup → l.length = n →
      w l ∈ A.X l.toFinset n ∧ A.d (w l) = b l)
    {l : List E} (hl : l.Nodup) (hn : l.length = n) :
    A.average w l ∈ A.X l.toFinset n ∧ A.d (A.average w l) = b l := by
  have hs : ∀ g : A.Γ, A.R g⁻¹ (w (l.map g.val)) ∈ A.X l.toFinset n ∧
      A.d (A.R g⁻¹ (w (l.map g.val))) = b l := by
    intro g
    obtain ⟨hm, hd⟩ := hw (l.map g.val) (hl.map g.val.injective) (by simpa using hn)
    have he : (l.map g.val).map (g⁻¹ : A.Γ).val = l := by
      change (l.map g.val).map g.val.symm = l
      simp [List.map_map, Function.comp_def]
    have ht := A.transport g⁻¹ _ _ _ hm
    rw [he] at ht
    refine ⟨ht, ?_⟩
    rw [A.dR, hd, hb, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel,
      map_one, Module.End.one_apply]
  refine ⟨(A.X _ _).smul_mem _ (Submodule.sum_mem _ fun g _ => (hs g).1), ?_⟩
  unfold average
  rw [map_smul, map_sum, Finset.sum_congr rfl (fun g _ => (hs g).2), Finset.sum_const,
    Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀]
  exact_mod_cast Fintype.card_ne_zero

structure Layer (n : ℕ) (c : List E → H) : Prop where
  alt : Alternates c
  eqv : A.Equivariant c
  mem : ∀ l : List E, l.Nodup → l.length = n → c l ∈ A.X l.toFinset n
  coeff : ∀ l : List E, l.Nodup → l.length = n → A.φ l (c l) = 1
  cycle : ∀ l : List E, l.Nodup → l.length = n + 1 → A.d (bd l c) = 0

omit [Fintype E] in
theorem start : A.Layer 0 (fun l => if l = [] then A.unit else 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro l x y r
    simp
  · intro g l
    cases l <;> simp [A.unit_fixed]
  · intro l _ hn
    obtain rfl := List.length_eq_zero_iff.mp hn
    simpa using A.unit_mem
  · intro l _ hn
    obtain rfl := List.length_eq_zero_iff.mp hn
    simpa using A.augment
  · intro l _ hn
    match l with
    | [] => simp at hn
    | [x] => simp [bd, A.unit_cycle]
    | x :: y :: t => simp at hn

omit [Fintype E] in
theorem project_boundary {n : ℕ} {c : List E → H} (hc : A.Layer n c) (x : E)
    (l : List E) (hl : (x :: l).Nodup) (hn : l.length = n) :
    A.φ l (bd (x :: l) c) = 1 := by
  obtain ⟨hx, hd⟩ := List.nodup_cons.mp hl
  have he : bd l (fun t => c (x :: t)) ∈ LinearMap.ker (A.φ l) := by
    apply bd_mem hd
    intro t ht hs hm
    have ht' : (x :: t).Nodup := List.nodup_cons.mpr ⟨fun ha => hx (hs ha), ht⟩
    apply LinearMap.mem_ker.mpr
    apply A.support _ _ _ _ (hc.mem _ ht' (hm.trans hn))
    intro hk
    have heq : l.toFinset = (x :: t).toFinset :=
      Finset.eq_of_subset_of_card_le hk (by
        rw [List.toFinset_card_of_nodup ht', List.toFinset_card_of_nodup hd,
          List.length_cons, hm])
    apply hx
    apply List.mem_toFinset.mp
    rw [heq]
    simp
  rw [bd, map_sub, hc.coeff l hd hn, LinearMap.mem_ker.mp he, sub_zero]

theorem extend_layer (van : A.Vanishing) {n : ℕ} {c : List E → H} (hc : A.Layer n c) :
    A.Layer (n + 1) (A.average (A.liftList n c)) := by
  have fill : ∀ l : List E, l.Nodup → l.length = n + 1 →
      A.liftList n c l ∈ A.X l.toFinset (n + 1) ∧ A.d (A.liftList n c l) = bd l c := by
    intro l hl hn
    apply A.lift_spec
    refine van l.toFinset n ((List.toFinset_card_of_nodup hl).trans hn) (bd l c) ?_ (hc.cycle l hl hn) ?_
    · apply bd_mem hl
      intro t ht hs he
      have hst : t.toFinset ⊆ l.toFinset :=
        fun _ hm => List.mem_toFinset.mpr (hs (List.mem_toFinset.mp hm))
      exact A.mono hst (hc.mem t ht (by omega))
    · intro x y hx hy hne h
      rw [← A.bd_equivariant hc.eqv ⟨Equiv.swap x y, h⟩ l]
      exact swap_sign hne (bd_alternates hc.alt) hl
        (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy)
  have step : ∀ {l : List E}, l.Nodup → l.length = n + 1 →
      A.average (A.liftList n c) l ∈ A.X l.toFinset (n + 1) ∧
      A.d (A.average (A.liftList n c) l) = bd l c :=
    fun hl hn => A.average_spec (A.bd_equivariant hc.eqv) (n + 1) fill hl hn
  refine ⟨A.average_alternates (A.lift_alternates hc.alt n), A.average_equivariant _,
    fun _ hl hn => (step hl hn).1, ?_, ?_⟩
  · intro l hl hn
    cases l with
    | nil => simp at hn
    | cons x l =>
      have he : l.length = n := Nat.succ.inj hn
      rw [A.top x l _ hl (by rw [he]; exact (step hl hn).1), (step hl hn).2]
      exact A.project_boundary hc x l hl he
  · intro l hl hn
    change A.d.toAddMonoidHom (bd l _) = 0
    rw [natural]
    refine (congr_bd hl (b := fun t => bd t c) ?_).trans (square l c)
    intro t ht _ he
    exact (step ht (by omega)).2

theorem all_layers (van : A.Vanishing) (n : ℕ) : ∃ c, A.Layer n c := by
  induction n with
  | zero => exact ⟨_, A.start⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨_, A.extend_layer van hc⟩

theorem fundamental_chain (van : A.Vanishing) (l : List E) (hl : l.Nodup) :
    ∃ z ∈ A.X l.toFinset l.length, A.φ l z = 1 := by
  obtain ⟨c, hc⟩ := A.all_layers van l.length
  exact ⟨c l, hc.mem _ hl rfl, hc.coeff _ hl rfl⟩

end Diagram
end EquitableDPAllD.Filling

end
