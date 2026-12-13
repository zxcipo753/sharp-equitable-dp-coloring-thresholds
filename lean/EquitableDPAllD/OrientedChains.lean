module

public import EquitableDPAllD.ChainFilling

@[expose] public section

noncomputable section

namespace EquitableDPAllD.Oriented

open Filling Finset

variable {I E : Type} [Fintype I] [DecidableEq E]

-- Alternating coordinates on ordered simplices. A coordinate with a
-- repeated vertex vanishes already over the reals.
abbrev Chains (I : Type) := List I → ℝ

omit [Fintype I] in
theorem duplicate {z : Chains I} (hz : Alternates z) (x : I) (l : List I) (h : x ∈ l) :
    z (x :: l) = 0 := by
  induction l generalizing z with
  | nil => simp at h
  | cons y l ih =>
    have hs : z (x :: y :: l) = -z (y :: x :: l) := hz [] x y l
    rcases List.mem_cons.mp h with he | he
    · subst y
      linarith
    · rw [hs, show z (y :: x :: l) = 0 from ih (prepend hz y) he, neg_zero]

def boundary (I : Type) [Fintype I] : Chains I →ₗ[ℝ] Chains I where
  toFun z t := ∑ i, z (i :: t)
  map_add' z w := by ext l; simp [sum_add_distrib]
  map_smul' a z := by ext l; simp [mul_sum]

theorem boundary_squared {z : Chains I} (hz : Alternates z) :
    boundary I (boundary I z) = 0 := by
  ext t
  change (∑ i : I, ∑ j : I, z (j :: i :: t)) = 0
  have h : (∑ i : I, ∑ j : I, z (j :: i :: t)) = -∑ i : I, ∑ j : I, z (j :: i :: t) := by
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun j _ => hz [] i j t
  linarith

def front (i : I) : Chains I →ₗ[ℝ] Chains I where
  toFun z l := z (i :: l)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

-- Φ is pushforward of alternating coordinates under a vertex map.
def project (π : I → E) : List E → Chains I →ₗ[ℝ] ℝ
  | [] => LinearMap.proj []
  | x :: l => ∑ i : I, if π i = x then (project π l).comp (front i) else 0

theorem project_cons (π : I → E) (x : E) (l : List E) (z : Chains I) :
    project π (x :: l) z = ∑ i : I, if π i = x then project π l (front i z) else 0 := by
  rw [project, LinearMap.sum_apply]
  apply sum_congr rfl
  intro i _
  split <;> rfl

theorem survivor {π : I → E} {l : List E} {z : Chains I} (h : project π l z ≠ 0) :
    ∃ t : List I, t.map π = l ∧ z t ≠ 0 := by
  induction l generalizing z with
  | nil => exact ⟨[], rfl, h⟩
  | cons x l ih =>
    rw [project_cons] at h
    obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero h
    by_cases he : π i = x
    · rw [ite_eq_left he] at hi
      obtain ⟨t, ht, hv⟩ := ih hi
      exact ⟨i :: t, by rw [List.map_cons, he, ht], hv⟩
    · simp [he] at hi

theorem project_alt (π : I → E) {z : Chains I} (hz : Alternates z) :
    Alternates (fun l => project π l z) := by
  intro l x y r
  induction l generalizing z with
  | nil =>
    simp only [List.nil_append, project_cons, ite_sum_zero, ← sum_neg_distrib]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    have he : front j (front i z) = -front i (front j z) :=
      funext fun t => hz [] i j t
    by_cases hi : π i = x <;> by_cases hj : π j = y <;> simp [hi, hj, he]
  | cons a l ih =>
    dsimp only
    rw [List.cons_append, List.cons_append, project_cons, project_cons, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi : π i = a
    · rw [ite_eq_left hi, ite_eq_left hi]
      exact ih (prepend hz i)
    · simp [hi]

theorem project_boundary [Fintype E] (π : I → E) (l : List E) (z : Chains I) :
    project π l (boundary I z) = ∑ x : E, project π (x :: l) z := by
  have he : boundary I z = ∑ i : I, front i z := by
    ext t
    exact (Finset.sum_apply t univ (fun i => front i z)).symm
  rw [he, map_sum]
  simp only [project_cons]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp

def relabel (g : Equiv.Perm I) : Chains I →ₗ[ℝ] Chains I where
  toFun z l := z (l.map g.symm)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem relabel_boundary (g : Equiv.Perm I) (z : Chains I) :
    boundary I (relabel g z) = relabel g (boundary I z) := by
  ext l
  change (∑ i : I, z (g.symm i :: l.map g.symm)) = ∑ i : I, z (i :: l.map g.symm)
  exact Fintype.sum_equiv g.symm _ _ fun _ => rfl

def action {G : Type} [Group G] (ρ : G →* Equiv.Perm I) : Representation ℝ G (Chains I) where
  toFun g := relabel (ρ g)
  map_one' := by
    ext z l
    change z (l.map (ρ 1).symm) = z l
    rw [map_one]
    simp [Equiv.Perm.one_def]
  map_mul' g h := by
    ext z l
    change z (l.map (ρ (g * h)).symm) = z ((l.map (ρ g).symm).map (ρ h).symm)
    rw [map_mul, List.map_map]; rfl

-- An ambient complex is described by supported words. In arguments with
-- artificial mean vertices, their slot image is fixed once and for all.
structure Family (I E : Type) [DecidableEq E] where
  π : I → E
  Γ : Subgroup (Equiv.Perm E)
  ρ : Γ →* Equiv.Perm I
  face : Finset E → List I → Prop
  empty : face ∅ []
  mono : ∀ {S T l}, S ⊆ T → face S l → face T l
  slots : ∀ {S l}, face S l → ∀ i ∈ l, π i ∈ S
  permute : ∀ (g : Γ) (s : List E) (l : List I), face s.toFinset l →
    face (s.map g.val).toFinset (l.map (ρ g))

namespace Family

variable (K : Family I E)

def space (S : Finset E) (n : ℕ) : Submodule ℝ (Chains I) where
  carrier := {z | Alternates z ∧ ∀ l, z l ≠ 0 → l.length = n ∧ K.face S l}
  zero_mem' := by
    constructor
    · intro l x y r
      simp
    · simp
  add_mem' := by
    rintro z w ⟨hz, hs⟩ ⟨hw, ht⟩
    constructor
    · intro l x y r
      simp only [Pi.add_apply, hz l x y r, hw l x y r, neg_add]
    · intro l h
      by_cases h' : z l = 0
      · exact ht l (by simpa [h'] using h)
      · exact hs l h'
  smul_mem' := by
    rintro a z ⟨hz, hs⟩
    constructor
    · intro l x y r
      simp [hz l x y r]
    · intro l h
      exact hs l (fun he => h (by simp [he]))

theorem project_support {S : Finset E} {n : ℕ} {z : Chains I}
    (hz : z ∈ K.space S n) (l : List E) (h : ¬ l.toFinset ⊆ S) :
    project K.π l z = 0 := by
  by_contra hne
  obtain ⟨t, rfl, ht⟩ := survivor hne
  apply h
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  exact K.slots (hz.2 t ht).2 i hi

omit [Fintype I] in
theorem transport (g : K.Γ) (l : List E) (n : ℕ) (z : Chains I)
    (h : z ∈ K.space l.toFinset n) :
    action K.ρ g z ∈ K.space (l.map g.val).toFinset n := by
  change relabel (K.ρ g) z ∈ _
  constructor
  · intro s x y t
    change z ((s ++ x :: y :: t).map _) = -z ((s ++ y :: x :: t).map _)
    simp only [List.map_append, List.map_cons]
    exact h.1 _ _ _ _
  · intro t ht
    have hh := h.2 (t.map (K.ρ g).symm) ht
    refine ⟨by simpa using hh.1, ?_⟩
    simpa [List.map_map, Function.comp_def] using K.permute g l _ hh.2

variable [Fintype E]

theorem top (x : E) (l : List E) (z : Chains I) (_hl : (x :: l).Nodup)
    (hz : z ∈ K.space (x :: l).toFinset (l.length + 1)) :
    project K.π (x :: l) z = project K.π l (boundary I z) := by
  rw [project_boundary, sum_eq_single x]
  · intro y _ hy
    by_cases hm : y ∈ l
    · exact duplicate (project_alt K.π hz.1) y l hm
    · apply K.project_support hz
      intro hs
      have := hs (List.mem_toFinset.mpr (show y ∈ y :: l from List.mem_cons_self))
      simp [hy, hm] at this
  · intro hn
    exact (hn (mem_univ x)).elim

open scoped Classical in
def emptyChain (I : Type) : Chains I := fun t => if t = [] then 1 else 0

def diagram : Diagram E (Chains I) where
  Γ := K.Γ
  R := action K.ρ
  X := K.space
  d := boundary I
  dR g z := relabel_boundary (K.ρ g) z
  mono h := fun _ hz => ⟨hz.1, fun l hl =>
    ⟨(hz.2 l hl).1, K.mono h (hz.2 l hl).2⟩⟩
  transport := K.transport
  unit := emptyChain I
  unit_mem := by
    constructor
    · intro l x y r
      simp [emptyChain]
    · intro l hl
      cases l with
      | nil => exact ⟨rfl, K.empty⟩
      | cons x l => simp [emptyChain] at hl
  unit_fixed := by
    intro g
    ext l
    change emptyChain I (l.map (K.ρ g).symm) = emptyChain I l
    simp [emptyChain]
  unit_cycle := by
    ext l
    change (∑ i : I, emptyChain I (i :: l)) = 0
    simp [emptyChain]
  φ := project K.π
  augment := by change emptyChain I [] = 1; simp [emptyChain]
  support _ _ _ _ hz h := K.project_support hz _ h
  top := K.top

theorem transversal (van : K.diagram.Vanishing) :
    ∃ t, K.face univ t ∧ (t.map K.π).Nodup ∧ (t.map K.π).toFinset = univ := by
  let l := (univ : Finset E).toList
  have hl : l.Nodup := Finset.nodup_toList _
  have he : l.toFinset = univ := Finset.toList_toFinset _
  obtain ⟨z, hz, h⟩ := K.diagram.fundamental_chain van l hl
  change project K.π l z = 1 at h
  change z ∈ K.space l.toFinset l.length at hz
  rw [he] at hz
  obtain ⟨t, ht, hne⟩ := survivor (show project K.π l z ≠ 0 by rw [h]; norm_num)
  exact ⟨t, (hz.2 t hne).2, by rw [ht]; exact hl, by rw [ht, he]⟩

end Family
end EquitableDPAllD.Oriented

end
