module

public import EquitableDPAllD.MeanSlots

@[expose] public section

noncomputable section

namespace EquitableDPAllD.Oriented

open Finset

variable {I : Type} [DecidableEq I] [Fintype I]

theorem dot_relabel (g : Equiv.Perm I) (n : ℕ) (x y : Chains I) :
    dot n (relabel g x) y = dot n x (relabel g.symm y) := by
  unfold dot
  refine sum_nbij' (List.map g.symm) (List.map g) ?_ ?_ ?_ ?_ ?_
  · intro l hl
    rw [mem_words, List.length_map]
    exact mem_words.mp hl
  · intro l hl
    rw [mem_words, List.length_map]
    exact mem_words.mp hl
  · intro l _
    simp [List.map_map, Function.comp_def]
  · intro l _
    simp [List.map_map, Function.comp_def]
  · intro l _
    change x (l.map g.symm) * y l = x (l.map g.symm) * y ((l.map g.symm).map g)
    simp [List.map_map, Function.comp_def]

-- An alternating class has an alternating harmonic representative.
-- Orthogonality to all boundaries is preserved by a vertex permutation.
theorem odd_representative {K : Faces I} {n : ℕ} {z v y : Chains I}
    (vrep : v = z - boundary I y) (hv : Supported K n v) (hy : Supported K (n + 1) y)
    (ho : ∀ w, Supported K (n + 1) w → dot n v (boundary I w) = 0)
    (g : Equiv.Perm I) (hg : g.symm = g)
    (ht : ∀ m x, Supported K m x → Supported K m (relabel g x))
    (he : ∃ w, Supported K (n + 1) w ∧ boundary I w = relabel g z + z) :
    relabel g v = -v := by
  obtain ⟨w, hw, hd⟩ := he
  let b := w - (relabel g y + y)
  have hb : Supported K (n + 1) b :=
    supported_sub hw ((layer _ _).add_mem (ht _ _ hy) hy)
  have hd' : boundary I b = relabel g v + v := by
    unfold b
    rw [map_sub, map_add, relabel_boundary, hd, vrep, map_sub]
    abel
  have h₁ := ho b hb
  have h₂ : dot n (relabel g v) (boundary I b) = 0 := by
    rw [dot_relabel, hg, ← relabel_boundary]
    exact ho _ (ht _ _ hb)
  apply eq_neg_iff_add_eq_zero.mpr
  apply Choices.definite (K := K) (n := n) ((layer _ _).add_mem (ht _ _ hv) hv)
  have hz : dot n (relabel g v + v) (boundary I b) = 0 := by
    calc
      _ = dot n (relabel g v) (boundary I b) + dot n v (boundary I b) := by
        simp only [dot, Pi.add_apply, add_mul, sum_add_distrib]
      _ = 0 := by rw [h₁, h₂, add_zero]
  rw [hd'] at hz
  exact hz

end EquitableDPAllD.Oriented

namespace EquitableDPAllD.Slots

open Oriented Finset

namespace Data

variable {V C : Type} [Fintype V] [DecidableEq C] (A : Data V C)

theorem swap_transport {T : Finset A.E} {x y : A.E} (hx : x ∈ T) (hy : y ∈ T)
    (h : Equiv.swap x y ∈ A.group) (n : ℕ) (z : Chains A.Vertex)
    (hz : z ∈ A.family.diagram.X T n) :
    relabel (A.act ⟨Equiv.swap x y, h⟩) z ∈ A.family.diagram.X T n := by
  let g : A.group := ⟨Equiv.swap x y, h⟩
  have ht : (T.toList.map g.val).toFinset = T := by
    have hm : ∀ e ∈ T, Equiv.swap x y e ∈ T := by
      intro e he
      by_cases h₁ : e = x
      · rw [h₁, Equiv.swap_apply_left]; exact hy
      by_cases h₂ : e = y
      · rw [h₂, Equiv.swap_apply_right]; exact hx
      rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
      exact he
    ext e
    constructor
    · intro he
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
      exact hm i (mem_toList.mp hi)
    · intro he
      exact List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨_, mem_toList.mpr (hm e he), Equiv.swap_apply_self _ _ _⟩)
  have hz' : z ∈ A.family.space T.toList.toFinset n := by rw [toList_toFinset]; exact hz
  have hs := A.family.transport g T.toList n z hz'
  rw [ht] at hs
  exact hs

-- The action on homology is expressed directly modulo boundaries.
def ClassVanishing : Prop :=
  ∀ T : Finset A.E, ∀ n, T.card = n + 1 → ∀ z, A.ProductChains T n z →
    boundary A.Vertex z = 0 →
    (∀ x ∈ T, ∀ y ∈ T, x ≠ y → ∀ h : Equiv.swap x y ∈ A.group,
      ∃ w, A.ProductChains T (n + 1) w ∧
        boundary A.Vertex w = relabel (A.act ⟨Equiv.swap x y, h⟩) z + z) →
    ∃ w, A.ProductChains T (n + 1) w ∧ boundary A.Vertex w = z

theorem class_vanishing (van : A.family.diagram.Vanishing) : A.ClassVanishing := by
  classical
  intro T n hn z hz hc ha
  apply A.balanced_fill hz.2
  by_contra hb
  push Not at hb
  have hh : ∀ S U, S ⊆ U → A.X T U → A.X T S := by
    rintro S U hs ⟨R, f, I, B, J, h, hu⟩
    exact ⟨R, f, I, B, J, h, fun i hi => hu i (hs hi)⟩
  obtain ⟨w, hw, v, hv, hv', hd, _, ho⟩ := project_cycle hh ((A.space_iff T n z).mp hz.1) hc hb
  have hvodd : A.Odd T v := by
    intro x y hx hy he h
    let g : A.group := ⟨Equiv.swap x y, h⟩
    have hg : (A.act g).symm = A.act g := by
      apply Equiv.ext
      rintro (⟨a, e⟩ | (e | e)) <;> rfl
    apply odd_representative hv hv' hw ho (A.act g) hg
    · intro m a h'
      exact (A.space_iff _ _ _).mp (A.swap_transport hx hy h m a ((A.space_iff _ _ _).mpr h'))
    · obtain ⟨u, hu, hu'⟩ := ha x hx y hy he h
      exact ⟨u, (A.space_iff _ _ _).mp hu.1, hu'⟩
  obtain ⟨u, hu, he⟩ := van T n hn v ((A.space_iff _ _ _).mpr hv') hd hvodd
  change boundary A.Vertex u = v at he
  exact hb (u + w) ((layer _ _).add_mem ((A.space_iff _ _ _).mp hu) hw)
    (by rw [map_add, he, hv, sub_add_cancel])

end Data

def ClassTarget : Prop :=
  ∀ (D k : ℕ), 1 ≤ D → ∀ hk : 2 * D + 1 ≤ k,
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
  G.maxDegree ≤ D → ∀ (C : Type) [DecidableEq C] (L : V → Finset C)
    (M : V → V → C → C → Prop) (hc : Cover G k L M),
    (slots D k G L M hk hc).ClassVanishing

theorem class_target : ClassTarget := by
  intro D k hD hk V _ _ G _ hd C _ L M h
  exact (slots D k G L M hk h).class_vanishing (alternating D k hD hk V G hd C L M h)

end EquitableDPAllD.Slots

end
