module

public import EquitableDPAllD.Cone

@[expose] public section

noncomputable section

namespace EquitableDPAllD.Oriented

open Filling Finset
open scoped RealInnerProductSpace

variable {I : Type} [DecidableEq I] [Fintype I]

def words (I : Type) [DecidableEq I] [Fintype I] : ℕ → Finset (List I)
  | 0 => {[]}
  | n + 1 => (univ ×ˢ words I n).image fun p : I × List I => p.1 :: p.2

theorem mem_words {n : ℕ} {t : List I} : t ∈ words I n ↔ t.length = n := by
  induction n generalizing t with
  | zero => simp [words]
  | succ n ih =>
    cases t with
    | nil => simp [words]
    | cons i t => simp [words, ih]

theorem sum_words (n : ℕ) (F : List I → ℝ) :
    (∑ l ∈ words I (n + 1), F l) = ∑ i : I, ∑ t ∈ words I n, F (i :: t) := by
  have h : Function.Injective (fun p : I × List I => p.1 :: p.2) := by
    rintro ⟨i, t⟩ ⟨j, s⟩ he
    simpa only [List.cons.injEq, Prod.mk.injEq] using he
  rw [words, sum_image h.injOn, sum_product]

def dot (n : ℕ) (z w : Chains I) : ℝ := ∑ l ∈ words I n, z l * w l

theorem dot_next (n : ℕ) (z w : Chains I) :
    dot (n + 1) z w = ∑ i, dot n (front i z) (front i w) :=
  sum_words n (fun l => z l * w l)

theorem dot_sub (n : ℕ) (z w v : Chains I) : dot n z (w - v) = dot n z w - dot n z v := by
  simp only [dot, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem dot_neg (n : ℕ) (z w : Chains I) : dot n (-z) w = -dot n z w := by
  simp only [dot, Pi.neg_apply, neg_mul, sum_neg_distrib]

theorem dot_sum {J : Type} (s : Finset J) (n : ℕ) (z : Chains I) (f : J → Chains I) :
    dot n z (∑ j ∈ s, f j) = ∑ j ∈ s, dot n z (f j) := by
  simp only [dot, Finset.sum_apply, mul_sum]
  rw [sum_comm]

theorem adjoint_cone (x : I) (n : ℕ) {z : Chains I} (hz : Alternates z) (w : Chains I) :
    dot (n + 1) z (cone x w) = ((n : ℝ) + 1) * dot n (front x z) w := by
  induction n generalizing z w with
  | zero =>
    rw [dot_next]
    have ht : ∀ i, dot 0 (front i z) (front i (cone x w)) =
        if i = x then dot 0 (front x z) w else 0 := by
      intro i
      rw [front_cone]
      by_cases he : i = x
      · subst i
        simp [dot, words, show cone x (front x w) [] = 0 from rfl]
      · simp [dot, words, he, show cone x (front i w) [] = 0 from rfl]
    rw [sum_congr rfl (fun i _ => ht i)]
    simp
  | succ n ih =>
    have h : ∀ i, dot (n + 1) (front i z) (front i (cone x w)) =
        (if i = x then dot (n + 1) (front x z) w else 0) +
        ((n : ℝ) + 1) * dot n (front i (front x z)) (front i w) := by
      intro i
      rw [front_cone, dot_sub, ih (z := front i z) (prepend hz i), front_anti hz x i,
        dot_neg, mul_neg, sub_neg_eq_add]
      by_cases he : i = x
      · simp [he]
      · simp [he, dot]
    rw [dot_next, sum_congr rfl (fun i _ => h i), sum_add_distrib, Fintype.sum_ite_eq',
      ← mul_sum, ← dot_next, Nat.cast_succ]
    ring

theorem adjoint_any (x : I) (n : ℕ) {z : Chains I} (hz : Alternates z) (w : Chains I) :
    dot n z (cone x w) = n * dot (n - 1) (front x z) w := by
  cases n with
  | zero => simp [dot, words, show cone x w [] = 0 from rfl]
  | succ n => simpa using adjoint_cone x n hz w

def layer (K : Faces I) (n : ℕ) : Submodule ℝ (Chains I) where
  carrier := {z | Supported K n z}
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

def restrict (n : ℕ) : Chains I →ₗ[ℝ] EuclideanSpace ℝ ↥(words I n) where
  toFun z := WithLp.toLp 2 (fun t => z t.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrict_dot (n : ℕ) (z w : Chains I) :
    ⟪restrict n z, restrict n w⟫ = dot n z w := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  unfold dotProduct dot
  rw [← sum_attach (words I n)]
  change (∑ i : ↥(words I n), w i.val * star (z i.val)) =
    ∑ i ∈ (words I n).attach, z i.val * w i.val
  simp only [star_trivial, mul_comm, univ_eq_attach]

-- Projection uses only the finite set of words in degree n. The
-- representative remains a cycle in the original coordinate model.
theorem project_cycle {K : Faces I} {n : ℕ}
    (hered : ∀ s t, s ⊆ t → K t → K s) {x : Chains I}
    (hx : Supported K n x) (he : boundary I x = 0)
    (hn : ∀ w, Supported K (n + 1) w → boundary I w ≠ x) :
    ∃ w : Chains I, Supported K (n + 1) w ∧
    ∃ z : Chains I, z = x - boundary I w ∧ Supported K n z ∧ boundary I z = 0 ∧ z ≠ 0 ∧
      ∀ y : Chains I, Supported K (n + 1) y → dot n z (boundary I y) = 0 := by
  let U := (layer K (n + 1)).map ((restrict n).comp (boundary I))
  obtain ⟨w, hw, hp⟩ := U.starProjection_apply_mem (restrict n x)
  change Supported K (n + 1) w at hw
  change restrict n (boundary I w) = U.starProjection (restrict n x) at hp
  let z := x - boundary I w
  refine ⟨w, hw, z, rfl, supported_sub hx (supported_boundary hered hw), ?_, ?_, ?_⟩
  · unfold z
    rw [map_sub, he, boundary_squared hw.1, sub_zero]
  · intro h
    exact hn w hw (sub_eq_zero.mp h).symm
  · intro y hy
    have hy' : restrict n (boundary I y) ∈ U := ⟨y, hy, rfl⟩
    rw [← restrict_dot]
    unfold z
    rw [map_sub, hp]
    exact Submodule.starProjection_inner_eq_zero (restrict n x) _ hy'

theorem harmonic {K : Faces I} {n : ℕ}
    (hered : ∀ s t, s ⊆ t → K t → K s) (bad : ¬ ExactAt K n) :
    ∃ z : Chains I, Supported K n z ∧ boundary I z = 0 ∧ z ≠ 0 ∧
      ∀ y : Chains I, Supported K (n + 1) y → dot n z (boundary I y) = 0 := by
  unfold ExactAt at bad
  push Not at bad
  obtain ⟨x, hx, he, hn⟩ := bad
  obtain ⟨_, _, z, _, hz⟩ := project_cycle hered hx he hn
  exact ⟨z, hz⟩

end EquitableDPAllD.Oriented

end
