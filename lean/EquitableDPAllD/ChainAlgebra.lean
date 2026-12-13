module

public import Mathlib

@[expose] public section

noncomputable section

namespace EquitableDPAllD.Chain

open scoped RealInnerProductSpace

-- A three-term window of an augmented real complex, in cardinality grading.
variable {A B C : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup C] [InnerProductSpace ℝ C] [FiniteDimensional ℝ C]

def energy (d : B →ₗ[ℝ] A) (e : C →ₗ[ℝ] B) (z : B) : ℝ :=
  ‖d z‖ ^ 2 + ‖e.adjoint z‖ ^ 2

theorem laplacian_form [FiniteDimensional ℝ A] (d : B →ₗ[ℝ] A) (e : C →ₗ[ℝ] B)
    (z : B) :
    ⟪z, (d.adjoint ∘ₗ d + e ∘ₗ e.adjoint) z⟫ = energy d e z := by
  unfold energy
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    inner_add_right, LinearMap.adjoint_inner_right, ← LinearMap.adjoint_inner_left e,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

theorem hodge (d : B →ₗ[ℝ] A) (e : C →ₗ[ℝ] B) (complex : ∀ y, d (e y) = 0)
    (positive : ∀ z, z ≠ 0 → 0 < energy d e z) :
    ∀ x, d x = 0 → ∃ y, e y = x := by
  intro x hx
  obtain ⟨y, hy⟩ := e.range.starProjection_apply_mem x
  refine ⟨y, ?_⟩
  have hz : d (x - e y) = 0 := by rw [map_sub, hx, complex, sub_zero]
  have ho := Submodule.sub_starProjection_mem_orthogonal (K := e.range) x
  rw [LinearMap.orthogonal_range, LinearMap.mem_ker, ← hy] at ho
  by_contra h
  have hp := positive (x - e y) (sub_ne_zero.mpr (Ne.symm h))
  simp [energy, hz, ho] at hp

-- Projecting a filling to the quotient, then subtracting a lifted boundary.
-- The same argument works in degree zero, when the quotient term can be zero.
section Relaxation

variable {W X Y Z R S T : Type}
  [AddCommGroup W] [Module ℝ W] [AddCommGroup X] [Module ℝ X]
  [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]
  [AddCommGroup R] [Module ℝ R] [AddCommGroup S] [Module ℝ S]
  [AddCommGroup T] [Module ℝ T]

theorem lift_filling (d : X →ₗ[ℝ] W) (e : Y →ₗ[ℝ] X) (b : Z →ₗ[ℝ] Y)
    (π : X →ₗ[ℝ] R) (ρ : Y →ₗ[ℝ] S) (τ : Z →ₗ[ℝ] T)
    (D : S →ₗ[ℝ] R) (E : T →ₗ[ℝ] S)
    (hb : ∀ z, e (b z) = 0) (hρ : ∀ y, D (ρ y) = π (e y))
    (hτ : ∀ z, E (τ z) = ρ (b z)) (hs : Function.Surjective τ)
    (relaxed : ∀ x, d x = 0 → ∃ y, e y = x)
    (link : ∀ y, D y = 0 → ∃ z, E z = y) :
    ∀ x, d x = 0 → π x = 0 → ∃ y, e y = x ∧ ρ y = 0 := by
  intro x hx hp
  obtain ⟨y, hy⟩ := relaxed x hx
  obtain ⟨t, ht⟩ := link (ρ y) (by rw [hρ, hy, hp])
  obtain ⟨z, rfl⟩ := hs t
  rw [hτ] at ht
  exact ⟨y - b z, by rw [map_sub, hy, hb, sub_zero], by rw [map_sub, ht, sub_self]⟩

theorem cone (d : X →ₗ[ℝ] W) (e : Y →ₗ[ℝ] X) (h : W →ₗ[ℝ] X) (k : X →ₗ[ℝ] Y)
    (identity : ∀ x, e (k x) = x - h (d x)) :
    ∀ x, d x = 0 → ∃ y, e y = x := by
  intro x hx
  exact ⟨k x, by rw [identity, hx, map_zero, sub_zero]⟩

end Relaxation
end EquitableDPAllD.Chain

end
