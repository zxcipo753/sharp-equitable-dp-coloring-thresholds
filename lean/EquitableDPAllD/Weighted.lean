module

public import EquitableDPAllD.CopyTest

@[expose] public section

noncomputable section

namespace EquitableDPAllD.Oriented

open Finset

variable {I : Type}

def factor (w : I → ℝ) (l : List I) : ℝ := (l.map w).prod

theorem factor_cons (w : I → ℝ) (x : I) (l : List I) :
    factor w (x :: l) = w x * factor w l := by
  simp only [factor, List.map_cons, List.prod_cons]

def scale (w : I → ℝ) : Chains I →ₗ[ℝ] Chains I where
  toFun z l := factor w l * z l
  map_add' x y := by ext l; simp [mul_add]
  map_smul' a x := by
    ext l
    change factor w l * (a * x l) = a * (factor w l * x l)
    exact mul_left_comm _ _ _

theorem scale_inverse {w v : I → ℝ} (h : ∀ i, w i * v i = 1) (z : Chains I) :
    scale w (scale v z) = z := by
  have hp : ∀ l, factor w l * factor v l = 1 := by
    intro l
    induction l with
    | nil => simp [factor]
    | cons i l ih =>
      rw [factor_cons, factor_cons, mul_mul_mul_comm, h, ih, one_mul]
  funext l
  change factor w l * (factor v l * z l) = z l
  rw [← mul_assoc, hp, one_mul]

theorem scale_support [DecidableEq I] {K : Faces I} {n : ℕ} {z : Chains I}
    (w : I → ℝ) (hz : Supported K n z) : Supported K n (scale w z) := by
  constructor
  · intro l x y t
    have hp : factor w (l ++ x :: y :: t) = factor w (l ++ y :: x :: t) := by
      simp only [factor, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
      rw [mul_left_comm (w x) (w y)]
    change factor w (l ++ x :: y :: t) * z (l ++ x :: y :: t) =
      -(factor w (l ++ y :: x :: t) * z (l ++ y :: x :: t))
    rw [hp, hz.1 l x y t, mul_neg]
  · intro l hl
    exact hz.2 l (fun he => hl (show factor w l * z l = 0 by rw [he, mul_zero]))

variable [Fintype I]

def weightedBoundary (w : I → ℝ) : Chains I →ₗ[ℝ] Chains I where
  toFun z t := ∑ i, w i * z (i :: t)
  map_add' x y := by ext t; simp [mul_add, sum_add_distrib]
  map_smul' a z := by
    ext t
    change (∑ i, w i * (a * z (i :: t))) = a * ∑ i, w i * z (i :: t)
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem intertwine (w : I → ℝ) (z : Chains I) :
    boundary I (scale w z) = scale w (weightedBoundary w z) := by
  funext t
  change (∑ i, factor w (i :: t) * z (i :: t)) = factor w t * ∑ i, w i * z (i :: t)
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [factor_cons]
  ring

variable [DecidableEq I]

def WeightedExactAt (w : I → ℝ) (K : Faces I) (n : ℕ) : Prop :=
  ∀ z, Supported K n z → weightedBoundary w z = 0 →
    ∃ y, Supported K (n + 1) y ∧ weightedBoundary w y = z

theorem weighted_complex {w : I → ℝ} (hw : ∀ i, w i ≠ 0) {K : Faces I}
    (hered : ∀ s t, s ⊆ t → K t → K s) {n : ℕ} {z : Chains I} (hz : Supported K (n + 1) z) :
    Supported K n (weightedBoundary w z) ∧ weightedBoundary w (weightedBoundary w z) = 0 := by
  let v := fun i => (w i)⁻¹
  have hl : ∀ x, scale v (scale w x) = x :=
    scale_inverse (fun i => inv_mul_cancel₀ (hw i))
  have hs := scale_support w hz
  have hd := scale_support v (supported_boundary hered hs)
  rw [intertwine, hl] at hd
  refine ⟨hd, ?_⟩
  have h := congrArg (scale v) (boundary_squared hs.1)
  rw [intertwine w z, intertwine, hl, map_zero] at h
  exact h

-- Diagonal rescaling preserves each supported space. The inverse multiplies
-- by the product of the reciprocal weights on the same oriented face.
theorem weighted_exact_iff {w : I → ℝ} (hw : ∀ i, w i ≠ 0) (K : Faces I) (n : ℕ) :
    WeightedExactAt w K n ↔ ExactAt K n := by
  let v := fun i => (w i)⁻¹
  have hr : ∀ z, scale w (scale v z) = z :=
    scale_inverse (fun i => mul_inv_cancel₀ (hw i))
  have hl : ∀ z, scale v (scale w z) = z :=
    scale_inverse (fun i => inv_mul_cancel₀ (hw i))
  have hi : Function.Injective (scale w) := by
    intro x y he
    have he' := congrArg (scale v) he
    rwa [hl, hl] at he'
  constructor
  · intro h z hz hd
    have hc : weightedBoundary w (scale v z) = 0 := by
      apply hi
      rw [← intertwine, hr, hd, map_zero]
    obtain ⟨y, hy, he⟩ := h _ (scale_support v hz) hc
    exact ⟨_, scale_support w hy, by rw [intertwine, he, hr]⟩
  · intro h z hz hd
    have hc : boundary I (scale w z) = 0 := by rw [intertwine, hd, map_zero]
    obtain ⟨y, hy, he⟩ := h _ (scale_support w hz) hc
    refine ⟨_, scale_support v hy, hi ?_⟩
    rw [← intertwine, hr, he]

end EquitableDPAllD.Oriented

namespace EquitableDPAllD.Choices

open Finset Oriented

variable {I V C : Type} [DecidableEq V] [DecidableEq C]

def multiplicity (row : I → V) (name : I → C) (W : Finset I) (i : I) : ℕ :=
  (W.filter fun j => row j = row i ∧ name j = name i).card

def copyWeight (row : I → V) (name : I → C) (W : Finset I) (i : I) : ℝ :=
  if multiplicity row name W i = 0 then 1 else 1 / Real.sqrt (multiplicity row name W i)

theorem copy_weight_sq (row : I → V) (name : I → C) (W : Finset I) {i : I} (hi : i ∈ W) :
    (multiplicity row name W i : ℝ) * copyWeight row name W i ^ 2 = 1 := by
  have hp : 0 < multiplicity row name W i :=
    card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, rfl, rfl⟩⟩
  have hr : (0 : ℝ) < multiplicity row name W i := by exact_mod_cast hp
  rw [copyWeight, ite_eq_right hp.ne', div_pow, one_pow, Real.sq_sqrt hr.le, mul_div_cancel₀ _ hr.ne']

theorem weighted_copies_of_token_test [Fintype I] [DecidableEq I] [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {row : I → V} {name : I → C}
    {W : Finset I} {B : Finset (I × I)} (h : Copies G row name W B) {u q : ℕ}
    (hm : Fintype.card V = q + u)
    (ht : ∀ f, 0 < Token.normSq u f → Token.Q G u f < Hodge.diagonal u (lengths row name W) f) :
    WeightedExactAt (copyWeight row name W) (complex W B) q := by
  have hw : ∀ i, copyWeight row name W i ≠ 0 := by
    intro i
    unfold copyWeight
    split
    · exact one_ne_zero
    · rename_i hn
      have hp : 0 < multiplicity row name W i := Nat.pos_of_ne_zero hn
      exact div_ne_zero one_ne_zero (Real.sqrt_pos.mpr (by exact_mod_cast hp)).ne'
  exact (weighted_exact_iff hw _ _).mpr (copies_of_token_test h hm ht)

end EquitableDPAllD.Choices

end
