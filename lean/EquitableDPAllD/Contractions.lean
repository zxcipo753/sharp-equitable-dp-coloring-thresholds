module

public import EquitableDPAllD.TopSlices

@[expose] public section

noncomputable section

namespace EquitableDPAllD.Oriented

open Finset Filling

variable {I : Type}

def contract (S : Finset I) : Chains I →ₗ[ℝ] Chains I := ∑ x ∈ S, front x

theorem contract_anti {z : Chains I} (ha : Alternates z) (S T : Finset I) :
    contract S (contract T z) = -contract T (contract S z) := by
  simp only [contract, LinearMap.sum_apply, map_sum]
  rw [sum_comm, ← sum_neg_distrib]
  apply sum_congr rfl
  intro y _
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun x _ => front_anti ha y x

theorem contract_square {z : Chains I} (ha : Alternates z) (S : Finset I) :
    contract S (contract S z) = 0 := by
  ext l
  have he := congrFun (contract_anti ha S S) l
  rw [Pi.neg_apply] at he
  rw [Pi.zero_apply]
  linarith

theorem contract_boundary [Fintype I] {z : Chains I} (ha : Alternates z) (S : Finset I) :
    boundary I (contract S z) = -contract S (boundary I z) := by
  simp only [contract, LinearMap.sum_apply, map_sum, front_boundary ha, sum_neg_distrib]

variable [DecidableEq I]

theorem contract_cone (S : Finset I) (x : I) (z : Chains I) :
    contract S (cone x z) = (if x ∈ S then z else 0) - cone x (contract S z) := by
  simp only [contract, LinearMap.sum_apply, front_cone, sum_sub_distrib,
    sum_ite_eq', map_sum]

def replaceable (K : Faces I) (S : Finset I) (x : I) : Prop :=
  ∀ i ∈ S, ∀ U : Finset I, i ∉ U → K (insert i U) → K (insert x U)

theorem replace_support {K : Faces I} {S : Finset I} {x : I}
    (hr : replaceable K S x) {z : Chains I} {n : ℕ} (hz : Supported K n z) :
    Supported K n (cone x (contract S z)) := by
  have ha : Alternates (contract S z) := by
    intro l a b r
    simp only [contract, LinearMap.sum_apply, Finset.sum_apply, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => hz.1 (i :: l) a b r
  refine ⟨cone_alt _ ha, ?_⟩
  intro t ht
  obtain ⟨r, he, hn, hs⟩ := cone_support x ht
  simp only [contract, LinearMap.sum_apply, Finset.sum_apply] at he
  obtain ⟨i, hi, he'⟩ := exists_ne_zero_of_sum_ne_zero he
  change z (i :: r) ≠ 0 at he'
  obtain ⟨hc, hface⟩ := hz.2 _ he'
  rw [List.toFinset_cons] at hface
  rw [hs, hn]
  exact ⟨hc, hr i hi _ (fun e => he' (duplicate hz.1 i r (List.mem_toFinset.mp e))) hface⟩

-- Remove the redundant direction in a complete group. The difference
-- x-y is a zero-boundary vector because both vertices have augmentation 1.
theorem normalize_one [Fintype I] {K : Faces I} (S : Finset I) {x y : I}
    (hx : x ∈ S) (hy : y ∉ S) (hx' : replaceable K S x) (hy' : replaceable K S y)
    {w : Chains I} {n : ℕ} (hw : Supported K n w) (hz : contract S (boundary I w) = 0) :
    ∃ u : Chains I, Supported K n u ∧ boundary I u = boundary I w ∧ contract S u = 0 ∧
      ∀ T : Finset I, x ∉ T → y ∉ T → contract T w = 0 → contract T u = 0 := by
  let a := contract S w
  have hd : boundary I a = 0 := by
    rw [show a = contract S w from rfl, contract_boundary hw.1, hz, neg_zero]
  have hs : contract S a = 0 := contract_square hw.1 S
  refine ⟨w - (cone x a - cone y a),
    supported_sub hw (supported_sub (replace_support hx' hw) (replace_support hy' hw)),
    ?_, ?_, ?_⟩
  · simp only [map_sub, cone_identity, hd, map_zero, sub_zero, sub_self]
  · simp only [map_sub, contract_cone, ite_eq_left hx, ite_eq_right hy, hs, map_zero, sub_zero]
    exact sub_self _
  · intro T h₁ h₂ h₃
    have ht : contract T a = 0 := by
      rw [show a = contract S w from rfl, contract_anti hw.1, h₃, map_zero, neg_zero]
    simp only [map_sub, contract_cone, ite_eq_right h₁, ite_eq_right h₂, ht, h₃, map_zero, sub_zero]

end EquitableDPAllD.Oriented

end
