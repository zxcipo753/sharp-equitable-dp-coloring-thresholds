module

public import EquitableDPAllD.Harmonic
public import EquitableDPAllD.ListAboveDegree

@[expose] public section

noncomputable section

namespace EquitableDPAllD.Choices

open Oriented Filling Finset
open scoped Classical

variable {I : Type} [DecidableEq I] [Fintype I]

def conflict (B : Finset (I × I)) (i j : I) : Prop := i = j ∨ (i, j) ∈ B

def free (B : Finset (I × I)) (i : I) (t : List I) : Prop :=
  ∀ j ∈ t, ¬ conflict B i j

def mask (B : Finset (I × I)) (i : I) (z : Chains I) : Chains I :=
  fun t => if free B i t then z t else 0

omit [DecidableEq I] [Fintype I] in
theorem mask_alt (B : Finset (I × I)) (i : I) {z : Chains I} (hz : Alternates z) :
    Alternates (mask B i z) := by
  intro s x y t
  have h : free B i (s ++ x :: y :: t) ↔ free B i (s ++ y :: x :: t) := by
    unfold free
    apply forall_congr'
    intro j
    simp only [List.mem_append, List.mem_cons]
    tauto
  simp only [mask, h, hz s x y t]
  split <;> simp

omit [Fintype I] in
theorem free_of_front {W : Finset I} {B : Finset (I × I)} {n : ℕ} {z : Chains I}
    (hz : Supported (complex W B) n z) {i : I} {t : List I} (h : z (i :: t) ≠ 0) :
    free B i t := by
  intro j hj he
  rcases he with he | he
  · exact h (duplicate hz.1 i t (he.symm ▸ hj))
  · exact (hz.2 _ h).2.2 i (by simp) j (by simp [hj]) he

omit [Fintype I] in
theorem mask_insert {W : Finset I} {B : Finset (I × I)} {n : ℕ} {z : Chains I}
    (hb : Sym B) (hℓ : Loopless B) (hz : Supported (complex W B) n z)
    {i : I} (hi : i ∈ W) : Supported (complex W B) (n + 1) (cone i (mask B i z)) := by
  refine ⟨cone_alt _ (mask_alt _ _ hz.1), ?_⟩
  intro t ht
  obtain ⟨l, hl, hn, hs⟩ := cone_support i ht
  have hf : free B i l := by
    by_contra h
    simp [mask, h] at hl
  rw [mask, ite_eq_left hf] at hl
  obtain ⟨hn', hw, he⟩ := hz.2 l hl
  rw [hs, hn, hn']
  refine ⟨rfl, insert_subset hi hw, ?_⟩
  intro x hx y hy hxy
  rcases mem_insert.mp hx with rfl | hx'
  · rcases mem_insert.mp hy with rfl | hy'
    · exact hℓ _ hxy
    · exact hf y (List.mem_toFinset.mp hy') (Or.inr hxy)
  · rcases mem_insert.mp hy with rfl | hy'
    · exact hf x (List.mem_toFinset.mp hx') (Or.inr (hb _ _ hxy))
    · exact he x hx' y hy' hxy

theorem sum_available {W : Finset I} {B : Finset (I × I)} {n : ℕ} {z : Chains I}
    (hz : Supported (complex W B) n z) (t : List I) :
    (∑ i ∈ W, z (i :: t)) = boundary I z t := by
  apply sum_subset (subset_univ W)
  intro i _ hi
  by_contra h
  exact hi ((hz.2 _ h).2.1 (by simp))

theorem commutator {W : Finset I} {B : Finset (I × I)} {n : ℕ} {z : Chains I}
    (hz : Supported (complex W B) n z) (hc : boundary I z = 0) (i : I) (t : List I)
    (hf : free B i t) :
    boundary I (mask B i z) t = -(∑ j ∈ W, if conflict B i j then z (j :: t) else 0) := by
  have hm : Supported (complex W B) n (mask B i z) := by
    refine ⟨mask_alt _ _ hz.1, fun l hl => hz.2 l ?_⟩
    exact fun he => hl (by simp [mask, he])
  rw [← sum_available hm, eq_neg_iff_add_eq_zero, ← sum_add_distrib]
  calc
    _ = ∑ j ∈ W, z (j :: t) := by
      apply sum_congr rfl
      intro j _
      have h : free B i (j :: t) ↔ ¬ conflict B i j := by
        constructor
        · exact fun h => h j List.mem_cons_self
        · intro h x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact h
          · exact hf x hx
      by_cases he : conflict B i j <;> simp [mask, h, he]
    _ = 0 := by rw [sum_available hz, hc, Pi.zero_apply]

def cross (n : ℕ) (z : Chains I) (i j : I) : ℝ :=
  (n : ℝ) * dot (n - 1) (front i z) (front j z)

def extension (n : ℕ) (z : Chains I) (B : Finset (I × I)) (i : I) : ℝ :=
  ∑ t ∈ words I n, if free B i t then (z t) ^ 2 else 0

theorem harmonic_row {W : Finset I} {B : Finset (I × I)} {n : ℕ} {z : Chains I}
    (hb : Sym B) (hl : Loopless B) (hz : Supported (complex W B) n z)
    (hc : boundary I z = 0)
    (ho : ∀ y : Chains I, Supported (complex W B) (n + 1) y → dot n z (boundary I y) = 0)
    {i : I} (hi : i ∈ W) :
    extension n z B i + (∑ j ∈ W, if conflict B i j then cross n z i j else 0) = 0 := by
  have hv := ho _ (mask_insert hb hl hz hi)
  rw [cone_identity, dot_sub, adjoint_any i n hz.1] at hv
  have he : dot n z (mask B i z) = extension n z B i := by
    apply sum_congr rfl
    intro t _
    by_cases h : free B i t <;> simp [mask, h, sq]
  have hp : (n : ℝ) * dot (n - 1) (front i z) (boundary I (mask B i z)) =
      -∑ j ∈ W, if conflict B i j then cross n z i j else 0 := by
    unfold cross dot
    simp only [mul_sum, ite_sum_zero, ← sum_neg_distrib]
    rw [sum_comm (s := W)]
    apply sum_congr rfl
    intro t _
    change (n : ℝ) * (z (i :: t) * boundary I (mask B i z) t) =
      ∑ j ∈ W, -(if conflict B i j then n * (z (i :: t) * z (j :: t)) else 0)
    by_cases h : z (i :: t) = 0
    · simp [h]
    rw [commutator hz hc i t (free_of_front hz h)]
    simp only [mul_neg, mul_sum, mul_ite, mul_zero, sum_neg_distrib]
  rw [he, hp, sub_neg_eq_add] at hv
  exact hv

variable {V : Type} [DecidableEq V] [Fintype V]

theorem same_row_nonneg (row : I → V) (W : Finset I) (n : ℕ) (z : Chains I) :
    0 ≤ ∑ i ∈ W, ∑ j ∈ W, if row i = row j then cross n z i j else 0 := by
  let F := fun v => W.filter fun i => row i = v
  have h : ∀ v, 0 ≤ ∑ i ∈ F v, ∑ j ∈ F v, cross n z i j := by
    intro v
    have he : (∑ i ∈ F v, ∑ j ∈ F v, cross n z i j) =
        n * ∑ l ∈ words I (n - 1), (∑ i ∈ F v, z (i :: l)) ^ 2 := by
      unfold cross dot
      simp only [← mul_sum]
      congr 1
      simp_rw [sum_comm (s := F v) (t := words I (n - 1))]
      apply sum_congr rfl
      intro t _
      rw [sq, sum_mul_sum]; rfl
    rw [he]
    positivity
  have hp := sum_nonneg (s := (univ : Finset V)) (fun v _ => h v)
  unfold F at hp
  simp only [sum_filter] at hp
  rw [sum_comm] at hp
  convert hp using 1
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_ite_eq]
  apply sum_congr rfl
  intro j _
  by_cases h : row i = row j
  · simp [h]
  · simp [h, Ne.symm h]

end EquitableDPAllD.Choices

end
