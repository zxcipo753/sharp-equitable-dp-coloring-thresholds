module

public import EquitableDPAllD.SlotComplex
public import EquitableDPAllD.LinkVanishing
public import EquitableDPAllD.CopyTest

@[expose] public section

noncomputable section

namespace EquitableDPAllD.Alternating

open Finset

variable {E P H : Type} [DecidableEq E] [DecidableEq P]

-- If a transposition fixing all individual indices fixes a coordinate
-- and negates the vector, that coordinate must vanish.
theorem support_count (key : E → P) (T F : Finset E) (v : ℝ)
    (hv : v ≠ 0)
    (swap : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → key x = key y → x ∉ F → y ∉ F → v = -v) :
    T.card ≤ (T.image key).card + F.card := by
  have hi : Set.InjOn key (↑(T \ F) : Set E) := by
    intro x hx y hy he
    obtain ⟨h₁, h₂⟩ := mem_sdiff.mp hx
    obtain ⟨h₃, h₄⟩ := mem_sdiff.mp hy
    by_contra h
    have := swap x h₁ y h₃ h he h₂ h₄
    exact hv (by linarith)
  have hs : (T \ F).image key ⊆ T.image key := image_subset_image sdiff_subset
  have hc := card_le_card hs
  rw [card_image_of_injOn hi] at hc
  have hu : T ⊆ (T \ F) ∪ F := by
    intro x hx
    by_cases h : x ∈ F
    · exact mem_union.mpr (Or.inr h)
    · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hx, h⟩))
  exact (card_le_card hu).trans ((card_union_le _ _).trans (Nat.add_le_add_right hc _))

-- The projection onto a one-dimensional real character.
section Projection

variable {G : Type} [Group G] [Fintype G] [AddCommGroup H] [Module ℝ H]

def signed (ρ : Representation ℝ G H) (χ : G →* ℝ) : H →ₗ[ℝ] H :=
  (Fintype.card G : ℝ)⁻¹ • ∑ g : G, χ g • ρ g

theorem signed_apply (ρ : Representation ℝ G H) (χ : G →* ℝ) (x : H) :
    signed ρ χ x = (Fintype.card G : ℝ)⁻¹ • ∑ g : G, χ g • ρ g x := by
  simp only [signed, LinearMap.smul_apply, LinearMap.sum_apply]

theorem fixed (ρ : Representation ℝ G H) (χ : G →* ℝ)
    (hχ : ∀ g, χ g * χ g = 1) {x : H} (hx : ∀ g, ρ g x = χ g • x) :
    signed ρ χ x = x := by
  rw [signed_apply]
  simp only [hx, smul_smul, hχ, one_smul, sum_const, card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀]
  exact_mod_cast Fintype.card_ne_zero

theorem eigen (ρ : Representation ℝ G H) (χ : G →* ℝ)
    (hχ : ∀ g, χ g * χ g = 1) (x : H) (g : G) :
    ρ g (signed ρ χ x) = χ g • signed ρ χ x := by
  rw [signed_apply, map_smul, map_sum, smul_comm (χ g)]
  congr 1
  rw [Finset.smul_sum]
  refine Fintype.sum_bijective (g * ·) (Group.mulLeft_bijective g) _ _ fun i => ?_
  rw [map_smul, ← Module.End.mul_apply, ← map_mul, map_mul χ, smul_smul, ← mul_assoc,
    hχ, one_mul]

theorem idempotent (ρ : Representation ℝ G H) (χ : G →* ℝ)
    (hχ : ∀ g, χ g * χ g = 1) (x : H) :
    signed ρ χ (signed ρ χ x) = signed ρ χ x :=
  fixed ρ χ hχ (eigen ρ χ hχ x)

theorem commutes (ρ : Representation ℝ G H) (χ : G →* ℝ) (d : H →ₗ[ℝ] H)
    (hd : ∀ g v, d (ρ g v) = ρ g (d v)) (x : H) :
    d (signed ρ χ x) = signed ρ χ (d x) := by
  simp only [signed_apply, map_smul, map_sum, hd]

theorem kills (ρ : Representation ℝ G H) (χ : G →* ℝ) {x : H} {g : G}
    (hχ : χ g = -1) (hg : ρ g x = x) : signed ρ χ x = 0 := by
  let F := fun i => χ i • ρ i x
  have h : (∑ i : G, F i) = -∑ i : G, F i := by
    rw [← sum_neg_distrib]
    refine Fintype.sum_bijective (· * g) (Group.mulRight_bijective g) _ _ fun i => ?_
    simp only [F, map_mul, hχ, Module.End.mul_apply, hg, mul_neg, mul_one, neg_smul, neg_neg]
  have hh : (2 : ℝ) • (∑ i : G, F i) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp h
  have hz := (smul_eq_zero.mp hh).resolve_left (by norm_num)
  rw [signed_apply, show (∑ i : G, χ i • ρ i x) = 0 from hz, smul_zero]

end Projection

-- The numerical conclusion of (10) after substituting the unused-slot caps.
theorem support_degree {a q B j w ℓ r m k δ N : ℕ}
    (hn : N = a + q + j + 1) (hw : w ≤ ℓ * (m - k + r))
    (hb : j = B + ℓ * (m - k) + δ) (hs : N ≤ w + (a + B)) :
    q + δ + 1 ≤ ℓ * r := by
  rw [Nat.mul_add] at hw
  omega

theorem degree_bound {p j α r m k δ N : ℕ}
    (hn : N = p + j + 1) (ht : N ≤ α * (m - k + r))
    (hj : j = α * (m - k) + δ) :
    p + δ + 1 ≤ α * r := by
  rw [Nat.mul_add] at ht
  omega

theorem group_endpoint {D s t r a q u α δ ℓ m j B : ℕ}
    (hd : 1 ≤ D) (hs : 2 ≤ s) (ht : 1 ≤ t) (htk : t ≤ 2 * D + 1)
    (row : Endpoint.Row (2 * D + 1) s t α δ ℓ)
    (hn : a + q + u = (s - 1) * (2 * D + 1) + t)
    (hr : 1 ≤ r) (hrk : r ≤ 2 * D + 1)
    (key : E → P) (T F : Finset E)
    (hp : T.card = a + q + j + 1)
    (ht' : T.card ≤ α * (m - (2 * D + 1) + r))
    (hw : (T.image key).card ≤ ℓ * (m - (2 * D + 1) + r))
    (hj : j = α * (m - (2 * D + 1)) + δ)
    (hb : j = B + ℓ * (m - (2 * D + 1)) + δ)
    (hf : F.card ≤ a + B) (v : ℝ) (hv : v ≠ 0)
    (swap : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → key x = key y → x ∉ F → y ∉ F → v = -v) :
    Endpoint.Inputs D r a q u α δ := by
  have hc := support_count key T F v hv swap
  exact Endpoint.group_counts hd hs ht htk row hn hr hrk
    (degree_bound hp ht' hj) (support_degree hp hw hb (by omega))

end EquitableDPAllD.Alternating

end
