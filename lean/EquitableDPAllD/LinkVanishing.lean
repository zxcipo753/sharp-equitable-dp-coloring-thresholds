module

public import EquitableDPAllD.GroupCounts
public import EquitableDPAllD.TokenLaplacian

@[expose] public section

noncomputable section

namespace EquitableDPAllD.Endpoint

-- Inequality (4), before replacing the number of cut edges by a bound.
def cost (D q u e z : ℝ) : ℝ :=
  2 * z ^ 2 * (D + 1) * q + 2 * (1 - z) ^ 2 * (D + 1) * u +
    (1 - 2 * (1 - z) ^ 2) * e

-- The large-q refinement in Lemma 6 implies this simpler quadratic estimate.
theorem large_q {D r q α β : ℝ} (hr : 0 < r) (hrd : r ≤ D)
    (hq : 0 ≤ q) (ha : 0 < α) (hb : 0 < β)
    (hc : β * q ≤ 3 * (α * r)) (hb' : 9 * D ≤ 2 * β * (β - 6)) :
    q ^ 2 ≤ 2 * α * (α * r - 2 * q) := by
  have hs := pow_le_pow_left₀ (mul_nonneg hb.le hq) hc 2
  have ht := mul_le_mul_of_nonneg_left hc (show 0 ≤ 4 * β * α by positivity)
  have hu := mul_le_mul_of_nonneg_right
    (show 9 * r ≤ 2 * β * (β - 6) by linarith) (show 0 ≤ α ^ 2 * r by positivity)
  refine le_of_mul_le_mul_left ?_ (show 0 < β ^ 2 by positivity)
  linarith only [hs, ht, hu]

theorem long_estimate {D r a q u α δ : ℕ} (h : Inputs D r a q u α δ)
    (hrd : r ≤ D) (hq : 2 * D + 1 < q) :
    (q : ℝ) ^ 2 ≤ 2 * α * ((α : ℝ) * r - 2 * q) := by
  have hd := h.degree
  have hr := h.lower
  have ha := h.scale
  obtain ⟨h₁, h₂⟩ := h.long hrd hq
  by_cases he : D = 1
  · have he' : r = 1 := by omega
    have hh : 5 * (q : ℝ) ≤ 2 * (α * (r : ℝ)) := by exact_mod_cast h₁ he
    rw [he', Nat.cast_one, mul_one] at hh ⊢
    nlinarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ (q : ℝ) by positivity),
      mul_le_mul_of_nonneg_right hh (show 0 ≤ (α : ℝ) by positivity)]
  · have hd' : 2 ≤ D := by omega
    have hd'' : (2 : ℝ) ≤ D := by exact_mod_cast hd'
    refine large_q (D := D) (β := 2 * D + 4) (by positivity)
      (by exact_mod_cast hrd) (by positivity) (by positivity) (by positivity) ?_ ?_
    · exact_mod_cast h₂ hd'
    · nlinarith [sq_nonneg ((D : ℝ) - 2)]

-- The two positive terms in the numerator of (5) absorb D q².
theorem numerator {D r q α : ℝ} (hd : 1 ≤ D) (hr : 0 < r) (hrd : r ≤ D)
    (hq : 0 ≤ q) (ha : 0 < α) (half : 2 * q ≤ α * r)
    (long : 2 * D + 1 < q → q ^ 2 ≤ 2 * α * (α * r - 2 * q)) :
    let k := 2 * D + 1
    let C := α * (D + 1 - r) + 1
    let M := k * C + D * q
    let P := (D + 1) * q
    let B := r * C + D + D * q
    2 * M * P < B * (M + P) := by
  let h := D + 1 - r
  let k := 2 * D + 1
  let C := α * h + 1
  have hd₀ : 0 < D := by linarith
  have hh : 1 ≤ h := by unfold h; linarith
  have hk : 0 < k := by unfold k; linarith
  have hC : α < C := by
    unfold C
    nlinarith
  have hp : 0 < k * C := mul_pos hk (ha.trans hC)
  have hpos : α * r - 2 * q < r * C - (h + 1) * q := by
    unfold C
    nlinarith only [hr, mul_nonneg (sub_nonneg.mpr hh)
      (show 0 ≤ α * r - q by linarith)]
  have ht := mul_lt_mul_of_pos_left hpos hp
  have hrem : D * q * (q - k) ≤ k * C * (α * r - 2 * q) := by
    by_cases hqk : q ≤ k
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hqk))
        (mul_nonneg hp.le (sub_nonneg.mpr half))
    · have hs := mul_le_mul_of_nonneg_left (long (lt_of_not_ge hqk)) (by linarith : 0 ≤ D)
      have hkc : D * (2 * α) ≤ k * C := by
        have hx : 2 * D ≤ k := by unfold k; linarith
        nlinarith only [mul_le_mul hx hC.le ha.le hk.le]
      have ht' := mul_le_mul_of_nonneg_right hkc (sub_nonneg.mpr half)
      linarith only [hs, ht', show 0 ≤ D * q * k by positivity]
  have h₀ : D * k * C ≥ 0 := by
    have hc := ha.trans hC
    positivity
  dsimp only
  unfold C k h at hrem ht h₀
  linarith only [hrem, ht, h₀]

theorem optimized {M P B : ℝ} (h : 0 < M + P) (hb : 2 * M * P < B * (M + P)) :
    2 * (M / (M + P)) ^ 2 * P + 2 * (1 - M / (M + P)) ^ 2 * M < B := by
  calc
    _ = 2 * M * P / (M + P) := by field_simp; ring
    _ < _ := (div_lt_iff₀ h).mpr hb

theorem small_cut {D r q a α u : ℝ} (hd : 1 ≤ D) (hr : 0 < r) (hrd : r ≤ D)
    (hq : 0 ≤ q) (ha : 0 < α) (half : 2 * q ≤ α * r)
    (fixed : a + q + 1 ≤ α * r) (vac : α * (2 * D + 1 - r) + 1 ≤ u)
    (long : 2 * D + 1 < q → q ^ 2 ≤ 2 * α * (α * r - 2 * q)) :
    ∃ z, ∀ e, e ≤ D * a → cost D q u e z < r * u := by
  let k := 2 * D + 1
  let C := α * (D + 1 - r) + 1
  let M := k * C + D * q
  let P := (D + 1) * q
  let B := r * C + D + D * q
  let u₀ := α * (2 * D + 1 - r) + 1
  let e₀ := D * (α * r - q - 1)
  let z := M / (M + P)
  have hd₀ : 0 < D := by linarith
  have hC : 0 < C := by unfold C; nlinarith
  have hk : 0 < k := by unfold k; linarith
  have hm : 0 < M + P := by unfold M P; positivity
  have hz₀ : 1 - z = P / (M + P) := by unfold z; field_simp; ring
  have hz₁ : 0 ≤ 1 - z := by rw [hz₀]; unfold P; positivity
  have hz₂ : k * (1 - z) ≤ r := by
    rw [hz₀, ← mul_div_assoc, div_le_iff₀ hm]
    have hi : (D + 1) * q ≤ r * (C + q) := by
      unfold C
      nlinarith only [hr, mul_nonneg (show 0 ≤ D + 1 - r by linarith)
        (show 0 ≤ α * r - q by linarith)]
    have he : M + P = k * (C + q) := by unfold M P k; ring
    rw [he]
    unfold P
    linarith only [mul_le_mul_of_nonneg_left hi hk.le]
  have hz₃ : 1 - z ≤ 1 / 2 := by
    refine le_of_mul_le_mul_left ?_ hk
    have hk' : k = 2 * D + 1 := rfl
    linarith
  have hcut : 0 ≤ 1 - 2 * (1 - z) ^ 2 := by
    nlinarith only [pow_le_pow_left₀ hz₁ hz₃ 2]
  have hrow : 2 * (1 - z) ^ 2 * (D + 1) ≤ r := by
    have h₁ : 2 * (1 - z) ^ 2 ≤ 1 - z := by nlinarith
    have h₂ : D + 1 ≤ k := by unfold k; linarith
    linarith only [mul_le_mul h₁ h₂ (by linarith : 0 ≤ D + 1) hz₁, hz₂]
  have hb : 2 * M * P < B * (M + P) := numerator hd hr hrd hq ha half long
  have he : M = (D + 1) * u₀ - e₀ := by unfold M C k u₀ e₀; ring
  have he' : B = r * u₀ - e₀ := by unfold B C u₀ e₀; ring
  have ht : 2 * z ^ 2 * P + 2 * (1 - z) ^ 2 * M < B := optimized hm hb
  rw [he', he] at ht
  unfold P at ht
  refine ⟨z, fun e he₁ => ?_⟩
  have he₂ : e ≤ e₀ := he₁.trans
    (mul_le_mul_of_nonneg_left (by linarith : a ≤ α * r - q - 1) (by linarith))
  have hu : u₀ ≤ u := vac
  unfold cost
  linarith only [ht, mul_le_mul_of_nonneg_left he₂ hcut,
    mul_nonneg (sub_nonneg.mpr hrow) (sub_nonneg.mpr hu)]

theorem low_range {D r a q u α δ : ℕ} (h : Inputs D r a q u α δ) (hrd : r ≤ D) :
    ∃ z : ℝ, ∀ e : ℝ, e ≤ (D : ℝ) * a → cost D q u e z < r * (u : ℝ) := by
  have hd := h.degree
  have hr := h.lower
  have ha := h.scale
  have hp := h.fixed
  have hv := h.vacancies
  have hv' : (α : ℝ) * ((2 * D + 1 - r : ℕ) : ℝ) + 1 ≤ u := by exact_mod_cast hv
  rw [Nat.cast_sub h.upper, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hv'
  refine small_cut (α := α) (by exact_mod_cast hd) (by positivity) (by exact_mod_cast hrd)
    (by positivity) (by positivity) (by exact_mod_cast h.half) ?_ hv' ?_
  · exact_mod_cast (show a + q + 1 ≤ α * r by omega)
  · intro hq
    exact long_estimate h hrd (by exact_mod_cast hq)

theorem quadratic {d b : ℝ} (hd : 5 ≤ d) (hb : 2 * d + 1 ≤ 7 * b)
    (hu : 3 * b ≤ 2 * d) :
    (d + 1) * (2 * d + 1 + b) ≤ 16 * b * (d - b) := by
  have h₁ := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hu)
  have h₂ := mul_nonneg (show 0 ≤ 5 * d + 69 by linarith) (sub_nonneg.mpr hu)
  have h₃ : 0 ≤ 8 * d ^ 2 - 33 * d - 9 := by nlinarith [sq_nonneg (d - 5)]
  linarith only [h₁, h₂, h₃]

theorem quarter {D r b a q u α δ : ℕ} (h : Inputs D r a q u α δ)
    (he : r + b = 2 * D + 1) (hb : 1 ≤ b) (hu : u ≤ q) (hq : q < 3 * u) :
    ((D : ℝ) + 1) * (q + (u : ℝ)) < 8 * (D - (b : ℝ)) * u := by
  have hd := h.degree
  have ha := h.scale
  have hr := h.lower
  have hf := h.half
  have hv := h.vacancies
  rw [show 2 * D + 1 - r = b by omega] at hv
  have hp : 0 < u := by omega
  have h₁ : 3 * b ≤ 2 * D := by
    by_contra hc
    have := Nat.mul_le_mul_left α (show r ≤ 2 * b by omega)
    rw [← Nat.mul_assoc, Nat.mul_comm α 2, Nat.mul_assoc] at this
    omega
  have hq' : (q : ℝ) < 3 * u := by exact_mod_cast hq
  have hp' : 0 < (u : ℝ) := by exact_mod_cast hp
  by_cases hsmall : 2 * b + 1 ≤ D
  · have h₁' : 2 * (b : ℝ) + 1 ≤ D := by exact_mod_cast hsmall
    linarith only [mul_le_mul_of_nonneg_right h₁' hp'.le,
      mul_lt_mul_of_pos_left hq' (show 0 < (D : ℝ) + 1 by positivity)]
  by_cases hlow : D ≤ 3
  · have hm := h.many
    have ht := h.two
    have hc : D = 2 ∧ b = 1 ∧ 3 * q < 5 * u := by
      rcases (show D = 2 ∧ b = 1 ∨ D = 3 ∧ b = 2 by omega) with ⟨hD, hB⟩ | ⟨hD, hB⟩
      · have hR : r = 4 := by omega
        refine ⟨hD, hB, ?_⟩
        rw [hB, mul_one] at hv
        by_cases hA : α = 2
        · have := ht hA
          omega
        · have := hm (by omega) (by omega)
          rw [hR] at this
          omega
      · have hR : r = 5 := by omega
        rw [hB] at hv
        by_cases hA : α = 2
        · have := ht hA
          omega
        · have := hm (by omega) (by omega)
          rw [hR] at this
          omega
    rw [hc.1, hc.2.1]
    have hh : 3 * (q : ℝ) < 5 * u := by exact_mod_cast hc.2.2
    push_cast
    linarith
  have h₃ : 2 * D + 1 ≤ 7 * b := by omega
  have h₂ : ((D : ℝ) + 1) * (2 * D + 1 + b) ≤ 16 * b * (D - (b : ℝ)) := by
    by_cases hD : D = 4
    · rw [hD, show b = 2 by omega]
      norm_num
    · exact quadratic (by exact_mod_cast (show 5 ≤ D by omega))
        (by exact_mod_cast h₃) (by exact_mod_cast h₁)
  have ht : 2 * b * q < r * u := by
    have h₄ := Nat.mul_le_mul_left b hf
    have h₅ := Nat.mul_lt_mul_of_pos_left (show α * b < u by omega) hr
    linarith only [h₄, h₅]
  have h₄ : 2 * (b : ℝ) * q < r * (u : ℝ) := by exact_mod_cast ht
  have h₅ : (r : ℝ) + b = 2 * D + 1 := by exact_mod_cast he
  have h₆ : 2 * (b : ℝ) * (q + (u : ℝ)) < (2 * D + 1 + b) * (u : ℝ) := by
    linarith only [h₄, congrArg (fun x : ℝ => x * u) h₅]
  refine lt_of_mul_lt_mul_left ?_ (show 0 ≤ 2 * (b : ℝ) by positivity)
  linarith only [mul_lt_mul_of_pos_left h₆ (by positivity : 0 < (D : ℝ) + 1),
    mul_le_mul_of_nonneg_right h₂ hp'.le]

theorem large_cut {D r b a q u α δ : ℕ} (h : Inputs D r a q u α δ)
    (he : r + b = 2 * D + 1) (hb : 1 ≤ b) (hu : u ≤ q) :
    ∃ z : ℝ, ∀ e : ℝ, 0 ≤ e → cost D q u e z < r * (u : ℝ) := by
  have hv := h.vacancies
  rw [show 2 * D + 1 - r = b by omega] at hv
  have hp : 0 < u := by omega
  have he' : (r : ℝ) + b = 2 * D + 1 := by exact_mod_cast he
  have hp' : 0 < (u : ℝ) := by exact_mod_cast hp
  have eq := congrArg (fun x : ℝ => x * u) he'
  by_cases hq : q < 3 * u
  · have ht := quarter h he hb hu hq
    refine ⟨1 / 4, fun e h₀ => ?_⟩
    unfold cost
    linarith only [eq, ht, h₀]
  have hf := h.half
  have hr := h.lower
  have h₁ : (b + 1) * q < r * u := by
    have h₄ := Nat.mul_le_mul_left b hf
    have h₅ := Nat.mul_lt_mul_of_pos_left (show α * b < u by omega) hr
    have h₆ := Nat.mul_le_mul_right q (show b + 1 ≤ 2 * b by omega)
    linarith only [h₄, h₅, h₆]
  have h₂ : ((b : ℝ) + 1) * q < r * (u : ℝ) := by exact_mod_cast h₁
  have h₃ : 3 * (u : ℝ) ≤ q := by exact_mod_cast le_of_not_gt hq
  let z := (u : ℝ) / (q + (u : ℝ))
  have h₄ : 0 < (q : ℝ) + u := by positivity
  have hz : z ≤ 1 / 4 := (div_le_iff₀ h₄).mpr (by linarith)
  have h₅ : 1 - 2 * (1 - z) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (1 / 4 - z)]
  have h₆ : 2 * ((D : ℝ) + 1) * q / (q + (u : ℝ)) < r := by
    apply (div_lt_iff₀ h₄).mpr
    linarith only [h₂, congrArg (fun x : ℝ => x * q) he']
  have h₇ : 2 * z ^ 2 * ((D : ℝ) + 1) * q + 2 * (1 - z) ^ 2 * (D + 1) * u =
      2 * ((D : ℝ) + 1) * q / (q + (u : ℝ)) * u := by
    unfold z
    field_simp
    ring
  refine ⟨z, fun e he₀ => ?_⟩
  unfold cost
  rw [h₇]
  exact lt_of_le_of_lt (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg h₅ he₀))
    (mul_lt_mul_of_pos_right h₆ hp')

-- The two remaining alternatives use respectively the elementary token
-- degree bound and the list-above-degree argument, not inequality (4).
theorem endpoint_cases {D r a q u α δ : ℕ} (h : Inputs D r a q u α δ) :
    r = 2 * D + 1 ∨ (D < r ∧ q < u) ∨
    ∃ z : ℝ, ∀ e : ℝ, 0 ≤ e → e ≤ (D : ℝ) * a → cost D q u e z < r * (u : ℝ) := by
  by_cases hr : r ≤ D
  · obtain ⟨z, hz⟩ := low_range h hr
    exact Or.inr (Or.inr ⟨z, fun e _ => hz e⟩)
  by_cases ht : r = 2 * D + 1
  · exact Or.inl ht
  by_cases hq : q < u
  · exact Or.inr (Or.inl ⟨lt_of_not_ge hr, hq⟩)
  have hk := h.upper
  obtain ⟨z, hz⟩ := large_cut (b := 2 * D + 1 - r) h (by omega) (by omega) (by omega)
  exact Or.inr (Or.inr ⟨z, fun e he _ => hz e he⟩)

end EquitableDPAllD.Endpoint

end
