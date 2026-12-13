module

public import Mathlib

@[expose] public section

namespace EquitableDPAllD.Endpoint

-- Cross-multiplied hypotheses (3) and the two refinements of Lemma 6.
structure Inputs (D r a q u α δ : ℕ) : Prop where
  degree : 1 ≤ D
  scale : 2 ≤ α
  lower : 1 ≤ r
  upper : r ≤ 2 * D + 1
  fixed : a + q + δ + 1 ≤ α * r
  vacancies : α * (2 * D + 1 - r) + 1 ≤ u
  half : 2 * q ≤ α * r
  two : α = 2 → q + 1 ≤ r
  many : 3 ≤ α → 2 ≤ D → 5 * q ≤ 2 * (α * r)
  long : r ≤ D → 2 * D + 1 < q →
    (D = 1 → 5 * q ≤ 2 * (α * r)) ∧ (2 ≤ D → (2 * D + 4) * q ≤ 3 * (α * r))

def groups (s k : ℕ) : ℕ := (s - 1 + k) / (k + 1)

theorem ceiling (s k : ℕ) :
    s - 1 ≤ (k + 1) * groups s k ∧ (k + 1) * groups s k ≤ s - 1 + k := by
  unfold groups
  have := Nat.div_add_mod (s - 1 + k) (k + 1)
  have := Nat.mod_lt (s - 1 + k) (show 0 < k + 1 by omega)
  omega

inductive Row (k s t : ℕ) : ℕ → ℕ → ℕ → Prop
  | whole (h : s ≤ t + 1) : Row k s t s (k - t) 1
  | leading (h : t + 2 ≤ s) : Row k s t s (k - t) (1 + groups s k)
  | tail (h : t + 2 ≤ s) : Row k s t (s - 1) 0 (groups s k)

theorem row_bounds {k s t α δ ℓ : ℕ} (hk : 3 ≤ k) (hs : 2 ≤ s) (ht : 1 ≤ t)
    (htk : t ≤ k) (row : Row k s t α δ ℓ) :
    2 ≤ α ∧ α * k ≤ (s - 1) * k + t + δ ∧
    (α = 2 → ℓ ≤ 1) ∧
    (ℓ = 2 → α ≤ 4 → k + 2 ≤ δ + α) ∧
    (3 ≤ ℓ → (k + 1) * ℓ ≤ α + 2 * k) := by
  have hc := (ceiling s k).2
  have hk' : s * k = (s - 1) * k + k := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ s)]
  cases row with
  | whole => simp only [Nat.mul_one]; omega
  | leading h =>
    rw [Nat.mul_add, Nat.mul_one]
    omega
  | tail h =>
    have hg : 2 ≤ groups s k → k + 3 ≤ s := by
      intro h'
      have := Nat.mul_le_mul_left (k + 1) h'
      omega
    omega

theorem ratio {D ℓ α : ℕ} (_hd : 1 ≤ D) (hl : 3 ≤ ℓ)
    (hc : (2 * D + 1 + 1) * ℓ ≤ α + 2 * (2 * D + 1)) :
    (2 * D + 4) * ℓ ≤ 3 * α := by
  nlinarith [Nat.mul_le_mul_left (2 * D + 1) hl]

theorem group_counts {D s t r a q α δ ℓ u : ℕ}
    (hd : 1 ≤ D) (hs : 2 ≤ s) (ht : 1 ≤ t) (htk : t ≤ 2 * D + 1)
    (row : Row (2 * D + 1) s t α δ ℓ)
    (hn : a + q + u = (s - 1) * (2 * D + 1) + t)
    (hr : 1 ≤ r) (hrk : r ≤ 2 * D + 1)
    (hp : a + q + δ + 1 ≤ α * r) (hq : q + δ + 1 ≤ ℓ * r) :
    Inputs D r a q u α δ := by
  obtain ⟨ha, hn', ht', hs', hl⟩ := row_bounds (by omega) hs ht htk row
  have hu : α * (2 * D + 1 - r) + 1 ≤ u := by
    have hrle : α * r ≤ α * (2 * D + 1) := Nat.mul_le_mul_left α hrk
    rw [Nat.mul_sub]
    omega
  have htwo : α = 2 → q + 1 ≤ r := by
    intro he
    have h := Nat.mul_le_mul_right r (ht' he)
    rw [one_mul] at h
    omega
  have small : ℓ ≤ 2 → q < 2 * r := by
    intro he
    have := Nat.mul_le_mul_right r he
    omega
  have scale : 3 ≤ ℓ → (2 * D + 4) * q ≤ 3 * (α * r) := by
    intro he
    have h₁ := Nat.mul_le_mul_left (2 * D + 4) (show q ≤ ℓ * r by omega)
    have h₂ := Nat.mul_le_mul_right r (ratio hd he (hl he))
    nlinarith only [h₁, h₂]
  have hm : 3 ≤ α → 2 ≤ D → 5 * q ≤ 2 * (α * r) := by
    intro ha' hd'
    by_cases he : 3 ≤ ℓ
    · have hl' := scale he
      have := Nat.mul_le_mul_right q (show 8 ≤ 2 * D + 4 by omega)
      omega
    by_cases he' : ℓ ≤ 1
    · have h₁ := Nat.mul_le_mul_right r he'
      have h₂ := Nat.mul_le_mul_right r ha'
      rw [one_mul] at h₁
      omega
    have h₃ := small (by omega)
    by_cases ha₁ : 5 ≤ α
    · have := Nat.mul_le_mul_right r ha₁
      omega
    have h₄ := hs' (by omega) (by omega)
    rw [show ℓ = 2 by omega] at hq
    rcases (show α = 3 ∨ α = 4 by omega) with rfl | rfl <;> omega
  refine ⟨hd, ha, hr, hrk, hp, hu, ?_, htwo, hm, ?_⟩
  · by_cases h : α = 2
    · have := htwo h
      rw [h]
      omega
    by_cases hd' : 2 ≤ D
    · have := hm (by omega) hd'
      omega
    by_cases he : 3 ≤ ℓ
    · have := scale he
      rw [show D = 1 by omega] at this
      omega
    by_cases hα : 4 ≤ α
    · have := Nat.mul_le_mul_right r hα
      have := small (by omega)
      omega
    rw [show α = 3 by omega]
    by_cases hℓ : ℓ = 2
    · have := hs' hℓ (by omega)
      rw [hℓ] at hq
      omega
    · have := Nat.mul_le_mul_right r (show ℓ ≤ 1 by omega)
      rw [one_mul] at this
      omega
  · intro hrd hqk
    have he : 3 ≤ ℓ := by
      by_contra hnℓ
      have := small (by omega)
      omega
    refine ⟨?_, fun _ => scale he⟩
    intro h
    have h₁ := hl he
    rw [show r = 1 by omega, mul_one] at hq ⊢
    rw [h] at h₁
    omega

-- The single-block slack is exactly (b+1)(k+1-n).
theorem single_block {n k b p : ℕ} (hn : n ≤ k) (hp : p + b + 1 ≤ n) :
    (k + 1) * p < n * (k - b) := by
  rw [Nat.mul_sub]
  have h := Nat.mul_le_mul_left (k + 1) hp
  have h' := Nat.mul_le_mul_right (b + 1) hn
  have hh : (k + 1) * p + n * b < n * k := by nlinarith only [h, h']
  omega

theorem missing_group {n D k r p h : ℕ}
    (hh : 2 * (D + 1) * h ≤ n) (hp : p < h * r)
    (hk : k ≤ 2 * (D + 1)) (hr : r ≤ k) :
    p < n ∧ 2 * (D + 1) * p < n * r := by
  have := Nat.mul_le_mul_right r hh
  have := Nat.mul_le_mul_left h (hr.trans hk)
  constructor <;> nlinarith [Nat.mul_lt_mul_of_pos_left hp (show 0 < 2 * (D + 1) by omega)]

end EquitableDPAllD.Endpoint
