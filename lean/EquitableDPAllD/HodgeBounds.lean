module

public import EquitableDPAllD.LinkVanishing

@[expose] public section

noncomputable section

namespace EquitableDPAllD.Hodge

open Finset Token

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {B C A : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup C] [InnerProductSpace ℝ C] [FiniteDimensional ℝ C]
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]

def diagonal (u : ℕ) (l : V → ℝ) (f : Finset V → ℝ) : ℝ :=
  ∑ U ∈ states V u, (∑ v ∈ U, l v) * f U ^ 2

-- This is the energy comparison required from the incidence matrix.
-- The strict inequality is supplied separately by the row graph.
structure Comparison (u : ℕ) (l : V → ℝ) (d : B →ₗ[ℝ] A) (e : C →ₗ[ℝ] B) where
  coeff : B → Finset V → ℝ
  norm : ∀ z, normSq u (coeff z) = ‖z‖ ^ 2
  lower : ∀ z, diagonal u l (coeff z) - Q G u (coeff z) ≤ Chain.energy d e z

variable {G}

theorem exact_of_strict {u : ℕ} {l : V → ℝ} {d : B →ₗ[ℝ] A} {e : C →ₗ[ℝ] B}
    (complex : ∀ y, d (e y) = 0) (c : Comparison G u l d e)
    (h : ∀ f, 0 < normSq u f → Q G u f < diagonal u l f) :
    ∀ z, d z = 0 → ∃ w, e w = z := by
  apply Chain.hodge d e complex
  intro z hz
  have hp : 0 < normSq u (c.coeff z) := by
    rw [c.norm]
    exact pow_pos (norm_pos_iff.mpr hz) _
  exact (sub_pos.mpr (h _ hp)).trans_le (c.lower z)

theorem uniform_lists {D q u r : ℕ} {l : V → ℝ} {d : B →ₗ[ℝ] A} {e : C →ₗ[ℝ] B}
    (complex : ∀ y, d (e y) = 0) (c : Comparison G u l d e)
    (hD : G.maxDegree ≤ D) (hm : Fintype.card V = q + u) (hu : 0 < u)
    (hr : ∀ v, (r : ℝ) ≤ l v) (hs : 2 * (D + 1) * q < Fintype.card V * r) :
    ∀ z, d z = 0 → ∃ w, e w = z := by
  apply exact_of_strict complex c
  intro f hf
  apply (Token.strict G hD hm hu hs f hf).trans_le
  unfold normSq diagonal
  rw [mul_sum]
  apply sum_le_sum
  intro U hU
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  calc
    (r : ℝ) * u = ∑ _v ∈ U, (r : ℝ) := by
      rw [sum_const, nsmul_eq_mul, (mem_powersetCard.mp hU).2, mul_comm]
    _ ≤ _ := sum_le_sum fun v _ => hr v

theorem local_strict {u : ℕ} {l : V → ℝ} {z : ℝ}
    (h : ∀ U ∈ states V u, (∑ v, charge G z U v) < ∑ v ∈ U, l v) :
    ∀ f, 0 < normSq u f → Q G u f < diagonal u l f := by
  intro f hf
  apply (local_bound G u f z).trans_lt
  apply sum_lt_sum
  · exact fun U hU => mul_le_mul_of_nonneg_right (h U hU).le (sq_nonneg _)
  · obtain ⟨U, hU, hp⟩ := (sum_pos_iff_of_nonneg
      (s := states V u) (f := fun U => f U ^ 2) (fun _ _ => sq_nonneg _)).mp hf
    exact ⟨U, hU, mul_lt_mul_of_pos_right (h U hU) hp⟩

-- The degree loss e(U,A) enters once in the list sum and with a negative
-- coefficient in the closed-neighborhood sum.
theorem cut_bound {D q u : ℕ} {U : Finset V} (hu : U.card = u)
    (hm : Fintype.card V = q + u) (hD : G.maxDegree ≤ D)
    {b : ℝ} (hb : (∑ v ∈ U, ((closed G v).card : ℝ)) ≤ (D + 1 : ℝ) * u - b)
    (z : ℝ) :
    (∑ v, charge G z U v) + b ≤ Endpoint.cost D q u b z := by
  have hq : (∑ v ∈ univ \ U, ((closed G v).card : ℝ)) ≤ (D + 1 : ℝ) * q := by
    calc
      _ ≤ ∑ _v ∈ univ \ U, (D + 1 : ℝ) := by
        apply sum_le_sum
        intro v _
        rw [closed_size]
        exact_mod_cast Nat.add_le_add_right ((G.degree_le_maxDegree v).trans hD) 1
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset (subset_univ _), card_univ, hu,
          hm, Nat.add_sub_cancel, mul_comm]
  have he : (∑ v, charge G z U v) =
      2 * (1 - z) ^ 2 * (∑ v ∈ U, ((closed G v).card : ℝ)) +
        2 * z ^ 2 * (∑ v ∈ univ \ U, ((closed G v).card : ℝ)) := by
    simp only [charge, ite_mul]
    rw [sum_ite, ← sdiff_eq_filter, filter_mem_eq_inter, univ_inter, mul_sum, mul_sum]
  rw [he]
  unfold Endpoint.cost
  linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ 2 * (1 - z) ^ 2 by positivity),
    mul_le_mul_of_nonneg_left hq (show 0 ≤ 2 * z ^ 2 by positivity)]

theorem endpoint {D r a q u α δ : ℕ} {l : V → ℝ} {d : B →ₗ[ℝ] A} {e : C →ₗ[ℝ] B}
    (complex : ∀ y, d (e y) = 0) (c : Comparison G u l d e)
    (data : Endpoint.Inputs D r a q u α δ)
    (hm : Fintype.card V = q + u) (hD : G.maxDegree ≤ D)
    (cut : ∀ U ∈ states V u, ∃ b : ℝ, 0 ≤ b ∧ b ≤ D * (a : ℝ) ∧
      (∑ v ∈ U, ((closed G v).card : ℝ)) ≤ (D + 1 : ℝ) * u - b ∧
      (r : ℝ) * u - b ≤ ∑ v ∈ U, l v)
    (top : r = 2 * D + 1 → ∀ z, d z = 0 → ∃ w, e w = z)
    (above : D < r → q < u → ∀ z, d z = 0 → ∃ w, e w = z) :
    ∀ z, d z = 0 → ∃ w, e w = z := by
  rcases Endpoint.endpoint_cases data with ht | ⟨hr, hq⟩ | ⟨z, hz⟩
  · exact top ht
  · exact above hr hq
  apply exact_of_strict complex c
  apply local_strict (z := z)
  intro U hU
  obtain ⟨b, hb, hba, hn, hl⟩ := cut U hU
  have he := cut_bound (mem_powersetCard.mp hU).2 hm hD hn z
  linarith only [he, hl, hz b hb hba]

-- The same choice z=u/n works uniformly after fixing any number of rows
-- in the interior range. The extra cut loss is paid for by the removed rows.
theorem interior_slack {D a e : ℝ} (hD : 0 ≤ D) (ha : 0 ≤ a)
    (he : 0 ≤ e) (hea : e ≤ D * a) (z : ℝ) :
    (1 - 2 * (1 - z) ^ 2) * e ≤ 2 * z ^ 2 * (D + 1) * a := by
  have h : (1 - 2 * (1 - z) ^ 2) ≤ 2 * z ^ 2 := by nlinarith [sq_nonneg (2 * z - 1)]
  have h' : 0 ≤ 2 * z ^ 2 := by positivity
  have h'' : 0 ≤ 2 * z ^ 2 * D * a := by positivity
  linarith only [mul_le_mul_of_nonneg_right h he, mul_le_mul_of_nonneg_left hea h',
    mul_nonneg h' ha, h'']

end EquitableDPAllD.Hodge

end
