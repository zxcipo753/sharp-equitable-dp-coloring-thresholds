module

public import EquitableDPAllD.IncidenceBound

@[expose] public section

noncomputable section

namespace EquitableDPAllD.Choices

open Oriented Token Finset

variable {I V : Type} [DecidableEq I] [Fintype I] [DecidableEq V] [Fintype V]
    {row : I → V} {B : Finset (I × I)} {W : Finset I}
    {G : SimpleGraph V} [DecidableRel G.Adj]

-- The fixed rows may have arbitrary degrees. Lost choices are counted by
-- incidences to them, so repetitions of a ban only improve the estimate.
structure Loss (G : SimpleGraph V) [DecidableRel G.Adj]
    (row : I → V) (W : Finset I) (D r a : ℕ) where
  lost : V → ℕ
  degree : ∀ v, G.degree v + lost v ≤ D
  choices : ∀ v, r ≤ (W.filter fun i => row i = v).card + lost v
  total : ∑ v, lost v ≤ D * a

variable {D r a q u α δ : ℕ}

omit [Fintype I] [DecidableEq I] in
theorem residual_cut (h : Loss G row W D r a) (U : Finset V) (hu : U.card = u) :
    ∃ e : ℝ, 0 ≤ e ∧ e ≤ D * (a : ℝ) ∧
      (∑ v ∈ U, ((closed G v).card : ℝ)) ≤ (D + 1 : ℝ) * u - e ∧
      r * (u : ℝ) - e ≤ ∑ v ∈ U, lists row W v := by
  refine ⟨∑ v ∈ U, (h.lost v : ℝ), sum_nonneg (fun _ _ => by positivity), ?_, ?_, ?_⟩
  · have hc := (sum_le_sum_of_subset (f := h.lost) (subset_univ U)).trans h.total
    exact_mod_cast hc
  · rw [le_sub_iff_add_le, ← sum_add_distrib]
    calc
      _ ≤ ∑ _v ∈ U, (D + 1 : ℝ) := by
        apply sum_le_sum
        intro v _
        rw [closed_size]
        exact_mod_cast (show G.degree v + 1 + h.lost v ≤ D + 1 by have := h.degree v; omega)
      _ = _ := by rw [sum_const, nsmul_eq_mul, hu, mul_comm]
  · rw [sub_le_iff_le_add, ← sum_add_distrib]
    calc
      _ = ∑ _v ∈ U, (r : ℝ) := by rw [sum_const, nsmul_eq_mul, hu, mul_comm]
      _ ≤ _ := sum_le_sum fun v _ => by unfold lists; exact_mod_cast h.choices v

theorem exact_of_cost (b : Board G row W B) (h : Loss G row W D r a)
    (hm : Fintype.card V = q + u) {z : ℝ}
    (bound : ∀ e : ℝ, 0 ≤ e → e ≤ D * (a : ℝ) → Endpoint.cost D q u e z < r * (u : ℝ)) :
    ExactAt (complex W B) q := by
  apply vanishing_of_token_test b hm
  apply Hodge.local_strict (z := z)
  intro U hU
  have hu := (mem_powersetCard.mp hU).2
  obtain ⟨e, h₁, h₂, h₃, h₄⟩ := residual_cut h U hu
  have hd := G.maxDegree_le_of_forall_degree_le D (fun v =>
    le_trans (Nat.le_add_right _ _) (h.degree v))
  have hc := Hodge.cut_bound hu hm hd h₃ z
  linarith only [hc, h₄, bound e h₁ h₂]

theorem endpoint_vanishing (b : Board G row W B) (h : Loss G row W D r a)
    (hm : Fintype.card V = q + u) (data : Endpoint.Inputs D r a q u α δ) :
    ExactAt (complex W B) q := by
  rcases Endpoint.endpoint_cases data with ht | ⟨hr, hq⟩ | ⟨z, hz⟩
  · have hv := data.vacancies
    apply top_vanishing b hm (by omega)
    intro v
    have := h.degree v
    have := h.choices v
    omega
  · refine list_above_degree row W B G b.sym b.loop b.same b.edge b.matching ?_ q (by omega)
    intro v
    have := h.degree v
    have := h.choices v
    omega
  · exact exact_of_cost b h hm hz

theorem interior_cost {D a q u r : ℝ} (hd : 0 ≤ D) (ha : 0 ≤ a) (hq : 0 ≤ q)
    (hu : 0 < u) (hr : 2 * (D + 1) * (a + q) < (a + q + u) * r) :
    ∀ e : ℝ, 0 ≤ e → e ≤ D * a →
      Endpoint.cost D q u e (u / (a + q + u)) < r * u := by
  let m := a + q + u
  let z := u / m
  have hm : 0 < m := by unfold m; positivity
  have he : u * (2 * (1 - z) ^ 2 * (D + 1)) +
      (m - u) * (2 * z ^ 2 * (D + 1)) = 2 * (D + 1) * (a + q) * u / m :=
    optimize hm _ _ _ rfl
  have hh : 2 * (D + 1) * (a + q) * u / m < r * u := by
    rw [div_lt_iff₀ hm]
    unfold m
    linarith only [mul_lt_mul_of_pos_right hr hu]
  intro e h₀ h₁
  have he' : m - u = a + q := by unfold m; ring
  rw [he'] at he
  change Endpoint.cost D q u e z < r * u
  unfold Endpoint.cost
  linarith only [he, hh, Hodge.interior_slack hd ha h₀ h₁ z]

theorem interior_vanishing (b : Board G row W B) (h : Loss G row W D r a)
    (hm : Fintype.card V = q + u) (hu : 0 < u)
    (hr : 2 * (D + 1) * (a + q) < (a + q + u) * r) :
    ExactAt (complex W B) q := by
  have hr' : 2 * (D + 1 : ℝ) * (a + (q : ℝ)) < (a + (q : ℝ) + u) * r := by exact_mod_cast hr
  exact exact_of_cost b h hm
    (interior_cost (by positivity) (by positivity) (by positivity) (by positivity) hr')

end EquitableDPAllD.Choices

end
