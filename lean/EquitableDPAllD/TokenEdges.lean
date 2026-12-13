module

public import EquitableDPAllD.TokenLaplacian

@[expose] public section

noncomputable section

namespace EquitableDPAllD.Token

open Finset

variable {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

def edges (u : ℕ) (F : Finset V → V → V → ℝ) : ℝ :=
  ∑ U ∈ states V u, ∑ v ∈ U, ∑ w ∈ G.neighborFinset v \ U, F U v w

def direction (U : Finset V) (v w : V) : Prop := v ∈ U ∧ w ∉ U ∧ G.Adj v w

open scoped Classical

theorem edges_eq (u : ℕ) (F : Finset V → V → V → ℝ) :
    edges G u F =
    ∑ U ∈ states V u, ∑ v, ∑ w, if direction G U v w then F U v w else 0 := by
  apply sum_congr rfl
  intro U _
  rw [← Fintype.sum_ite_mem U]
  apply sum_congr rfl
  intro v _
  by_cases hv : v ∈ U
  · rw [ite_eq_left hv, ← Fintype.sum_ite_mem (G.neighborFinset v \ U)]
    simp only [mem_sdiff, SimpleGraph.mem_neighborFinset, direction, hv, true_and]
    apply sum_congr rfl
    intro w _
    simp only [and_comm]
  · simp [direction, hv]

theorem rev_edges (u : ℕ) (F : Finset V → V → V → ℝ) :
    edges G u (fun U v w => F (exchange v w U) w v) = edges G u F := by
  rw [edges_eq, edges_eq]
  calc
    _ = ∑ U ∈ states V u, ∑ v : V, ∑ w : V,
        if direction G U w v then F U w v else 0 := by
      rw [sum_comm, sum_comm (s := states V u) (t := univ)]
      apply sum_congr rfl
      intro v _
      rw [sum_comm, sum_comm (s := states V u) (t := univ)]
      apply sum_congr rfl
      intro w _
      apply sum_nbij' (exchange v w) (exchange v w)
        (fun _ h => exchange_states v w h) (fun _ h => exchange_states v w h)
        (fun _ _ => exchange_twice _ _ _) (fun _ _ => exchange_twice _ _ _)
      intro U _
      simp only [direction, exchange_left, exchange_right, G.adj_comm w v]
      by_cases h : v ∈ U ∧ w ∉ U ∧ G.Adj v w <;> simp [h]
    _ = _ := sum_congr rfl fun U _ => sum_comm

theorem star_edges (u : ℕ) (F : Finset V → V → V → ℝ)
    (hs : ∀ U v w, F U v w = F U w v) :
    (∑ v, ∑ U ∈ states V u, ∑ w ∈ across (closed G v) v U, F U v w) = 2 * edges G u F := by
  rw [sum_comm, edges_eq, mul_sum]
  apply sum_congr rfl
  intro U _
  let A := fun v w => if direction G U v w then F U v w else 0
  calc
    _ = ∑ v : V, ∑ w : V, (A v w + A w v) := by
      apply sum_congr rfl
      intro v _
      rw [← Fintype.sum_ite_mem (across _ _ _)]
      apply sum_congr rfl
      intro w _
      by_cases he : w = v
      · subst w
        simp [across, A, direction]
      · have h : w ∈ closed G v ↔ G.Adj v w := by simp [closed, he]
        by_cases hv : v ∈ U <;> by_cases hw : w ∈ U <;>
          simp [across, h, A, direction, hv, hw, G.adj_comm w v, hs U w v]
    _ = _ := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun v w => A w v), two_mul]

theorem Q_edges (u : ℕ) (f : Finset V → ℝ) :
    Q G u f = edges G u (fun U _ _ => f U ^ 2) +
      edges G u (fun U v w => f U * f (exchange v w U)) := by
  let F := fun U v w => (f U + f (exchange v w U)) ^ 2
  have hs : ∀ U v w, F U v w = F U w v := by
    intro U v w
    unfold F exchange
    rw [Equiv.swap_comm v w]
  have hh : edges G u F = edges G u (fun U _ _ => f U ^ 2) +
      edges G u (fun U v w => f (exchange v w U) ^ 2) +
      2 * edges G u (fun U v w => f U * f (exchange v w U)) := by
    unfold edges F
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun U _ => sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
    ring
  rw [rev_edges G u (fun U _ _ => f U ^ 2)] at hh
  unfold Q star
  rw [star_edges G u F hs, hh]
  ring

theorem degree_form (u : ℕ) (f : Finset V → ℝ) :
    Q G u f ≤ 2 * edges G u (fun U _ _ => f U ^ 2) := by
  have he := rev_edges G u (fun U _ _ => f U ^ 2)
  have hi : 2 * edges G u (fun U v w => f U * f (exchange v w U)) ≤
      edges G u (fun U _ _ => f U ^ 2) + edges G u (fun U v w => f (exchange v w U) ^ 2) := by
    unfold edges
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun U _ => sum_le_sum fun v _ => sum_le_sum fun w _ => ?_
    nlinarith only [sq_nonneg (f U - f (exchange v w U))]
  rw [Q_edges]
  linarith only [he, hi]

end EquitableDPAllD.Token

end
