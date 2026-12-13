module

public import EquitableDPAllD.ChainAlgebra

@[expose] public section

noncomputable section

namespace EquitableDPAllD.Token

open Finset

-- A diagonal majorant for one edge, with the diagonal shares already
-- divided by the two local degrees. This avoids an adjacency norm argument.
theorem two_by_two {A B d e : ℝ} (hd : 0 < d) (he : 0 < e)
    (ha : 0 ≤ A - d) (hab : d * e ≤ (A - d) * (B - e)) (x y : ℝ) :
    (x + y) ^ 2 ≤ A / d * x ^ 2 + B / e * y ^ 2 := by
  have hap : 0 < A - d := by
    rcases ha.eq_or_lt with hz | hp
    · rw [← hz, zero_mul] at hab
      exact (not_lt.mpr hab (mul_pos hd he)).elim
    · exact hp
  have h1 : 0 < A / d - 1 := sub_pos.mpr ((one_lt_div hd).mpr (sub_pos.mp hap))
  have h2 : 1 ≤ (A / d - 1) * (B / e - 1) := by
    rw [div_sub_one hd.ne', div_sub_one he.ne', div_mul_div_comm]
    exact (one_le_div (mul_pos hd he)).mpr hab
  refine le_of_mul_le_mul_left ?_ h1
  nlinarith only [sq_nonneg ((A / d - 1) * x - y),
    mul_nonneg (sub_nonneg.mpr h2) (sq_nonneg y)]

def bill (z m j : ℝ) (p : Prop) [Decidable p] : ℝ :=
  4 * z ^ 2 * m + 2 * (1 - 2 * z) * (j + if p then m else 0)

theorem star_pair (z m j x y : ℝ) (hj : 0 < j) (hm : j < m) :
    (x + y) ^ 2 ≤ bill z m j False / j * x ^ 2 +
      bill z m j True / (m - j) * y ^ 2 := by
  apply two_by_two hj (sub_pos.mpr hm)
  · simp only [bill, ite_false]
    nlinarith only [mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hm.le),
      mul_nonneg (sq_nonneg (1 - 2 * z)) hj.le]
  · simp only [bill, ite_false, ite_true]
    nlinarith only [mul_nonneg (sq_nonneg (1 - 2 * z)) (sq_nonneg (j - m * z))]

variable {V : Type} [DecidableEq V]

def exchange (v w : V) (U : Finset V) : Finset V := U.map (Equiv.swap v w).toEmbedding

theorem exchange_twice (v w : V) (U : Finset V) :
    exchange v w (exchange v w U) = U := by
  ext i
  simp only [exchange, mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_self]

theorem exchange_left (v w : V) (U : Finset V) : v ∈ exchange v w U ↔ w ∈ U := by
  simp only [exchange, mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_left]

theorem exchange_right (v w : V) (U : Finset V) : w ∈ exchange v w U ↔ v ∈ U := by
  simp only [exchange, mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_right]

def inside (S U : Finset V) : ℝ := ((S.filter fun x => x ∈ U).card : ℝ)

theorem inside_swap {S : Finset V} {v w : V} (hv : v ∈ S) (hw : w ∈ S) (U : Finset V) :
    inside S (exchange v w U) = inside S U := by
  unfold inside
  congr 1
  apply card_equiv (Equiv.swap v w)
  intro i
  simp only [mem_filter, exchange, mem_map_equiv, Equiv.symm_swap]
  by_cases h : i = v
  · simp [h, hv, hw]
  by_cases h' : i = w
  · simp [h', hv, hw]
  rw [Equiv.swap_apply_of_ne_of_ne h h']

def across (S : Finset V) (v : V) (U : Finset V) : Finset V :=
  S.filter fun w => ¬ (v ∈ U ↔ w ∈ U)

theorem across_absent {S U : Finset V} {v : V} (hv : v ∉ U) :
    ((across S v U).card : ℝ) = inside S U := by
  simp [across, hv, inside]

theorem across_present {S U : Finset V} {v : V} (hv : v ∈ U) :
    ((across S v U).card : ℝ) = (S.card : ℝ) - inside S U := by
  rw [eq_sub_iff_add_eq]
  simp only [across, hv, true_iff, inside, ← Nat.cast_add]
  rw [add_comm, card_filter_add_card_filter_not]

def share (S : Finset V) (v : V) (z : ℝ) (f : Finset V → ℝ) (U : Finset V) : ℝ :=
  bill z S.card (inside S U) (v ∈ U) / (across S v U).card * f U ^ 2

theorem absent_edge {S U : Finset V} {v w : V} (hv : v ∈ S) (hw : w ∈ S)
    (h : v ∉ U) (h' : w ∈ U) (z : ℝ) (f : Finset V → ℝ) :
    (f U + f (exchange v w U)) ^ 2 ≤
      share S v z f U + share S v z f (exchange v w U) := by
  have ht := (exchange_left v w U).mpr h'
  have h₁ : 0 < ((across S v U).card : ℝ) := by
    exact_mod_cast card_pos.mpr (show (across S v U).Nonempty from
      ⟨w, mem_filter.mpr ⟨hw, fun e => h (e.mpr h')⟩⟩)
  have h₂ : 0 < ((across S v (exchange v w U)).card : ℝ) := by
    exact_mod_cast card_pos.mpr (show (across S v (exchange v w U)).Nonempty from
      ⟨w, mem_filter.mpr ⟨hw, fun e => h ((exchange_right v w U).mp (e.mp ht))⟩⟩)
  rw [across_absent h] at h₁
  rw [across_present ht, inside_swap hv hw] at h₂
  unfold share
  rw [across_absent h, across_present ht, inside_swap hv hw]
  simpa only [bill, ite_eq_right h, ite_eq_left ht, ite_false, ite_true] using
    star_pair z S.card (inside S U) (f U) (f (exchange v w U)) h₁ (sub_pos.mp h₂)

theorem edge {S U : Finset V} {v w : V} (hv : v ∈ S) (hw : w ∈ across S v U)
    (z : ℝ) (f : Finset V → ℝ) :
    (f U + f (exchange v w U)) ^ 2 ≤
      share S v z f U + share S v z f (exchange v w U) := by
  obtain ⟨hs, h⟩ := mem_filter.mp hw
  by_cases ht : v ∈ U
  · have he := absent_edge hv hs
      (U := exchange v w U) (fun a => h (iff_of_true ht ((exchange_left v w U).mp a)))
      ((exchange_right v w U).mpr ht) z f
    rw [exchange_twice, add_comm (f _), add_comm (share _ _ _ _ _)] at he
    exact he
  · exact absent_edge hv hs ht (by by_contra hn; exact h (iff_of_false ht hn)) z f

theorem shares_le (S U : Finset V) (v : V) (z : ℝ) (f : Finset V → ℝ) :
    (∑ _w ∈ across S v U, share S v z f U) ≤
      bill z S.card (inside S U) (v ∈ U) * f U ^ 2 := by
  rw [sum_const, nsmul_eq_mul]
  unfold share
  by_cases h : (across S v U).card = 0
  · rw [h, Nat.cast_zero, zero_mul]
    apply mul_nonneg _ (sq_nonneg _)
    have hz : ((across S v U).card : ℝ) = 0 := by exact_mod_cast h
    by_cases hv : v ∈ U
    · rw [across_present hv, sub_eq_zero] at hz
      rw [← hz, bill, ite_eq_left hv]
      nlinarith only [mul_nonneg (sq_nonneg (1 - z)) (Nat.cast_nonneg (α := ℝ) S.card)]
    · rw [across_absent hv] at hz
      rw [hz, bill, ite_eq_right hv, zero_add, mul_zero, add_zero]
      positivity
  · have h' : ((across S v U).card : ℝ) ≠ 0 := by exact_mod_cast h
    rw [← mul_assoc, mul_div_cancel₀ _ h']

variable [Fintype V]

def states (V : Type) [Fintype V] (u : ℕ) : Finset (Finset V) := powersetCard u univ

theorem exchange_states {u : ℕ} (v w : V) {U : Finset V} (hU : U ∈ states V u) :
    exchange v w U ∈ states V u :=
  mem_powersetCard.mpr ⟨subset_univ _, (card_map _).trans (mem_powersetCard.mp hU).2⟩

theorem exchange_sum (u : ℕ) (S : Finset V) (v : V) (F : Finset V → ℝ) :
    (∑ U ∈ states V u, ∑ w ∈ across S v U, F (exchange v w U)) =
      ∑ U ∈ states V u, ∑ _w ∈ across S v U, F U := by
  simp only [across, sum_filter]
  rw [sum_comm, sum_comm (s := states V u) (t := S)]
  apply sum_congr rfl
  intro w _
  apply sum_nbij' (exchange v w) (exchange v w)
    (fun _ h => exchange_states v w h) (fun _ h => exchange_states v w h)
    (fun _ _ => exchange_twice _ _ _) (fun _ _ => exchange_twice _ _ _)
  intro U _
  simp only [exchange_left, exchange_right]
  by_cases hv : v ∈ U <;> by_cases hw : w ∈ U <;> simp [hv, hw]

def star (u : ℕ) (S : Finset V) (v : V) (f : Finset V → ℝ) : ℝ :=
  ∑ U ∈ states V u, ∑ w ∈ across S v U, (f U + f (exchange v w U)) ^ 2

theorem star_bound (u : ℕ) {S : Finset V} {v : V} (hv : v ∈ S)
    (z : ℝ) (f : Finset V → ℝ) :
    star u S v f ≤ ∑ U ∈ states V u, 2 * (bill z S.card (inside S U) (v ∈ U) * f U ^ 2) := by
  let F := share S v z f
  calc
    star u S v f ≤ ∑ U ∈ states V u, ∑ w ∈ across S v U, (F U + F (exchange v w U)) :=
      sum_le_sum fun _ _ => sum_le_sum fun _ hw => edge hv hw z f
    _ = ∑ U ∈ states V u, 2 * (∑ _w ∈ across S v U, F U) := by
      simp only [sum_add_distrib, exchange_sum, two_mul]
    _ ≤ _ := sum_le_sum fun U _ => mul_le_mul_of_nonneg_left (shares_le S U v z f) (by norm_num)

variable (G : SimpleGraph V) [DecidableRel G.Adj]

def closed (v : V) : Finset V := insert v (G.neighborFinset v)

theorem closed_symm (v w : V) : w ∈ closed G v ↔ v ∈ closed G w := by
  simp only [closed, mem_insert, SimpleGraph.mem_neighborFinset]
  exact or_congr eq_comm (G.adj_comm v w)

theorem closed_size (v : V) : (closed G v).card = G.degree v + 1 :=
  card_insert_of_notMem (G.notMem_neighborFinset_self v)

theorem sum_inside (U : Finset V) :
    (∑ v, inside (closed G v) U) =
    ∑ v, if v ∈ U then ((closed G v).card : ℝ) else 0 := by
  calc
    _ = ∑ v : V, ∑ w : V, if w ∈ closed G v then (if w ∈ U then (1 : ℝ) else 0) else 0 := by
      apply sum_congr rfl
      intro v _
      unfold inside
      rw [Fintype.sum_ite_mem, sum_boole]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro w _
      by_cases hw : w ∈ U
      · simp only [ite_eq_left hw, closed_symm G _ w]
        rw [Fintype.sum_ite_mem]
        simp
      · simp [hw]

def charge (z : ℝ) (U : Finset V) (v : V) : ℝ :=
  (if v ∈ U then 2 * (1 - z) ^ 2 else 2 * z ^ 2) * (closed G v).card

theorem sum_bill (z : ℝ) (U : Finset V) :
    (∑ v, bill z (closed G v).card (inside (closed G v) U) (v ∈ U)) =
      2 * ∑ v, charge G z U v := by
  simp only [bill, sum_add_distrib, ← mul_sum, sum_inside]
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  unfold charge
  by_cases h : v ∈ U <;> simp [h] <;> ring

-- Each unordered token edge occurs with two choices of center and two
-- choices of the initial state. The squared sum is independent of both.
def Q (u : ℕ) (f : Finset V → ℝ) : ℝ :=
  (∑ v, star u (closed G v) v f) / 4

theorem local_bound (u : ℕ) (f : Finset V → ℝ) (z : ℝ) :
    Q G u f ≤ ∑ U ∈ states V u, (∑ v, charge G z U v) * f U ^ 2 := by
  unfold Q
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
  calc
    (∑ v, star u (closed G v) v f) ≤
        ∑ v, ∑ U ∈ states V u,
          2 * (bill z (closed G v).card (inside (closed G v) U) (v ∈ U) * f U ^ 2) :=
      sum_le_sum fun v _ => star_bound u (mem_insert_self v (G.neighborFinset v)) z f
    _ = _ := by
      rw [sum_comm, sum_mul]
      apply sum_congr rfl
      intro U _
      rw [← mul_sum, ← sum_mul, sum_bill]
      ring

theorem charge_bound {D : ℕ} (hD : G.maxDegree ≤ D) (z : ℝ) (U : Finset V) :
    (∑ v, charge G z U v) ≤
      (U.card : ℝ) * (2 * (1 - z) ^ 2 * (D + 1 : ℝ)) +
        ((Fintype.card V : ℝ) - U.card) * (2 * z ^ 2 * (D + 1 : ℝ)) := by
  calc
    _ ≤ ∑ v : V, if v ∈ U then 2 * (1 - z) ^ 2 * (D + 1 : ℝ)
        else 2 * z ^ 2 * (D + 1 : ℝ) := by
      apply sum_le_sum
      intro v _
      have hc : ((closed G v).card : ℝ) ≤ D + (1 : ℝ) := by
        rw [closed_size, Nat.cast_add, Nat.cast_one]
        exact add_le_add_left (by exact_mod_cast (G.degree_le_maxDegree v).trans hD) _
      unfold charge
      rw [ite_mul]
      split <;> exact mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by
      rw [sum_ite, ← sdiff_eq_filter, filter_mem_eq_inter, univ_inter]
      simp [card_sdiff_of_subset (subset_univ U), Nat.cast_sub (card_le_univ U)]

theorem optimize {m : ℝ} (hm : 0 < m) (q u N : ℝ) (h : m = q + u) :
    u * (2 * (1 - u / m) ^ 2 * N) + (m - u) * (2 * (u / m) ^ 2 * N) =
      2 * N * q * u / m := by
  field_simp
  rw [h]
  ring

def normSq (u : ℕ) (f : Finset V → ℝ) : ℝ :=
  ∑ U ∈ states V u, f U ^ 2

theorem spectral {D q u : ℕ} (hD : G.maxDegree ≤ D) (hm : 0 < Fintype.card V)
    (hu : Fintype.card V = q + u) (f : Finset V → ℝ) :
    Q G u f ≤ 2 * (D + 1 : ℝ) * q * u / Fintype.card V * normSq u f := by
  let m : ℝ := Fintype.card V
  have hp : 0 < m := Nat.cast_pos.mpr hm
  have he : m = (q : ℝ) + u := by
    dsimp only [m]
    exact_mod_cast hu
  refine (local_bound G u f (u / m)).trans ?_
  unfold normSq
  rw [mul_sum]
  apply sum_le_sum
  intro U hU
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  refine (charge_bound G hD (u / m) U).trans ?_
  rw [(mem_powersetCard.mp hU).2]
  exact (optimize hp q u (D + 1) he).le

theorem strict {D q u r : ℕ} (hD : G.maxDegree ≤ D) (hu : Fintype.card V = q + u)
    (hv : 0 < u) (hn : 2 * (D + 1) * q < Fintype.card V * r)
    (f : Finset V → ℝ) (hf : 0 < normSq u f) :
    Q G u f < r * (u : ℝ) * normSq u f := by
  have hm : 0 < Fintype.card V := by omega
  refine (spectral G hD hm hu f).trans_lt (mul_lt_mul_of_pos_right ?_ hf)
  apply (div_lt_iff₀ (by exact_mod_cast hm : (0 : ℝ) < Fintype.card V)).mpr
  have hh : 2 * (D + 1 : ℝ) * q < (Fintype.card V : ℝ) * r := by exact_mod_cast hn
  linarith only [mul_lt_mul_of_pos_right hh (by exact_mod_cast hv : (0 : ℝ) < u)]

end EquitableDPAllD.Token

end
