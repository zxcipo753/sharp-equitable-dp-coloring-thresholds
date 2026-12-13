module

public import EquitableDPAllD.Energy
public import EquitableDPAllD.TokenEdges

@[expose] public section

noncomputable section

namespace EquitableDPAllD.Choices

open Oriented Filling Token Finset

variable {I V : Type} [DecidableEq I] [Fintype I] [DecidableEq V] [Fintype V]

def vacancy (row : I → V) (l : List I) : Finset V := univ \ l.toFinset.image row

omit [Fintype I] in
theorem vacant_iff (row : I → V) (l : List I) (v : V) :
    v ∈ vacancy row l ↔ ∀ i ∈ l, row i ≠ v := by
  simp [vacancy]

omit [Fintype I] [DecidableEq I] in
theorem nonzero_nodup {z : Chains I} (ha : Alternates z) {l : List I} (h : z l ≠ 0) :
    l.Nodup := by
  induction l generalizing z with
  | nil => exact List.nodup_nil
  | cons x l ih =>
    exact List.nodup_cons.mpr ⟨fun hx => h (duplicate ha x l hx),
      ih (z := front x z) (prepend ha x) h⟩

omit [Fintype I] [DecidableEq V] [Fintype V] in
theorem inj_rows {row : I → V} {B : Finset (I × I)} {W : Finset I}
    (hs : SameRow row W B) {l : List I} (h : complex W B l.toFinset) :
    Set.InjOn row l.toFinset := by
  intro i hi j hj he
  by_contra hn
  exact h.2 _ hi _ hj (hs _ (h.1 hi) _ (h.1 hj) hn he)

omit [Fintype I] in
theorem front_vacant {row : I → V} {B : Finset (I × I)} {W : Finset I}
    (hs : SameRow row W B) {q : ℕ} {z : Chains I}
    (hz : Supported (complex W B) q z) {i : I} {l : List I} (h : z (i :: l) ≠ 0) :
    row i ∈ vacancy row l := by
  apply (vacant_iff _ _ _).mpr
  intro j hj he
  have he' := inj_rows hs (hz.2 _ h).2 (List.mem_toFinset.mpr
    (List.mem_cons_of_mem i hj)) (List.mem_toFinset.mpr List.mem_cons_self) he
  subst j
  exact (List.nodup_cons.mp (nonzero_nodup hz.1 h)).1 hj

omit [Fintype I] in
theorem vacancy_state {row : I → V} {B : Finset (I × I)} {W : Finset I}
    (hs : SameRow row W B) {q u : ℕ} (hm : Fintype.card V = q + u) {z : Chains I}
    (hz : Supported (complex W B) q z) {l : List I} (h : z l ≠ 0) :
    vacancy row l ∈ states V u := by
  apply mem_powersetCard.mpr
  refine ⟨subset_univ _, ?_⟩
  unfold vacancy
  rw [card_sdiff_of_subset (subset_univ _), card_univ,
    card_image_of_injOn (inj_rows hs (hz.2 _ h).2),
    List.toFinset_card_of_nodup (nonzero_nodup hz.1 h), (hz.2 _ h).1, hm]
  omega

omit [Fintype I] in
theorem vacancy_cons (row : I → V) (i : I) (l : List I) (v : V) :
    v ∈ vacancy row (i :: l) ↔ row i ≠ v ∧ v ∈ vacancy row l := by
  simp [vacant_iff]

omit [Fintype I] in
theorem exchange_at_front {row : I → V} {B : Finset (I × I)} {W : Finset I}
    (hs : SameRow row W B) {q : ℕ} {z : Chains I}
    (hz : Supported (complex W B) q z) {i j : I} {l : List I}
    (hi : z (i :: l) ≠ 0) (hj : z (j :: l) ≠ 0) (hne : row i ≠ row j) :
    row j ∈ vacancy row (i :: l) ∧ row i ∉ vacancy row (i :: l) ∧
    vacancy row (j :: l) = exchange (row j) (row i) (vacancy row (i :: l)) := by
  have h₁ := front_vacant hs hz hi
  have h₂ := front_vacant hs hz hj
  refine ⟨(vacancy_cons _ _ _ _).mpr ⟨hne, h₂⟩, by simp [vacancy_cons], ?_⟩
  ext v
  by_cases hv : v = row j
  · rw [hv, exchange_left]
    simp [vacancy_cons]
  by_cases hw : v = row i
  · rw [hw, exchange_right]
    simp [vacancy_cons, h₁, h₂, hne, hne.symm]
  simp [exchange, mem_map_equiv, Equiv.swap_apply_of_ne_of_ne hv hw, vacancy_cons,
    Ne.symm hv, Ne.symm hw]

def mass (row : I → V) (q : ℕ) (z : Chains I) (U : Finset V) : ℝ :=
  Real.sqrt (∑ l ∈ words I q, if vacancy row l = U then z l ^ 2 else 0)

theorem mass_sq (row : I → V) (q : ℕ) (z : Chains I) (U : Finset V) :
    mass row q z U ^ 2 = ∑ l ∈ words I q, if vacancy row l = U then z l ^ 2 else 0 := by
  unfold mass
  apply Real.sq_sqrt
  apply sum_nonneg
  intro t _
  split <;> positivity

theorem mass_sum {row : I → V} {B : Finset (I × I)} {W : Finset I}
    (hs : SameRow row W B) {q u : ℕ} (hm : Fintype.card V = q + u) {z : Chains I}
    (hz : Supported (complex W B) q z) (F : Finset V → ℝ) :
    (∑ U ∈ states V u, F U * mass row q z U ^ 2) =
      ∑ l ∈ words I q, F (vacancy row l) * z l ^ 2 := by
  simp only [mass_sq, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  by_cases h : z l = 0
  · simp [h]
  · rw [sum_ite_eq_of_mem _ _ _ (vacancy_state hs hm hz h)]

theorem mass_pos {row : I → V} {B : Finset (I × I)} {W : Finset I}
    (hs : SameRow row W B) {q u : ℕ} (hm : Fintype.card V = q + u) {z : Chains I}
    (hz : Supported (complex W B) q z) (hne : z ≠ 0) :
    0 < normSq u (mass row q z) := by
  have he := mass_sum hs hm hz (fun _ => 1)
  simp only [one_mul] at he
  unfold normSq
  rw [he]
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hne
  exact sum_pos' (fun _ _ => sq_nonneg _)
    ⟨l, mem_words.mpr (hz.2 _ hl).1, sq_pos_of_ne_zero hl⟩

-- The operator x ∧ ιₓ is the diagonal test for the occurrence of x.
omit [Fintype I] in
theorem occurrence (i : I) {z : Chains I} (ha : Alternates z) (t : List I) :
    cone i (front i z) t = if i ∈ t then z t else 0 := by
  induction t generalizing z with
  | nil => rw [ite_eq_right (List.not_mem_nil (a := i))]; rfl
  | cons j t ih =>
    rw [cone_cons, front_anti ha j i, map_neg, Pi.neg_apply,
      ih (z := front j z) (prepend ha j)]
    change (if j = i then z (i :: t) else 0) -
      -(if i ∈ t then z (j :: t) else 0) = _
    by_cases h : j = i
    · subst j
      by_cases hi : i ∈ t
      · simp [hi, duplicate ha i t hi]
      · simp [hi]
    · simp [h, Ne.symm h]

def restricted (row : I → V) (U : Finset V) (z : Chains I) : Chains I :=
  fun t => if vacancy row t = U then z t else 0

omit [Fintype I] in
theorem restricted_alt (row : I → V) (U : Finset V) {z : Chains I} (ha : Alternates z) :
    Alternates (restricted row U z) := by
  intro l i j t
  have he : vacancy row (l ++ i :: j :: t) = vacancy row (l ++ j :: i :: t) := by
    unfold vacancy
    rw [List.toFinset_append, List.toFinset_append, List.toFinset_cons, List.toFinset_cons,
      List.toFinset_cons, List.toFinset_cons, insert_comm i j]
  simp only [restricted, he, ha l i j t]
  split <;> simp

-- For one prescribed occupied row, summing squared contraction coordinates
-- with the word normalization q costs at most the whole fiber mass.
theorem row_mass {row : I → V} {B : Finset (I × I)} {W : Finset I}
    (hs : SameRow row W B) {q : ℕ} {z : Chains I} (hz : Supported (complex W B) q z)
    (U : Finset V) (v : V) :
    (q : ℝ) * (∑ i ∈ W.filter (fun i => row i = v), ∑ t ∈ words I (q - 1),
      if vacancy row (i :: t) = U then z (i :: t) ^ 2 else 0) ≤ mass row q z U ^ 2 := by
  let y := restricted row U z
  have ha : Alternates y := restricted_alt _ _ hz.1
  let S := W.filter fun i => row i = v
  have he : ∀ i, (q : ℝ) * (∑ t ∈ words I (q - 1),
      if vacancy row (i :: t) = U then z (i :: t) ^ 2 else 0) =
      ∑ l ∈ words I q, if i ∈ l then y l ^ 2 else 0 := by
    intro i
    calc
      _ = (q : ℝ) * dot (q - 1) (front i y) (front i y) := by
        congr 1
        apply sum_congr rfl
        intro t _
        change _ = y (i :: t) * y (i :: t)
        unfold y restricted
        split <;> simp [sq]
      _ = dot q y (cone i (front i y)) := (adjoint_any _ _ ha _).symm
      _ = _ := by
        unfold dot
        apply sum_congr rfl
        intro t _
        rw [occurrence i ha]
        split <;> simp [sq]
  rw [mul_sum, sum_congr rfl (fun i _ => he i), sum_comm, mass_sq]
  apply sum_le_sum
  intro l _
  by_cases hl : z l = 0
  · simp [y, restricted, hl]
  have hc : (S.filter fun i => i ∈ l).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    exact inj_rows hs (hz.2 _ hl).2 (List.mem_toFinset.mpr (mem_filter.mp hi).2)
      (List.mem_toFinset.mpr (mem_filter.mp hj).2)
      ((mem_filter.mp (mem_filter.mp hi).1).2.trans (mem_filter.mp (mem_filter.mp hj).1).2.symm)
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have h' : ((S.filter fun i => i ∈ l).card : ℝ) ≤ 1 := by exact_mod_cast hc
  refine (mul_le_mul_of_nonneg_right h' (sq_nonneg (y l))).trans ?_
  rw [one_mul]
  unfold y restricted
  split <;> simp

end EquitableDPAllD.Choices

end
