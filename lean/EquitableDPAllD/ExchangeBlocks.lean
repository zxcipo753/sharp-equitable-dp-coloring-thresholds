module

public import EquitableDPAllD.Vacancies

@[expose] public section

noncomputable section

namespace EquitableDPAllD.Choices

open Oriented Token Finset
open scoped Classical

variable {I V : Type} [DecidableEq I] [Fintype I] [DecidableEq V] [Fintype V]
    {row : I → V} {B : Finset (I × I)} {W : Finset I}
    {G : SimpleGraph V} [DecidableRel G.Adj]

structure Board (G : SimpleGraph V) (row : I → V) (W : Finset I) (B : Finset (I × I)) : Prop where
  sym : Sym B
  loop : Loopless B
  same : SameRow row W B
  edge : ∀ i ∈ W, ∀ j ∈ W, row i ≠ row j → (i, j) ∈ B → G.Adj (row i) (row j)
  matching : ∀ i ∈ W, ∀ j ∈ W, ∀ k ∈ W, row i ≠ row j → row j = row k →
    (i, j) ∈ B → (i, k) ∈ B → j = k

abbrev Entry (I : Type) := (I × I) × List I

def pairs (W : Finset I) (q : ℕ) : Finset (Entry I) := (W ×ˢ W) ×ˢ words I (q - 1)

def leftWord (p : Entry I) : List I := p.1.1 :: p.2
def rightWord (p : Entry I) : List I := p.1.2 :: p.2

def active (row : I → V) (B : Finset (I × I)) (z : Chains I) (p : Entry I) : Prop :=
  row p.1.1 ≠ row p.1.2 ∧ p.1 ∈ B ∧ z (leftWord p) ≠ 0 ∧ z (rightWord p) ≠ 0

def block (row : I → V) (W : Finset I) (B : Finset (I × I)) (q : ℕ) (z : Chains I)
    (U : Finset V) (v w : V) : Finset (Entry I) :=
  (pairs W q).filter fun p => active row B z p ∧
    vacancy row (leftWord p) = U ∧ row p.1.2 = v ∧ row p.1.1 = w

def off (row : I → V) (W : Finset I) (B : Finset (I × I)) (q : ℕ) (z : Chains I) : ℝ :=
  ∑ i ∈ W, ∑ j ∈ W, if row i ≠ row j ∧ (i, j) ∈ B then cross q z i j else 0

omit [Fintype V] in
theorem pair_sum (row : I → V) (W : Finset I) (B : Finset (I × I)) (q : ℕ)
    (z : Chains I) :
    off row W B q z = q * ∑ p ∈ pairs W q,
      if active row B z p then z (leftWord p) * z (rightWord p) else 0 := by
  unfold off pairs
  rw [sum_product, sum_product, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases h : row i ≠ row j ∧ (i, j) ∈ B
  · rw [ite_eq_left h]
    unfold cross dot
    congr 1
    apply sum_congr rfl
    intro t _
    change z (i :: t) * z (j :: t) = _
    by_cases h₁ : z (i :: t) = 0 <;> by_cases h₂ : z (j :: t) = 0 <;>
      simp [active, leftWord, rightWord, h.1, h.2, h₁, h₂]
  · rw [ite_eq_right h]
    have he : ∀ t : List I, ¬ active row B z ((i, j), t) := fun _ h' => h ⟨h'.1, h'.2.1⟩
    simp [he]

theorem blocks_sum (b : Board G row W B) {q u : ℕ} (hm : Fintype.card V = q + u)
    {z : Chains I} (hz : Supported (complex W B) q z) :
    edges G u (fun U v w => q * ∑ p ∈ block row W B q z U v w, z (leftWord p) * z (rightWord p)) =
    off row W B q z := by
  rw [edges_eq, pair_sum]
  simp only [block, sum_filter, mul_sum, ite_sum_zero, mul_ite, mul_zero]
  simp_rw [sum_comm (s := (univ : Finset V)) (t := pairs W q)]
  rw [sum_comm (s := states V u) (t := pairs W q)]
  apply sum_congr rfl
  intro p hp
  obtain ⟨h₁, h₂⟩ := mem_product.mp (mem_product.mp hp).1
  by_cases he : active row B z p
  · obtain ⟨hne, hb, hi, hj⟩ := he
    have ha := exchange_at_front b.same hz hi hj hne
    let U := vacancy row (leftWord p)
    have hu : U ∈ states V u := vacancy_state b.same hm hz hi
    have hd : direction G U (row p.1.2) (row p.1.1) :=
      ⟨ha.1, ha.2.1, (b.edge _ h₁ _ h₂ hne hb).symm⟩
    have ha' : active row B z p := ⟨hne, hb, hi, hj⟩
    rw [sum_eq_single_of_mem U hu]
    · rw [sum_eq_single (row p.1.2)]
      · rw [sum_eq_single (row p.1.1)]
        · have he' : active row B z p ∧ vacancy row (leftWord p) = U ∧
              row p.1.2 = row p.1.2 ∧ row p.1.1 = row p.1.1 := ⟨ha', rfl, rfl, rfl⟩
          rw [ite_eq_left hd, ite_eq_left he', ite_eq_left ha']
        · intro w _ hw
          simp [Ne.symm hw]
        · simp
      · intro v _ hv
        simp [Ne.symm hv]
      · simp
    · intro T _ ht
      have ht' : vacancy row (leftWord p) ≠ T := Ne.symm ht
      simp [ht']
  · simp [he]

omit [DecidableRel G.Adj] in
theorem partial_mass {J : Type} (S : Finset J) (index : J → I × List I)
    (b : Board G row W B) {q : ℕ} {z : Chains I} (hz : Supported (complex W B) q z)
    (v : V) (U : Finset V)
    (ok : ∀ j ∈ S, (index j).1 ∈ W ∧ row (index j).1 = v ∧
      (index j).2 ∈ words I (q - 1) ∧ vacancy row ((index j).1 :: (index j).2) = U)
    (hi : Set.InjOn index S) :
    (q : ℝ) * (∑ j ∈ S, z ((index j).1 :: (index j).2) ^ 2) ≤ mass row q z U ^ 2 := by
  refine le_trans ?_ (row_mass b.same hz U v)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← sum_product' (W.filter fun i => row i = v) (words I (q - 1))]
  apply sum_le_sum_of_injOn index hi
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    obtain ⟨h₁, h₂, h₃, _⟩ := ok j hj
    exact mem_product.mpr ⟨mem_filter.mpr ⟨h₁, h₂⟩, h₃⟩
  · intro j hj
    simp only [ite_eq_left (ok _ hj).2.2.2, le_refl]
  · intro i _ _
    split <;> positivity

omit [DecidableRel G.Adj] in
theorem block_bound (b : Board G row W B) {q : ℕ} {z : Chains I}
    (hz : Supported (complex W B) q z) (U : Finset V) (v w : V) :
    -(mass row q z U * mass row q z (exchange v w U)) ≤
      q * ∑ p ∈ block row W B q z U v w, z (leftWord p) * z (rightWord p) := by
  let S := block row W B q z U v w
  have hx : (q : ℝ) * (∑ p ∈ S, z (leftWord p) ^ 2) ≤ mass row q z U ^ 2 := by
    apply partial_mass S (fun p => (p.1.1, p.2)) b hz w U
    · intro p hp
      obtain ⟨hs, _, he, _, hrow⟩ := mem_filter.mp hp
      obtain ⟨hp', ht⟩ := mem_product.mp hs
      exact ⟨(mem_product.mp hp').1, hrow, ht, he⟩
    · rintro ⟨⟨i,j⟩,t⟩ hp ⟨⟨i',j'⟩,t'⟩ hp' he
      change (i, t) = (i', t') at he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      obtain ⟨hs, ha, _, hv, _⟩ := mem_filter.mp hp
      obtain ⟨hs', ha', _, hv', _⟩ := mem_filter.mp hp'
      have hi := mem_product.mp (mem_product.mp hs).1
      have hi' := mem_product.mp (mem_product.mp hs').1
      have h : j = j' := b.matching _ hi.1 _ hi.2 _ hi'.2 ha.1
        (hv.trans hv'.symm) ha.2.1 ha'.2.1
      rw [h]
  have hy : (q : ℝ) * (∑ p ∈ S, z (rightWord p) ^ 2) ≤ mass row q z (exchange v w U) ^ 2 := by
    apply partial_mass S (fun p => (p.1.2, p.2)) b hz v (exchange v w U)
    · intro p hp
      obtain ⟨hs, ha, he, hv, hw⟩ := mem_filter.mp hp
      obtain ⟨hp', ht⟩ := mem_product.mp hs
      refine ⟨(mem_product.mp hp').2, hv, ht, ?_⟩
      rw [← he, ← hv, ← hw]
      exact (exchange_at_front b.same hz ha.2.2.1 ha.2.2.2 ha.1).2.2
    · rintro ⟨⟨i,j⟩,t⟩ hp ⟨⟨i',j'⟩,t'⟩ hp' he
      change (j, t) = (j', t') at he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      obtain ⟨hs, ha, _, _, hw⟩ := mem_filter.mp hp
      obtain ⟨hs', ha', _, _, hw'⟩ := mem_filter.mp hp'
      have hi := mem_product.mp (mem_product.mp hs).1
      have hi' := mem_product.mp (mem_product.mp hs').1
      have h : i = i' := b.matching _ hi.2 _ hi.1 _ hi'.1 ha.1.symm
        (hw.trans hw'.symm) (b.sym _ _ ha.2.1) (b.sym _ _ ha'.2.1)
      rw [h]
  have hc := sum_mul_sq_le_sq_mul_sq S (fun p => z (leftWord p)) (fun p => z (rightWord p))
  have hn : 0 ≤ mass row q z U * mass row q z (exchange v w U) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h₂ := mul_le_mul hx hy (by positivity) (sq_nonneg _)
  have h₃ := mul_le_mul_of_nonneg_left hc (sq_nonneg (q : ℝ))
  change _ ≤ (q : ℝ) * ∑ p ∈ S, z (leftWord p) * z (rightWord p)
  by_contra! h
  have h₄ := pow_lt_pow_left₀ (show mass row q z U * mass row q z (exchange v w U) <
      -((q : ℝ) * ∑ p ∈ S, z (leftWord p) * z (rightWord p)) by linarith) hn (by decide : 2 ≠ 0)
  linarith only [h₂, h₃, h₄]

theorem off_bound (b : Board G row W B) {q u : ℕ} (hm : Fintype.card V = q + u)
    {z : Chains I} (hz : Supported (complex W B) q z) :
    -edges G u (fun U v w => mass row q z U * mass row q z (exchange v w U)) ≤
      off row W B q z := by
  rw [← blocks_sum b hm hz]
  unfold edges
  simp only [← sum_neg_distrib]
  exact sum_le_sum fun U _ => sum_le_sum fun v _ => sum_le_sum fun w _ =>
    block_bound b hz U v w

end EquitableDPAllD.Choices

end
