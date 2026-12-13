module

public import EquitableDPAllD.Restriction

@[expose] public section

noncomputable section

namespace EquitableDPAllD.Choices

open Finset Token Oriented

variable {I V C : Type} [DecidableEq I] [Fintype I] [DecidableEq V] [Fintype V]
    [DecidableEq C] {row : I → V} {name : I → C} {W A T : Finset I}
    {B : Finset (I × I)} {G : SimpleGraph V} [DecidableRel G.Adj]

def lengths (row : I → V) (name : I → C) (W : Finset I) (v : V) : ℝ :=
  (choices row name W v).card

-- Compress the strict comparison to a link. A lost neighbor need not
-- exclude a name, so the comparison of diagonals goes in one direction.
theorem compressed_test (h : Copies G row name W B) {u q : ℕ}
    (hm : Fintype.card V = A.card + q + u) (hu : 0 < u)
    (test : ∀ f, 0 < normSq u f → Q G u f < Hodge.diagonal u (lengths row name W) f)
    (hp : Pool row name W B A T) (ht : Distinct row name T) :
    ExactAt (complex T B) q := by
  have hsize : Fintype.card ↥(remaining row A) = q + u := by
    rw [remaining_card h hp.partialFace]; omega
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ↥(remaining row A) by omega)
  let r : I → ↥(remaining row A) := fun i => if hi : i ∈ T then ⟨_, assigned_row hp hi⟩ else v
  have hr : ∀ i ∈ T, (r i).val = row i := by
    intro i hi
    simp [r, hi]
  apply vanishing_of_token_test (induced_board h hp ht r hr) hsize
  refine inherit_test (remaining row A) G (removed row A) ?_ ?_ test
  · intro x
    simp [remaining]
  · intro x
    have he : (T.filter fun i => r i = x) = T.filter fun i => row i = x.val := by
      ext i
      by_cases hi : i ∈ T
      · simp only [mem_filter, hi, true_and, ← hr i hi, Subtype.val_inj]
      · simp [hi]
    unfold lengths lists losses
    rw [he]
    exact_mod_cast lost_choices h hp x

-- Lemma 3, without any uniform lower bound on the row lengths. The
-- strict test descends through arbitrary copy deletion and link steps.
theorem copied_pool (h : Copies G row name W B) {u p : ℕ}
    (hu : 0 < u) (hm : Fintype.card V = p + u)
    (test : ∀ f, 0 < normSq u f → Q G u f < Hodge.diagonal u (lengths row name W) f)
    (hp : Pool row name W B A T) {q : ℕ} (hq : p = A.card + q) :
    ExactAt (complex T B) q := by
  induction T using Finset.strongInductionOn generalizing A q with
  | _ T ih =>
    by_cases ht : Distinct row name T
    · exact compressed_test h (by rw [← hq, hm]) hu test hp ht
    unfold Distinct at ht
    push Not at ht
    obtain ⟨x, hx, y, hy, he, hn, hne⟩ := ht
    apply erase_vertex hx h.sym h.loop
      (ih _ (erase_ssubset hx) (erase_twin hp hy hne he hn) hq)
    rintro j rfl
    have hx' : x ∉ A := fun hxA => (hp.legal x hx x hxA).1 rfl
    have hl' : after T B x ⊂ T := by
      refine ⟨filter_subset _ _, fun e => ?_⟩
      exact (mem_filter.mp (e hx)).2.1 rfl
    exact ih _ hl' (add_fixed h hp hx) (by rw [card_insert_of_notMem hx']; omega)

theorem copies_of_token_test (h : Copies G row name W B) {u q : ℕ}
    (hm : Fintype.card V = q + u)
    (test : ∀ f, 0 < normSq u f → Q G u f < Hodge.diagonal u (lengths row name W) f) :
    ExactAt (complex W B) q := by
  have hu : 0 < u := by
    by_contra hn
    have he : u = 0 := by omega
    subst u
    have ht := test (fun _ => 1) (by simp [normSq, states])
    rw [sum_flow] at ht
    simp [states, Hodge.diagonal] at ht
  have hp : Pool row name W B ∅ W := by
    refine ⟨⟨empty_subset _, by simp⟩, Subset.rfl, by simp [Good], ?_⟩
    exact fun i hi _ => ⟨i, hi, rfl, rfl⟩
  exact copied_pool h hu hm test hp (by simp)

theorem copied_vanishing (h : Copies G row name W B)
    {D r u q : ℕ} (hd : G.maxDegree ≤ D) (hl : ∀ v, r ≤ (choices row name W v).card)
    (hu : 0 < u) (hm : Fintype.card V = q + u) (hs : 2 * (D + 1) * q < Fintype.card V * r) :
    ExactAt (complex W B) q := by
  apply copies_of_token_test h hm
  intro f hf
  apply (Token.strict G hd hm hu hs f hf).trans_le
  unfold normSq Hodge.diagonal
  rw [mul_sum]
  refine sum_le_sum fun U hU => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  calc
    (r : ℝ) * u = ∑ _v ∈ U, (r : ℝ) := by
      rw [sum_const, nsmul_eq_mul, (mem_powersetCard.mp hU).2, mul_comm]
    _ ≤ _ := sum_le_sum fun v _ => by unfold lengths; exact_mod_cast hl v

end EquitableDPAllD.Choices

end
