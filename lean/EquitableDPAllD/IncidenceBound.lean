module

public import EquitableDPAllD.ExchangeBlocks
public import EquitableDPAllD.HodgeBounds

@[expose] public section

noncomputable section

namespace EquitableDPAllD.Choices

open Oriented Token Finset
open scoped Classical

variable {I V : Type} [DecidableEq I] [Fintype I] [DecidableEq V] [Fintype V]
    {row : I → V} {B : Finset (I × I)} {W : Finset I}
    {G : SimpleGraph V} [DecidableRel G.Adj]

def lists (row : I → V) (W : Finset I) (v : V) : ℝ :=
  (W.filter fun i => row i = v).card

def cut (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (v : V) : ℝ :=
  (G.neighborFinset v \ U).card

-- Charge each lost choice to a particular occupied neighbor.
omit [Fintype I] in
theorem extension_count (b : Board G row W B) {l : List I} (h : complex W B l.toFinset)
    (v : V) (hv : v ∈ vacancy row l) :
    lists row W v - cut G (vacancy row l) v ≤
      ∑ i ∈ W.filter (fun i => row i = v), if free B i l then (1 : ℝ) else 0 := by
  let L := W.filter fun i => row i = v
  let D := L.filter fun i => ¬free B i l
  have hd : ∀ j : D, ∃ i ∈ l, conflict B j.val i := by
    intro j
    have hn := (mem_filter.mp j.property).2
    unfold free at hn
    push Not at hn
    exact hn
  choose f hf he using hd
  have hw : ∀ j : D, j.val ∈ W ∧ row j.val = v :=
    fun j => mem_filter.mp (mem_filter.mp j.property).1
  have hi : ∀ j : D, f j ∈ W := fun j => h.1 (List.mem_toFinset.mpr (hf j))
  have hn : ∀ j : D, row (f j) ≠ v := fun j => (vacant_iff _ _ _).mp hv _ (hf j)
  have hm : ∀ j : D, (f j, j.val) ∈ B := by
    intro j
    rcases he j with he' | he'
    · exact (hn j ((congrArg row he'.symm).trans (hw j).2)).elim
    · exact b.sym _ _ he'
  let N := G.neighborFinset v \ vacancy row l
  have ht : ∀ j : D, row (f j) ∈ N := by
    intro j
    refine mem_sdiff.mpr ⟨?_, fun hv' => (vacant_iff _ _ _).mp hv' _ (hf j) rfl⟩
    rw [G.mem_neighborFinset, ← (hw j).2]
    exact (b.edge _ (hi j) _ (hw j).1 (by rw [(hw j).2]; exact hn j) (hm j)).symm
  let g : D → ↥N := fun j => ⟨_, ht j⟩
  have hg : Function.Injective g := by
    intro j k hh
    have hfk : f j = f k := inj_rows b.same h (List.mem_toFinset.mpr (hf j))
      (List.mem_toFinset.mpr (hf k)) (congrArg Subtype.val hh)
    apply Subtype.ext
    exact b.matching _ (hi j) _ (hw j).1 _ (hw k).1
      (by rw [(hw j).2]; exact hn j) ((hw j).2.trans (hw k).2.symm) (hm j)
      (by rw [hfk]; exact hm k)
  have hc := Fintype.card_le_of_injective g hg
  rw [Fintype.card_coe, Fintype.card_coe] at hc
  have heq : (L.filter fun i => free B i l).card + D.card = L.card :=
    card_filter_add_card_filter_not _
  rw [sum_boole, sub_le_iff_le_add]
  change (L.card : ℝ) ≤ ((L.filter fun i => free B i l).card : ℝ) + N.card
  exact_mod_cast (show L.card ≤ (L.filter fun i => free B i l).card + N.card by omega)

omit [Fintype I] in
theorem extension_sum (b : Board G row W B) {l : List I} (h : complex W B l.toFinset) :
    (∑ v ∈ vacancy row l, (lists row W v - cut G (vacancy row l) v)) ≤
      ∑ i ∈ W, if free B i l then (1 : ℝ) else 0 := by
  let F := fun v => ∑ i ∈ W.filter (fun i => row i = v), if free B i l then (1 : ℝ) else 0
  calc
    _ ≤ ∑ v ∈ vacancy row l, F v := sum_le_sum fun v hv => extension_count b h v hv
    _ ≤ ∑ v, F v := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ =>
      sum_nonneg fun _ _ => by split <;> norm_num
    _ = _ := sum_fiberwise W row (fun i => if free B i l then (1 : ℝ) else 0)

theorem diagonal_bound (b : Board G row W B) {q u : ℕ} (hm : Fintype.card V = q + u)
    {z : Chains I} (hz : Supported (complex W B) q z) :
    Hodge.diagonal u (lists row W) (mass row q z) -
      edges G u (fun U _ _ => mass row q z U ^ 2) ≤ ∑ i ∈ W, extension q z B i := by
  have he : edges G u (fun U _ _ => mass row q z U ^ 2) =
      ∑ U ∈ states V u, (∑ v ∈ U, cut G U v) * mass row q z U ^ 2 := by
    simp only [edges, sum_const, nsmul_eq_mul, cut, sum_mul]
  rw [he, Hodge.diagonal, ← sum_sub_distrib]
  simp only [← sub_mul, ← sum_sub_distrib]
  rw [mass_sum b.same hm hz]
  unfold extension
  rw [sum_comm (s := W)]
  apply sum_le_sum
  intro l _
  by_cases h : z l = 0
  · simp [h]
  apply le_trans (mul_le_mul_of_nonneg_right (extension_sum b (hz.2 _ h).2) (sq_nonneg _))
  simp only [sum_mul, ite_mul, one_mul, zero_mul, le_refl]

omit [DecidableRel G.Adj] in
theorem total_energy (b : Board G row W B) {q : ℕ} {z : Chains I}
    (hz : Supported (complex W B) q z) (hc : boundary I z = 0)
    (ho : ∀ y : Chains I, Supported (complex W B) (q + 1) y → dot q z (boundary I y) = 0) :
    (∑ i ∈ W, extension q z B i) + off row W B q z ≤ 0 := by
  have he : (∑ i ∈ W, extension q z B i) + off row W B q z +
      (∑ i ∈ W, ∑ j ∈ W, if row i = row j then cross q z i j else 0) = 0 := by
    unfold off
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_eq_zero
    intro i hi
    rw [add_assoc, ← sum_add_distrib]
    have h := harmonic_row b.sym b.loop hz hc ho hi
    refine Eq.trans ?_ h
    congr 1
    apply sum_congr rfl
    intro j hj
    by_cases hr : row i = row j
    · have hf : conflict B i j := or_iff_not_imp_left.mpr fun hne => b.same _ hi _ hj hne hr
      simp [hr, hf]
    · have hn : i ≠ j := fun h' => hr (congrArg row h')
      simp [hr, conflict, hn]
  linarith only [he, same_row_nonneg row W q z]

theorem vanishing_of_token_test (b : Board G row W B) {q u : ℕ}
    (hm : Fintype.card V = q + u)
    (test : ∀ f, 0 < normSq u f → Q G u f < Hodge.diagonal u (lists row W) f) :
    ExactAt (complex W B) q := by
  by_contra bad
  obtain ⟨z, hz, hc, hne, ho⟩ := harmonic (hered _ _) bad
  have h := test _ (mass_pos b.same hm hz hne)
  rw [Q_edges] at h
  linarith only [h, diagonal_bound b hm hz, off_bound b hm hz, total_energy b hz hc ho]

theorem uniform_vanishing (b : Board G row W B) {q u D r : ℕ}
    (hd : G.maxDegree ≤ D) (hm : Fintype.card V = q + u) (hu : 0 < u)
    (hr : ∀ v, r ≤ (W.filter fun i => row i = v).card)
    (h : 2 * (D + 1) * q < Fintype.card V * r) : ExactAt (complex W B) q := by
  apply vanishing_of_token_test b hm
  intro f hf
  apply (Token.strict G hd hm hu h f hf).trans_le
  unfold normSq Hodge.diagonal
  rw [mul_sum]
  refine sum_le_sum fun U hU => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  calc
    (r : ℝ) * u = ∑ _v ∈ U, (r : ℝ) := by
      rw [sum_const, nsmul_eq_mul, (mem_powersetCard.mp hU).2, mul_comm]
    _ ≤ _ := sum_le_sum fun v _ => by unfold lists; exact_mod_cast hr v

theorem top_vanishing (b : Board G row W B) {q u : ℕ}
    (hm : Fintype.card V = q + u) (hu : 0 < u)
    (listsOK : ∀ v, 2 * G.degree v < (W.filter fun i => row i = v).card) :
    ExactAt (complex W B) q := by
  apply vanishing_of_token_test b hm
  intro f hf
  apply (degree_form G u f).trans_lt
  have he : 2 * edges G u (fun U _ _ => f U ^ 2) =
      ∑ U ∈ states V u, (∑ v ∈ U, 2 * cut G U v) * f U ^ 2 := by
    simp only [edges, sum_const, nsmul_eq_mul, cut, sum_mul, mul_sum, mul_assoc]
  rw [he]
  have hs : ∀ U ∈ states V u, (∑ v ∈ U, 2 * cut G U v) < ∑ v ∈ U, lists row W v := by
    intro U hU
    apply sum_lt_sum_of_nonempty (card_pos.mp (by rw [(mem_powersetCard.mp hU).2]; exact hu))
    intro v _
    have hc : (G.neighborFinset v \ U).card ≤ G.degree v := card_le_card sdiff_subset
    unfold cut lists
    exact_mod_cast (Nat.mul_le_mul_left 2 hc).trans_lt (listsOK v)
  apply sum_lt_sum
  · exact fun U hU => mul_le_mul_of_nonneg_right (hs _ hU).le (sq_nonneg _)
  · obtain ⟨U, hU, hp⟩ := (sum_pos_iff_of_nonneg
      (s := states V u) (f := fun U => f U ^ 2) (fun _ _ => sq_nonneg _)).mp hf
    exact ⟨U, hU, mul_lt_mul_of_pos_right (hs U hU) hp⟩

end EquitableDPAllD.Choices

end
