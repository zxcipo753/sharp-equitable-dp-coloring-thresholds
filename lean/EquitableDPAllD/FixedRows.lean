module

public import EquitableDPAllD.Residual

@[expose] public section

noncomputable section

namespace EquitableDPAllD.Choices

open Oriented Finset

variable {I V C : Type} [DecidableEq I] [Fintype I] [DecidableEq V] [Fintype V]
  [DecidableEq C] {row : I → V} {name : I → C} {W A T : Finset I}
  {B : Finset (I × I)} {G : SimpleGraph V} [DecidableRel G.Adj]

-- Instances in different rows can use the same name. Twins are determined
-- by both the row and the underlying name, never by the name alone.
structure Copies (G : SimpleGraph V) (row : I → V) (name : I → C)
    (W : Finset I) (B : Finset (I × I)) : Prop where
  sym : Sym B
  loop : Loopless B
  same : SameRow row W B
  edge : ∀ i ∈ W, ∀ j ∈ W, row i ≠ row j → (i, j) ∈ B → G.Adj (row i) (row j)
  matching : ∀ i ∈ W, ∀ j ∈ W, ∀ k ∈ W, row i ≠ row j → row j = row k →
    (i, j) ∈ B → (i, k) ∈ B → name j = name k
  twin : ∀ i ∈ W, ∀ j ∈ W, ∀ k ∈ W, row i = row j → name i = name j →
    row k ≠ row i → (i, k) ∈ B → (j, k) ∈ B

def Good (row : I → V) (B : Finset (I × I)) (A : Finset I) (i : I) : Prop :=
  ∀ j ∈ A, row j ≠ row i ∧ (j, i) ∉ B

structure Pool (row : I → V) (name : I → C) (W : Finset I) (B : Finset (I × I))
    (A T : Finset I) : Prop where
  partialFace : complex W B A
  sub : T ⊆ W
  legal : ∀ i ∈ T, Good row B A i
  represents : ∀ i ∈ W, Good row B A i → ∃ j ∈ T, row j = row i ∧ name j = name i

def Distinct (row : I → V) (name : I → C) (T : Finset I) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, row i = row j → name i = name j → i = j

def choices (row : I → V) (name : I → C) (W : Finset I) (v : V) : Finset C :=
  (W.filter fun i => row i = v).image name

def removed (row : I → V) (A : Finset I) : Finset V := A.image row
def remaining (row : I → V) (A : Finset I) : Finset V := univ \ removed row A

omit [DecidableEq I] [Fintype I] [DecidableEq V] [Fintype V] [DecidableEq C] [DecidableRel G.Adj] in
theorem inj_fixed (h : Copies G row name W B) (ha : complex W B A) :
    Set.InjOn row A := by
  intro i hi j hj he
  by_contra hn
  exact ha.2 i hi j hj (h.same _ (ha.1 hi) _ (ha.1 hj) hn he)

omit [DecidableEq I] [Fintype I] [DecidableEq C] [DecidableRel G.Adj] in
theorem remaining_card (h : Copies G row name W B) (ha : complex W B A) :
    Fintype.card ↥(remaining row A) = Fintype.card V - A.card := by
  rw [Fintype.card_coe, remaining, card_sdiff_of_subset (subset_univ _),
    card_univ, removed, card_image_of_injOn (inj_fixed h ha)]

omit [DecidableEq I] [Fintype I] [DecidableEq C] in
theorem assigned_row (hp : Pool row name W B A T) {i : I} (hi : i ∈ T) :
    row i ∈ remaining row A := by
  apply mem_sdiff.mpr
  refine ⟨mem_univ _, ?_⟩
  intro he
  obtain ⟨j, hj, hj'⟩ := mem_image.mp he
  exact (hp.legal i hi j hj).1 hj'

omit [DecidableEq I] [Fintype I] [DecidableEq C] [DecidableRel G.Adj] in
theorem induced_board (h : Copies G row name W B) (hp : Pool row name W B A T)
    (hd : Distinct row name T) (r : I → ↥(remaining row A))
    (hr : ∀ i ∈ T, (r i).val = row i) :
    Board (G.comap Subtype.val) r T B := by
  refine ⟨h.sym, h.loop, ?_, ?_, ?_⟩
  · intro i hi j hj hn he
    exact h.same _ (hp.sub hi) _ (hp.sub hj) hn
      ((hr i hi).symm.trans ((congrArg Subtype.val he).trans (hr j hj)))
  · intro i hi j hj hn he
    have hne : row i ≠ row j := by
      rw [← hr _ hi, ← hr _ hj]
      exact fun e => hn (Subtype.ext e)
    change G.Adj (r i).val (r j).val
    rw [hr _ hi, hr _ hj]
    exact h.edge _ (hp.sub hi) _ (hp.sub hj) hne he
  · intro i hi j hj k hk hn he hij hik
    have hne : row i ≠ row j := by
      rw [← hr _ hi, ← hr _ hj]
      exact fun e => hn (Subtype.ext e)
    have he' : row j = row k := by rw [← hr _ hj, ← hr _ hk, he]
    exact hd j hj k hk he' (h.matching _ (hp.sub hi) _ (hp.sub hj) _ (hp.sub hk) hne he' hij hik)

omit [DecidableEq I] [Fintype I] in
theorem lost_choices (h : Copies G row name W B) (hp : Pool row name W B A T)
    (v : ↥(remaining row A)) :
    (choices row name W v.val).card ≤ (T.filter fun i => row i = v.val).card +
      (G.neighborFinset v.val ∩ removed row A).card := by
  let L := choices row name W v.val
  let L' := choices row name T v.val
  let D := L \ L'
  have hx : ∀ c : D, ∃ i ∈ W, row i = v.val ∧ name i = c.val := by
    intro c
    obtain ⟨i, hi, he⟩ := mem_image.mp (mem_sdiff.mp c.property).1
    exact ⟨i, (mem_filter.mp hi).1, (mem_filter.mp hi).2, he⟩
  choose f hf hv he using hx
  have hout : ∀ i ∈ A, row i ≠ v.val := by
    intro i hi hi'
    exact (mem_sdiff.mp v.property).2 (mem_image.mpr ⟨i, hi, hi'⟩)
  have ht : ∀ c : D, ∃ i ∈ A, (i, f c) ∈ B := by
    intro c
    by_contra hn
    have hgood : Good row B A (f c) := by
      intro i hi
      exact ⟨by rw [hv]; exact hout i hi, fun e => hn ⟨i, hi, e⟩⟩
    obtain ⟨j, hj, hj', he'⟩ := hp.represents _ (hf c) hgood
    exact (mem_sdiff.mp c.property).2 (mem_image.mpr
      ⟨j, mem_filter.mpr ⟨hj, hj'.trans (hv c)⟩, he'.trans (he c)⟩)
  choose g hg hb using ht
  let N := G.neighborFinset v.val ∩ removed row A
  have hm : ∀ c : D, row (g c) ∈ N := by
    intro c
    refine mem_inter.mpr ⟨?_, mem_image_of_mem _ (hg c)⟩
    rw [G.mem_neighborFinset, ← hv c]
    exact (h.edge _ (hp.partialFace.1 (hg c)) _ (hf c)
      (by rw [hv]; exact hout _ (hg c)) (hb c)).symm
  let p : D → ↥N := fun c => ⟨_, hm c⟩
  have hi : Function.Injective p := by
    intro c d hcd
    have hgd : g c = g d :=
      inj_fixed h hp.partialFace (hg c) (hg d) (congrArg Subtype.val hcd)
    have he' := h.matching _ (hp.partialFace.1 (hg c)) _ (hf c) _ (hf d)
      (by rw [hv]; exact hout _ (hg c)) ((hv c).trans (hv d).symm) (hb c)
      (by rw [hgd]; exact hb d)
    exact Subtype.ext ((he c).symm.trans (he'.trans (he d)))
  have h₁ := Fintype.card_le_of_injective p hi
  rw [Fintype.card_coe, Fintype.card_coe] at h₁
  have h₂ : L.card ≤ D.card + L'.card := card_le_card_sdiff_add_card
  have h₃ : L'.card ≤ (T.filter fun i => row i = v.val).card := card_image_le
  change L.card ≤ _ + N.card
  omega

theorem degree_loss (G : SimpleGraph V) [DecidableRel G.Adj] (R S : Finset V)
    (hs : Disjoint R S) (v : R) :
    (G.comap (Subtype.val : R → V)).degree v + (G.neighborFinset v.val ∩ S).card ≤
      G.degree v.val := by
  let F := G.comap (Subtype.val : R → V)
  let T := (F.neighborFinset v).image Subtype.val
  have ht : ∀ i ∈ T, i ∈ G.neighborFinset v.val ∧ i ∈ R := by
    intro i hi
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
    exact ⟨(G.mem_neighborFinset _ _).mpr ((F.mem_neighborFinset v _).mp ha), a.property⟩
  have hd : Disjoint T (G.neighborFinset v.val ∩ S) :=
    disjoint_left.mpr fun i hi h => disjoint_left.mp hs (ht _ hi).2 (mem_inter.mp h).2
  have hu : T ∪ (G.neighborFinset v.val ∩ S) ⊆ G.neighborFinset v.val :=
    union_subset (fun i hi => (ht i hi).1) inter_subset_left
  have hc := card_le_card hu
  rw [card_union_of_disjoint hd, show T.card = F.degree v from
    card_image_of_injective _ Subtype.val_injective] at hc
  exact hc

theorem total_loss (G : SimpleGraph V) [DecidableRel G.Adj] (R S : Finset V)
    {D : ℕ} (hd : G.maxDegree ≤ D) :
    (∑ v : R, (G.neighborFinset v.val ∩ S).card) ≤ D * S.card := by
  let F := fun i => (G.neighborFinset i ∩ S).card
  rw [← sum_subtype R (fun _ => Iff.rfl) F]
  calc
    _ ≤ ∑ i, F i := sum_le_sum_of_subset (subset_univ _)
    _ = ∑ j ∈ S, G.degree j := by
      calc
        _ = ∑ i : V, ∑ j ∈ S, if G.Adj i j then (1 : ℕ) else 0 := by
          apply sum_congr rfl
          intro i _
          rw [sum_boole, Nat.cast_id]
          unfold F
          congr 1
          ext j
          simp [and_comm]
        _ = _ := by
          rw [sum_comm]
          apply sum_congr rfl
          intro j _
          rw [sum_boole, Nat.cast_id, ← G.card_neighborFinset_eq_degree j]
          congr 1
          ext i
          simp [G.adj_comm i j]
    _ ≤ ∑ _j ∈ S, D := sum_le_sum fun j _ => (G.degree_le_maxDegree j).trans hd
    _ = _ := by simp [Nat.mul_comm]

def induced_loss (h : Copies G row name W B) (hp : Pool row name W B A T)
    (r : I → ↥(remaining row A)) (hr : ∀ i ∈ T, (r i).val = row i)
    {D k : ℕ} (hd : G.maxDegree ≤ D) (hl : ∀ v, k ≤ (choices row name W v).card) :
    Loss (G.comap Subtype.val) r T D k A.card where
  lost v := (G.neighborFinset v.val ∩ removed row A).card
  degree v := (degree_loss G _ _ sdiff_disjoint v).trans ((G.degree_le_maxDegree _).trans hd)
  choices v := by
    have he : (T.filter fun i => r i = v) = T.filter fun i => row i = v.val := by
      ext i
      by_cases hi : i ∈ T
      · simp only [mem_filter, hi, true_and, ← hr i hi, Subtype.val_inj]
      · simp [hi]
    rw [he]
    exact (hl _).trans (lost_choices h hp v)
  total := by
    have ht := total_loss G (remaining row A) (removed row A) hd
    rw [show (removed row A).card = A.card from card_image_of_injOn (inj_fixed h hp.partialFace)] at ht
    exact ht

end EquitableDPAllD.Choices

end
