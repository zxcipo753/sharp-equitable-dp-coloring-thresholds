module

public import EquitableDPAllD.TwinHomology

@[expose] public section

noncomputable section

namespace EquitableDPAllD.Choices

open Oriented Finset

variable {I V C E P : Type} [DecidableEq I] [Fintype I] [DecidableEq V] [Fintype V]
    [DecidableEq C] [DecidableEq E] [DecidableEq P]
    {row : I → V} {name : I → C} {W A T : Finset I}
    {B : Finset (I × I)} {G : SimpleGraph V} [DecidableRel G.Adj]

def Swaps (row : I → V) (name : I → C) (π : I → E) (key : E → P)
    (S F : Finset E) (T : Finset I) (z : Chains I) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → key x = key y → x ∉ F → y ∉ F →
    ∃ g : I → I, Function.Involutive g ∧ (∀ i, π i ≠ x → π i ≠ y → g i = i) ∧
      (∀ i ∈ T, g i ∈ T ∧ row (g i) = row i ∧ name (g i) = name i) ∧
      ∀ l : List I, z (l.map g) = -z l

omit [Fintype I] [DecidableEq V] [Fintype V] [DecidableEq C] [DecidableRel G.Adj] [DecidableEq P] in
theorem swaps_after (h : Copies G row name W B) (ht : T ⊆ W)
    {π : I → E} {key : E → P} {S F : Finset E} {z : Chains I}
    (ha : Swaps row name π key S F T z) {i : I} (hi : i ∈ T) :
    Swaps row name π key S (insert (π i) F) (after T B i) (front i z) := by
  intro x hx y hy hxy he h₁ h₂
  obtain ⟨g, hg, hfix, hm, ho⟩ := ha x hx y hy hxy he
    (fun e => h₁ (mem_insert_of_mem e)) (fun e => h₂ (mem_insert_of_mem e))
  have hi' := hfix i (fun e => h₁ (mem_insert.mpr (Or.inl e.symm)))
    (fun e => h₂ (mem_insert.mpr (Or.inl e.symm)))
  refine ⟨g, hg, hfix, ?_, ?_⟩
  · intro a ha'
    obtain ⟨haT, hne, hb⟩ := mem_filter.mp ha'
    obtain ⟨hga, hr, hn⟩ := hm a haT
    have hd : row i ≠ row a := fun e => hb (h.same _ (ht hi) _ (ht haT) hne.symm e)
    refine ⟨mem_filter.mpr ⟨hga, fun e => hne (hg.injective (e.trans hi'.symm)), ?_⟩, hr, hn⟩
    exact fun e => hb (h.sym _ _ (h.twin _ (ht hga) _ (ht haT) _ (ht hi)
      hr hn (by rw [hr]; exact hd) (h.sym _ _ e)))
  · intro l
    have e := ho (i :: l)
    rw [List.map_cons, hi'] at e
    exact e

-- Descent detects precisely the individual indices that a nonzero
-- alternating class must use. Every descent fixes one more row.
theorem odd_pool (h : Copies G row name W B)
    {D s t r α δ ℓ : ℕ} (hd : G.maxDegree ≤ D) (hl : ∀ v, r ≤ (choices row name W v).card)
    (hD : 1 ≤ D) (hs : 2 ≤ s) (ht : 1 ≤ t) (htk : t ≤ 2 * D + 1)
    (mode : Endpoint.Row (2 * D + 1) s t α δ ℓ)
    (hn : Fintype.card V = (s - 1) * (2 * D + 1) + t)
    (hr : 1 ≤ r) (hrk : r ≤ 2 * D + 1)
    {π : I → E} {key : E → P} {S F : Finset E}
    (hp : Pool row name W B A T) {q : ℕ}
    (ha : A.card + q + δ + 1 ≤ α * r)
    (hw : (S.image key).card + F.card + q + δ + 1 ≤ S.card + ℓ * r)
    {z : Chains I} (hz : Supported (complex T B) q z) (hc : boundary I z = 0)
    (ho : Swaps row name π key S F T z) :
    ∃ w, Supported (complex T B) (q + 1) w ∧ boundary I w = z := by
  induction q generalizing A T F z with
  | zero =>
    by_cases he : 0 + δ + 1 ≤ ℓ * r
    · exact endpoint_pool h hd hl hD hs ht htk mode hn hr hrk hp ha he z hz hc
    have he' : z [] = 0 := by
      by_contra hne
      have hc' : S.card ≤ (S.image key).card + F.card := by
        apply Alternating.support_count key S F (z []) hne
        intro x hx y hy hxy heq h₁ h₂
        obtain ⟨_, _, _, _, he''⟩ := ho x hx y hy hxy heq h₁ h₂
        exact he'' []
      omega
    have hv : z = 0 := by
      ext l
      change z l = 0
      by_contra hl'
      exact hl' ((congrArg z (List.length_eq_zero_iff.mp (hz.2 _ hl').1)).trans he')
    exact ⟨0, (layer _ _).zero_mem, (map_zero _).trans hv.symm⟩
  | succ q ih =>
    by_cases he : q + 1 + δ + 1 ≤ ℓ * r
    · exact endpoint_pool h hd hl hD hs ht htk mode hn hr hrk hp ha he z hz hc
    by_contra hb
    push Not at hb
    have hc' : S.card ≤ (S.image key).card + F.card := by
      apply Alternating.support_count key S F 1 one_ne_zero
      intro x hx y hy hxy heq h₁ h₂
      obtain ⟨g, hg, _, hm, he'⟩ := ho x hx y hy hxy heq h₁ h₂
      obtain ⟨i, hi, _, hbad⟩ := odd_front h hp.sub hz hc hb g hg hm he'
      have hi' : i ∉ A := fun e => (hp.legal i hi i e).1 rfl
      have hsize := card_insert_le (π i) F
      have hf := swaps_after h hp.sub ho hi
      obtain ⟨w, hw', hd'⟩ := ih (add_fixed h hp hi)
        (by rw [card_insert_of_notMem hi']; omega) (F := insert (π i) F)
        (by omega) (supported_after hz) (by rw [front_boundary hz.1, hc, map_zero, neg_zero]) hf
      exact (hbad w hw' hd').elim
    omega

end EquitableDPAllD.Choices

end
