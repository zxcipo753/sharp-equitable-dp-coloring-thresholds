module

public import EquitableDPAllD.SlotSwaps

@[expose] public section

noncomputable section

namespace EquitableDPAllD.Slots.Data

open Finset

variable {V C : Type} [Fintype V] [DecidableEq C] (A : Data V C)

def width : ℕ := if A.splitRule then 1 + Endpoint.groups A.s A.k else 1

theorem groups_le : Endpoint.groups A.s A.k ≤ A.s - 1 := by
  have hc := (Endpoint.ceiling A.s A.k).2
  by_contra h
  have h' := Nat.mul_le_mul_left (A.k + 1) (show A.s - 1 + 1 ≤ Endpoint.groups A.s A.k by omega)
  rw [Nat.mul_add, mul_one, Nat.add_mul, one_mul] at h'
  omega

theorem width_bounds : 1 ≤ A.width ∧ A.width ≤ A.s := by
  have hs := A.quotas.1
  have hg := A.groups_le
  unfold width
  split <;> omega

theorem key_lt (e : A.E) : (A.key e).2 < A.width := by
  by_cases h : A.splitRule = true
  · simp only [key, width, ite_eq_left h]
    split
    · omega
    · have hc := (Endpoint.ceiling A.s A.k).1
      have he := e.2.isLt
      have hl : (e.2.val - 1) / (A.k + 1) < Endpoint.groups A.s A.k := by
        rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos A.k), Nat.mul_comm (Endpoint.groups _ _), Nat.succ_eq_add_one]
        omega
      omega
  · simp [key, width, h]

-- The first slot of a tail group with index i+1 is 1+i(k+1).
theorem head_exists (c : C) (hc : c ∈ A.P) (i : ℕ) (hi : i < A.width) :
    ∃ e : A.E, A.key e = (c, i) ∧ ∀ x : A.E, A.key x = A.key e → e.2.val ≤ x.2.val := by
  cases i with
  | zero =>
    refine ⟨(⟨c, hc⟩, ⟨0, A.quotas.1⟩), ?_, fun _ _ => Nat.zero_le _⟩
    simp [key, name]
  | succ i =>
    have h : A.splitRule = true := by
      by_contra h'
      simp [width, h'] at hi
    simp only [width, ite_eq_left h] at hi
    have hi' : i + 1 ≤ Endpoint.groups A.s A.k := by omega
    have hm := Nat.mul_le_mul_right (A.k + 1) hi'
    have hg := (Endpoint.ceiling A.s A.k).2
    rw [Nat.add_one_mul, Nat.mul_comm (Endpoint.groups _ _)] at hm
    let j := i * (A.k + 1) + 1
    have hj : j < A.s := by unfold j; omega
    let e : A.E := (⟨c, hc⟩, ⟨j, hj⟩)
    have hk : A.key e = (c, i + 1) := by
      change (c, if A.splitRule then (if j = 0 then 0 else 1 + (j - 1) / (A.k + 1)) else 0) = _
      rw [ite_eq_left h, ite_eq_right (show j ≠ 0 by unfold j; omega)]
      unfold j
      rw [Nat.add_sub_cancel, Nat.mul_div_cancel i (Nat.succ_pos A.k), Nat.add_comm 1]
    refine ⟨e, hk, ?_⟩
    intro x hx
    rw [hk] at hx
    have hl := congrArg Prod.snd hx
    simp only [key, ite_eq_left h] at hl
    change i * (A.k + 1) + 1 ≤ x.2.val
    split at hl
    · omega
    · have hdiv := Nat.div_mul_le_self (x.2.val - 1) (A.k + 1)
      rw [show (x.2.val - 1) / (A.k + 1) = i by omega] at hdiv
      omega

theorem keys_count (T : Finset A.E) (b : ℕ) (h : ∀ e ∈ T, b ≤ (A.key e).2) :
    (T.image A.key).card ≤ (A.width - b) * (A.names T).card := by
  have hs : T.image A.key ⊆ A.names T ×ˢ Ico b A.width := by
    intro p hp
    obtain ⟨e, he, rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_image_of_mem A.name he, mem_Ico.mpr ⟨h e he, A.key_lt e⟩⟩
  have ht := card_le_card hs
  rw [card_product, Nat.card_Ico, Nat.mul_comm] at ht
  exact ht

-- A group that has no marker omits at least one slot. Passing to
-- the key image of the complement counts different omissions only once.
theorem slots_count (T : Finset A.E) (b : ℕ) (hb : b ≤ A.width)
    (h : ∀ e, A.marker T e → b ≤ (A.key e).2) :
    T.card ≤ (A.s - b) * (A.names T).card := by
  let U := (univ : Finset A.E).filter fun e => A.name e ∈ A.names T
  have hs : T ⊆ U := fun e he => mem_filter.mpr ⟨mem_univ _, mem_image_of_mem _ he⟩
  have hu : U.card ≤ A.s * (A.names T).card := by
    let f : A.E → Fin A.s × C := fun e => (e.2, A.name e)
    have hi : Function.Injective f := fun _ _ he =>
      Prod.ext (Subtype.ext (congrArg Prod.snd he)) (congrArg Prod.fst he)
    have sub : U.image f ⊆ (univ : Finset (Fin A.s)) ×ˢ A.names T := by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
      exact mem_product.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
    have hc := card_le_card sub
    rw [card_image_of_injective U hi, card_product, card_univ, Fintype.card_fin] at hc
    exact hc
  have miss : A.names T ×ˢ range b ⊆ (U \ T).image A.key := by
    rintro ⟨c, i⟩ hp
    obtain ⟨hc, hi⟩ := mem_product.mp hp
    have hi' : i < b := mem_range.mp hi
    obtain ⟨e, he, hmin⟩ := A.head_exists c (A.names_sub T hc) i (hi'.trans_le hb)
    by_contra hn
    have hm : A.marker T e := by
      intro x hx
      refine ⟨?_, hmin x hx⟩
      by_contra hxt
      have he' := hx.trans he
      have hx' : A.name x = c := congrArg Prod.fst he'
      have hxu : x ∈ U := mem_filter.mpr ⟨mem_univ _, by rw [hx']; exact hc⟩
      exact hn (mem_image.mpr ⟨x, mem_sdiff.mpr ⟨hxu, hxt⟩, he'⟩)
    have := h e hm
    rw [he] at this
    exact hi'.not_ge this
  have hm := (card_le_card miss).trans card_image_le
  rw [card_product, card_range, Nat.mul_comm] at hm
  have := card_sdiff_add_card_eq_card hs
  rw [Nat.sub_mul]
  omega

theorem individual_eq : A.individual = (A.s - A.width) * (A.P.card - A.k) := by
  unfold individual width extras
  split
  · rw [Nat.sub_sub]
  · rfl

theorem no_marker_count {T : Finset A.E} (hb : ¬ A.Base T) (ht : ¬ A.Tail T) :
    T.card ≤ (A.s - A.width) * (A.names T).card := by
  apply A.slots_count T A.width le_rfl
  intro e he
  by_cases h : (A.key e).2 = 0
  · exact (hb ⟨e, he, h⟩).elim
  · exact (ht ⟨e, he, h⟩).elim

theorem slack_no_marker {D : ℕ} (hk : 2 * D + 1 ≤ A.k)
    (hr : A.splitRule = true ↔ A.k = 2 * D + 1 ∧ A.t + 2 ≤ A.s) :
    2 * (D + 1) * (A.s - A.width) ≤ Fintype.card V := by
  obtain ⟨_, _, _, hn⟩ := A.quotas
  by_cases h : A.splitRule = true
  · have he := (hr.mp h).1
    have hc := (Endpoint.ceiling A.s A.k).1
    simp only [width, ite_eq_left h]
    rw [show 2 * (D + 1) = A.k + 1 by omega, ← Nat.sub_sub, Nat.mul_sub]
    rw [Nat.add_mul, one_mul, Nat.mul_comm A.k]
    omega
  · have h' : A.t + 2 ≤ A.s → 2 * (D + 1) ≤ A.k := by
      intro ht
      have : A.k ≠ 2 * D + 1 := fun e => h (hr.mpr ⟨e, ht⟩)
      omega
    simp only [width, ite_eq_right h]
    by_cases hs : A.t + 2 ≤ A.s
    · have := Nat.mul_le_mul_right (A.s - 1) (h' hs)
      rw [Nat.mul_comm A.k] at this
      omega
    · have := Nat.mul_le_mul_right (A.s - 1) (show 2 * (D + 1) ≤ A.k + 1 by omega)
      rw [Nat.add_mul A.k, one_mul, Nat.mul_comm A.k] at this
      omega

end EquitableDPAllD.Slots.Data

end
