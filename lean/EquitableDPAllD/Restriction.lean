module

public import EquitableDPAllD.Copies

@[expose] public section

noncomputable section

namespace EquitableDPAllD.Token

open Finset

variable {V : Type} (R : Finset V)

def incl : ↥R ↪ V := ⟨Subtype.val, Subtype.val_injective⟩

def pad (f : Finset ↥R → ℝ) : Finset V → ℝ :=
  Function.extend (Finset.map (incl R)) f (fun _ => 0)

theorem pad_in (f : Finset ↥R → ℝ) (U : Finset ↥R) :
    pad R f (U.map (incl R)) = f U :=
  (map_injective (incl R)).extend_apply f _ U

theorem pad_out (f : Finset ↥R → ℝ) {U : Finset V}
    (h : ¬ ∃ S : Finset ↥R, S.map (incl R) = U) : pad R f U = 0 :=
  Function.extend_apply' f _ U h

theorem incl_sub (S : Finset ↥R) : S.map (incl R) ⊆ R := by
  intro _ hi
  obtain ⟨v, _, rfl⟩ := mem_map.mp hi
  exact v.property

theorem incl_iff {v : ↥R} {S : Finset ↥R} : v.val ∈ S.map (incl R) ↔ v ∈ S :=
  (show incl R v ∈ S.map (incl R) ↔ v ∈ S from mem_map' _)

variable [DecidableEq V]

theorem exchange_in (S : Finset ↥R) (v w : ↥R) :
    exchange v.val w.val (S.map (incl R)) = (exchange v w S).map (incl R) := by
  have h : (incl R).trans (Equiv.swap v.val w.val).toEmbedding =
      (Equiv.swap v w).toEmbedding.trans (incl R) := by
    ext a
    change Equiv.swap v.val w.val a.val = (Equiv.swap v w a).val
    by_cases ha : a = v
    · subst a
      rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
    by_cases hb : a = w
    · subst a
      rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
    rw [Equiv.swap_apply_of_ne_of_ne (fun e => ha (Subtype.ext e)) (fun e => hb (Subtype.ext e)),
      Equiv.swap_apply_of_ne_of_ne ha hb]
  rw [exchange, exchange, map_map, map_map, h]

variable [Fintype V]

omit [DecidableEq V] in
theorem pad_sum (u : ℕ) (f : Finset ↥R → ℝ) (F : Finset V → ℝ)
    (hz : ∀ U, pad R f U = 0 → F U = 0) :
    ∑ U ∈ states V u, F U = ∑ S ∈ states ↥R u, F (S.map (incl R)) := by
  let i : Finset ↥R ↪ Finset V := ⟨Finset.map (incl R), map_injective _⟩
  change _ = ∑ S ∈ states ↥R u, F (i S)
  rw [← sum_map (states ↥R u) i F]
  symm
  have hi : (states ↥R u).map i ⊆ states V u := by
    intro U hU
    obtain ⟨S, hS, rfl⟩ := mem_map.mp hU
    exact mem_powersetCard.mpr ⟨subset_univ _, (card_map _).trans (mem_powersetCard.mp hS).2⟩
  apply sum_subset hi
  intro U hU he
  apply hz
  apply pad_out
  rintro ⟨S, rfl⟩
  have hs : (S.map (incl R)).card = u := (mem_powersetCard.mp hU).2
  rw [card_map] at hs
  exact he (mem_map.mpr ⟨S, mem_powersetCard.mpr ⟨subset_univ _, hs⟩, rfl⟩)

omit [DecidableEq V] in
theorem norm_pad (u : ℕ) (f : Finset ↥R → ℝ) : normSq u (pad R f) = normSq u f := by
  unfold normSq
  rw [pad_sum R u f (fun U => pad R f U ^ 2) (fun _ h => by simp [h])]
  simp only [pad_in]

omit [DecidableEq V] in
theorem diagonal_pad (u : ℕ) (l : V → ℝ) (f : Finset ↥R → ℝ) :
    Hodge.diagonal u l (pad R f) = Hodge.diagonal u (fun v : ↥R => l v.val) f := by
  unfold Hodge.diagonal
  rw [pad_sum R u f (fun U => (∑ v ∈ U, l v) * pad R f U ^ 2) (fun _ h => by simp [h])]
  apply sum_congr rfl
  intro U _
  rw [sum_map, pad_in]; rfl

variable (G : SimpleGraph V) [DecidableRel G.Adj]

def flow (f : Finset V → ℝ) (U : Finset V) (v : V) : ℝ :=
  ∑ w ∈ G.neighborFinset v \ U, (f U ^ 2 + f U * f (exchange v w U))

theorem sum_flow (u : ℕ) (f : Finset V → ℝ) :
    Q G u f = ∑ U ∈ states V u, ∑ v ∈ U, flow G f U v := by
  rw [Q_edges]
  simp only [flow, edges, sum_add_distrib]

theorem cut_decomposition (S : Finset V) (h : ∀ v, v ∈ S ↔ v ∉ R)
    (U : Finset ↥R) (v : ↥R) :
    G.neighborFinset v.val \ U.map (incl R) =
      (((G.comap Subtype.val).neighborFinset v \ U).map (incl R)) ∪
      (G.neighborFinset v.val ∩ S) := by
  ext w
  by_cases hw : w ∈ R
  · let x : ↥R := ⟨w, hw⟩
    change x.val ∈ _ ↔ x.val ∈ _
    rw [mem_sdiff, mem_union, incl_iff, incl_iff, mem_sdiff, mem_inter, h,
      SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
    have hx : x.val ∈ R := hw
    have h' : (G.comap Subtype.val).Adj v x ↔ G.Adj v.val x.val := Iff.rfl
    rw [h']
    tauto
  · have h₁ := mt (fun he => incl_sub R U he) hw
    have h₂ := mt (fun he => incl_sub R ((G.comap Subtype.val).neighborFinset v \ U) he) hw
    simp only [mem_sdiff, mem_union, mem_inter, h, h₁, h₂, hw, not_false_eq_true,
      and_true, false_or]

def losses (S : Finset V) (v : ↥R) : ℝ := (G.neighborFinset v.val ∩ S).card

-- The additional diagonal entries when extending by zero are precisely
-- the edges from the vacant rows to rows that have been fixed.
theorem flow_pad (S : Finset V) (h : ∀ v, v ∈ S ↔ v ∉ R)
    (U : Finset ↥R) (v : ↥R) (hv : v ∈ U) (f : Finset ↥R → ℝ) :
    flow G (pad R f) (U.map (incl R)) v.val =
      flow (G.comap Subtype.val) f U v + losses R G S v * f U ^ 2 := by
  have hd : Disjoint (((G.comap Subtype.val).neighborFinset v \ U).map (incl R))
      (G.neighborFinset v.val ∩ S) :=
    disjoint_left.mpr fun w h₁ h₂ => (h w).mp (mem_inter.mp h₂).2 (incl_sub _ _ h₁)
  unfold flow
  rw [cut_decomposition R G S h U v, sum_union hd, sum_map, pad_in]
  congr 1
  · apply sum_congr rfl
    intro w _
    change f U ^ 2 + f U * pad R f (exchange v.val w.val (U.map (incl R))) = _
    rw [exchange_in, pad_in]
  · have he : ∀ w ∈ G.neighborFinset v.val ∩ S,
        pad R f (exchange v.val w (U.map (incl R))) = 0 := by
      intro w hw
      apply pad_out
      rintro ⟨T, hT⟩
      apply (h w).mp (mem_inter.mp hw).2
      apply incl_sub R T
      rw [hT, exchange_right, incl_iff]
      exact hv
    calc
      _ = ∑ _w ∈ G.neighborFinset v.val ∩ S, f U ^ 2 := by
        apply sum_congr rfl
        intro w hw
        rw [he w hw, mul_zero, add_zero]
      _ = _ := by rw [sum_const, nsmul_eq_mul, losses]

theorem Q_pad (S : Finset V) (h : ∀ v, v ∈ S ↔ v ∉ R) (u : ℕ) (f : Finset ↥R → ℝ) :
    Q G u (pad R f) = Q (G.comap Subtype.val) u f + Hodge.diagonal u (losses R G S) f := by
  rw [sum_flow, sum_flow, Hodge.diagonal, ← sum_add_distrib]
  rw [pad_sum R u f (fun U => ∑ v ∈ U, flow G (pad R f) U v) (fun _ he => by simp [flow, he])]
  apply sum_congr rfl
  intro U _
  rw [sum_map, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun v hv => flow_pad R G S h U v hv f

theorem inherit_test (S : Finset V) (h : ∀ v, v ∈ S ↔ v ∉ R)
    {u : ℕ} {l : V → ℝ} {l' : ↥R → ℝ}
    (hl : ∀ v : ↥R, l v.val ≤ l' v + losses R G S v)
    (ht : ∀ f, 0 < normSq u f → Q G u f < Hodge.diagonal u l f)
    (f : Finset ↥R → ℝ) (hf : 0 < normSq u f) :
    Q (G.comap Subtype.val) u f < Hodge.diagonal u l' f := by
  have he := ht (pad R f) (by rw [norm_pad]; exact hf)
  rw [Q_pad R G S h, diagonal_pad] at he
  suffices hlt : Q (G.comap Subtype.val) u f + Hodge.diagonal u (losses R G S) f <
      Hodge.diagonal u l' f + Hodge.diagonal u (losses R G S) f from
    lt_of_add_lt_add_right hlt
  refine he.trans_le ?_
  unfold Hodge.diagonal
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro U _
  rw [← add_mul, ← sum_add_distrib]
  exact mul_le_mul_of_nonneg_right (sum_le_sum fun v _ => hl v) (sq_nonneg _)

end EquitableDPAllD.Token

end
