module

public import EquitableDPAllD.Blocks

@[expose] public section

namespace EquitableDPAllD
namespace Obstruction

open Finset

theorem biclique_degree (D : ℕ) :
    ((⊤ : SimpleGraph (Fin 2)).comap (Prod.fst : Fin 2 × Fin D → Fin 2)).maxDegree ≤ D := by
  let G := (⊤ : SimpleGraph (Fin 2)).comap (Prod.fst : Fin 2 × Fin D → Fin 2)
  apply G.maxDegree_le_of_forall_degree_le
  intro v
  have hi : Set.InjOn Prod.snd (G.neighborFinset v : Set (Fin 2 × Fin D)) := by
    intro x hx y hy he
    have h₁ : v.1 ≠ x.1 := (G.mem_neighborFinset v x).mp hx
    have h₂ : v.1 ≠ y.1 := (G.mem_neighborFinset v y).mp hy
    exact Prod.ext (by omega) he
  calc
    G.degree v = ((G.neighborFinset v).image Prod.snd).card :=
      (card_image_of_injOn hi).symm
    _ ≤ Fintype.card (Fin D) := card_le_univ _
    _ = D := Fintype.card_fin D

open Fin.NatCast in
theorem cyclic_closure {n : ℕ} [NeZero n] (P : Fin n → Prop) (x : Fin n)
    (h : P x) (hs : ∀ a, P a → P (a + 1)) (y : Fin n) : P y := by
  have ha : ∀ m : ℕ, P (x + (m : Fin n)) := by
    intro m
    induction m with
    | zero => simpa using h
    | succ m ih => simpa only [Nat.cast_succ, add_assoc] using hs _ ih
  have he := ha (y - x).val
  rw [Fin.cast_val_eq_self, add_comm x, sub_add_cancel] at he
  exact he

theorem no_quotas {V C : Type} [Fintype V] [Nonempty V] [DecidableEq C] {k : ℕ}
    {f : V → C} (hn : Fintype.card V ≤ k) (h : ¬ Function.Injective f) :
    ¬ Function.Injective f ∧ ¬ Equitable k f ∧ ¬ Strong k f :=
  ⟨h, fun he => h (injection_of_equity hn he), fun he => h (injection_of_equity hn he.1)⟩

theorem biclique : SpecGate.lower_bound_kdd_obstruction := by
  intro D hD
  let : NeZero D := ⟨by omega⟩
  let : NeZero (2 * D) := ⟨by omega⟩
  have hn : Fintype.card (Fin 2 × Fin D) = 2 * D := by simp
  refine ⟨hn, biclique_degree D, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro v
    simp
  · rintro u v x y ⟨hne, hm⟩
    refine ⟨hne.symm, ?_⟩
    by_cases hu : u.1 = 0
    · have hv : v.1 ≠ 0 := by omega
      simpa only [ite_eq_left hu, ite_eq_right hv] using hm
    · have hv : v.1 = 0 := by omega
      simpa only [ite_eq_right hu, ite_eq_left hv] using hm
  · exact fun _ _ _ _ h => h.1
  · rintro u v x y z ⟨_, h⟩ ⟨_, h'⟩
    by_cases hu : u.1 = 0
    · rw [ite_eq_left hu] at h h'
      exact h.trans h'.symm
    · rw [ite_eq_right hu] at h h'
      exact add_right_cancel (h.symm.trans h')
  · rintro u v x y z ⟨_, h⟩ ⟨_, h'⟩
    by_cases hu : u.1 = 0
    · rw [ite_eq_left hu] at h h'
      exact add_right_cancel (h.symm.trans h')
    · rw [ite_eq_right hu] at h h'
      exact h.trans h'.symm
  · intro f hf
    apply no_quotas hn.le
    intro hi
    have hs : Function.Surjective f :=
      (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq
        (show Fintype.card (Fin 2 × Fin D) = Fintype.card (Fin (2 * D)) by simp))).mp hi
    let P := fun x => ∃ i : Fin D, f (0, i) = x
    have step : ∀ x, P x → P (x + 1) := by
      rintro x ⟨i, rfl⟩
      obtain ⟨⟨b, j⟩, he⟩ := hs (f (0, i) + 1)
      by_cases hb : b = 0
      · subst b
        exact ⟨j, he⟩
      · exact False.elim (hf.2 (0, i) (b, j) (Ne.symm hb)
          ⟨Ne.symm hb, by simpa only [ite_true] using he⟩)
    obtain ⟨j, he⟩ := cyclic_closure P (f (0, 0)) ⟨0, rfl⟩ step (f (1, 0))
    exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.fst (hi he))

theorem clique : SpecGate.lower_bound_kd1_obstruction := by
  intro D hD
  have hn : Fintype.card (Fin (D + 1)) = D + 1 := Fintype.card_fin _
  refine ⟨hn, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [SimpleGraph.maxDegree_top]
  · intro v
    simp [Nat.mul_comm]
  · exact fun _ _ _ _ h => ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
  · exact fun _ _ _ _ h => h.1
  · rintro u v x y z ⟨_, h, hn₁⟩ ⟨_, h', hn₂⟩
    exact Prod.ext (h.symm.trans h') (by omega)
  · rintro u v x y z ⟨_, h, hn₁⟩ ⟨_, h', hn₂⟩
    exact Prod.ext (h.trans h'.symm) (by omega)
  · intro f hf
    apply no_quotas (show Fintype.card (Fin (D + 1)) ≤ 2 * D by omega)
    intro hi
    have hp : Function.Injective (fun v => (f v).1) := by
      intro u v he
      by_contra hne
      exact hf.2 u v hne ⟨hne, he, fun he' => hne (hi (Prod.ext he he'))⟩
    have hc := Fintype.card_le_of_injective _ hp
    rw [hn, Fintype.card_fin] at hc
    omega

end Obstruction

theorem injective_of_strong
    (upper : SpecGate.strongly_equitable_dp_coloring_2D_plus_1) :
    SpecGate.injective_dp_coloring_2D_plus_1 := by
  intro D k hD hk V _ _ G _ hg hn C _ L M hc
  obtain ⟨f, hp, he⟩ := upper D k hD hk V G hg C L M hc
  exact ⟨f, hp, injection_of_equity hn he.1⟩

theorem thresholds_of_strong
    (upper : SpecGate.strongly_equitable_dp_coloring_2D_plus_1) :
    SpecGate.exact_thresholds_2D_plus_1 := by
  intro D hD
  let : NeZero D := ⟨by omega⟩
  let : NeZero (2 * D) := ⟨by omega⟩
  obtain ⟨hn, hg, hc, hbad⟩ := Obstruction.biclique D hD
  let G := (⊤ : SimpleGraph (Fin 2)).comap (Prod.fst : Fin 2 × Fin D → Fin 2)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro k hk V _ _ G' _ hg' hn'
    exact injective_of_strong upper D k hD hk V G' hg' hn'.le
  · intro d hd
    by_contra h
    obtain ⟨f, hp, hi⟩ := hd (2 * D) (by omega) _ G hg hn _ _ _ hc
    exact (hbad f hp).1 hi
  · intro k hk V _ _ G' _ hg' C _ L M hc'
    obtain ⟨f, hp, he⟩ := upper D k hD hk V G' hg' C L M hc'
    exact ⟨f, hp, he.1⟩
  · intro d hd
    by_contra h
    obtain ⟨f, hp, he⟩ := hd (2 * D) (by omega) _ G hg _ _ _ hc
    exact (hbad f hp).2.1 he
  · exact fun k hk => upper D k hD hk
  · intro d hd
    by_contra h
    obtain ⟨f, hp, he⟩ := hd (2 * D) (by omega) _ G hg _ _ _ hc
    exact (hbad f hp).2.2 he

theorem strong_of_thresholds (h : SpecGate.exact_thresholds_2D_plus_1) :
    SpecGate.strongly_equitable_dp_coloring_2D_plus_1 :=
  fun D k hD hk => (h D hD).2.2.1 k hk

end EquitableDPAllD
