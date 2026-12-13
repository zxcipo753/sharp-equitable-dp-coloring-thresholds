module

public import EquitableDPAllD.SlotJoin

@[expose] public section

noncomputable section

namespace EquitableDPAllD.Slots.Data

open Finset Choices Oriented

variable {V C : Type} [Fintype V] [DecidableEq C] (A : Data V C)

theorem swap_mem {x y : A.E} (h : A.key x = A.key y) : Equiv.swap x y ∈ A.group := by
  change ∀ e, A.key (Equiv.swap x y e) = A.key e
  intro e
  by_cases hx : e = x
  · rw [hx, Equiv.swap_apply_left, h]
  by_cases hy : e = y
  · rw [hy, Equiv.swap_apply_right, h]
  rw [Equiv.swap_apply_of_ne_of_ne hx hy]

def Odd (T : Finset A.E) (z : Chains A.Vertex) : Prop :=
  ∀ (x y : A.E), x ∈ T → y ∈ T → x ≠ y → ∀ h : Equiv.swap x y ∈ A.group,
    relabel (A.act ⟨Equiv.swap x y, h⟩) z = -z

theorem real_mem (v : V) (e : A.E) (T : Finset A.E) :
    Sum.inl (v, e) ∈ A.vertices T ↔ e ∈ T ∧ A.name e ∈ A.L v := by
  classical
  simp [vertices, aux, row, label, projectVertex]

theorem only_real {T : Finset A.E} {i : A.Vertex} (hi : i ∈ A.vertices T) :
    ∃ v e, i = Sum.inl (v, e) := by
  rcases i with ⟨v, e⟩ | x
  · exact ⟨v, e, rfl⟩
  · exact ((A.mem_vertices.mp hi).1 (by simp [aux])).elim

theorem slice_swaps {T : Finset A.E} {S : Finset A.Vertex} {z : Chains A.Vertex}
    (hs : S ⊆ A.aux) (hx : A.X T S) (ha : A.Odd T z) :
    ∃ F : Finset A.E, F.card ≤ A.individual ∧
      Swaps A.row A.label A.projectVertex A.key T F (A.vertices T) (slice S.toList z) := by
  obtain ⟨_, _, I, _, _, h, hu⟩ := hx
  refine ⟨I, h.atom, ?_⟩
  intro x hx' y hy hn he hxi hyi
  let p : A.group := ⟨Equiv.swap x y, A.swap_mem he⟩
  let g : A.Vertex → A.Vertex := (A.act p).symm
  have real : ∀ v e, g (.inl (v, e)) = .inl (v, Equiv.swap x y e) := fun _ _ => rfl
  have atom : ∀ e, g (.inr (.inl e)) = .inr (.inl (Equiv.swap x y e)) := fun _ => rfl
  have fixed : ∀ e, g (.inr (.inr e)) = .inr (.inr e) := fun _ => rfl
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · rintro (⟨v, e⟩ | (e | e))
    · rw [real, real, Equiv.swap_apply_self]
    · rw [atom, atom, Equiv.swap_apply_self]
    · rw [fixed, fixed]
  · rintro (⟨v, e⟩ | (e | e)) h₁ h₂
    · rw [real, Equiv.swap_apply_of_ne_of_ne (show e ≠ x from h₁) (show e ≠ y from h₂)]
    · rw [atom, Equiv.swap_apply_of_ne_of_ne (show e ≠ x from h₁) (show e ≠ y from h₂)]
    · exact fixed e
  · intro i hi
    obtain ⟨v, e, rfl⟩ := A.only_real hi
    obtain ⟨het, hel⟩ := (A.real_mem v e T).mp hi
    have hname : A.name (Equiv.swap x y e) = A.name e := A.name_action p e
    rw [real]
    refine ⟨(A.real_mem _ _ _).mpr ⟨?_, by rw [hname]; exact hel⟩, rfl, hname⟩
    by_cases h₁ : e = x
    · rw [h₁, Equiv.swap_apply_left]; exact hy
    by_cases h₂ : e = y
    · rw [h₂, Equiv.swap_apply_right]; exact hx'
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    exact het
  · intro l
    have hmap : S.toList.map g = S.toList := by
      refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
      intro a ha'
      have has := mem_toList.mp ha'
      rcases a with v | (e | e)
      · have hbad := hs has
        simp [aux] at hbad
      · have hei : e ∈ I := hu _ has
        exact (atom e).trans (by
          rw [Equiv.swap_apply_of_ne_of_ne (show e ≠ x from fun h' => hxi (h' ▸ hei))
            (show e ≠ y from fun h' => hyi (h' ▸ hei))]; rfl)
      · exact fixed e
    have hneg := congrFun (ha x y hx' hy hn (A.swap_mem he)) (S.toList ++ l)
    change z ((S.toList ++ l).map g) = -z (S.toList ++ l) at hneg
    rw [List.map_append, hmap] at hneg
    exact hneg

def names (T : Finset A.E) : Finset C := T.image A.name

theorem names_sub (T : Finset A.E) : A.names T ⊆ A.P := by
  intro c hc
  obtain ⟨e, _, rfl⟩ := mem_image.mp hc
  exact e.1.property

theorem available [DecidableEq V] (hc : Cover A.G A.k A.L A.M) (hp : ∀ v, A.L v ⊆ A.P)
    {T : Finset A.E} {r : ℕ} (hr : (A.names T).card = A.P.card - A.k + r) (v : V) :
    r ≤ (choices A.row A.label (A.vertices T) v).card := by
  have hsub : A.L v ∩ A.names T ⊆ choices A.row A.label (A.vertices T) v := by
    intro c h
    obtain ⟨hl, hm⟩ := mem_inter.mp h
    obtain ⟨e, he, rfl⟩ := mem_image.mp hm
    exact mem_image.mpr ⟨Sum.inl (v, e), mem_filter.mpr
      ⟨(A.real_mem _ _ _).mpr ⟨he, hl⟩, rfl⟩, rfl⟩
  have h₁ := card_union_add_card_inter (A.L v) (A.names T)
  have h₂ := card_le_card (union_subset (hp v) (A.names_sub T))
  have h₃ := card_le_card hsub
  have h₄ := hc.1 v
  omega

end EquitableDPAllD.Slots.Data

end
