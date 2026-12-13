module

public import EquitableDPAllD.SlotFaces

@[expose] public section

noncomputable section

namespace EquitableDPAllD.Slots.Data

open Finset Choices Oriented

variable {V C : Type} [Fintype V] [DecidableEq C] (A : Data V C)

def Base (T : Finset A.E) : Prop := ∃ e, A.marker T e ∧ (A.key e).2 = 0
def Tail (T : Finset A.E) : Prop := ∃ e, A.marker T e ∧ (A.key e).2 ≠ 0

inductive Level (T : Finset A.E) : ℕ → Prop
  | base (h : A.Base T) : Level T A.unused
  | tail (h : ¬ A.Base T) (h' : A.Tail T) : Level T A.extras
  | atom (h : ¬ A.Base T) (h' : ¬ A.Tail T) : Level T A.individual

theorem level_exists (T : Finset A.E) : ∃ j, A.Level T j := by
  by_cases h : A.Base T
  · exact ⟨_, .base h⟩
  by_cases ht : A.Tail T
  · exact ⟨_, .tail h ht⟩
  exact ⟨_, .atom h ht⟩

theorem levels : A.individual ≤ A.extras ∧ A.extras ≤ A.unused := by
  have ht := A.quotas.2.2.1
  have h := A.counts.2
  have he := A.enough
  refine ⟨?_, by omega⟩
  unfold individual
  split
  · exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  · exact le_rfl

theorem tail_rule {T : Finset A.E} (ht : A.Tail T) : A.splitRule = true := by
  obtain ⟨e, _, he⟩ := ht
  by_contra h
  exact he (by simp [key, h])

theorem nonfirst {T : Finset A.E} (h : ¬ A.Base T) (hs : A.splitRule = true)
    {e : A.E} (he : e ∈ T) : (A.key e).2 ≠ 0 := by
  have zero : ∀ i : A.E, (A.key i).2 = 0 → i.2.val = 0 := by
    intro i hi
    simp only [key, ite_eq_left hs] at hi
    split at hi
    · assumption
    · exfalso; simp at hi
  intro hz
  apply h
  refine ⟨e, ?_, hz⟩
  intro i hi
  have he' := zero e hz
  have hi' := zero i (by rw [hi, hz])
  have eq : i = e := Prod.ext (Subtype.ext (congrArg Prod.fst hi)) (Fin.ext (hi'.trans he'.symm))
  subst i
  exact ⟨he, le_rfl⟩

variable [DecidableEq V]

theorem join (hc : Cover A.G A.k A.L A.M) {T : Finset A.E} (ht : T.Nonempty)
    {j : ℕ} (hj : A.Level T j) :
    Join (complex (A.vertices T) A.conflicts) (A.X T) A.aux j := by
  refine ⟨?_, fun _ => A.real_part hc, fun _ => A.separate, fun _ _ => A.combine, ?_, ?_⟩
  · rintro S U hs ⟨R, f, I, B, J, h, hu⟩
    exact ⟨R, f, I, B, J, h, fun i hi => hu i (hs hi)⟩
  · intro S hS
    obtain ⟨_, _, I, B, J, h, _, he⟩ := A.normal hS
    have hb : ¬ A.Base T → B.card = 0 := fun hn =>
      card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun e he' => hn ⟨e, h.base e he'⟩)
    have ht' : ¬ A.Tail T → J.card = 0 := fun hn =>
      card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun e he' => hn ⟨e, h.tail e he'⟩)
    rw [he]
    cases hj with
    | base => exact h.total
    | tail hn _ => rw [hb hn, add_zero]; exact h.extra
    | atom hn hn' => rw [hb hn, ht' hn', add_zero, add_zero]; exact h.atom
  · obtain ⟨h₁, h₂⟩ := A.levels
    cases hj with
    | base hb =>
      obtain ⟨e, he⟩ := hb
      refine ⟨Sum.inr (Sum.inr e), ?_⟩
      intro S hS hl
      obtain ⟨R, f, I, B, J, h, hu, hn⟩ := A.normal hS
      have hi := card_insert_le e B
      refine ⟨R, f, I, insert e B, J,
        ⟨h.listed, h.proper, h.atoms, ?_, h.tail, by omega, h.extra, h.atom⟩, ?_⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx'
        · exact he
        · exact h.base _ hx'
      · intro i hx
        rcases mem_insert.mp hx with rfl | hx'
        · exact Or.inl (mem_insert_self _ _)
        rcases i with p | (x | x)
        · exact hu _ hx'
        · exact hu _ hx'
        · exact (hu _ hx').imp_left (fun h' => mem_insert_of_mem h')
    | tail _ ht' =>
      obtain ⟨e, he⟩ := ht'
      refine ⟨Sum.inr (Sum.inr e), ?_⟩
      intro S hS hl
      obtain ⟨R, f, I, B, J, h, hu, hn⟩ := A.normal hS
      have hi := card_insert_le e J
      refine ⟨R, f, I, B, insert e J,
        ⟨h.listed, h.proper, h.atoms, h.base, ?_, by omega, by omega, h.atom⟩, ?_⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx'
        · exact he
        · exact h.tail _ hx'
      · intro i hx
        rcases mem_insert.mp hx with rfl | hx'
        · exact Or.inr (mem_insert_self _ _)
        rcases i with p | (x | x)
        · exact hu _ hx'
        · exact hu _ hx'
        · exact (hu _ hx').imp_right (fun h' => mem_insert_of_mem h')
    | atom hb _ =>
      obtain ⟨e, he⟩ := ht
      refine ⟨Sum.inr (Sum.inl e), ?_⟩
      intro S hS hl
      obtain ⟨R, f, I, B, J, h, hu, hn⟩ := A.normal hS
      have hi := card_insert_le e I
      refine ⟨R, f, insert e I, B, J,
        ⟨h.listed, h.proper, ?_, h.base, h.tail, by omega, by omega, by omega⟩, ?_⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx'
        · exact ⟨he, fun hs => A.nonfirst hb hs he⟩
        · exact h.atoms _ hx'
      · intro i hx
        rcases mem_insert.mp hx with rfl | hx'
        · exact mem_insert_self _ _
        rcases i with p | (x | x)
        · exact hu _ hx'
        · exact mem_insert_of_mem (hu _ hx')
        · exact hu _ hx'

end EquitableDPAllD.Slots.Data

end
