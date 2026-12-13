module

public import EquitableDPAllD.SlotVanishing
public import EquitableDPAllD.Contractions

@[expose] public section

noncomputable section

namespace EquitableDPAllD.Slots.Data

open Oriented Finset

variable {V C : Type} [Fintype V] [DecidableEq C] (A : Data V C)

def atomVertex (e : A.E) : A.Vertex := Sum.inr (Sum.inl e)
def meanVertex (e : A.E) : A.Vertex := Sum.inr (Sum.inr e)

def atomsOf (e : A.E) : Finset A.Vertex :=
  (∅ : Finset (V × A.E)).disjSum ((univ.filter fun i => A.key i = A.key e).disjSum ∅)

theorem mem_atoms {x e : A.E} : A.atomVertex x ∈ A.atomsOf e ↔ A.key x = A.key e := by
  simp [atomVertex, atomsOf]
  exact ⟨fun ⟨_, _, _, hk, he⟩ => he ▸ hk, fun hk => ⟨x.1.1, x.1.2, x.2, hk, rfl⟩⟩

theorem no_mean (x e : A.E) : A.meanVertex x ∉ A.atomsOf e := by
  simp [meanVertex, atomsOf]

-- Mean and difference coordinates for the unused-slot factor.
-- A complete group's mean has its own basis vector. Its individual
-- coordinates are restricted to the kernel of the sum functional.
def Balanced (T : Finset A.E) (z : Chains A.Vertex) : Prop :=
  ∀ e, A.marker T e → contract (A.atomsOf e) z = 0

def ProductChains (T : Finset A.E) (n : ℕ) (z : Chains A.Vertex) : Prop :=
  z ∈ A.family.diagram.X T n ∧ A.Balanced T z

theorem balanced_boundary {T : Finset A.E} {n : ℕ} {z : Chains A.Vertex}
    (h : A.ProductChains T (n + 1) z) : A.Balanced T (boundary A.Vertex z) := by
  intro e he
  have ha : Filling.Alternates z := h.1.1
  have hb := contract_boundary ha (A.atomsOf e)
  rw [h.2 e he, map_zero, eq_neg_iff_add_eq_zero, zero_add] at hb
  exact hb

variable [DecidableEq V]

theorem replacements {T : Finset A.E} {e : A.E} (he : A.marker T e) :
    replaceable (A.X T) (A.atomsOf e) (A.atomVertex e) ∧
    replaceable (A.X T) (A.atomsOf e) (A.meanVertex e) := by
  have both : ∀ i ∈ A.atomsOf e, ∀ U : Finset A.Vertex, i ∉ U → A.X T (insert i U) →
      A.X T (insert (A.atomVertex e) U) ∧ A.X T (insert (A.meanVertex e) U) := by
    rintro (p | (x | x)) hi U hn hU
    · simp [atomsOf] at hi
    · have hkey : A.key x = A.key e := A.mem_atoms.mp hi
      obtain ⟨R, f, I, B, J, h, hu⟩ := hU
      have hx : x ∈ I := hu _ (mem_insert_self _ _)
      let I' := I.erase x
      have hc : I'.card + 1 = I.card := card_erase_add_one hx
      have ha : ∀ y ∈ I', y ∈ T ∧ (A.splitRule = true → (A.key y).2 ≠ 0) :=
        fun y hy => h.atoms y (mem_of_mem_erase hy)
      have hs : ∀ I₀ B₀ J₀ : Finset A.E, I' ⊆ I₀ → B ⊆ B₀ → J ⊆ J₀ →
          ∀ i ∈ U, A.uses R f I₀ B₀ J₀ i := by
        intro I₀ B₀ J₀ hi' hb hj i h'
        have hv := hu i (mem_insert_of_mem h')
        rcases i with p | (y | y)
        · exact hv
        · exact hi' (mem_erase.mpr ⟨fun hxy => hn (hxy ▸ h'), hv⟩)
        · exact hv.imp (fun a => hb a) (fun a => hj a)
      have ht := h.total
      have hex := h.extra
      have hat := h.atom
      constructor
      · have := card_insert_le e I'
        refine ⟨R, f, insert e I', B, J,
          ⟨h.listed, h.proper, ?_, h.base, h.tail, by omega, by omega, by omega⟩, ?_⟩
        · intro i hh
          rcases mem_insert.mp hh with rfl | hh
          · exact ⟨(he _ rfl).1, fun h' => by rw [← hkey]; exact (h.atoms x hx).2 h'⟩
          · exact ha i hh
        · intro i hh
          rcases mem_insert.mp hh with rfl | hh
          · exact mem_insert_self _ _
          · exact hs _ _ _ (subset_insert _ _) Subset.rfl Subset.rfl i hh
      · by_cases hb : (A.key e).2 = 0
        · have := card_insert_le e B
          refine ⟨R, f, I', insert e B, J,
            ⟨h.listed, h.proper, ha, ?_, h.tail, by omega, by omega, by omega⟩, ?_⟩
          · intro i hh
            rcases mem_insert.mp hh with rfl | hh
            · exact ⟨he, hb⟩
            · exact h.base i hh
          · intro i hh
            rcases mem_insert.mp hh with rfl | hh
            · exact Or.inl (mem_insert_self _ _)
            · exact hs _ _ _ Subset.rfl (subset_insert _ _) Subset.rfl i hh
        · have := card_insert_le e J
          refine ⟨R, f, I', B, insert e J,
            ⟨h.listed, h.proper, ha, h.base, ?_, by omega, by omega, by omega⟩, ?_⟩
          · intro i hh
            rcases mem_insert.mp hh with rfl | hh
            · exact ⟨he, hb⟩
            · exact h.tail i hh
          · intro i hh
            rcases mem_insert.mp hh with rfl | hh
            · exact Or.inr (mem_insert_self _ _)
            · exact hs _ _ _ Subset.rfl Subset.rfl (subset_insert _ _) i hh
    · exact (A.no_mean x e hi).elim
  exact ⟨fun i hi U hn hu => (both i hi U hn hu).1,
    fun i hi U hn hu => (both i hi U hn hu).2⟩

-- Normalizing a filling leaves its boundary unchanged when that
-- boundary is already in mean and difference coordinates.
theorem balanced_fill {T : Finset A.E} {z : Chains A.Vertex} {n : ℕ}
    (hz : A.Balanced T z) (hw : ∃ w, Supported (A.X T) (n + 1) w ∧ boundary A.Vertex w = z) :
    ∃ w, A.ProductChains T (n + 1) w ∧ boundary A.Vertex w = z := by
  have step : ∀ S : Finset A.E, ∃ w, Supported (A.X T) (n + 1) w ∧ boundary A.Vertex w = z ∧
      ∀ e ∈ S, A.marker T e → contract (A.atomsOf e) w = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨w, hw', hd⟩ := hw
      exact ⟨w, hw', hd, by simp⟩
    | @insert e S _ ih =>
      obtain ⟨w, hw', hd, ha⟩ := ih
      by_cases he : A.marker T e
      · obtain ⟨hx, hy⟩ := A.replacements he
        obtain ⟨u, hu, hd', hu', hf⟩ := normalize_one (A.atomsOf e)
          (A.mem_atoms.mpr rfl) (A.no_mean e e) hx hy hw' (by rw [hd]; exact hz e he)
        refine ⟨u, hu, hd'.trans hd, ?_⟩
        intro i hi hm
        by_cases h : i = e
        · subst i
          exact hu'
        have hi' := (mem_insert.mp hi).resolve_left h
        exact hf _ (fun h' => h (A.marker_unique hm he (A.mem_atoms.mp h').symm))
          (A.no_mean _ _) (ha _ hi' hm)
      · refine ⟨w, hw', hd, ?_⟩
        intro i hi hm
        rcases mem_insert.mp hi with rfl | hi
        · exact (he hm).elim
        exact ha _ hi hm
  obtain ⟨w, hw', hd, ha⟩ := step univ
  exact ⟨w, ⟨(A.space_iff _ _ _).mpr hw', fun e => ha e (mem_univ _)⟩, hd⟩

end EquitableDPAllD.Slots.Data

end
