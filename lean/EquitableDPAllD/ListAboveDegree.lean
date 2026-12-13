module

public import EquitableDPAllD.Cone

@[expose] public section

noncomputable section

namespace EquitableDPAllD.Choices

open Finset Oriented

variable {I V : Type} [DecidableEq I] [DecidableEq V]

-- W contains the available assignments. B contains both orientations of
-- each forbidden pair, including pairs of alternatives at one row.
def complex (W : Finset I) (B : Finset (I × I)) : Faces I :=
  fun s => s ⊆ W ∧ ∀ x ∈ s, ∀ y ∈ s, (x, y) ∉ B

def Sym (B : Finset (I × I)) : Prop := ∀ x y, (x, y) ∈ B → (y, x) ∈ B

def Loopless (B : Finset (I × I)) : Prop := ∀ x, (x, x) ∉ B

def relax (B : Finset (I × I)) (x y : I) := (B.erase (x, y)).erase (y, x)

def rest (W : Finset I) (B : Finset (I × I)) (x y : I) : Finset I :=
  W.filter fun i => i ≠ x ∧ i ≠ y ∧ (x, i) ∉ B ∧ (y, i) ∉ B

theorem relax_sub (B : Finset (I × I)) (x y : I) : relax B x y ⊆ B :=
  (erase_subset _ _).trans (erase_subset _ _)

theorem relax_lt {B : Finset (I × I)} {x y : I} (h : (x, y) ∈ B) :
    relax B x y ⊂ B :=
  Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset h)

theorem relax_sym {B : Finset (I × I)} (hb : Sym B) (x y : I) : Sym (relax B x y) := by
  intro i j h
  simp only [relax, mem_erase, ne_eq, Prod.mk.injEq] at h ⊢
  exact ⟨fun he => h.2.1 ⟨he.2, he.1⟩, fun he => h.1 ⟨he.2, he.1⟩, hb _ _ h.2.2⟩

omit [DecidableEq I] in
theorem hered (W : Finset I) (B : Finset (I × I)) :
    ∀ s t, s ⊆ t → complex W B t → complex W B s :=
  fun _ _ hs h => ⟨hs.trans h.1, fun x hx y hy => h.2 x (hs hx) y (hs hy)⟩

theorem delete_eq (W : Finset I) {B : Finset (I × I)} {x y : I} (h : (x, y) ∈ B) :
    complex W B = removePair (complex W (relax B x y)) x y := by
  funext s
  apply propext
  constructor
  · intro hs
    exact ⟨⟨hs.1, fun i hi j hj he => hs.2 i hi j hj (relax_sub _ _ _ he)⟩,
      fun he => hs.2 x he.1 y he.2 h⟩
  · rintro ⟨⟨hs, ht⟩, he⟩
    refine ⟨hs, fun i hi j hj hb => ht i hi j hj ?_⟩
    simp only [relax, mem_erase, ne_eq, Prod.mk.injEq]
    exact ⟨fun h' => he ⟨h'.2 ▸ hj, h'.1 ▸ hi⟩, fun h' => he ⟨h'.1 ▸ hi, h'.2 ▸ hj⟩, hb⟩

theorem link_eq {W : Finset I} {B : Finset (I × I)} {x y : I}
    (hx : x ∈ W) (hy : y ∈ W) (hb : Sym B) (hl : Loopless B) :
    pairLink (complex W (relax B x y)) x y =
      complex (rest W B x y) (relax B x y) := by
  funext s
  apply propext
  constructor
  · rintro ⟨hx', hy', hs, he⟩
    have sub : s ⊆ insert x (insert y s) := (subset_insert _ _).trans (subset_insert _ _)
    refine ⟨?_, fun i hi j hj => he i (sub hi) j (sub hj)⟩
    intro i hi
    have ix : i ≠ x := fun h => hx' (h ▸ hi)
    have iy : i ≠ y := fun h => hy' (h ▸ hi)
    refine mem_filter.mpr ⟨hs (sub hi), ix, iy, ?_, ?_⟩
    · intro h
      exact he x (by simp) i (sub hi) (by simp [relax, ix, iy, h])
    · intro h
      exact he y (by simp) i (sub hi) (by simp [relax, ix, iy, h])
  · rintro ⟨hs, he⟩
    have sub : s ⊆ W := fun _ h => (mem_filter.mp (hs h)).1
    have ht : ∀ i ∈ s, i ≠ x ∧ i ≠ y ∧ (x, i) ∉ B ∧ (y, i) ∉ B :=
      fun _ hi => (mem_filter.mp (hs hi)).2
    refine ⟨fun h => (ht _ h).1 rfl, fun h => (ht _ h).2.1 rfl,
      insert_subset hx (insert_subset hy sub), ?_⟩
    intro i hi j hj h
    have hh := relax_sub _ _ _ h
    rcases mem_insert.mp hi with rfl | hi₁
    · rcases mem_insert.mp hj with rfl | hj₁
      · exact hl _ hh
      · rcases mem_insert.mp hj₁ with rfl | hj₂
        · simp [relax] at h
        · exact (ht _ hj₂).2.2.1 hh
    · rcases mem_insert.mp hi₁ with rfl | hi₂
      · rcases mem_insert.mp hj with rfl | hj₁
        · simp [relax] at h
        · rcases mem_insert.mp hj₁ with rfl | hj₂
          · exact hl _ hh
          · exact (ht _ hj₂).2.2.2 hh
      · rcases mem_insert.mp hj with rfl | hj₁
        · exact (ht _ hi₂).2.2.1 (hb _ _ hh)
        · rcases mem_insert.mp hj₁ with rfl | hj₂
          · exact (ht _ hi₂).2.2.2 (hb _ _ hh)
          · exact he i hi₂ j hj₂ h

-- Selecting at most one entry in every other row never exhausts a list.
def Robust (row : I → V) (R : Finset V) (W : Finset I) (B : Finset (I × I)) : Prop :=
  ∀ v ∈ R, ∀ A ⊆ W, Set.InjOn row A → (∀ i ∈ A, row i ≠ v) →
    ∃ j ∈ W, row j = v ∧ ∀ i ∈ A, (i, j) ∉ B

def SameRow (row : I → V) (W : Finset I) (B : Finset (I × I)) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, x ≠ y → row x = row y → (x, y) ∈ B

def Internal (row : I → V) (W : Finset I) (B : Finset (I × I)) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, (x, y) ∈ B → row x = row y

def Live (row : I → V) (R : Finset V) (W : Finset I) : Prop :=
  ∀ v ∈ R, ∃ i ∈ W, row i = v

omit [DecidableEq I] [DecidableEq V] in
theorem live_of_robust {row : I → V} {R : Finset V} {W : Finset I} {B : Finset (I × I)}
    (h : Robust row R W B) : Live row R W := by
  intro v hv
  obtain ⟨x, hx, he, _⟩ := h v hv ∅ (empty_subset _) (by simp) (by simp)
  exact ⟨x, hx, he⟩

omit [DecidableEq V] in
theorem inj_insert {row : I → V} {A : Finset I} {x : I} (hi : Set.InjOn row A)
    (hx : ∀ i ∈ A, row i ≠ row x) : Set.InjOn row (insert x A : Finset I) := by
  intro i hi' j hj he
  rcases mem_insert.mp hi' with rfl | h₁
  · rcases mem_insert.mp hj with rfl | h₂
    · rfl
    · exact (hx _ h₂ he.symm).elim
  rcases mem_insert.mp hj with rfl | h₂
  · exact (hx _ h₁ he).elim
  exact hi h₁ h₂ he

theorem robust_step {row : I → V} {R : Finset V} {W : Finset I} {B : Finset (I × I)}
    (hs : SameRow row W B) (hr : Robust row R W B) {x y : I}
    (hx : x ∈ W) (hy : y ∈ W) (hne : row x ≠ row y) :
    Robust row ((R.erase (row x)).erase (row y)) (rest W B x y) (relax B x y) := by
  intro v hv A ha hi hv'
  obtain ⟨hvy, hvx, hvr⟩ := (show v ≠ row y ∧ v ≠ row x ∧ v ∈ R by simpa using hv)
  have hw : A ⊆ W := fun _ h => (mem_filter.mp (ha h)).1
  have hav : ∀ i ∈ A, row i ≠ row y ∧ row i ≠ row x := by
    intro i h
    obtain ⟨hw', h₁, h₂, h₃, h₄⟩ := mem_filter.mp (ha h)
    exact ⟨fun e => h₄ (hs _ hy _ hw' h₂.symm e.symm),
      fun e => h₃ (hs _ hx _ hw' h₁.symm e.symm)⟩
  have hin : Set.InjOn row (insert x (insert y A) : Finset I) := by
    apply inj_insert (inj_insert hi (fun i h => (hav i h).1))
    intro i h
    rcases mem_insert.mp h with rfl | h
    · exact hne.symm
    · exact (hav i h).2
  have hsub : insert x (insert y A) ⊆ W := insert_subset hx (insert_subset hy hw)
  obtain ⟨j, hj, he, hk⟩ := hr v hvr _ hsub hin (by
    intro i h
    rcases mem_insert.mp h with rfl | h
    · exact hvx.symm
    rcases mem_insert.mp h with rfl | h
    · exact hvy.symm
    · exact hv' i h)
  refine ⟨j, mem_filter.mpr ⟨hj, ?_, ?_, hk x (by simp), hk y (by simp)⟩, he, ?_⟩
  · exact fun e => hvx (he.symm.trans (congrArg row e))
  · exact fun e => hvy (he.symm.trans (congrArg row e))
  · exact fun i h h' => hk i (by simp [h]) (relax_sub _ _ _ h')

variable [Fintype I]

theorem step {W : Finset I} {B : Finset (I × I)} {x y : I} {n : ℕ}
    (hx : x ∈ W) (hy : y ∈ W) (he : (x, y) ∈ B) (hb : Sym B) (hl : Loopless B)
    (easy : ExactAt (complex W (relax B x y)) n)
    (link : ∀ j, n = j + 1 → ExactAt (complex (rest W B x y) (relax B x y)) j) :
    ExactAt (complex W B) n := by
  have hxy : x ≠ y := fun h => hl y (h ▸ he)
  rw [delete_eq W he]
  apply relax_pair hxy (hered _ _) easy
  rw [link_eq hx hy hb hl]
  exact link

theorem fewer_rows {R : Finset V} (x y : V) {j : ℕ} (h : 2 * (j + 1) < R.card) :
    2 * j < ((R.erase x).erase y).card := by
  have h₁ : R.card - 1 ≤ (R.erase x).card := pred_card_le_card_erase
  have h₂ : (R.erase x).card - 1 ≤ ((R.erase x).erase y).card := pred_card_le_card_erase
  omega

theorem internal_exact (row : I → V) (R : Finset V) (W : Finset I) (B : Finset (I × I))
    (hb : Sym B) (hl : Loopless B) (h : Internal row W B) (hv : Live row R W)
    (n : ℕ) (hn : 2 * n < R.card) : ExactAt (complex W B) n := by
  induction B using Finset.strongInductionOn generalizing R W n with
  | _ B ih =>
    by_cases hp : ∃ x ∈ W, ∃ y ∈ W, (x, y) ∈ B
    · obtain ⟨x, hx, y, hy, he⟩ := hp
      have h₁ := relax_lt he
      have h₂ := relax_sym hb x y
      have h₃ : Loopless (relax B x y) := fun i e => hl i (relax_sub _ _ _ e)
      have ht : Internal row W (relax B x y) :=
        fun i hi j hj e => h i hi j hj (relax_sub _ _ _ e)
      apply step hx hy he hb hl (ih _ h₁ R W h₂ h₃ ht hv n hn)
      rintro j rfl
      refine ih _ h₁ ((R.erase (row x)).erase (row y)) _ h₂ h₃ ?_ ?_ j
        (fewer_rows _ _ hn)
      · exact fun i hi k hk => ht i (mem_filter.mp hi).1 k (mem_filter.mp hk).1
      · intro v hm
        obtain ⟨h₄, h₅, h₆⟩ := (show v ≠ row y ∧ v ≠ row x ∧ v ∈ R by simpa using hm)
        obtain ⟨i, hi, hv'⟩ := hv v h₆
        have hi' : row i ≠ row x := fun he => h₅ (hv'.symm.trans he)
        have hi'' : row i ≠ row y := fun he => h₄ (hv'.symm.trans he)
        exact ⟨i, mem_filter.mpr ⟨hi, fun e => hi' (congrArg row e),
          fun e => hi'' (congrArg row e), fun e => hi' (h _ hx _ hi e).symm,
          fun e => hi'' (h _ hy _ hi e).symm⟩, hv'⟩
    · obtain ⟨v, hv'⟩ := card_pos.mp (show 0 < R.card by omega)
      obtain ⟨i, hi, _⟩ := hv v hv'
      apply exact_cone n i
      intro s hs
      have hsub := insert_subset hi hs.1
      exact ⟨hsub, fun x hx y hy he => hp ⟨x, hsub hx, y, hsub hy, he⟩⟩

theorem robust_exact (row : I → V) (R : Finset V) (W : Finset I) (B : Finset (I × I))
    (hb : Sym B) (hl : Loopless B) (hs : SameRow row W B) (hr : Robust row R W B)
    (n : ℕ) (hn : 2 * n < R.card) : ExactAt (complex W B) n := by
  induction B using Finset.strongInductionOn generalizing R W n with
  | _ B ih =>
    by_cases hp : ∃ x ∈ W, ∃ y ∈ W, (x, y) ∈ B ∧ row x ≠ row y
    · obtain ⟨x, hx, y, hy, he, hne⟩ := hp
      have h₁ := relax_lt he
      have h₂ := relax_sym hb x y
      have h₃ : Loopless (relax B x y) := fun i e => hl i (relax_sub _ _ _ e)
      have ht : SameRow row W (relax B x y) := by
        intro i hi j hj hne' he'
        simp only [relax, mem_erase, ne_eq, Prod.mk.injEq]
        refine ⟨?_, ?_, hs _ hi _ hj hne' he'⟩
        · rintro ⟨rfl, rfl⟩
          exact hne he'.symm
        · rintro ⟨rfl, rfl⟩
          exact hne he'
      have hr' : Robust row R W (relax B x y) := by
        intro v hv A ha hai hav
        obtain ⟨i, hi, hi', hm⟩ := hr v hv A ha hai hav
        exact ⟨i, hi, hi', fun j hj e => hm _ hj (relax_sub _ _ _ e)⟩
      apply step hx hy he hb hl (ih _ h₁ R W h₂ h₃ ht hr' n hn)
      rintro j rfl
      exact ih _ h₁ _ _ h₂ h₃
        (fun i hi k hk => ht i (mem_filter.mp hi).1 k (mem_filter.mp hk).1)
        (robust_step hs hr hx hy hne) j (fewer_rows _ _ hn)
    · have h : Internal row W B := by
        intro x hx y hy he
        by_contra hne
        exact hp ⟨x, hx, y, hy, he, hne⟩
      exact internal_exact row R W B hb hl h (live_of_robust hr) n hn

-- One occupied neighbor excludes at most one element in this fiber.
variable [Fintype V]

omit [Fintype I] in
theorem fiber_count (row : I → V) (W : Finset I) (B : Finset (I × I))
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (edge : ∀ i ∈ W, ∀ j ∈ W, row i ≠ row j → (i, j) ∈ B → G.Adj (row i) (row j))
    (matchRight : ∀ i ∈ W, ∀ j ∈ W, ∀ k ∈ W, row i ≠ row j → row j = row k →
      (i, j) ∈ B → (i, k) ∈ B → j = k)
    (v : V) (S : Finset I) (hs : S ⊆ W) (hi : Set.InjOn row S)
    (hv : ∀ i ∈ S, row i ≠ v) :
    ((W.filter fun j => row j = v).filter fun j => ∃ i ∈ S, (i, j) ∈ B).card ≤
      G.degree v := by
  let T := (W.filter fun j => row j = v).filter fun j => ∃ i ∈ S, (i, j) ∈ B
  have ht : ∀ j : T, ∃ i ∈ S, (i, j.val) ∈ B := fun j => (mem_filter.mp j.property).2
  choose f hf he using ht
  have hw : ∀ j : T, j.val ∈ W ∧ row j.val = v :=
    fun j => mem_filter.mp (mem_filter.mp j.property).1
  have hg : ∀ j : T, row (f j) ∈ G.neighborFinset v := by
    intro j
    rw [G.mem_neighborFinset, ← (hw j).2]
    exact (edge _ (hs (hf j)) _ (hw j).1 (by rw [(hw j).2]; exact hv _ (hf j)) (he j)).symm
  let g : T → ↥(G.neighborFinset v) := fun j => ⟨row (f j), hg j⟩
  have hin : Function.Injective g := by
    intro j k eq
    have hfk := hi (hf j) (hf k) (congrArg Subtype.val eq)
    apply Subtype.ext
    exact matchRight _ (hs (hf j)) _ (hw j).1 _ (hw k).1
      (by rw [(hw j).2]; exact hv _ (hf j)) ((hw j).2.trans (hw k).2.symm) (he j)
      (by rw [hfk]; exact he k)
  have h := Fintype.card_le_of_injective g hin
  rw [Fintype.card_coe, Fintype.card_coe, G.card_neighborFinset_eq_degree] at h
  exact h

theorem list_above_degree (row : I → V) (W : Finset I) (B : Finset (I × I))
    (G : SimpleGraph V) [DecidableRel G.Adj] (hb : Sym B) (hl : Loopless B)
    (hs : SameRow row W B)
    (edge : ∀ i ∈ W, ∀ j ∈ W, row i ≠ row j → (i, j) ∈ B → G.Adj (row i) (row j))
    (matchRight : ∀ i ∈ W, ∀ j ∈ W, ∀ k ∈ W, row i ≠ row j → row j = row k →
      (i, j) ∈ B → (i, k) ∈ B → j = k)
    (lists : ∀ v, G.degree v + 1 ≤ (W.filter fun i => row i = v).card)
    (n : ℕ) (hn : 2 * n < Fintype.card V) : ExactAt (complex W B) n := by
  refine robust_exact row univ W B hb hl hs ?_ n (by rwa [card_univ])
  intro v _ S hh hi hv
  let L := W.filter fun j => row j = v
  let bad := fun j => ∃ i ∈ S, (i, j) ∈ B
  have hc : (L.filter bad).card ≤ G.degree v :=
    fiber_count row W B G edge matchRight v S hh hi hv
  have hl' : G.degree v + 1 ≤ L.card := lists v
  have he : (L.filter bad).card + (L.filter fun j => ¬bad j).card = L.card :=
    card_filter_add_card_filter_not _
  obtain ⟨j, hj⟩ := card_pos.mp (show 0 < (L.filter fun j => ¬bad j).card by omega)
  obtain ⟨hw, hgood⟩ := mem_filter.mp hj
  exact ⟨j, (mem_filter.mp hw).1, (mem_filter.mp hw).2,
    fun i hi' h => hgood ⟨i, hi', h⟩⟩

end EquitableDPAllD.Choices

end
