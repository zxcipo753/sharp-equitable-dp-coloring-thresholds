module

public import EquitableDPAllD.OddPool

@[expose] public section

noncomputable section

namespace EquitableDPAllD.Slots.Data

open Finset Choices Oriented

variable {V C : Type} [Fintype V] [DecidableEq C] (A : Data V C)

def row : A.Vertex → V
  | .inl p => p.1
  | .inr _ => Classical.choice (Fintype.card_pos_iff.mp A.rows)

def label (i : A.Vertex) : C := A.name (A.projectVertex i)

def aux : Finset A.Vertex := (∅ : Finset (V × A.E)).disjSum univ

def vertices (T : Finset A.E) : Finset A.Vertex :=
  by
    classical
    exact univ.filter fun i => i ∉ A.aux ∧ A.projectVertex i ∈ T ∧ A.label i ∈ A.L (A.row i)

theorem mem_vertices {T : Finset A.E} {i : A.Vertex} :
    i ∈ A.vertices T ↔ i ∉ A.aux ∧ A.projectVertex i ∈ T ∧ A.label i ∈ A.L (A.row i) := by
  classical
  simp [vertices]

def conflicts : Finset (A.Vertex × A.Vertex) := by
  classical
  exact univ.filter fun p => (p.1 ≠ p.2 ∧ A.row p.1 = A.row p.2) ∨
    A.M (A.row p.1) (A.row p.2) (A.label p.1) (A.label p.2)

theorem conflict_iff (i j : A.Vertex) :
    (i, j) ∈ A.conflicts ↔ (i ≠ j ∧ A.row i = A.row j) ∨
      A.M (A.row i) (A.row j) (A.label i) (A.label j) := by
  classical
  simp [conflicts]

theorem copies (hc : Cover A.G A.k A.L A.M) (T : Finset A.E) :
    Copies A.G A.row A.label (A.vertices T) A.conflicts := by
  obtain ⟨_, hs, he, hm, _⟩ := hc
  have actual : ∀ i j, A.row i ≠ A.row j → (i, j) ∈ A.conflicts →
      A.M (A.row i) (A.row j) (A.label i) (A.label j) :=
    fun i j h e => ((A.conflict_iff i j).mp e).resolve_left (fun p => h p.2)
  constructor
  · intro i j h
    rw [A.conflict_iff] at h ⊢
    exact h.imp (fun e => ⟨e.1.symm, e.2.symm⟩) (hs _ _ _ _)
  · intro i h
    rcases (A.conflict_iff _ _).mp h with h' | h'
    · exact h'.1 rfl
    · exact (he _ _ _ _ h').ne rfl
  · intro i _ j _ hn hr
    exact (A.conflict_iff _ _).mpr (Or.inl ⟨hn, hr⟩)
  · intro i _ j _ hn e
    exact he _ _ _ _ (actual _ _ hn e)
  · intro i _ j _ k _ hn hr e e'
    have h := actual i k (fun eq => hn (eq.trans hr.symm)) e'
    rw [← hr] at h
    exact hm _ _ _ _ _ (actual _ _ hn e) h
  · intro i _ j _ k _ hr hn hne e
    rw [A.conflict_iff]
    right
    rw [← hr, ← hn]
    exact actual i k hne.symm e

def X (T : Finset A.E) : Faces A.Vertex := fun S =>
  ∃ R f I B J, A.Allowed T R f I B J ∧ ∀ i ∈ S, A.uses R f I B J i

variable [DecidableEq V]

theorem space_iff (T : Finset A.E) (n : ℕ) (z : Chains A.Vertex) :
    z ∈ A.family.diagram.X T n ↔ Supported (A.X T) n z := by
  change (Filling.Alternates z ∧ ∀ l, z l ≠ 0 → l.length = n ∧ A.face T l) ↔ _
  simp only [Supported, X, face, List.mem_toFinset]

theorem real_part (hc : Cover A.G A.k A.L A.M) {T : Finset A.E} {S : Finset A.Vertex}
    (h : A.X T S) : complex (A.vertices T) A.conflicts (S \ A.aux) := by
  obtain ⟨R, f, I, B, J, h, hu⟩ := h
  have hp : ∀ i ∈ S \ A.aux, A.row i ∈ R ∧ f (A.row i) = A.projectVertex i ∧
      i = Sum.inl (A.row i, f (A.row i)) := by
    rintro (⟨v, e⟩ | e) hi
    · obtain ⟨hv, he⟩ := hu _ (mem_sdiff.mp hi).1
      exact ⟨hv, he, by change Sum.inl (v, e) = Sum.inl (v, f v); rw [he]⟩
    · exact ((mem_sdiff.mp hi).2 (by simp [aux])).elim
  constructor
  · intro i hi
    obtain ⟨hr, he, _⟩ := hp _ hi
    refine A.mem_vertices.mpr ⟨(mem_sdiff.mp hi).2, ?_⟩
    unfold label
    rw [← he]
    exact h.listed _ hr
  · intro i hi j hj e
    obtain ⟨hi', hf, h₁⟩ := hp i hi
    obtain ⟨hj', hg, h₂⟩ := hp j hj
    rcases (A.conflict_iff i j).mp e with ⟨hne, he⟩ | he
    · rw [he] at h₁
      exact hne (h₁.trans h₂.symm)
    · have hadj := hc.2.2.1 _ _ _ _ he
      unfold label at he
      rw [← hf, ← hg] at he
      exact h.proper _ hi' _ hj' hadj he

omit [DecidableEq V] in
theorem separate {T : Finset A.E} {S : Finset A.Vertex}
    (h : complex (A.vertices T) A.conflicts S) : Disjoint A.aux S :=
  disjoint_left.mpr fun _ ha hi => (A.mem_vertices.mp (h.1 hi)).1 ha

theorem combine {T : Finset A.E} {S U : Finset A.Vertex}
    (hs : A.X T S) (hu : complex (A.vertices T) A.conflicts U) :
    A.X T ((S ∩ A.aux) ∪ U) := by
  classical
  obtain ⟨_, _, I, B, J, h, huse⟩ := hs
  obtain ⟨e⟩ := A.has_slot
  let R := U.image A.row
  have chooseRow : ∀ v, ∃ x : A.E, v ∈ R → Sum.inl (v, x) ∈ U := by
    intro v
    by_cases hv : v ∈ R
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
      rcases i with ⟨v, x⟩ | x
      · exact ⟨x, fun _ => hi⟩
      · exact (disjoint_left.mp (A.separate hu) (by simp [aux]) hi).elim
    · exact ⟨e, fun a => (hv a).elim⟩
  choose f hf using chooseRow
  refine ⟨R, f, I, B, J, ⟨?_, ?_, h.atoms, h.base, h.tail, h.total, h.extra, h.atom⟩, ?_⟩
  · intro v hv
    exact (mem_filter.mp (hu.1 (hf v hv))).2.2
  · intro v hv w hw _ he
    exact hu.2 _ (hf v hv) _ (hf w hw) ((A.conflict_iff _ _).mpr (Or.inr he))
  · intro i hi
    rcases mem_union.mp hi with h' | h'
    · obtain ⟨hs', ha⟩ := mem_inter.mp h'
      rcases i with p | (x | x)
      · simp [aux] at ha
      · exact huse _ hs'
      · exact huse _ hs'
    · rcases i with ⟨v, x⟩ | x
      · have hv : v ∈ R := mem_image.mpr ⟨_, h', rfl⟩
        refine ⟨hv, ?_⟩
        by_contra hn
        exact hu.2 _ (hf _ hv) _ h' ((A.conflict_iff _ _).mpr
          (Or.inl ⟨fun eq => hn (congrArg Prod.snd (Sum.inl.inj eq)), rfl⟩))
      · exact (disjoint_left.mp (A.separate hu) (by simp [aux]) h').elim

-- Remove redundant witnesses. In this normal form each dummy coordinate
-- is counted once, including when a marker and its least slot both occur.
theorem normal {T : Finset A.E} {S : Finset A.Vertex} (hs : A.X T S) :
    ∃ R f I B J, A.Allowed T R f I B J ∧ (∀ i ∈ S, A.uses R f I B J i) ∧
      (S ∩ A.aux).card = I.card + B.card + J.card := by
  classical
  obtain ⟨R, f, I, B, J, h, hu⟩ := hs
  let I' := I.filter fun e => Sum.inr (Sum.inl e) ∈ S
  let B' := B.filter fun e => Sum.inr (Sum.inr e) ∈ S
  let J' := J.filter fun e => Sum.inr (Sum.inr e) ∈ S
  have hI' : I' ⊆ I := filter_subset _ I
  have hB' : B' ⊆ B := filter_subset _ B
  have hJ' : J' ⊆ J := filter_subset _ J
  have hi : I'.card ≤ I.card := card_le_card hI'
  have hb : B'.card ≤ B.card := card_le_card hB'
  have hj : J'.card ≤ J.card := card_le_card hJ'
  refine ⟨R, f, I', B', J', ⟨h.listed, h.proper, fun e he => h.atoms e (hI' he),
    fun e he => h.base e (hB' he), fun e he => h.tail e (hJ' he),
    (Nat.add_le_add (Nat.add_le_add hi hb) hj).trans h.total,
    (Nat.add_le_add hi hj).trans h.extra, hi.trans h.atom⟩, ?_, ?_⟩
  · rintro (p | (e | e)) he
    · exact hu _ he
    · exact (mem_filter (s := I)).mpr ⟨hu _ he, he⟩
    · exact (hu _ he).imp (fun h' => (mem_filter (s := B)).mpr ⟨h', he⟩)
        (fun h' => (mem_filter (s := J)).mpr ⟨h', he⟩)
  · have hd : Disjoint B' J' := disjoint_left.mpr fun x a b =>
      (h.tail x (hJ' b)).2 (h.base x (hB' a)).2
    have he : S ∩ A.aux = (∅ : Finset (V × A.E)).disjSum (I'.disjSum (B' ∪ J')) := by
      ext i
      rcases i with p | (e | e)
      · simp [aux]
      · simp only [aux, mem_inter, inr_mem_disjSum, inl_mem_disjSum, mem_univ,
          and_true, I']
        exact ⟨fun a => mem_filter.mpr ⟨hu _ a, a⟩, fun a => (mem_filter.mp a).2⟩
      · simp only [aux, mem_inter, inr_mem_disjSum, mem_univ, and_true, mem_union,
          B', J']
        exact ⟨fun a => (hu _ a).imp (fun b => mem_filter.mpr ⟨b, a⟩) (fun b => mem_filter.mpr ⟨b, a⟩),
          fun a => a.elim (fun b => (mem_filter.mp b).2) (fun b => (mem_filter.mp b).2)⟩
    rw [he, card_disjSum, card_empty, zero_add, card_disjSum,
      card_union_of_disjoint hd, add_assoc]

end EquitableDPAllD.Slots.Data

end
