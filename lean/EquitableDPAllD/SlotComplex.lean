module

public import EquitableDPAllD.OrientedChains
public import EquitableDPAllD.GroupCounts
public import EquitableDPAllD.Blocks

@[expose] public section

noncomputable section

namespace EquitableDPAllD.Slots

open Finset

structure Data (V C : Type) [Fintype V] [DecidableEq C] where
  G : SimpleGraph V
  L : V → Finset C
  M : V → V → C → C → Prop
  P : Finset C
  k : ℕ
  splitRule : Bool
  nonempty : P.Nonempty
  positive : 1 ≤ k
  enough : k ≤ P.card
  rows : 1 ≤ Fintype.card V

namespace Data

variable {V C : Type} [Fintype V] [DecidableEq C] (A : Data V C)

def s : ℕ := (Fintype.card V + A.k - 1) / A.k
def t : ℕ := Fintype.card V - (A.s - 1) * A.k
abbrev E := ↥A.P × Fin A.s
abbrev Vertex := (V × A.E) ⊕ (A.E ⊕ A.E)

theorem quotas :
    1 ≤ A.s ∧ 1 ≤ A.t ∧ A.t ≤ A.k ∧ Fintype.card V = (A.s - 1) * A.k + A.t :=
  quota_division A.rows A.positive

theorem has_slot : Nonempty A.E := by
  obtain ⟨c, hc⟩ := A.nonempty
  exact ⟨⟨c, hc⟩, ⟨0, A.quotas.1⟩⟩

theorem size : Fintype.card A.E = A.P.card * A.s := by
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]

def unused : ℕ := A.s * (A.P.card - A.k) + (A.k - A.t)
def extras : ℕ := (A.s - 1) * (A.P.card - A.k)
def individual : ℕ :=
  if A.splitRule then
    (A.s - 1 - Endpoint.groups A.s A.k) * (A.P.card - A.k)
  else A.extras

theorem counts :
    Fintype.card A.E = Fintype.card V + A.unused ∧
    A.unused + A.t = A.extras + A.P.card := by
  obtain ⟨hs, _, ht, hn⟩ := A.quotas
  have h : A.s * (A.P.card - A.k) = A.extras + (A.P.card - A.k) := by
    unfold extras
    rw [← Nat.add_one_mul, Nat.sub_add_cancel hs]
  have he := A.enough
  unfold unused
  constructor
  · rw [A.size, Nat.mul_sub]
    have hi : (A.s - 1) * A.k + A.k = A.s * A.k := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hs]
    rw [Nat.mul_comm A.P.card]
    have := Nat.mul_le_mul_left A.s he
    omega
  · omega

def name (e : A.E) : C := e.1.val

def key (e : A.E) : C × ℕ :=
  (A.name e, if A.splitRule then
    if e.2.val = 0 then 0 else 1 + (e.2.val - 1) / (A.k + 1)
    else 0)

def group : Subgroup (Equiv.Perm A.E) where
  carrier := {g | ∀ e, A.key (g e) = A.key e}
  one_mem' := fun _ => rfl
  mul_mem' := fun {_ _} hg hh e => (hg _).trans (hh e)
  inv_mem' := by
    intro g hg e
    have h := hg (g.symm e)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm

theorem key_action (g : A.group) (e : A.E) : A.key (g.val e) = A.key e := g.property e

theorem name_action (g : A.group) (e : A.E) : A.name (g.val e) = A.name e :=
  congrArg Prod.fst (A.key_action g e)

-- A separate vertex for an available group mean. In this enlarged
-- complex a mean is a cone vertex, even when individual slots coexist.
-- Its projection can use the least slot of its group since equivariance
-- is needed only on the source of the projection.
def marker (T : Finset A.E) (e : A.E) : Prop :=
  ∀ e', A.key e' = A.key e → e' ∈ T ∧ e.2.val ≤ e'.2.val

theorem marker_unique {T : Finset A.E} {e e' : A.E}
    (h : A.marker T e) (h' : A.marker T e') (he : A.key e = A.key e') : e = e' := by
  apply Prod.ext
  · exact Subtype.ext (congrArg Prod.fst he)
  · exact Fin.ext (Nat.le_antisymm (h _ he.symm).2 (h' _ he).2)

def projectVertex : A.Vertex → A.E
  | .inl p => p.2
  | .inr (.inl e) => e
  | .inr (.inr e) => e

def act : A.group →* Equiv.Perm A.Vertex where
  toFun g := Equiv.sumCongr (Equiv.prodCongr (Equiv.refl V) g.val)
    (Equiv.sumCongr g.val (Equiv.refl A.E))
  map_one' := by
    apply Equiv.ext
    rintro (⟨v, e⟩ | (e | e)) <;> rfl
  map_mul' g h := by
    apply Equiv.ext
    rintro (⟨v, e⟩ | (e | e)) <;> rfl

structure Allowed (T : Finset A.E) (R : Finset V) (f : V → A.E)
    (I B J : Finset A.E) : Prop where
  listed : ∀ v ∈ R, f v ∈ T ∧ A.name (f v) ∈ A.L v
  proper : ∀ u ∈ R, ∀ v ∈ R, A.G.Adj u v → ¬ A.M u v (A.name (f u)) (A.name (f v))
  atoms : ∀ e ∈ I, e ∈ T ∧ (A.splitRule = true → (A.key e).2 ≠ 0)
  base : ∀ e ∈ B, A.marker T e ∧ (A.key e).2 = 0
  tail : ∀ e ∈ J, A.marker T e ∧ (A.key e).2 ≠ 0
  total : I.card + B.card + J.card ≤ A.unused
  extra : I.card + J.card ≤ A.extras
  atom : I.card ≤ A.individual

def uses (R : Finset V) (f : V → A.E) (I B J : Finset A.E) : A.Vertex → Prop
  | .inl p => p.1 ∈ R ∧ f p.1 = p.2
  | .inr (.inl e) => e ∈ I
  | .inr (.inr e) => e ∈ B ∨ e ∈ J

def face (T : Finset A.E) (l : List A.Vertex) : Prop :=
  ∃ R f I B J, A.Allowed T R f I B J ∧ ∀ i ∈ l, A.uses R f I B J i

theorem face_empty : A.face ∅ [] := by
  obtain ⟨e⟩ := A.has_slot
  refine ⟨∅, fun _ => e, ∅, ∅, ∅, ?_, by simp⟩
  constructor <;> simp

theorem face_mono {S T : Finset A.E} {l : List A.Vertex}
    (hs : S ⊆ T) (hl : A.face S l) : A.face T l := by
  obtain ⟨R, f, I, B, J, h, hl⟩ := hl
  have hm : ∀ e, A.marker S e → A.marker T e :=
    fun _ he x hx => ⟨hs (he x hx).1, (he x hx).2⟩
  exact ⟨R, f, I, B, J, ⟨fun v hv => (h.listed v hv).imp_left (fun hn => hs hn), h.proper,
    fun e he => (h.atoms e he).imp_left (fun hn => hs hn),
    fun e he => (h.base e he).imp_left (hm e),
    fun e he => (h.tail e he).imp_left (hm e), h.total, h.extra, h.atom⟩, hl⟩

theorem face_slots {T : Finset A.E} {l : List A.Vertex} (hl : A.face T l) :
    ∀ i ∈ l, A.projectVertex i ∈ T := by
  obtain ⟨R, f, I, B, J, h, hh⟩ := hl
  rintro (⟨v, e⟩ | (e | e)) hi
  · obtain ⟨hv, he⟩ := hh _ hi
    dsimp only at hv he
    change e ∈ T
    rw [← he]
    exact (h.listed v hv).1
  · exact (h.atoms _ (hh _ hi)).1
  · rcases hh _ hi with he | he
    · exact ((h.base _ he).1 e rfl).1
    · exact ((h.tail _ he).1 e rfl).1

theorem face_permute (g : A.group) (s : List A.E) (l : List A.Vertex)
    (hl : A.face s.toFinset l) : A.face (s.map g.val).toFinset (l.map (A.act g)) := by
  obtain ⟨R, f, I, B, J, h, hh⟩ := hl
  have hm : ∀ e, A.marker s.toFinset e → A.marker (s.map g.val).toFinset e := by
    intro e he x hx
    refine ⟨?_, (he x hx).2⟩
    have hx' : A.key (g.val.symm x) = A.key e := by
      rw [← A.key_action g (g.val.symm x), Equiv.apply_symm_apply, hx]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, List.mem_toFinset.mp (he _ hx').1,
      g.val.apply_symm_apply x⟩)
  have ht : ∀ e ∈ s.toFinset, g.val e ∈ (s.map g.val).toFinset :=
    fun e he => List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, List.mem_toFinset.mp he, rfl⟩)
  refine ⟨R, fun v => g.val (f v), I.image g.val, B, J, ?_, ?_⟩
  · have hc := card_image_of_injective I g.val.injective
    refine ⟨?_, ?_, ?_, fun e he => (h.base e he).imp_left (hm e),
      fun e he => (h.tail e he).imp_left (hm e), by rw [hc]; exact h.total,
      by rw [hc]; exact h.extra, by rw [hc]; exact h.atom⟩
    · intro v hv
      rw [A.name_action]
      exact ⟨ht _ (h.listed v hv).1, (h.listed v hv).2⟩
    · intro u hu v hv
      rw [A.name_action, A.name_action]
      exact h.proper u hu v hv
    · intro e he
      obtain ⟨x, hx, rfl⟩ := mem_image.mp he
      rw [A.key_action]
      exact ⟨ht _ (h.atoms x hx).1, (h.atoms x hx).2⟩
  · intro i hi
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
    have hu := hh x hx
    rcases x with ⟨v, e⟩ | (e | e)
    · exact ⟨hu.1, congrArg g.val hu.2⟩
    · exact mem_image_of_mem _ hu
    · exact hu

def family : Oriented.Family A.Vertex A.E where
  π := A.projectVertex
  Γ := A.group
  ρ := A.act
  face := A.face
  empty := A.face_empty
  mono := A.face_mono
  slots := A.face_slots
  permute := A.face_permute

theorem quota_of_slots (f : V → A.E) (hf : Function.Injective f) (B : Finset A.E)
    (hb : Set.InjOn A.name B) (hsize : A.P.card ≤ B.card + A.t)
    (hd : Disjoint (univ.image f) B) :
    Strong A.k (fun v => A.name (f v)) := by
  let g := fun v => A.name (f v)
  let rowsOf := fun c => univ.filter fun v => g v = c
  let pos := fun v => (f v).2
  have hi : ∀ c, Set.InjOn pos (rowsOf c) := by
    intro c x hx y hy he
    have hx' : A.name (f x) = c := (mem_filter.mp hx).2
    have hy' : A.name (f y) = c := (mem_filter.mp hy).2
    exact hf (Prod.ext (Subtype.ext (hx'.trans hy'.symm)) he)
  have load : ∀ c, (rowsOf c).card ≤ A.s := by
    intro c
    rw [← card_image_of_injOn (hi c)]
    exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  let full := (univ.image g).filter fun c => (rowsOf c).card = A.s
  have hn : Disjoint full (B.image A.name) := by
    apply disjoint_left.mpr
    intro c hc hm
    obtain ⟨e, he, rfl⟩ := mem_image.mp hm
    have hfull : (rowsOf (A.name e)).card = A.s := (mem_filter.mp hc).2
    have hu : (rowsOf (A.name e)).image pos = univ := by
      apply (card_eq_iff_eq_univ _).mp
      rw [card_image_of_injOn (hi _), hfull, Fintype.card_fin]
    obtain ⟨v, hv, hp⟩ := mem_image.mp (show e.2 ∈ (rowsOf (A.name e)).image pos by simp [hu])
    have hv' : A.name (f v) = A.name e := (mem_filter.mp hv).2
    have eq : f v = e := Prod.ext (Subtype.ext hv') hp
    exact disjoint_left.mp hd (mem_image.mpr ⟨v, mem_univ _, eq⟩) he
  have hs : full ∪ B.image A.name ⊆ A.P := by
    intro c hc
    rcases mem_union.mp hc with h | h
    · obtain ⟨v, _, rfl⟩ := mem_image.mp (mem_filter.mp h).1
      exact (f v).1.property
    · obtain ⟨e, _, rfl⟩ := mem_image.mp h
      exact e.1.property
  have ht := card_le_card hs
  rw [card_union_of_disjoint hn, card_image_of_injOn hb] at ht
  exact ⟨load, show full.card ≤ A.t by omega⟩

theorem color_of_covering {R : Finset V} {f : V → A.E} {I B J : Finset A.E}
    (h : A.Allowed univ R f I B J)
    (hc : (univ : Finset A.E) ⊆ (R.image f ∪ B) ∪ (I ∪ J)) :
    ∃ g : V → C, Proper A.G A.L A.M g ∧ Strong A.k g := by
  have hm := card_le_card hc
  rw [card_univ, A.counts.1] at hm
  have h₁ := card_union_le (R.image f ∪ B) (I ∪ J)
  have h₂ := card_union_le (R.image f) B
  have h₃ := card_union_le I J
  have h₄ : (R.image f).card ≤ R.card := card_image_le
  have h₅ := card_le_univ R
  have ht := h.total
  have he := h.extra
  have hb := A.counts.2
  have hr : R = univ := (card_eq_iff_eq_univ _).mp (by omega)
  have hi : (R.image f).card = R.card := by omega
  have hd : Disjoint (R.image f) B := card_union_eq_card_add_card.mp (by omega)
  have hsize : A.P.card ≤ B.card + A.t := by omega
  subst R
  have hj : Function.Injective f := fun x y hxy =>
    (card_image_iff.mp hi) (mem_univ x) (mem_univ y) hxy
  have hname : Set.InjOn A.name B := by
    intro e he' e' he'' hne
    apply A.marker_unique (h.base e he').1 (h.base e' he'').1
    exact Prod.ext hne ((h.base e he').2.trans (h.base e' he'').2.symm)
  exact ⟨fun v => A.name (f v), ⟨fun v => (h.listed v (mem_univ _)).2,
    fun u v => h.proper u (mem_univ _) v (mem_univ _)⟩,
    A.quota_of_slots f hj B hname hsize hd⟩

theorem color_of_transversal {l : List A.Vertex} (hl : A.face univ l)
    (ht : (l.map A.projectVertex).toFinset = univ) :
    ∃ g : V → C, Proper A.G A.L A.M g ∧ Strong A.k g := by
  obtain ⟨R, f, I, B, J, h, hu⟩ := hl
  apply A.color_of_covering h
  intro e he
  rw [← ht] at he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
  have hm := hu x hx
  rcases x with ⟨v, c⟩ | (c | c)
  · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl
      (mem_image.mpr ⟨v, hm.1, hm.2⟩))))
  · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inl hm)))
  · rcases hm with hB | hJ
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr hB)))
    · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inr hJ)))

theorem color_of_vanishing (h : A.family.diagram.Vanishing) :
    ∃ g : V → C, Proper A.G A.L A.M g ∧ Strong A.k g := by
  obtain ⟨_, hl, _, ht⟩ := A.family.transversal h
  exact A.color_of_transversal hl ht

end Data

def slots {V C : Type} [Fintype V] [Nonempty V] [DecidableEq C]
    (D k : ℕ) (G : SimpleGraph V) (L : V → Finset C) (M : V → V → C → C → Prop)
    (hk : 2 * D + 1 ≤ k) (hc : Cover G k L M) : Data V C :=
  let P := univ.biUnion L
  let s := (Fintype.card V + k - 1) / k
  let t := Fintype.card V - (s - 1) * k
  have hm : k ≤ P.card := by
    obtain ⟨v⟩ := ‹Nonempty V›
    have hs : L v ⊆ P := fun _ h => mem_biUnion.mpr ⟨v, mem_univ _, h⟩
    exact (hc.1 v).symm.trans_le (card_le_card hs)
  ⟨G, L, M, P, k, decide (k = 2 * D + 1 ∧ t + 2 ≤ s),
    card_pos.mp (by omega), by omega, hm, Fintype.card_pos⟩

def AlternatingTarget : Prop :=
  ∀ (D k : ℕ), 1 ≤ D → ∀ hk : 2 * D + 1 ≤ k,
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
  G.maxDegree ≤ D → ∀ (C : Type) [DecidableEq C] (L : V → Finset C)
    (M : V → V → C → C → Prop) (hc : Cover G k L M),
    (slots D k G L M hk hc).family.diagram.Vanishing

theorem strong_of_alternating (van : AlternatingTarget) :
    SpecGate.strongly_equitable_dp_coloring_2D_plus_1 := by
  intro D k hD hk V _ _ G _ hg C _ L M hc
  exact (slots D k G L M hk hc).color_of_vanishing (van D k hD hk V G hg C L M hc)

end EquitableDPAllD.Slots

end
