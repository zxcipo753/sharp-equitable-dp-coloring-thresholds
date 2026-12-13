module

public import EquitableDPAllD.FixedRows

@[expose] public section

noncomputable section

namespace EquitableDPAllD.Choices

open Oriented Finset Filling

variable {I V C : Type} [DecidableEq I] [Fintype I] [DecidableEq V] [Fintype V]
    [DecidableEq C] {row : I → V} {name : I → C} {W A T : Finset I}
    {B : Finset (I × I)} {G : SimpleGraph V} [DecidableRel G.Adj]

def after (T : Finset I) (B : Finset (I × I)) (x : I) :=
  T.filter fun i => i ≠ x ∧ (x, i) ∉ B

omit [Fintype I] in
theorem supported_after {x : I} {q : ℕ} {z : Chains I}
    (hz : Supported (complex T B) (q + 1) z) :
    Supported (complex (after T B x) B) q (front x z) := by
  refine ⟨prepend hz.1 x, ?_⟩
  intro t ht
  change z (x :: t) ≠ 0 at ht
  obtain ⟨hc, hs⟩ := hz.2 _ ht
  have hn := free_of_front hz ht
  rw [List.toFinset_cons] at hs
  have h := hered T B t.toFinset _ (subset_insert _ _) hs
  refine ⟨Nat.succ.inj hc, ?_, h.2⟩
  intro i hi
  have he := hn i (List.mem_toFinset.mp hi)
  exact mem_filter.mpr ⟨h.1 hi, fun e => he (Or.inl e.symm), fun e => he (Or.inr e)⟩

omit [Fintype I] in
theorem insert_after {x : I} (hx : x ∈ T) (hb : Sym B) (hl : Loopless B)
    {s : Finset I} (hs : complex (after T B x) B s) : complex T B (insert x s) := by
  refine ⟨insert_subset hx (fun _ h => (mem_filter.mp (hs.1 h)).1), ?_⟩
  intro i hi j hj he
  rcases mem_insert.mp hi with rfl | hi'
  · rcases mem_insert.mp hj with rfl | hj'
    · exact hl _ he
    · exact (mem_filter.mp (hs.1 hj')).2.2 he
  · rcases mem_insert.mp hj with rfl | hj'
    · exact (mem_filter.mp (hs.1 hi')).2.2 (hb _ _ he)
    · exact hs.2 i hi' j hj' he

omit [Fintype I] in
theorem avoid {x : I} {n : ℕ} {z : Chains I} (hz : Supported (complex T B) n z)
    (he : front x z = 0) : Supported (complex (T.erase x) B) n z := by
  refine ⟨hz.1, fun l hl => ⟨(hz.2 _ hl).1, ?_, (hz.2 _ hl).2.2⟩⟩
  intro i hi
  exact mem_erase.mpr ⟨fun h => hl (front_zero hz.1 he l
    (List.mem_toFinset.mp (h ▸ hi))), (hz.2 _ hl).2.1 hi⟩

theorem erase_vertex {x : I} (hx : x ∈ T) (hb : Sym B) (hl : Loopless B) {q : ℕ}
    (easy : ExactAt (complex (T.erase x) B) q)
    (link : ∀ j, q = j + 1 → ExactAt (complex (after T B x) B) j) :
    ExactAt (complex T B) q := by
  have lift : ∀ n z, Supported (complex (T.erase x) B) n z → Supported (complex T B) n z := by
    rintro n z ⟨ha, hs⟩
    exact ⟨ha, fun l h => ⟨(hs _ h).1, (hs _ h).2.1.trans (erase_subset _ _), (hs _ h).2.2⟩⟩
  intro z hz hc
  cases q with
  | zero =>
    have he : front x z = 0 := by
      ext l
      change z (x :: l) = 0
      by_contra h
      have hn := (hz.2 _ h).1
      simp at hn
    obtain ⟨w, hw, hd⟩ := easy z (avoid hz he) hc
    exact ⟨w, lift _ _ hw, hd⟩
  | succ j =>
    have hf : boundary I (front x z) = 0 := by rw [front_boundary hz.1, hc, map_zero, neg_zero]
    obtain ⟨w, hw, hd⟩ := link j rfl _ (supported_after hz) hf
    have hn : front x w = 0 := by
      ext l
      change w (x :: l) = 0
      by_contra he
      exact (mem_filter.mp ((hw.2 _ he).2.1 (show x ∈ (x :: l).toFinset by simp))).2.1 rfl
    have ha : Supported (complex T B) (j + 1 + 1) (cone x w) :=
      supported_cone x hw (fun _ h => insert_after hx hb hl h)
    have hs : Supported (complex T B) (j + 1) (z + boundary I (cone x w)) :=
      (layer _ _).add_mem hz (supported_boundary (hered _ _) ha)
    have he : front x (z + boundary I (cone x w)) = 0 := by
      rw [map_add, cone_identity, map_sub, hn, hd, front_cone, ite_eq_left rfl,
        show front x (front x z) = 0 by
          ext t
          exact duplicate hz.1 x (x :: t) List.mem_cons_self,
        map_zero, sub_zero, zero_sub, add_neg_cancel]
    have hcycle : boundary I (z + boundary I (cone x w)) = 0 := by
      rw [map_add, hc, boundary_squared ha.1, add_zero]
    obtain ⟨u, hu, hu'⟩ := easy _ (avoid hs he) hcycle
    exact ⟨u - cone x w, supported_sub (lift _ _ hu) ha,
      by rw [map_sub, hu', add_sub_cancel_right]⟩

omit [Fintype I] [DecidableEq V] [Fintype V] [DecidableEq C] in
theorem erase_twin (hp : Pool row name W B A T) {x y : I}
    (hy : y ∈ T) (hne : x ≠ y) (hr : row x = row y) (hn : name x = name y) :
    Pool row name W B A (T.erase x) := by
  refine ⟨hp.partialFace, (erase_subset _ _).trans hp.sub,
    fun i hi => hp.legal i (mem_of_mem_erase hi), ?_⟩
  intro i hi h
  obtain ⟨j, hj, he, hn'⟩ := hp.represents _ hi h
  by_cases h' : j = x
  · subst j
    exact ⟨y, mem_erase.mpr ⟨hne.symm, hy⟩, hr.symm.trans he, hn.symm.trans hn'⟩
  · exact ⟨j, mem_erase.mpr ⟨h', hj⟩, he, hn'⟩

omit [Fintype I] [DecidableEq V] [Fintype V] [DecidableEq C] [DecidableRel G.Adj] in
theorem add_fixed (h : Copies G row name W B) (hp : Pool row name W B A T)
    {x : I} (hx : x ∈ T) : Pool row name W B (insert x A) (after T B x) := by
  have hx' := hp.sub hx
  have hs : complex W B (insert x A) := by
    apply insert_after hx' h.sym h.loop
    refine ⟨?_, hp.partialFace.2⟩
    intro i hi
    have he := hp.legal x hx i hi
    exact mem_filter.mpr ⟨hp.partialFace.1 hi, fun e => he.1 (congrArg row e),
      fun e => he.2 (h.sym _ _ e)⟩
  refine ⟨hs, (filter_subset _ _).trans hp.sub, ?_, ?_⟩
  · intro i hi j hj
    obtain ⟨hi', hn, hb⟩ := mem_filter.mp hi
    rcases mem_insert.mp hj with rfl | hj
    · exact ⟨fun e => hb (h.same _ hx' _ (hp.sub hi') hn.symm e), hb⟩
    · exact hp.legal i hi' j hj
  · intro i hi hi'
    obtain ⟨j, hj, he, hn⟩ := hp.represents i hi (fun k hk => hi' k (mem_insert_of_mem hk))
    obtain ⟨hr, hb⟩ := hi' x (mem_insert_self _ _)
    have hne : row x ≠ row j := fun e => hr (e.trans he)
    refine ⟨j, mem_filter.mpr ⟨hj, fun e => hne (congrArg row e.symm), ?_⟩, he, hn⟩
    exact fun e => hb (h.sym _ _ (h.twin _ (hp.sub hj) _ hi _ hx' he hn hne (h.sym _ _ e)))

omit [Fintype I] [DecidableEq I] in
theorem residual_model (h : Copies G row name W B) (hp : Pool row name W B A T)
    (ht : Distinct row name T) {D r : ℕ} (hd : G.maxDegree ≤ D)
    (hl : ∀ v, r ≤ (choices row name W v).card) (ha : A.card < Fintype.card V) :
    ∃ f : I → ↥(remaining row A), Board (G.comap Subtype.val) f T B ∧
    Nonempty (Loss (G.comap Subtype.val) f T D r A.card) := by
  classical
  have hc := remaining_card h hp.partialFace
  have hne : Nonempty ↥(remaining row A) := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v⟩ := hne
  let f : I → ↥(remaining row A) := fun i => if hi : i ∈ T then ⟨row i, assigned_row hp hi⟩ else v
  have hf : ∀ i ∈ T, (f i).val = row i := by
    intro i hi
    simp [f, hi]
  exact ⟨f, induced_board h hp ht f hf, ⟨induced_loss h hp f hf hd hl⟩⟩

theorem link_vanishing (h : Copies G row name W B) (hp : Pool row name W B A T)
    (ht : Distinct row name T) {D r q u α δ : ℕ} (hd : G.maxDegree ≤ D)
    (hl : ∀ v, r ≤ (choices row name W v).card) (hm : Fintype.card V = A.card + q + u)
    (inputs : Endpoint.Inputs D r A.card q u α δ) :
    ExactAt (complex T B) q := by
  have hv := inputs.vacancies
  obtain ⟨f, hb, ⟨loss⟩⟩ := residual_model h hp ht hd hl (by omega)
  exact endpoint_vanishing hb loss (by rw [remaining_card h hp.partialFace]; omega) inputs

def faceLink (K : Faces I) (A : Finset I) : Faces I :=
  fun S => Disjoint A S ∧ K (A ∪ S)

-- The link is literally the complex of the assignments still available.
-- No separate model of the remaining lists has to be supplied.
omit [Fintype I] [DecidableEq V] [Fintype V] [DecidableEq C] [DecidableRel G.Adj] in
theorem face_link_pool (h : Copies G row name W B) (ha : complex W B A) :
    ∃ T, Pool row name W B A T ∧ faceLink (complex W B) A = complex T B := by
  classical
  let S := W.filter (Good row B A)
  have hs : S ⊆ W := filter_subset _ _
  have hg : ∀ i ∈ S, Good row B A i := fun _ hi => (mem_filter.mp hi).2
  refine ⟨S, ⟨ha, hs, hg, fun i hi he => ⟨i, mem_filter.mpr ⟨hi, he⟩, rfl, rfl⟩⟩, ?_⟩
  funext U
  apply propext
  constructor
  · rintro ⟨hd, hu, hb⟩
    refine ⟨?_, fun i hi j hj => hb i (mem_union_right _ hi) j (mem_union_right _ hj)⟩
    intro i hi
    have hwi := hu (mem_union_right _ hi)
    refine mem_filter.mpr ⟨hwi, ?_⟩
    intro j hj
    have he := hb j (mem_union_left _ hj) i (mem_union_right _ hi)
    have hne : j ≠ i := fun e => disjoint_left.mp hd hj (e.symm ▸ hi)
    exact ⟨fun hr => he (h.same j (ha.1 hj) i hwi hne hr), he⟩
  · rintro ⟨hu, hb⟩
    refine ⟨disjoint_left.mpr (fun i hi hi' => (hg i (hu hi') i hi).1 rfl),
      union_subset ha.1 (hu.trans hs), ?_⟩
    intro i hi j hj
    rcases mem_union.mp hi with hi | hi <;> rcases mem_union.mp hj with hj | hj
    · exact ha.2 i hi j hj
    · exact (hg j (hu hj) i hi).2
    · exact fun e => (hg i (hu hi) j hj).2 (h.sym i j e)
    · exact hb i hi j hj

end EquitableDPAllD.Choices

end
