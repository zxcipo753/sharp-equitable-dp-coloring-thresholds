module

public import EquitableDPAllD.Copies

@[expose] public section

noncomputable section

namespace EquitableDPAllD.Oriented

open Finset Filling

variable {I : Type} [DecidableEq I] [Fintype I]

def slice (t : List I) : Chains I →ₗ[ℝ] Chains I where
  toFun z l := z (t ++ l)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq I] [Fintype I] in
theorem slice_cons (x : I) (t : List I) (z : Chains I) :
    slice (x :: t) z = slice t (front x z) := rfl

omit [DecidableEq I] [Fintype I] in
theorem slice_alt (t : List I) {z : Chains I} (ha : Alternates z) :
    Alternates (slice t z) := by
  intro l i j r
  change z (t ++ (l ++ i :: j :: r)) = -z (t ++ (l ++ j :: i :: r))
  rw [← List.append_assoc, ← List.append_assoc]
  exact ha _ _ _ _

omit [DecidableEq I] in
theorem slice_cycle (t : List I) {z : Chains I} (ha : Alternates z) (hd : boundary I z = 0) :
    boundary I (slice t z) = 0 := by
  induction t generalizing z with
  | nil => exact hd
  | cons x t ih =>
    rw [slice_cons]
    exact ih (prepend ha x) (by rw [front_boundary ha, hd, map_zero, neg_zero])

omit [DecidableEq I] [Fintype I] in
theorem slice_front {z : Chains I} (ha : Alternates z) (i : I) (t : List I)
    (h : slice t z = 0) : slice t (front i z) = 0 := by
  induction t generalizing z with
  | nil => change z = 0 at h; rw [h, map_zero, map_zero]
  | cons x t ih =>
    rw [slice_cons] at h ⊢
    rw [front_anti ha x i, map_neg, ih (z := front x z) (prepend ha x) h, neg_zero]

omit [DecidableEq I] [Fintype I] in
theorem move_zero {z : Chains I} (ha : Alternates z) {p r : List I} {i : I}
    (h : z (i :: (p ++ r)) = 0) : z (p ++ i :: r) = 0 := by
  induction p generalizing z with
  | nil => exact h
  | cons x p ih =>
    have he : z (i :: x :: (p ++ r)) = -z (x :: i :: (p ++ r)) := ha [] _ _ _
    rw [List.cons_append, he, neg_eq_zero] at h
    exact ih (z := front x z) (prepend ha x) h

omit [Fintype I] in
theorem slice_zero {z : Chains I} (ha : Alternates z) {t : List I} (ht : t.Nodup)
    (h : slice t z = 0) {l : List I} (hs : t.toFinset ⊆ l.toFinset) : z l = 0 := by
  induction t generalizing l z with
  | nil => exact congrFun h l
  | cons i t ih =>
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp ht
    obtain ⟨p, r, rfl⟩ := List.append_of_mem
      (List.mem_toFinset.mp (hs (List.mem_toFinset.mpr List.mem_cons_self)))
    apply move_zero ha
    apply ih (z := front i z) (prepend ha i) hn h
    intro x hx
    have hx' := List.mem_toFinset.mp (hs (List.mem_toFinset.mpr
      (List.mem_cons_of_mem i (List.mem_toFinset.mp hx))))
    have he : x ≠ i := fun e => hi (e ▸ List.mem_toFinset.mp hx)
    simpa [he] using hx'

-- Lift a boundary in a slice. All lifted terms contain the prescribed
-- vertices, and consecutive insertions account for their signs.
theorem slice_lift {z : Chains I} (ha : Alternates z) (t : List I) (ht : t.Nodup)
    (hd : ∀ l, z l ≠ 0 → Disjoint t.toFinset l.toFinset) :
    ∃ y : Chains I, Alternates y ∧ slice t (boundary I y) = boundary I z ∧
      ∀ l, y l ≠ 0 → ∃ r : List I, z r ≠ 0 ∧ l.length = t.length + r.length ∧
        l.toFinset = t.toFinset ∪ r.toFinset := by
  induction t with
  | nil =>
    refine ⟨z, ha, rfl, fun l hl => ⟨l, hl, ?_, ?_⟩⟩ <;> simp
  | cons i t ih =>
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp ht
    have hd' : ∀ l, z l ≠ 0 → Disjoint t.toFinset l.toFinset := by
      intro l hl
      apply Disjoint.mono_left _ (hd l hl)
      rw [List.toFinset_cons]
      exact subset_insert _ _
    obtain ⟨w, hw, hb, hs⟩ := ih hn hd'
    have he : front i w = 0 := by
      ext l
      change w (i :: l) = 0
      by_contra h
      obtain ⟨r, hr, _, he'⟩ := hs _ h
      have hm : i ∈ (i :: l).toFinset := by simp
      rw [he'] at hm
      rcases mem_union.mp hm with hm | hm
      · exact hi (List.mem_toFinset.mp hm)
      exact disjoint_left.mp (hd r hr) (by simp) hm
    refine ⟨-cone i w, ?_, ?_, ?_⟩
    · intro l x y r
      simp only [Pi.neg_apply, cone_alt i hw l x y r]
    · have he' := front_boundary (cone_alt i hw) i
      rw [front_cone, ite_eq_left rfl, he, map_zero, sub_zero] at he'
      rw [slice_cons, map_neg, map_neg, ← he', hb]
    · intro l hl
      have hl' : cone i w l ≠ 0 := fun h => hl (by simp [h])
      obtain ⟨s, hs', hn', he'⟩ := cone_support i hl'
      obtain ⟨r, hr, h₁, h₂⟩ := hs s hs'
      refine ⟨r, hr, by simp only [List.length_cons]; omega, ?_⟩
      rw [he', h₂, List.toFinset_cons, insert_union]

structure Join (K X : Faces I) (D : Finset I) (j : ℕ) : Prop where
  hered : ∀ s t, s ⊆ t → X t → X s
  realPart : ∀ s, X s → K (s \ D)
  separate : ∀ s, K s → Disjoint D s
  combine : ∀ s r, X s → K r → X ((s ∩ D) ∪ r)
  cap : ∀ s, X s → (s ∩ D).card ≤ j
  coneVertex : ∃ i, ∀ s, X s → (s ∩ D).card < j → X (insert i s)

variable {K X : Faces I} {D : Finset I} {j n : ℕ}

omit [Fintype I] in
theorem top_part (h : Join K X D j) {t : List I} (ht : t.Nodup)
    (hs : t.toFinset ⊆ D) (hc : t.length = j) {z : Chains I} (hz : Supported X n z) :
    Supported K (n - j) (slice t z) := by
  refine ⟨slice_alt t hz.1, ?_⟩
  intro l hl
  change z (t ++ l) ≠ 0 at hl
  obtain ⟨hn, hx⟩ := hz.2 _ hl
  rw [List.length_append] at hn
  have hv : t.toFinset = (t ++ l).toFinset ∩ D := by
    apply eq_of_subset_of_card_le
    · rw [List.toFinset_append]
      exact subset_inter subset_union_left hs
    · rw [List.toFinset_card_of_nodup ht, hc]
      exact h.cap _ hx
  have hd := List.disjoint_of_nodup_append (Choices.nonzero_nodup hz.1 hl)
  have he : (t ++ l).toFinset \ D = l.toFinset := by
    ext a
    constructor
    · intro ha
      obtain ⟨h₁, h₂⟩ := mem_sdiff.mp ha
      rw [List.toFinset_append] at h₁
      exact (mem_union.mp h₁).resolve_left (fun h' => h₂ (hs h'))
    · intro ha
      have ht' : a ∈ (t ++ l).toFinset := by rw [List.toFinset_append]; exact mem_union_right _ ha
      refine mem_sdiff.mpr ⟨ht', fun had => ?_⟩
      have hi : a ∈ t.toFinset := by rw [hv]; exact mem_inter.mpr ⟨ht', had⟩
      exact hd (List.mem_toFinset.mp hi) (List.mem_toFinset.mp ha)
  exact ⟨by omega, he ▸ h.realPart _ hx⟩

theorem lift_one (h : Join K X D j) (S : Finset I) (hs : S ⊆ D) (hj : S.card = j)
    {z : Chains I} (hz : Supported X n z)
    (fill : X S → j ≤ n → ∃ w, Supported K (n - j + 1) w ∧
        boundary I w = slice S.toList z) :
    ∃ y : Chains I, Supported X (n + 1) y ∧
      slice S.toList (boundary I y) = slice S.toList z ∧
      ∀ l, boundary I y l ≠ 0 → (l.toFinset ∩ D).card = j → l.toFinset ∩ D = S := by
  by_cases he : slice S.toList z = 0
  · refine ⟨0, (layer X (n + 1)).zero_mem, ?_, ?_⟩
    · rw [map_zero, map_zero, he]
    · simp
  obtain ⟨l, hl⟩ := Function.ne_iff.mp he
  have hl' := hz.2 (S.toList ++ l) hl
  have hx : X S := h.hered S (S.toList ++ l).toFinset
    (by rw [List.toFinset_append, toList_toFinset]; exact subset_union_left) hl'.2
  have hle : j ≤ n := by
    have hn := hl'.1
    rw [List.length_append, length_toList, hj] at hn
    omega
  obtain ⟨w, hw, hd⟩ := fill hx hle
  have hs' : ∀ t, w t ≠ 0 → Disjoint S.toList.toFinset t.toFinset := by
    intro t ht
    rw [toList_toFinset]
    exact Disjoint.mono_left hs (h.separate _ (hw.2 _ ht).2)
  obtain ⟨y, ha, hb, hp⟩ := slice_lift hw.1 S.toList S.nodup_toList hs'
  refine ⟨y, ⟨ha, ?_⟩, hb.trans hd, ?_⟩
  · intro t ht
    obtain ⟨r, hr, h₁, h₂⟩ := hp _ ht
    obtain ⟨h₃, h₄⟩ := hw.2 _ hr
    rw [length_toList, hj] at h₁
    rw [h₂, toList_toFinset]
    have hh := h.combine S _ hx h₄
    rw [inter_eq_left.mpr hs] at hh
    exact ⟨by omega, hh⟩
  · intro t ht hcard
    change (∑ i : I, y (i :: t)) ≠ 0 at ht
    obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero ht
    obtain ⟨r, hr, _, h₁⟩ := hp _ hi
    rw [toList_toFinset] at h₁
    have hd' := h.separate _ (hw.2 _ hr).2
    refine eq_of_subset_of_card_le ?_ (by omega)
    intro a hat
    obtain ⟨ha', haD⟩ := mem_inter.mp hat
    have hm : a ∈ (i :: t).toFinset := by rw [List.toFinset_cons]; exact mem_insert_of_mem ha'
    rw [h₁] at hm
    exact (mem_union.mp hm).resolve_right (disjoint_left.mp hd' haD)

theorem join_fill (h : Join K X D j) {z : Chains I} (hz : Supported X n z)
    (hc : boundary I z = 0)
    (fill : ∀ S ⊆ D, S.card = j → X S → j ≤ n →
      ∃ w, Supported K (n - j + 1) w ∧ boundary I w = slice S.toList z) :
    ∃ y, Supported X (n + 1) y ∧ boundary I y = z := by
  let P := powersetCard j D
  have lifts : ∀ S : P, ∃ y : Chains I, Supported X (n + 1) y ∧
      slice S.val.toList (boundary I y) = slice S.val.toList z ∧
      ∀ l, boundary I y l ≠ 0 → (l.toFinset ∩ D).card = j → l.toFinset ∩ D = S.val := by
    intro S
    obtain ⟨hs, hj⟩ := mem_powersetCard.mp S.property
    exact lift_one h _ hs hj hz (fill _ hs hj)
  choose Y hY hslice honly using lifts
  let y := ∑ S : P, Y S
  have hy : Supported X (n + 1) y := (layer X (n + 1)).sum_mem (fun S _ => hY S)
  let r := z - boundary I y
  have hr : Supported X n r := supported_sub hz (supported_boundary h.hered hy)
  have hd : boundary I r = 0 := by
    unfold r
    rw [map_sub, hc, boundary_squared hy.1, sub_zero]
  have hsmall : ∀ l : List I, r l ≠ 0 → (l.toFinset ∩ D).card < j := by
    intro l hl
    have hle := h.cap _ (hr.2 _ hl).2
    by_contra hn
    have he : (l.toFinset ∩ D).card = j := by omega
    let S : ↥P := ⟨l.toFinset ∩ D, mem_powersetCard.mpr ⟨inter_subset_right, he⟩⟩
    have h₁ : slice S.val.toList (z - boundary I (Y S)) = 0 := by
      rw [map_sub, hslice S, sub_self]
    have h₂ := slice_zero (supported_sub hz (supported_boundary h.hered (hY S))).1
      S.val.nodup_toList h₁ (l := l) (by rw [toList_toFinset]; exact inter_subset_left)
    have h₃ : boundary I y l = boundary I (Y S) l := by
      unfold y
      rw [map_sum, Finset.sum_apply, sum_eq_single S]
      · intro T _ ht
        by_contra h'
        exact ht (Subtype.ext (honly T _ h' he).symm)
      · exact fun h' => (h' (mem_univ _)).elim
    apply hl
    unfold r
    rw [Pi.sub_apply, h₃]
    exact h₂
  obtain ⟨i, hi⟩ := h.coneVertex
  have hcone : Supported X (n + 1) (cone i r) := by
    refine ⟨cone_alt i hr.1, ?_⟩
    intro l hl
    obtain ⟨t, ht, hn, he⟩ := cone_support i hl
    rw [hn, (hr.2 _ ht).1, he]
    exact ⟨rfl, hi _ (hr.2 _ ht).2 (hsmall _ ht)⟩
  refine ⟨cone i r + y, (layer X (n + 1)).add_mem hcone hy, ?_⟩
  rw [map_add, cone_identity, hd, map_zero, sub_zero]
  exact sub_add_cancel _ _

end EquitableDPAllD.Oriented

end
