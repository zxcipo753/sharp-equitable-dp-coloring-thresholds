module

public import EquitableDPAllD.OrientedChains

@[expose] public section

noncomputable section

namespace EquitableDPAllD.Oriented

open Filling Finset

variable {I : Type} [DecidableEq I]

-- Left exterior multiplication by one vertex.
def wedge (x : I) : List I → Chains I → ℝ
  | [], _ => 0
  | i :: l, z => (if i = x then z l else 0) - wedge x l (front i z)

def cone (x : I) : Chains I →ₗ[ℝ] Chains I where
  toFun z l := wedge x l z
  map_add' z w := by
    ext l
    change wedge x l (z + w) = wedge x l z + wedge x l w
    induction l generalizing z w with
    | nil => simp [wedge]
    | cons a t ih =>
      simp only [wedge, map_add, ih, Pi.add_apply]
      split <;> ring
  map_smul' a z := by
    ext l
    change wedge x l (a • z) = a * wedge x l z
    induction l generalizing z with
    | nil => simp [wedge]
    | cons b t ih =>
      simp only [wedge, map_smul, ih, Pi.smul_apply, smul_eq_mul]
      split <;> ring

theorem cone_cons (x i : I) (z : Chains I) (t : List I) :
    cone x z (i :: t) = (if i = x then z t else 0) - cone x (front i z) t := rfl

theorem front_cone (x i : I) (z : Chains I) :
    front i (cone x z) = (if i = x then z else 0) - cone x (front i z) := by
  ext l
  change cone x z (i :: l) = ((if i = x then z else 0) - cone x (front i z)) l
  rw [cone_cons, Pi.sub_apply]
  split <;> rfl

omit [DecidableEq I] in
theorem front_anti {z : Chains I} (hz : Alternates z) (x y : I) :
    front x (front y z) = -front y (front x z) :=
  funext fun t => hz [] y x t

theorem cone_alt (x : I) {z : Chains I} (hz : Alternates z) : Alternates (cone x z) := by
  intro l i j t
  induction l generalizing z with
  | nil =>
    simp only [List.nil_append, cone_cons]
    change (if i = x then z (j :: t) else 0) -
        ((if j = x then z (i :: t) else 0) - cone x (front j (front i z)) t) =
      -((if j = x then z (i :: t) else 0) -
        ((if i = x then z (j :: t) else 0) - cone x (front i (front j z)) t))
    rw [front_anti hz j i, map_neg, Pi.neg_apply]
    ring
  | cons b l ih =>
    rw [List.cons_append, List.cons_append, cone_cons, cone_cons, hz l i j t,
      ih (z := front b z) (prepend hz b)]
    split <;> ring

theorem cone_support (x : I) {z : Chains I} {t : List I} (h : cone x z t ≠ 0) :
    ∃ r : List I, z r ≠ 0 ∧ t.length = r.length + 1 ∧ t.toFinset = insert x r.toFinset := by
  induction t generalizing z with
  | nil => exact (h rfl).elim
  | cons a t ih =>
    rw [cone_cons] at h
    by_cases he : cone x (front a z) t = 0
    · rw [he, sub_zero] at h
      by_cases ha : a = x
      · rw [ite_eq_left ha] at h
        exact ⟨t, h, rfl, by rw [ha, List.toFinset_cons]⟩
      · exact (h (ite_eq_right ha)).elim
    · obtain ⟨r, hr, hn, hs⟩ := ih he
      exact ⟨a :: r, hr, congrArg Nat.succ hn, by
        rw [List.toFinset_cons, List.toFinset_cons, hs, insert_comm]⟩

omit [DecidableEq I] in
theorem front_zero {x : I} {z : Chains I} (ha : Alternates z) (h : front x z = 0)
    (l : List I) (hx : x ∈ l) : z l = 0 := by
  induction l generalizing z with
  | nil => simp at hx
  | cons y l ih =>
    rcases List.mem_cons.mp hx with he | he
    · subst y
      exact congrFun h l
    · have ht : front x (front y z) = 0 := by rw [front_anti ha, h, map_zero, neg_zero]
      exact ih (prepend ha y) ht he

variable [Fintype I]

omit [DecidableEq I] in
theorem sum_front (z : Chains I) : (∑ i, front i z) = boundary I z := by
  ext l
  exact Finset.sum_apply l univ (fun i => front i z)

theorem cone_identity (x : I) (z : Chains I) :
    boundary I (cone x z) = z - cone x (boundary I z) := by
  rw [← sum_front]
  simp only [front_cone, sum_sub_distrib, Fintype.sum_ite_eq', ← map_sum, sum_front]

omit [DecidableEq I] in
theorem front_boundary {z : Chains I} (hz : Alternates z) (x : I) :
    boundary I (front x z) = -front x (boundary I z) := by
  rw [← sum_front, ← sum_front, map_sum, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => front_anti hz i x

-- Families of faces are predicates on finite sets. No vertex ordering
-- assumptions occur in a homology statement.
abbrev Faces (I : Type) := Finset I → Prop

def Supported (K : Faces I) (n : ℕ) (z : Chains I) : Prop :=
  Alternates z ∧ ∀ t, z t ≠ 0 → t.length = n ∧ K t.toFinset

def ExactAt (K : Faces I) (n : ℕ) : Prop :=
  ∀ z : Chains I, Supported K n z → boundary I z = 0 →
    ∃ w : Chains I, Supported K (n + 1) w ∧ boundary I w = z

omit [Fintype I] in
theorem supported_cone {K K' : Faces I} {n : ℕ} {z : Chains I} (x : I)
    (hz : Supported K n z) (hc : ∀ s, K s → K' (insert x s)) :
    Supported K' (n + 1) (cone x z) := by
  refine ⟨cone_alt x hz.1, ?_⟩
  intro t ht
  obtain ⟨r, hr, hn, hs⟩ := cone_support x ht
  obtain ⟨he, hk⟩ := hz.2 r hr
  exact ⟨by omega, hs.symm ▸ hc _ hk⟩

theorem exact_cone {K : Faces I} (n : ℕ) (x : I) (h : ∀ s, K s → K (insert x s)) :
    ExactAt K n := by
  intro z hz hc
  exact ⟨cone x z, supported_cone x hz h, by rw [cone_identity, hc, map_zero, sub_zero]⟩

def removePair (K : Faces I) (x y : I) : Faces I :=
  fun s => K s ∧ ¬ (x ∈ s ∧ y ∈ s)

def pairLink (K : Faces I) (x y : I) : Faces I :=
  fun s => x ∉ s ∧ y ∉ s ∧ K (insert x (insert y s))

omit [Fintype I] in
theorem reduce_zero {K : Faces I} {x y : I} {n : ℕ} {z : Chains I}
    (h : Supported (removePair K x y) n z) : front y (front x z) = 0 := by
  ext l
  change z (x :: y :: l) = 0
  by_contra hn
  exact (h.2 _ hn).2.2 (by simp)

omit [Fintype I] in
theorem reduce_cycle {K : Faces I} {x y : I} {n : ℕ} {w : Chains I}
    (h : Supported K (n + 1 + 1) w) :
    Supported (pairLink K x y) n (front y (front x w)) := by
  refine ⟨prepend (prepend h.1 x) y, ?_⟩
  intro l hl
  change w (x :: y :: l) ≠ 0 at hl
  obtain ⟨hc, he⟩ := h.2 _ hl
  simp only [List.length_cons, List.toFinset_cons] at hc he
  exact ⟨by omega, fun hx => hl (duplicate h.1 x (y :: l)
    (List.mem_cons.mpr (Or.inr (List.mem_toFinset.mp hx)))),
    fun hy => hl (duplicate (prepend h.1 x) y l (List.mem_toFinset.mp hy)), he⟩

omit [Fintype I] in
theorem lift_pair {K : Faces I} {x y : I} (hxy : x ≠ y) {n : ℕ} {v : Chains I}
    (hv : Supported (pairLink K x y) n v) :
    front y (front x (cone x (cone y v))) = v := by
  have hx : front x v = 0 := by
    ext l
    change v (x :: l) = 0
    by_contra h
    exact (hv.2 _ h).2.1 (by simp)
  have hy : front y v = 0 := by
    ext l
    change v (y :: l) = 0
    by_contra h
    exact (hv.2 _ h).2.2.1 (by simp)
  simp only [front_cone, ite_true, ite_eq_right hxy, hx, hy, map_zero, sub_zero]

omit [DecidableEq I] [Fintype I] in
theorem two_front_zero {x y : I} (hxy : x ≠ y) {w : Chains I}
    (hw : Alternates w) (he : front y (front x w) = 0)
    (l : List I) (hx : x ∈ l) (hy : y ∈ l) : w l = 0 := by
  induction l generalizing w with
  | nil => simp at hx
  | cons i l ih =>
    rcases List.mem_cons.mp hx with hxi | hxl
    · subst hxi
      exact front_zero (prepend hw x) he l ((List.mem_cons.mp hy).resolve_left hxy.symm)
    · rcases List.mem_cons.mp hy with hyi | hyl
      · subst hyi
        have hf : front x (front y w) = 0 := by rw [front_anti hw, he, neg_zero]
        exact front_zero (prepend hw y) hf l hxl
      · have hf : front y (front x (front i w)) = 0 := by
          rw [front_anti hw x i, map_neg, front_anti (z := front x w) (prepend hw x) y i,
            he, map_zero, neg_zero, neg_zero]
        exact ih (w := front i w) (prepend hw i) hf hxl hyl

omit [Fintype I] in
theorem restore_pair {K : Faces I} {x y : I} (hxy : x ≠ y) {n : ℕ} {w : Chains I}
    (hw : Supported K n w) (he : front y (front x w) = 0) :
    Supported (removePair K x y) n w := by
  refine ⟨hw.1, fun t ht => ⟨(hw.2 t ht).1, (hw.2 t ht).2, ?_⟩⟩
  rintro ⟨hx, hy⟩
  exact ht (two_front_zero hxy hw.1 he t (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy))

theorem supported_boundary {K : Faces I} {n : ℕ} {w : Chains I}
    (hered : ∀ s t, s ⊆ t → K t → K s) (hw : Supported K (n + 1) w) :
    Supported K n (boundary I w) := by
  constructor
  · intro l x y r
    change (∑ i : I, w (i :: (l ++ x :: y :: r))) = -∑ i : I, w (i :: (l ++ y :: x :: r))
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => hw.1 (i :: l) x y r
  · intro t ht
    change (∑ i : I, w (i :: t)) ≠ 0 at ht
    obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero ht
    obtain ⟨hn, hs⟩ := hw.2 _ hi
    rw [List.toFinset_cons] at hs
    exact ⟨Nat.succ.inj hn, hered _ _ (subset_insert _ _) hs⟩

omit [Fintype I] in
theorem supported_sub {K : Faces I} {n : ℕ} {w v : Chains I}
    (hw : Supported K n w) (hv : Supported K n v) : Supported K n (w - v) := by
  constructor
  · intro l x y r
    simp only [Pi.sub_apply, hw.1 l x y r, hv.1 l x y r]
    ring
  · intro l h
    by_cases he : w l = 0
    · exact hv.2 l (fun e => h (by simp [e, he]))
    · exact hw.2 l he

-- The quotient map is the double contraction at x,y. Its section on
-- chains is exterior multiplication in the reverse operator order.
theorem relax_pair {K : Faces I} {x y : I} (hxy : x ≠ y)
    (hered : ∀ s t, s ⊆ t → K t → K s) {n : ℕ} (easy : ExactAt K n)
    (link : ∀ j, n = j + 1 → ExactAt (pairLink K x y) j) :
    ExactAt (removePair K x y) n := by
  intro z hz hcycle
  obtain ⟨w, hw, he⟩ := easy z
    ⟨hz.1, fun t ht => ⟨(hz.2 t ht).1, (hz.2 t ht).2.1⟩⟩ hcycle
  cases n with
  | zero =>
    refine ⟨w, restore_pair hxy hw ?_, he⟩
    ext l
    change w (x :: y :: l) = 0
    by_contra hn
    have hh := (hw.2 _ hn).1
    simp at hh
  | succ j =>
    have hc : boundary I (front y (front x w)) = 0 := by
      rw [front_boundary (z := front x w) (prepend hw.1 x), front_boundary hw.1,
        map_neg, neg_neg, he, reduce_zero hz]
    obtain ⟨t, ht, hd⟩ := link j rfl _ (reduce_cycle hw) hc
    let b := cone x (cone y t)
    have hb : Supported K (j + 1 + 1 + 1) b := by
      have h₁ : Supported (fun s => K (insert x s)) (j + 1 + 1) (cone y t) :=
        supported_cone y ht fun _ h => h.2.2
      exact supported_cone x h₁ fun _ h => h
    have hf : front y (front x (boundary I b)) = front y (front x w) := by
      have h₁ := front_boundary (z := front x b) (prepend hb.1 x) y
      rw [front_boundary hb.1, map_neg, neg_neg] at h₁
      rw [← h₁, show front y (front x b) = t from lift_pair hxy ht, hd]
    refine ⟨w - boundary I b, restore_pair hxy
      (supported_sub hw (supported_boundary hered hb)) ?_, ?_⟩
    · rw [map_sub, map_sub, hf, sub_self]
    · rw [map_sub, he, boundary_squared hb.1, sub_zero]

end EquitableDPAllD.Oriented

end
