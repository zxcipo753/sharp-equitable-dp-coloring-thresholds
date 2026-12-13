module

public import EquitableDPAllD.AlternatingVanishing
public import EquitableDPAllD.TopSlices

@[expose] public section

noncomputable section

namespace EquitableDPAllD.Choices

open Oriented Filling Finset

variable {I V C : Type} [DecidableEq I] [Fintype I] [DecidableEq V] [Fintype V]
    [DecidableEq C] {row : I → V} {name : I → C} {W A T : Finset I}
    {B : Finset (I × I)} {G : SimpleGraph V} [DecidableRel G.Adj]

-- Link vanishing is stable under additional copies of available names.
theorem endpoint_pool (h : Copies G row name W B)
    {D s t r α δ ℓ : ℕ} (hd : G.maxDegree ≤ D) (hl : ∀ v, r ≤ (choices row name W v).card)
    (hD : 1 ≤ D) (hs : 2 ≤ s) (ht : 1 ≤ t) (htk : t ≤ 2 * D + 1)
    (mode : Endpoint.Row (2 * D + 1) s t α δ ℓ)
    (hn : Fintype.card V = (s - 1) * (2 * D + 1) + t)
    (hr : 1 ≤ r) (hrk : r ≤ 2 * D + 1) (hp : Pool row name W B A T) {q : ℕ}
    (ha : A.card + q + δ + 1 ≤ α * r) (hq : q + δ + 1 ≤ ℓ * r) :
    ExactAt (complex T B) q := by
  induction T using Finset.strongInductionOn generalizing A q with
  | _ T ih =>
    by_cases ht' : Distinct row name T
    · have hv := (Endpoint.row_bounds (by omega) hs ht htk mode).2.1
      have := Nat.mul_le_mul_left α hrk
      let u := Fintype.card V - (A.card + q)
      have hu : Fintype.card V = A.card + q + u := by unfold u; omega
      exact link_vanishing h hp ht' hd hl hu
        (Endpoint.group_counts hD hs ht htk mode (hu.symm.trans hn) hr hrk ha hq)
    unfold Distinct at ht'
    push Not at ht'
    obtain ⟨x, hx, y, hy, he, hn', hne⟩ := ht'
    apply erase_vertex hx h.sym h.loop
      (ih _ (erase_ssubset hx) (erase_twin hp hy hne he hn') ha hq)
    rintro j rfl
    have hx' : x ∉ A := fun hxA => (hp.legal x hx x hxA).1 rfl
    have hl' : after T B x ⊂ T := by
      refine ⟨filter_subset _ _, fun e => ?_⟩
      exact (mem_filter.mp (e hx)).2.1 rfl
    exact ih _ hl' (add_fixed h hp hx) (q := j)
      (by rw [card_insert_of_notMem hx']; omega) (by omega)

omit [Fintype I] [DecidableEq V] [Fintype V] [DecidableEq C] [DecidableRel G.Adj] in
theorem same_link (h : Copies G row name W B) (hs : T ⊆ W)
    {x y : I} (hx : x ∈ T) (hy : y ∈ T) (he : row x = row y) (hn : name x = name y) :
    after T B x = after T B y := by
  have sub : ∀ a ∈ T, ∀ b ∈ T, row a = row b → name a = name b →
      after T B a ⊆ after T B b := by
    intro a ha b hb hr hc i hi
    obtain ⟨hi', hi₁, hi₂⟩ := mem_filter.mp hi
    have hd : row a ≠ row i := fun e => hi₂ (h.same _ (hs ha) _ (hs hi') hi₁.symm e)
    exact mem_filter.mpr ⟨hi', fun e => hd (hr.trans (congrArg row e.symm)),
      fun e => hi₂ (h.twin b (hs hb) a (hs ha) i (hs hi') hr.symm hc.symm
        (by rw [← hr]; exact hd.symm) e)⟩
  exact Subset.antisymm (sub _ hx _ hy he hn) (sub _ hy _ hx he.symm hn.symm)

theorem definite {K : Faces I} {z : Chains I} {n : ℕ} (hz : Supported K n z)
    (hd : dot n z z = 0) : z = 0 := by
  ext t
  change z t = 0
  by_contra ht
  have he := (sum_eq_zero_iff_of_nonneg
    (fun l (_ : l ∈ words I n) => mul_self_nonneg (z l))).mp hd t
    (mem_words.mpr (hz.2 t ht).1)
  exact (mul_ne_zero ht ht) he

omit [DecidableEq V] [Fintype V] [DecidableEq C] [DecidableRel G.Adj] in
theorem equal_fronts (h : Copies G row name W B) {x y : I} (hx : x ∈ T) (hy : y ∈ T)
    (he : after T B x = after T B y) {q : ℕ} {z w : Chains I}
    (hz : Supported (complex T B) (q + 1) z)
    (ho : ∀ u, Supported (complex T B) (q + 1 + 1) u → dot (q + 1) z (boundary I u) = 0)
    (hw : Supported (complex (after T B x) B) (q + 1) w)
    (hd : boundary I w = front x z - front y z) : front x z = front y z := by
  have hw' := hw
  rw [he] at hw'
  have h₁ := ho (cone x w) (supported_cone x hw (fun _ hs => insert_after hx h.sym h.loop hs))
  have h₂ := ho (cone y w) (supported_cone y hw' (fun _ hs => insert_after hy h.sym h.loop hs))
  rw [cone_identity, dot_sub, adjoint_cone _ _ hz.1] at h₁ h₂
  have heq : dot q (front x z) (boundary I w) = dot q (front y z) (boundary I w) := by
    apply mul_left_cancel₀ (show (q : ℝ) + 1 ≠ 0 by positivity)
    linarith
  have h₃ : dot q (boundary I w) (boundary I w) = 0 := by
    exact (show dot q (boundary I w) (boundary I w) = dot q (front x z - front y z)
      (boundary I w) by rw [hd]).trans (by
        unfold dot at heq ⊢
        simp only [Pi.sub_apply, sub_mul, sum_sub_distrib, heq, sub_self])
  have hzero := definite (supported_boundary (hered _ _) hw) h₃
  exact sub_eq_zero.mp (hd.symm.trans hzero)

omit [DecidableEq I] [Fintype I] in
theorem map_fixed {z : Chains I} (hz : Alternates z) (g : I → I)
    (he : ∀ i, front (g i) z = front i z) (l : List I) : z (l.map g) = z l := by
  induction l generalizing z with
  | nil => rfl
  | cons x l ih =>
    change front (g x) z (l.map g) = front x z l
    rw [he]
    apply ih (prepend hz x)
    intro i
    change front (g i) (front x z) = front i (front x z)
    rw [front_anti hz (g i) x, he, front_anti hz i x]

theorem odd_dot {z v : Chains I} (n : ℕ) (g : I → I) (hg : Function.Involutive g)
    (ha : ∀ l : List I, z (l.map g) = -z l)
    (hb : ∀ l : List I, v (l.map g) = v l) : dot n v z = 0 := by
  have hi : ∀ l : List I, (l.map g).map g = l := by
    intro l
    rw [List.map_map, show g ∘ g = id from funext hg, List.map_id]
  have h : dot n v z = -dot n v z := by
    unfold dot
    rw [← sum_neg_distrib]
    refine sum_nbij' (List.map g) (List.map g) ?_ ?_ (fun l _ => hi l)
      (fun l _ => hi l) ?_
    · intro l hl
      rw [mem_words, List.length_map]
      exact mem_words.mp hl
    · intro l hl
      rw [mem_words, List.length_map]
      exact mem_words.mp hl
    · intro l _
      rw [hb, ha, mul_neg, neg_neg]
  linarith

-- In the odd component for a swap of copies, some moved front must
-- represent a nonzero link class. Orthogonal projection is taken once,
-- before any choice of a moved vertex.
omit [DecidableEq V] [Fintype V] [DecidableEq C] [DecidableRel G.Adj] in
theorem odd_front (h : Copies G row name W B) (hs : T ⊆ W)
    {q : ℕ} {z : Chains I} (hz : Supported (complex T B) (q + 1) z)
    (hc : boundary I z = 0)
    (hn : ∀ w, Supported (complex T B) (q + 1 + 1) w → boundary I w ≠ z)
    (g : I → I) (hg : Function.Involutive g)
    (ht : ∀ i ∈ T, g i ∈ T ∧ row (g i) = row i ∧ name (g i) = name i)
    (ha : ∀ l : List I, z (l.map g) = -z l) :
    ∃ x ∈ T, g x ≠ x ∧ ∀ w, Supported (complex (after T B x) B) (q + 1) w →
      boundary I w ≠ front x z := by
  by_contra hbad
  push Not at hbad
  obtain ⟨y, hy, v, hv, hv', _, hne, ho⟩ := project_cycle (hered _ _) hz hc hn
  have fills : ∀ x ∈ T, g x ≠ x →
      ∃ w, Supported (complex (after T B x) B) (q + 1) w ∧ boundary I w = front x v := by
    intro x hx hne'
    obtain ⟨w, hw, hd⟩ := hbad x hx hne'
    refine ⟨w + front x y, (layer _ _).add_mem hw (supported_after hy), ?_⟩
    rw [map_add, hd, front_boundary hy.1, hv, map_sub, sub_eq_add_neg]
  have hf : ∀ i, front (g i) v = front i v := by
    intro i
    by_cases hi : i ∈ T
    · by_cases he : g i = i
      · rw [he]
      obtain ⟨hj, hr, hname⟩ := ht i hi
      have hl := same_link h hs hj hi hr hname
      obtain ⟨w, hw, hw'⟩ := fills i hi he
      obtain ⟨u, hu, hu'⟩ := fills (g i) hj (by rw [hg i]; exact Ne.symm he)
      rw [← hl] at hw
      exact equal_fronts h hj hi hl hv' ho (supported_sub hu hw) (by rw [map_sub, hu', hw'])
    · have zero : ∀ j ∉ T, front j v = 0 := by
        intro j hj
        ext l
        change v (j :: l) = 0
        by_contra e
        exact hj ((hv'.2 _ e).2.1 (by simp))
      rw [zero i hi, zero (g i) (fun e => hi (hg i ▸ (ht _ e).1))]
  have he := odd_dot (q + 1) g hg ha (map_fixed hv'.1 g hf)
  apply hne
  apply definite hv'
  calc
    dot (q + 1) v v = dot (q + 1) v (z - boundary I y) := congrArg (dot (q + 1) v) hv
    _ = 0 := by rw [dot_sub, he, ho y hy, sub_zero]

end EquitableDPAllD.Choices

end
