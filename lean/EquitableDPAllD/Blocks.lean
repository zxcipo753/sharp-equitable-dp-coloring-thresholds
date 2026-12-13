module

public import EquitableDPAllD.SpecGates

@[expose] public section

namespace EquitableDPAllD

open Finset

theorem quota_division {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    let s := (n + k - 1) / k
    let t := n - (s - 1) * k
    1 ≤ s ∧ 1 ≤ t ∧ t ≤ k ∧ n = (s - 1) * k + t := by
  have h : (n + k - 1) / k = (n - 1) / k + 1 := by
    rw [show n + k - 1 = n - 1 + k by omega, Nat.add_div_right _ hk]
  have hd := Nat.div_add_mod (n - 1) k
  have hm := Nat.mod_lt (n - 1) hk
  rw [Nat.mul_comm k] at hd
  dsimp only
  rw [h, Nat.add_sub_cancel]
  generalize (n - 1) / k * k = m at hd ⊢
  exact ⟨Nat.succ_pos _, by omega, by omega, by omega⟩

theorem injection_of_equity {V C : Type} [Fintype V] [Nonempty V] [DecidableEq C]
    {k : ℕ} {f : V → C} (hn : Fintype.card V ≤ k) (hf : Equitable k f) :
    Function.Injective f := by
  have hp := Fintype.card_pos (α := V)
  have h : (Fintype.card V + k - 1) / k ≤ 1 := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr
    omega
  intro x y he
  exact card_le_one.mp ((hf (f y)).trans h) x (mem_filter.mpr ⟨mem_univ _, he⟩)
    y (mem_filter.mpr ⟨mem_univ _, rfl⟩)

namespace Blocks

variable {V C : Type} [DecidableEq C] {f : V → C}

-- Choose one representative of each selected color.
theorem representatives {S : Finset V} {T : Finset C} (ht : T ⊆ S.image f) :
    ∃ A ⊆ S, A.image f = T ∧ A.card = T.card ∧ Set.InjOn f A := by
  classical
  have h : ∀ c : T, ∃ v ∈ S, f v = c.val := fun c => mem_image.mp (ht c.property)
  choose g hg he using h
  let A := univ.image g
  have gi : Function.Injective g := by
    intro a b hab
    exact Subtype.ext ((he a).symm.trans ((congrArg f hab).trans (he b)))
  have ha : A.card = T.card := by
    change (univ.image g).card = T.card
    rw [card_image_of_injective _ gi, card_univ,
      Fintype.card_coe]
  have hi : A.image f = T := by
    ext c
    constructor
    · intro hc
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hc
      obtain ⟨a, _, rfl⟩ := mem_image.mp hv
      rw [he]
      exact a.property
    · intro hc
      exact mem_image.mpr ⟨g ⟨c, hc⟩, mem_image_of_mem _ (mem_univ _), he ⟨c, hc⟩⟩
  refine ⟨A, ?_, hi, ha, card_image_iff.mp ((congrArg Finset.card hi).trans ha.symm)⟩
  intro v hv
  obtain ⟨a, _, rfl⟩ := mem_image.mp hv
  exact hg a

theorem mass_bound (S : Finset V) {d : ℕ}
    (h : ∀ c, (S.filter fun v => f v = c).card ≤ d) :
    S.card ≤ (S.image f).card * d := by
  calc
    S.card = ∑ c ∈ S.image f, (S.filter fun v => f v = c).card :=
      card_eq_sum_card_image f S
    _ ≤ ∑ _c ∈ S.image f, d := sum_le_sum fun c _ => h c
    _ = _ := by simp

theorem full_bound (S : Finset V) (f : V → C) (d : ℕ) :
    ((S.image f).filter fun c => (S.filter fun v => f v = c).card = d).card * d ≤
      S.card := by
  let T := (S.image f).filter fun c => (S.filter fun v => f v = c).card = d
  calc
    T.card * d = ∑ _c ∈ T, d := by simp
    _ = ∑ c ∈ T, (S.filter fun v => f v = c).card :=
      sum_congr rfl fun _ hc => (mem_filter.mp hc).2.symm
    _ ≤ ∑ c ∈ S.image f, (S.filter fun v => f v = c).card :=
      sum_le_sum_of_subset (filter_subset _ _)
    _ = S.card := (card_eq_sum_card_image f S).symm

-- Removing a transversal that meets every full class lowers the cap by one.
theorem peel [DecidableEq V] {S : Finset V} {r t : ℕ}
    (ht : t * (r + 1) ≤ S.card)
    (hload : ∀ c, (S.filter fun v => f v = c).card ≤ r + 1)
    (hfull : ((S.image f).filter fun c => (S.filter fun v => f v = c).card = r + 1).card ≤ t) :
    ∃ A ⊆ S, A.card = t ∧ Set.InjOn f A ∧
      ∀ c, ((S \ A).filter fun v => f v = c).card ≤ r := by
  have hmany : t ≤ (S.image f).card :=
    Nat.le_of_mul_le_mul_right (ht.trans (mass_bound S hload)) (by omega)
  obtain ⟨T, ht₁, ht₂, ht₃⟩ := exists_subsuperset_card_eq (filter_subset _ _) hfull hmany
  obtain ⟨A, hA, hi, hc, hin⟩ := representatives ht₂
  refine ⟨A, hA, hc.trans ht₃, hin, fun c => ?_⟩
  let R := (S \ A).filter fun v => f v = c
  let F := S.filter fun v => f v = c
  have hrs : R ⊆ F := by
    intro x hx
    obtain ⟨h, e⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_sdiff.mp h).1, e⟩
  have hle : F.card ≤ r + 1 := hload c
  change R.card ≤ r
  by_cases h : F.card = r + 1
  · obtain ⟨x, hx⟩ := card_pos.mp (show 0 < F.card by omega)
    have hc' : c ∈ A.image f := by
      rw [hi]
      exact ht₁ (mem_filter.mpr ⟨mem_image.mpr ⟨x, (mem_filter.mp hx).1,
        (mem_filter.mp hx).2⟩, h⟩)
    obtain ⟨y, hy, he⟩ := mem_image.mp hc'
    have hn : ¬ F ⊆ R := by
      intro hh
      exact (mem_sdiff.mp (mem_filter.mp (hh (mem_filter.mpr ⟨hA hy, he⟩))).1).2 hy
    have := card_lt_card (show R ⊂ F from ⟨hrs, hn⟩)
    omega
  · have := card_le_card hrs
    omega

def Partition (f : V → C) (S : Finset V) (r k : ℕ) (B : ℕ → Finset V) : Prop :=
  (∀ i, i < r → (B i).card = k) ∧ (∀ i, i < r → Set.InjOn f (B i)) ∧
  (∀ i, i < r → B i ⊆ S) ∧ (∀ v ∈ S, ∃! i, i < r ∧ v ∈ B i)

omit [DecidableEq C] in
theorem append [DecidableEq V] {S A : Finset V} {r k : ℕ} {B : ℕ → Finset V}
    (hA : A ⊆ S) (hin : Set.InjOn f A) (hB : Partition f (S \ A) r k B) :
    ∃ B' : ℕ → Finset V, (∀ i, i < r + 1 → (B' i).card =
        if i + 1 = r + 1 then A.card else k) ∧
      (∀ i, i < r + 1 → Set.InjOn f (B' i)) ∧ (∀ i, i < r + 1 → B' i ⊆ S) ∧
      (∀ v ∈ S, ∃! i, i < r + 1 ∧ v ∈ B' i) := by
  obtain ⟨hc, hi, hs, hu⟩ := hB
  let B' := fun i => if i = r then A else B i
  refine ⟨B', ?_, ?_, ?_, ?_⟩
  · intro i h
    by_cases he : i = r
    · simp [B', he]
    · simpa [B', he] using hc i (by omega)
  · intro i h
    by_cases he : i = r
    · simpa [B', he] using hin
    · simpa [B', he] using hi i (by omega)
  · intro i h
    by_cases he : i = r
    · simpa [B', he] using hA
    · simpa [B', he] using (hs i (by omega)).trans (sdiff_subset : S \ A ⊆ S)
  · intro v hv
    by_cases ha : v ∈ A
    · refine ⟨r, ⟨by omega, by simp [B', ha]⟩, ?_⟩
      rintro i ⟨hlt, hm⟩
      by_contra he
      have hm' : v ∈ B i := by simpa [B', he] using hm
      exact (mem_sdiff.mp (hs i (by omega) hm')).2 ha
    · obtain ⟨i, ⟨hi', hv'⟩, he⟩ := hu v (mem_sdiff.mpr ⟨hv, ha⟩)
      refine ⟨i, ⟨by omega, by simpa [B', hi'.ne] using hv'⟩, ?_⟩
      rintro j ⟨hj, hm⟩
      have hne : j ≠ r := by
        intro hjr
        exact ha (by simpa [B', hjr] using hm)
      exact he j ⟨by omega, by simpa [B', hne] using hm⟩

theorem uniform [DecidableEq V] (S : Finset V) (r k : ℕ) (hS : S.card = r * k)
    (hm : ∀ c, (S.filter fun v => f v = c).card ≤ r) :
    ∃ B : ℕ → Finset V, Partition f S r k B := by
  induction r generalizing S with
  | zero =>
    have he : S = ∅ := card_eq_zero.mp (by simpa using hS)
    exact ⟨fun _ => ∅, by simp [Partition, he]⟩
  | succ r ih =>
    have ht : k * (r + 1) = S.card := (Nat.mul_comm _ _).trans hS.symm
    have hf := Nat.le_of_mul_le_mul_right ((full_bound S f (r + 1)).trans ht.ge)
      (show 0 < r + 1 by omega)
    obtain ⟨A, ha, hc, hi, hl⟩ := peel ht.le hm hf
    have hr : (S \ A).card = r * k := by
      rw [card_sdiff_of_subset ha, hS, hc, Nat.succ_mul, Nat.add_sub_cancel]
    obtain ⟨B, hb⟩ := ih (S \ A) hr hl
    obtain ⟨B', hb', hi', hs', hu⟩ := append ha hi hb
    exact ⟨B', fun i h => by simpa [hc] using hb' i h, hi', hs', hu⟩

theorem partition_proof : SpecGate.post_coloring_block_partition := by
  classical
  intro V C _ _ _ k hk f hf
  let S : Finset V := univ
  let s := (Fintype.card V + k - 1) / k
  let r := s - 1
  let t := Fintype.card V - r * k
  obtain ⟨hs, _, ht, hn⟩ := quota_division (Fintype.card_pos (α := V)) hk
  have he : s = r + 1 := (Nat.sub_add_cancel hs).symm
  have hc : S.card = r * k + t := card_univ.trans hn
  have hm : ∀ c, (S.filter fun v => f v = c).card ≤ r + 1 := by
    rw [← he]
    exact hf.1
  have hfull : ((S.image f).filter fun c =>
      (S.filter fun v => f v = c).card = r + 1).card ≤ t := by
    rw [← he]
    exact hf.2
  have ht' : t * (r + 1) ≤ S.card := by
    rw [hc, Nat.mul_add, Nat.mul_one, Nat.mul_comm t r]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left r ht) t
  obtain ⟨A, ha, hcard, hi, hl⟩ := peel ht' hm hfull
  have hr : (S \ A).card = r * k := by
    rw [card_sdiff_of_subset ha, hc, hcard, Nat.add_sub_cancel]
  obtain ⟨B, hb⟩ := uniform (S \ A) r k hr hl
  obtain ⟨B', hb', hi', _, hu⟩ := append ha hi hb
  rw [hcard, ← he] at hb'
  rw [← he] at hi' hu
  exact ⟨B', hb', hi', fun v => hu v (mem_univ _)⟩

end Blocks
end EquitableDPAllD
