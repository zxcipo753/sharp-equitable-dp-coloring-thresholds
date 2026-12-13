module

public import EquitableDPAllD.SlotCounts

@[expose] public section

noncomputable section

namespace EquitableDPAllD.Slots

open Choices Oriented Finset

namespace Data

variable {V C : Type} [Fintype V] [DecidableEq C] (A : Data V C)

theorem residual_names {T : Finset A.E} {α p j δ : ℕ}
    (hc : T.card = p + j + 1) (ht : T.card ≤ α * (A.names T).card)
    (hj : j = α * (A.P.card - A.k) + δ) :
    ∃ r, (A.names T).card = A.P.card - A.k + r ∧
      1 ≤ r ∧ r ≤ A.k ∧ p + δ + 1 ≤ α * r := by
  have he := A.enough
  have hs := card_le_card (A.names_sub T)
  have hgt := Nat.lt_of_mul_lt_mul_left
    (show α * (A.P.card - A.k) < α * (A.names T).card by omega)
  let r := (A.names T).card - (A.P.card - A.k)
  have hr : (A.names T).card = A.P.card - A.k + r := by unfold r; omega
  rw [hr, Nat.mul_add] at ht
  exact ⟨r, hr, by omega, by omega, by omega⟩

theorem base_capacity :
    A.unused = A.individual + A.width * (A.P.card - A.k) + (A.k - A.t) := by
  rw [unused, A.individual_eq, ← Nat.add_mul, Nat.sub_add_cancel A.width_bounds.2]

theorem tail_capacity (h : A.splitRule = true) :
    A.extras = A.individual + Endpoint.groups A.s A.k * (A.P.card - A.k) + 0 := by
  rw [individual, ite_eq_left h, add_zero, ← Nat.add_mul, Nat.sub_add_cancel A.groups_le, extras]

theorem base_slack {p D r : ℕ} (hk : 2 * D + 1 ≤ A.k) (hrk : r ≤ A.k)
    (hp : p + (A.k - A.t) + 1 ≤ A.s * r) :
    p < Fintype.card V ∧
      (A.k = 2 * D + 1 ∧ 2 ≤ A.s ∨ 2 * (D + 1) * p < Fintype.card V * r) := by
  obtain ⟨hs, _, ht, hn⟩ := A.quotas
  have he : A.s * A.k = Fintype.card V + (A.k - A.t) := by
    have h' : (A.s - 1) * A.k + A.k = A.s * A.k := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hs]
    omega
  have := Nat.mul_le_mul_left A.s hrk
  refine ⟨by omega, ?_⟩
  by_cases hk' : 2 * (D + 1) ≤ A.k
  · right
    have h₁ := Nat.mul_le_mul_left A.k hp
    have h₂ := Nat.mul_le_mul_left (A.k - A.t) hrk
    have h₃ := Nat.mul_le_mul_right p hk'
    have h₄ := congrArg (fun x : ℕ => x * r) he
    have hpos := A.positive
    nlinarith only [h₁, h₂, h₃, h₄, hpos]
  by_cases hs' : 2 ≤ A.s
  · exact Or.inl ⟨by omega, hs'⟩
  right
  have h₁ : A.s = 1 := by omega
  rw [h₁, one_mul] at hp he
  have h' := Endpoint.single_block (n := Fintype.card V) (k := A.k) (b := A.k - r)
    (p := p) (by omega) (by omega)
  rw [Nat.sub_sub_self hrk, show A.k + 1 = 2 * (D + 1) by omega] at h'
  exact h'

variable [DecidableEq V] [DecidableRel A.G.Adj]

theorem fill_endpoint {T : Finset A.E} {D p j r α δ ℓ : ℕ} (hD : 1 ≤ D)
    (hk : A.k = 2 * D + 1) (hd : A.G.maxDegree ≤ D)
    (h : Cover A.G A.k A.L A.M) (hs : 2 ≤ A.s)
    (hl : ∀ v, r ≤ (choices A.row A.label (A.vertices T) v).card)
    (hr : 1 ≤ r) (hrk : r ≤ A.k) (mode : Endpoint.Row A.k A.s A.t α δ ℓ)
    (hc : T.card = p + j + 1) (hp : p + δ + 1 ≤ α * r)
    (hj : j = A.individual + ℓ * (A.P.card - A.k) + δ)
    (hw : (T.image A.key).card ≤ ℓ * (A.P.card - A.k + r))
    {z : Chains A.Vertex} (hz : Supported (complex (A.vertices T) A.conflicts) p z)
    (hcycle : boundary A.Vertex z = 0)
    (ho : ∃ F : Finset A.E, F.card ≤ A.individual ∧
      Swaps A.row A.label A.projectVertex A.key T F (A.vertices T) z) :
    ∃ w, Supported (complex (A.vertices T) A.conflicts) (p + 1) w ∧ boundary A.Vertex w = z := by
  obtain ⟨F, hf, ha⟩ := ho
  obtain ⟨_, ht, htk, hn⟩ := A.quotas
  rw [hk] at htk hn hrk mode
  have hpool : Pool A.row A.label (A.vertices T) A.conflicts ∅ (A.vertices T) := by
    refine ⟨⟨empty_subset _, by simp⟩, Subset.rfl, by simp [Good], ?_⟩
    exact fun i hi _ => ⟨i, hi, rfl, rfl⟩
  rw [Nat.mul_add] at hw
  exact odd_pool (A.copies h T) hd hl hD hs ht htk mode hn hr hrk hpool
    (by rw [card_empty, zero_add]; exact hp) (by omega) hz hcycle ha

theorem fill_real {D p j : ℕ} (hD : 1 ≤ D) (hk : 2 * D + 1 ≤ A.k)
    (hd : A.G.maxDegree ≤ D) (h : Cover A.G A.k A.L A.M)
    (hsub : ∀ v, A.L v ⊆ A.P)
    (rule : A.splitRule = true ↔ A.k = 2 * D + 1 ∧ A.t + 2 ≤ A.s)
    {T : Finset A.E} (hj : A.Level T j) (hc : T.card = p + j + 1)
    {z : Chains A.Vertex} (hz : Supported (complex (A.vertices T) A.conflicts) p z)
    (hcycle : boundary A.Vertex z = 0)
    (ho : ∃ F : Finset A.E, F.card ≤ A.individual ∧
      Swaps A.row A.label A.projectVertex A.key T F (A.vertices T) z) :
    ∃ w, Supported (complex (A.vertices T) A.conflicts) (p + 1) w ∧ boundary A.Vertex w = z := by
  have easy : ∀ r, (A.names T).card = A.P.card - A.k + r → p < Fintype.card V →
      2 * (D + 1) * p < Fintype.card V * r →
      ∃ w, Supported (complex (A.vertices T) A.conflicts) (p + 1) w ∧
        boundary A.Vertex w = z := by
    intro r hr hv htest
    exact copied_vanishing (A.copies h T) hd (A.available h hsub hr)
      (u := Fintype.card V - p) (by omega) (by omega) htest z hz hcycle
  cases hj with
  | atom hb ht =>
    obtain ⟨r, hr, _, hrk, hp⟩ := A.residual_names (δ := 0) hc (A.no_marker_count hb ht)
      (A.individual_eq.trans (Nat.add_zero _).symm)
    have hh := A.slack_no_marker hk rule
    have hm := Nat.mul_le_mul_right r hh
    have hlt := Nat.mul_lt_mul_of_pos_left (show p < (A.s - A.width) * r by omega)
      (show 0 < 2 * (D + 1) by omega)
    rw [← Nat.mul_assoc] at hlt
    have hn := Nat.mul_le_mul_left (A.s - A.width) hrk
    have hw := A.width_bounds.1
    have h₁ := Nat.mul_le_mul_right A.k (show A.s - A.width ≤ A.s - 1 by omega)
    have h₂ := A.quotas.2.2.2
    exact easy r hr (by omega) (hlt.trans_le hm)
  | base _ =>
    have hsize : T.card ≤ A.s * (A.names T).card := by
      simpa only [Nat.sub_zero] using A.slots_count T 0 (Nat.zero_le _) (fun _ _ => Nat.zero_le _)
    obtain ⟨r, hr, hr', hrk, hp⟩ := A.residual_names (δ := A.k - A.t) hc hsize rfl
    obtain ⟨hv, hcase⟩ := A.base_slack hk hrk hp
    rcases hcase with ⟨he, hs⟩ | he
    · have mode : Endpoint.Row A.k A.s A.t A.s (A.k - A.t) A.width := by
        by_cases h' : A.splitRule = true
        · rw [width, ite_eq_left h']
          exact .leading (rule.mp h').2
        · rw [width, ite_eq_right h']
          exact .whole (by
            have ht : ¬ A.t + 2 ≤ A.s := fun e => h' (rule.mpr ⟨he, e⟩)
            omega)
      have hw := A.keys_count T 0 (fun _ _ => Nat.zero_le _)
      rw [Nat.sub_zero, hr] at hw
      exact A.fill_endpoint hD he hd h hs (A.available h hsub hr) hr' hrk mode hc hp
        A.base_capacity hw hz hcycle ho
    · exact easy r hr hv he
  | tail hb ht =>
    have hs := A.tail_rule ht
    obtain ⟨he, hs'⟩ := rule.mp hs
    have ht' := A.quotas.2.1
    have hsize := A.slots_count T 1 A.width_bounds.1 (fun e h' =>
      Nat.one_le_iff_ne_zero.mpr (fun h₀ => hb ⟨e, h', h₀⟩))
    obtain ⟨r, hr, hr', hrk, hp⟩ := A.residual_names (δ := 0) hc hsize (Nat.add_zero _).symm
    have hw := A.keys_count T 1 (fun _ e => Nat.one_le_iff_ne_zero.mpr (A.nonfirst hb hs e))
    rw [hr, width, ite_eq_left hs, Nat.add_sub_cancel_left] at hw
    exact A.fill_endpoint hD he hd h (by omega) (A.available h hsub hr) hr' hrk
      (.tail hs') hc hp (A.tail_capacity hs) hw hz hcycle ho

omit [DecidableEq V] in
theorem vanishing {D : ℕ} (hD : 1 ≤ D) (hk : 2 * D + 1 ≤ A.k)
    (hd : A.G.maxDegree ≤ D) (h : Cover A.G A.k A.L A.M)
    (hsub : ∀ v, A.L v ⊆ A.P)
    (rule : A.splitRule = true ↔ A.k = 2 * D + 1 ∧ A.t + 2 ≤ A.s) :
    A.family.diagram.Vanishing := by
  classical
  intro T n hn z hz hc ha
  obtain ⟨j, hj⟩ := A.level_exists T
  have hjoin := A.join h (card_pos.mp (by omega)) hj
  have hd' : boundary A.Vertex z = 0 := hc
  have hz' := (A.space_iff T n z).mp hz
  have hfill : ∀ S ⊆ A.aux, S.card = j → A.X T S → j ≤ n →
      ∃ w, Supported (complex (A.vertices T) A.conflicts) (n - j + 1) w ∧
        boundary A.Vertex w = slice S.toList z := by
    intro S hs hsj hx hjn
    have hp := top_part hjoin S.nodup_toList (by rw [toList_toFinset]; exact hs)
      (by rw [length_toList, hsj]) hz'
    exact A.fill_real hD hk hd h hsub rule hj (p := n - j) (by omega) hp
      (slice_cycle S.toList hz'.1 hd') (A.slice_swaps hs hx ha)
  obtain ⟨w, hw, he⟩ := join_fill hjoin hz' hd' hfill
  exact ⟨w, (A.space_iff _ _ _).mpr hw, he⟩

end Data

theorem alternating : AlternatingTarget := by
  intro D k hD hk V _ _ G _ hd C _ L M h
  classical
  let A := slots D k G L M hk h
  let : DecidableRel A.G.Adj := ‹DecidableRel G.Adj›
  apply A.vanishing hD hk hd h
  · intro v _ he
    exact mem_biUnion.mpr ⟨v, mem_univ _, he⟩
  · exact decide_eq_true_iff

end EquitableDPAllD.Slots

end
