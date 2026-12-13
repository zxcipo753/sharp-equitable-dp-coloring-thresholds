module

public import EquitableDPAllD.Main

@[expose] public section

namespace EquitableDPAllD.Audit

theorem spec_gate_strongly_equitable_dp_coloring_2D_plus_1 :
    SpecGate.strongly_equitable_dp_coloring_2D_plus_1 =
    (
      ∀ (D k : ℕ), 1 ≤ D → 2 * D + 1 ≤ k → (∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.maxDegree ≤ D → ∀ (C : Type) [DecidableEq C] (L : V → Finset C)
        (M : V → V → C → C → Prop), (
          (∀ v, (L v).card = k) ∧
          (∀ u v x y, M u v x y → M v u y x) ∧
          (∀ u v x y, M u v x y → G.Adj u v) ∧
          (∀ u v x y z, M u v x y → M u v x z → y = z) ∧
          (∀ u v x y z, M u v x y → M u v z y → x = z)) →
        ∃ f : V → C,
          ((∀ v, f v ∈ L v) ∧ (∀ u v, G.Adj u v → ¬ M u v (f u) (f v))) ∧ (
          let n := Fintype.card V
          let s := (n + k - 1) / k
          let t := n - (s - 1) * k
          (∀ c : C, (Finset.univ.filter fun v => f v = c).card ≤ (Fintype.card V + k - 1) / k) ∧
            ((Finset.univ.image f).filter fun c =>
              (Finset.univ.filter fun v => f v = c).card = s).card ≤ t))) := rfl

theorem spec_gate_injective_dp_coloring_2D_plus_1 :
    SpecGate.injective_dp_coloring_2D_plus_1 =
    (
      ∀ (D k : ℕ), 1 ≤ D → 2 * D + 1 ≤ k →
      ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.maxDegree ≤ D → Fintype.card V ≤ k → ∀ (C : Type) [DecidableEq C]
        (L : V → Finset C) (M : V → V → C → C → Prop), (
          (∀ v, (L v).card = k) ∧
          (∀ u v x y, M u v x y → M v u y x) ∧
          (∀ u v x y, M u v x y → G.Adj u v) ∧
          (∀ u v x y z, M u v x y → M u v x z → y = z) ∧
          (∀ u v x y z, M u v x y → M u v z y → x = z)) →
        ∃ f : V → C,
          ((∀ v, f v ∈ L v) ∧ (∀ u v, G.Adj u v → ¬ M u v (f u) (f v))) ∧ Function.Injective f) := rfl

theorem spec_gate_lower_bound_kdd_obstruction :
    SpecGate.lower_bound_kdd_obstruction =
    (
      ∀ (D : ℕ) (hD : 1 ≤ D),
      letI : NeZero (2 * D) := ⟨by omega⟩
      let G : SimpleGraph (Fin 2 × Fin D) := (⊤ : SimpleGraph (Fin 2)).comap Prod.fst
      let L := fun _ : Fin 2 × Fin D => (Finset.univ : Finset (Fin (2 * D)))
      let M := fun (u v : Fin 2 × Fin D) (x y : Fin (2 * D)) =>
        u.1 ≠ v.1 ∧ (if u.1 = 0 then y = x + 1 else x = y + 1)
      Fintype.card (Fin 2 × Fin D) = 2 * D ∧ G.maxDegree ≤ D ∧ (
          (∀ v, (L v).card = (2 * D)) ∧
          (∀ u v x y, M u v x y → M v u y x) ∧
          (∀ u v x y, M u v x y → G.Adj u v) ∧
          (∀ u v x y z, M u v x y → M u v x z → y = z) ∧
          (∀ u v x y z, M u v x y → M u v z y → x = z)) ∧
        ∀ f : (Fin 2 × Fin D) → (Fin (2 * D)),
          ((∀ v, f v ∈ L v) ∧ (∀ u v, G.Adj u v → ¬ M u v (f u) (f v))) →
          ¬ Function.Injective f ∧
          ¬ (∀ c : (Fin (2 * D)), (Finset.univ.filter fun v => f v = c).card ≤ (Fintype.card (Fin 2 × Fin D) + (2 * D) - 1) / (2 * D)) ∧ ¬ (
          let n := Fintype.card (Fin 2 × Fin D)
          let s := (n + (2 * D) - 1) / (2 * D)
          let t := n - (s - 1) * (2 * D)
          (∀ c : (Fin (2 * D)), (Finset.univ.filter fun v => f v = c).card ≤ (Fintype.card (Fin 2 × Fin D) + (2 * D) - 1) / (2 * D)) ∧
            ((Finset.univ.image f).filter fun c =>
              (Finset.univ.filter fun v => f v = c).card = s).card ≤ t)) := rfl

theorem spec_gate_lower_bound_kd1_obstruction :
    SpecGate.lower_bound_kd1_obstruction =
    (
      ∀ D : ℕ, 1 ≤ D →
      let G := (⊤ : SimpleGraph (Fin (D + 1)))
      let L := fun _ : Fin (D + 1) => (Finset.univ : Finset (Fin D × Fin 2))
      let M := fun (u v : Fin (D + 1)) (x y : Fin D × Fin 2) =>
        u ≠ v ∧ x.1 = y.1 ∧ x.2 ≠ y.2
      Fintype.card (Fin (D + 1)) = D + 1 ∧ G.maxDegree ≤ D ∧ (
          (∀ v, (L v).card = (2 * D)) ∧
          (∀ u v x y, M u v x y → M v u y x) ∧
          (∀ u v x y, M u v x y → G.Adj u v) ∧
          (∀ u v x y z, M u v x y → M u v x z → y = z) ∧
          (∀ u v x y z, M u v x y → M u v z y → x = z)) ∧
        ∀ f : (Fin (D + 1)) → (Fin D × Fin 2),
          ((∀ v, f v ∈ L v) ∧ (∀ u v, G.Adj u v → ¬ M u v (f u) (f v))) →
          ¬ Function.Injective f ∧
          ¬ (∀ c : (Fin D × Fin 2), (Finset.univ.filter fun v => f v = c).card ≤ (Fintype.card (Fin (D + 1)) + (2 * D) - 1) / (2 * D)) ∧ ¬ (
          let n := Fintype.card (Fin (D + 1))
          let s := (n + (2 * D) - 1) / (2 * D)
          let t := n - (s - 1) * (2 * D)
          (∀ c : (Fin D × Fin 2), (Finset.univ.filter fun v => f v = c).card ≤ (Fintype.card (Fin (D + 1)) + (2 * D) - 1) / (2 * D)) ∧
            ((Finset.univ.image f).filter fun c =>
              (Finset.univ.filter fun v => f v = c).card = s).card ≤ t)) := rfl

theorem spec_gate_exact_thresholds_2D_plus_1 :
    SpecGate.exact_thresholds_2D_plus_1 =
    (
      ∀ D : ℕ, 1 ≤ D →
      IsLeast {d : ℕ | ∀ k ≥ d, (∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.maxDegree ≤ D → Fintype.card V = k → ∀ (C : Type) [DecidableEq C]
        (L : V → Finset C) (M : V → V → C → C → Prop), (
          (∀ v, (L v).card = k) ∧
          (∀ u v x y, M u v x y → M v u y x) ∧
          (∀ u v x y, M u v x y → G.Adj u v) ∧
          (∀ u v x y z, M u v x y → M u v x z → y = z) ∧
          (∀ u v x y z, M u v x y → M u v z y → x = z)) →
        ∃ f : V → C,
          ((∀ v, f v ∈ L v) ∧ (∀ u v, G.Adj u v → ¬ M u v (f u) (f v))) ∧ Function.Injective f)} (2 * D + 1) ∧
      IsLeast {d : ℕ | ∀ k ≥ d, (∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.maxDegree ≤ D → ∀ (C : Type) [DecidableEq C] (L : V → Finset C)
        (M : V → V → C → C → Prop), (
          (∀ v, (L v).card = k) ∧
          (∀ u v x y, M u v x y → M v u y x) ∧
          (∀ u v x y, M u v x y → G.Adj u v) ∧
          (∀ u v x y z, M u v x y → M u v x z → y = z) ∧
          (∀ u v x y z, M u v x y → M u v z y → x = z)) →
        ∃ f : V → C,
          ((∀ v, f v ∈ L v) ∧ (∀ u v, G.Adj u v → ¬ M u v (f u) (f v))) ∧ (∀ c : C, (Finset.univ.filter fun v => f v = c).card ≤ (Fintype.card V + k - 1) / k))} (2 * D + 1) ∧
      IsLeast {d : ℕ | ∀ k ≥ d, (∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.maxDegree ≤ D → ∀ (C : Type) [DecidableEq C] (L : V → Finset C)
        (M : V → V → C → C → Prop), (
          (∀ v, (L v).card = k) ∧
          (∀ u v x y, M u v x y → M v u y x) ∧
          (∀ u v x y, M u v x y → G.Adj u v) ∧
          (∀ u v x y z, M u v x y → M u v x z → y = z) ∧
          (∀ u v x y z, M u v x y → M u v z y → x = z)) →
        ∃ f : V → C,
          ((∀ v, f v ∈ L v) ∧ (∀ u v, G.Adj u v → ¬ M u v (f u) (f v))) ∧ (
          let n := Fintype.card V
          let s := (n + k - 1) / k
          let t := n - (s - 1) * k
          (∀ c : C, (Finset.univ.filter fun v => f v = c).card ≤ (Fintype.card V + k - 1) / k) ∧
            ((Finset.univ.image f).filter fun c =>
              (Finset.univ.filter fun v => f v = c).card = s).card ≤ t))} (2 * D + 1)) := rfl

theorem spec_gate_post_coloring_block_partition :
    SpecGate.post_coloring_block_partition =
    (
      ∀ (V C : Type) [Fintype V] [Nonempty V] [DecidableEq C] (k : ℕ), 1 ≤ k →
      ∀ f : V → C, (
          let n := Fintype.card V
          let s := (n + k - 1) / k
          let t := n - (s - 1) * k
          (∀ c : C, (Finset.univ.filter fun v => f v = c).card ≤ (Fintype.card V + k - 1) / k) ∧
            ((Finset.univ.image f).filter fun c =>
              (Finset.univ.filter fun v => f v = c).card = s).card ≤ t) →
      let s := (Fintype.card V + k - 1) / k
      let t := Fintype.card V - (s - 1) * k
      ∃ blocks : ℕ → Finset V,
        (∀ i, i < s → (blocks i).card = if i + 1 = s then t else k) ∧
        (∀ i, i < s → Set.InjOn f (blocks i)) ∧
        (∀ v, ∃! i, i < s ∧ v ∈ blocks i)) := rfl

theorem verified_bundle :
    SpecGate.strongly_equitable_dp_coloring_2D_plus_1 ∧
    SpecGate.injective_dp_coloring_2D_plus_1 ∧
    SpecGate.lower_bound_kdd_obstruction ∧
    SpecGate.lower_bound_kd1_obstruction ∧
    SpecGate.exact_thresholds_2D_plus_1 ∧
    SpecGate.post_coloring_block_partition :=
  ⟨EquitableDPAllD.strongly_equitable_dp_coloring_2D_plus_1,
    EquitableDPAllD.injective_dp_coloring_2D_plus_1,
    EquitableDPAllD.lower_bound_kdd_obstruction,
    EquitableDPAllD.lower_bound_kd1_obstruction,
    EquitableDPAllD.exact_thresholds_2D_plus_1,
    EquitableDPAllD.post_coloring_block_partition⟩

end EquitableDPAllD.Audit

#print axioms EquitableDPAllD.strongly_equitable_dp_coloring_2D_plus_1
#print axioms EquitableDPAllD.injective_dp_coloring_2D_plus_1
#print axioms EquitableDPAllD.lower_bound_kdd_obstruction
#print axioms EquitableDPAllD.lower_bound_kd1_obstruction
#print axioms EquitableDPAllD.exact_thresholds_2D_plus_1
#print axioms EquitableDPAllD.post_coloring_block_partition
#print axioms EquitableDPAllD.token_laplacian_vanishing
#print axioms EquitableDPAllD.link_homology_vanishing
#print axioms EquitableDPAllD.Audit.spec_gate_strongly_equitable_dp_coloring_2D_plus_1
#print axioms EquitableDPAllD.Audit.spec_gate_injective_dp_coloring_2D_plus_1
#print axioms EquitableDPAllD.Audit.spec_gate_lower_bound_kdd_obstruction
#print axioms EquitableDPAllD.Audit.spec_gate_lower_bound_kd1_obstruction
#print axioms EquitableDPAllD.Audit.spec_gate_exact_thresholds_2D_plus_1
#print axioms EquitableDPAllD.Audit.spec_gate_post_coloring_block_partition
#print axioms EquitableDPAllD.Chain.laplacian_form
#print axioms EquitableDPAllD.Chain.hodge
#print axioms EquitableDPAllD.Chain.lift_filling
#print axioms EquitableDPAllD.Token.spectral
#print axioms EquitableDPAllD.Token.local_bound
#print axioms EquitableDPAllD.Hodge.uniform_lists
#print axioms EquitableDPAllD.Hodge.endpoint
#print axioms EquitableDPAllD.Endpoint.group_counts
#print axioms EquitableDPAllD.Endpoint.endpoint_cases
#print axioms EquitableDPAllD.Alternating.group_endpoint
#print axioms EquitableDPAllD.Alternating.idempotent
#print axioms EquitableDPAllD.Filling.Diagram.fundamental_chain
#print axioms EquitableDPAllD.Oriented.Family.transversal
#print axioms EquitableDPAllD.Slots.Data.color_of_transversal
#print axioms EquitableDPAllD.Slots.strong_of_alternating
#print axioms EquitableDPAllD.injective_of_strong
#print axioms EquitableDPAllD.thresholds_of_strong
#print axioms EquitableDPAllD.Choices.list_above_degree
#print axioms EquitableDPAllD.Choices.face_link_pool
#print axioms EquitableDPAllD.Choices.link_vanishing
#print axioms EquitableDPAllD.Choices.vanishing_of_token_test
#print axioms EquitableDPAllD.Token.Q_pad
#print axioms EquitableDPAllD.Token.inherit_test
#print axioms EquitableDPAllD.Choices.copies_of_token_test
#print axioms EquitableDPAllD.Oriented.intertwine
#print axioms EquitableDPAllD.Oriented.weighted_complex
#print axioms EquitableDPAllD.Oriented.weighted_exact_iff
#print axioms EquitableDPAllD.Choices.copy_weight_sq
#print axioms EquitableDPAllD.Choices.weighted_copies_of_token_test
#print axioms EquitableDPAllD.Choices.copied_pool
#print axioms EquitableDPAllD.Oriented.relax_pair
#print axioms EquitableDPAllD.Oriented.harmonic
#print axioms EquitableDPAllD.Choices.block_bound
#print axioms EquitableDPAllD.Choices.harmonic_row
#print axioms EquitableDPAllD.alternating_homology_vanishing
#print axioms EquitableDPAllD.Oriented.join_fill
#print axioms EquitableDPAllD.Oriented.project_cycle
#print axioms EquitableDPAllD.Choices.odd_front
#print axioms EquitableDPAllD.Choices.odd_pool
#print axioms EquitableDPAllD.Choices.endpoint_pool
#print axioms EquitableDPAllD.Slots.Data.join
#print axioms EquitableDPAllD.Slots.Data.slice_swaps
#print axioms EquitableDPAllD.Slots.Data.fill_real
#print axioms EquitableDPAllD.Slots.Data.vanishing
#print axioms EquitableDPAllD.Oriented.odd_representative
#print axioms EquitableDPAllD.Oriented.normalize_one
#print axioms EquitableDPAllD.Slots.Data.balanced_fill
#print axioms EquitableDPAllD.Slots.Data.class_vanishing
#print axioms EquitableDPAllD.Audit.verified_bundle
