module

public import EquitableDPAllD.ObstructionsAndBlocks
public import EquitableDPAllD.HodgeBounds
public import EquitableDPAllD.ClassVanishing
public import EquitableDPAllD.Weighted

@[expose] public section

namespace EquitableDPAllD

theorem lower_bound_kdd_obstruction : SpecGate.lower_bound_kdd_obstruction :=
  Obstruction.biclique

theorem lower_bound_kd1_obstruction : SpecGate.lower_bound_kd1_obstruction :=
  Obstruction.clique

theorem post_coloring_block_partition : SpecGate.post_coloring_block_partition :=
  Blocks.partition_proof

theorem alternating_homology_vanishing : Slots.ClassTarget ∧ Slots.AlternatingTarget :=
  ⟨Slots.class_target, Slots.alternating⟩

theorem strongly_equitable_dp_coloring_2D_plus_1 : SpecGate.strongly_equitable_dp_coloring_2D_plus_1 :=
  Slots.strong_of_alternating alternating_homology_vanishing.2

theorem injective_dp_coloring_2D_plus_1 : SpecGate.injective_dp_coloring_2D_plus_1 :=
  injective_of_strong strongly_equitable_dp_coloring_2D_plus_1

theorem exact_thresholds_2D_plus_1 : SpecGate.exact_thresholds_2D_plus_1 :=
  thresholds_of_strong strongly_equitable_dp_coloring_2D_plus_1

open Choices Oriented

-- All positive copy multiplicities are allowed. Only distinct names at
-- each row contribute to the lower bound r.
theorem token_laplacian_vanishing
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {D q u : ℕ} (hd : G.maxDegree ≤ D) (hm : Fintype.card V = q + u)
    (hp : 0 < Fintype.card V) :
    (∀ f : Finset V → ℝ,
      Token.Q G u f ≤ 2 * (D + 1 : ℝ) * q * u / Fintype.card V * Token.normSq u f) ∧
    ∀ (I C : Type) [Fintype I] [DecidableEq I] [DecidableEq C]
      (row : I → V) (name : I → C) (W : Finset I) (B : Finset (I × I)),
      Copies G row name W B →
        ((∀ f, 0 < Token.normSq u f →
          Token.Q G u f < Hodge.diagonal u (lengths row name W) f) → ExactAt (complex W B) q) ∧
        (∀ r : ℕ, (∀ v, r ≤ (choices row name W v).card) →
          0 < u → 2 * (D + 1) * q < Fintype.card V * r → ExactAt (complex W B) q) :=
  ⟨Token.spectral G hd hp hm, by
    intro I C _ _ _ row name W B h
    refine ⟨copies_of_token_test h hm, ?_⟩
    intro r hr hu hs
    exact copied_vanishing h hd hr hu hm hs⟩

-- In an ordinary cover each row has one assignment per listed name.
-- The link uses disjointness and compatibility with A directly.
theorem link_homology_vanishing
    {I V C : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V] [DecidableEq C]
    {G : SimpleGraph V} [DecidableRel G.Adj] {row : I → V} {name : I → C}
    {W A : Finset I} {B : Finset (I × I)}
    (h : Copies G row name W B) (hw : Distinct row name W) (ha : complex W B A)
    {D r q u α δ : ℕ} (hd : G.maxDegree ≤ D)
    (hl : ∀ v, r ≤ (choices row name W v).card) (hm : Fintype.card V = A.card + q + u)
    (inputs : Endpoint.Inputs D r A.card q u α δ) :
    ExactAt (faceLink (complex W B) A) q := by
  obtain ⟨T, hp, he⟩ := face_link_pool h ha
  have ht : Distinct row name T :=
    fun i hi j hj => hw i (hp.sub hi) j (hp.sub hj)
  rw [he]
  exact link_vanishing h hp ht hd hl hm inputs

end EquitableDPAllD
