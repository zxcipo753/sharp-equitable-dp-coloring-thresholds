module

public import Mathlib

@[expose] public section

namespace EquitableDPAllD

variable {V C : Type}

def Cover (G : SimpleGraph V) (k : ℕ) (L : V → Finset C)
    (M : V → V → C → C → Prop) : Prop :=
  (∀ v, (L v).card = k) ∧
  (∀ u v x y, M u v x y → M v u y x) ∧
  (∀ u v x y, M u v x y → G.Adj u v) ∧
  (∀ u v x y z, M u v x y → M u v x z → y = z) ∧
  (∀ u v x y z, M u v x y → M u v z y → x = z)

def Proper (G : SimpleGraph V) (L : V → Finset C)
    (M : V → V → C → C → Prop) (f : V → C) : Prop :=
  (∀ v, f v ∈ L v) ∧ (∀ u v, G.Adj u v → ¬ M u v (f u) (f v))

def Equitable [Fintype V] [DecidableEq C] (k : ℕ) (f : V → C) : Prop :=
  ∀ c : C, (Finset.univ.filter fun v => f v = c).card ≤ (Fintype.card V + k - 1) / k

def Strong [Fintype V] [DecidableEq C] (k : ℕ) (f : V → C) : Prop :=
  let n := Fintype.card V
  let s := (n + k - 1) / k
  let t := n - (s - 1) * k
  Equitable k f ∧
    ((Finset.univ.image f).filter fun c =>
      (Finset.univ.filter fun v => f v = c).card = s).card ≤ t

def Universal (D k : ℕ) (P : ∀ {V C : Type} [Fintype V] [DecidableEq C],
    (V → C) → Prop) : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
  G.maxDegree ≤ D → ∀ (C : Type) [DecidableEq C] (L : V → Finset C)
    (M : V → V → C → C → Prop), Cover G k L M →
    ∃ f : V → C, Proper G L M f ∧ P f

def InjectionAt (D k : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
  G.maxDegree ≤ D → Fintype.card V = k → ∀ (C : Type) [DecidableEq C]
    (L : V → Finset C) (M : V → V → C → C → Prop), Cover G k L M →
    ∃ f : V → C, Proper G L M f ∧ Function.Injective f

namespace SpecGate

def strongly_equitable_dp_coloring_2D_plus_1 : Prop :=
  ∀ (D k : ℕ), 1 ≤ D → 2 * D + 1 ≤ k → Universal D k (fun f => Strong k f)

def injective_dp_coloring_2D_plus_1 : Prop :=
  ∀ (D k : ℕ), 1 ≤ D → 2 * D + 1 ≤ k →
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
  G.maxDegree ≤ D → Fintype.card V ≤ k → ∀ (C : Type) [DecidableEq C]
    (L : V → Finset C) (M : V → V → C → C → Prop), Cover G k L M →
    ∃ f : V → C, Proper G L M f ∧ Function.Injective f

def lower_bound_kdd_obstruction : Prop :=
  ∀ (D : ℕ) (hD : 1 ≤ D),
  letI : NeZero (2 * D) := ⟨by omega⟩
  let G : SimpleGraph (Fin 2 × Fin D) := (⊤ : SimpleGraph (Fin 2)).comap Prod.fst
  let L := fun _ : Fin 2 × Fin D => (Finset.univ : Finset (Fin (2 * D)))
  let M := fun (u v : Fin 2 × Fin D) (x y : Fin (2 * D)) =>
    u.1 ≠ v.1 ∧ (if u.1 = 0 then y = x + 1 else x = y + 1)
  Fintype.card (Fin 2 × Fin D) = 2 * D ∧ G.maxDegree ≤ D ∧ Cover G (2 * D) L M ∧
    ∀ f, Proper G L M f →
      ¬ Function.Injective f ∧ ¬ Equitable (2 * D) f ∧ ¬ Strong (2 * D) f

def lower_bound_kd1_obstruction : Prop :=
  ∀ D : ℕ, 1 ≤ D →
  let G := (⊤ : SimpleGraph (Fin (D + 1)))
  let L := fun _ : Fin (D + 1) => (Finset.univ : Finset (Fin D × Fin 2))
  let M := fun (u v : Fin (D + 1)) (x y : Fin D × Fin 2) =>
    u ≠ v ∧ x.1 = y.1 ∧ x.2 ≠ y.2
  Fintype.card (Fin (D + 1)) = D + 1 ∧ G.maxDegree ≤ D ∧ Cover G (2 * D) L M ∧
    ∀ f, Proper G L M f →
      ¬ Function.Injective f ∧ ¬ Equitable (2 * D) f ∧ ¬ Strong (2 * D) f

def exact_thresholds_2D_plus_1 : Prop :=
  ∀ D : ℕ, 1 ≤ D →
  IsLeast {d : ℕ | ∀ k ≥ d, InjectionAt D k} (2 * D + 1) ∧
  IsLeast {d : ℕ | ∀ k ≥ d, Universal D k (fun f => Equitable k f)} (2 * D + 1) ∧
  IsLeast {d : ℕ | ∀ k ≥ d, Universal D k (fun f => Strong k f)} (2 * D + 1)

def post_coloring_block_partition : Prop :=
  ∀ (V C : Type) [Fintype V] [Nonempty V] [DecidableEq C] (k : ℕ), 1 ≤ k →
  ∀ f : V → C, Strong k f →
  let s := (Fintype.card V + k - 1) / k
  let t := Fintype.card V - (s - 1) * k
  ∃ blocks : ℕ → Finset V,
    (∀ i, i < s → (blocks i).card = if i + 1 = s then t else k) ∧
    (∀ i, i < s → Set.InjOn f (blocks i)) ∧
    (∀ v, ∃! i, i < s ∧ v ∈ blocks i)

end SpecGate
end EquitableDPAllD
