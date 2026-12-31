module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component

public section

open scoped DirectSum

namespace HodgeAtoms

/-- The homogeneous completion component is the projection of the direct sum. -/
theorem degreewiseCompletionComponent_eq_component
    {R : Type} [CommRing R]
    {P : Type*} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P}
    {K : ∀ w : ℤ, ℕ → Submodule R (G w)}
    {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (q : QuotientComponentProductData G K J alg_mem hmul)
    (x : degreewiseBulkCoordinateCompletion q) (u : ℤ) :
    degreewiseCompletionComponent q x u =
      DirectSum.component R ℤ (fun i => ↥((q.quotientTower i).lim)) u x :=
  rfl

/-- The homogeneous completion component is additive. -/
theorem degreewiseCompletionComponent_add
    {R : Type} [CommRing R]
    {P : Type*} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P}
    {K : ∀ w : ℤ, ℕ → Submodule R (G w)}
    {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (q : QuotientComponentProductData G K J alg_mem hmul)
    (a b : degreewiseBulkCoordinateCompletion q) (u : ℤ) :
    degreewiseCompletionComponent q (a + b) u =
      degreewiseCompletionComponent q a u + degreewiseCompletionComponent q b u := by
  rw [degreewiseCompletionComponent_eq_component]
  exact map_add _ _ _

/-- The homogeneous completion component is `R`-linear in the scalar. -/
theorem degreewiseCompletionComponent_smul
    {R : Type} [CommRing R]
    {P : Type*} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P}
    {K : ∀ w : ℤ, ℕ → Submodule R (G w)}
    {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (q : QuotientComponentProductData G K J alg_mem hmul)
    (c : R) (a : degreewiseBulkCoordinateCompletion q) (u : ℤ) :
    degreewiseCompletionComponent q (c • a) u =
      c • degreewiseCompletionComponent q a u := by
  rw [degreewiseCompletionComponent_eq_component]
  exact map_smul _ _ _

end HodgeAtoms
