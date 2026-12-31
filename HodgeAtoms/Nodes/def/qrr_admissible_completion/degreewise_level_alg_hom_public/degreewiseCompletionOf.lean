module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.TensorPower.Basic

@[expose] public noncomputable section

open scoped DirectSum

universe u v w

namespace HodgeAtoms

variable {R : Type v} [CommRing R] {P : Type u} [Ring P] [Algebra R P]
  {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
  {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
  {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
  (q : QuotientComponentProductData G K J alg_mem hmul) (n : ℕ)
  {N : Type w} [Ring N] [Algebra R N]

/-- The inclusion of the degree-`w` inverse limit in the degreewise completion. -/
def degreewiseCompletionOf (w : ℤ) :
    (q.quotientTower w).lim →ₗ[R] degreewiseBulkCoordinateCompletion q :=
  DirectSum.lof R ℤ (fun u => ↥((q.quotientTower u).lim)) w









end HodgeAtoms
