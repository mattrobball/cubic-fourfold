module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewiseCompletionLevelLift
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.TensorPower.Basic

@[expose] public section

open scoped TensorProduct DirectSum

universe u v w'

namespace HodgeAtoms

/-- For a degreewise graded completion `⨁ w, lim_n P_w ⧸ K w n` and an `R`-linear map
`f : P → N` vanishing on `J 0`, the `R`-linear map sending `x` to the sum over `w` of `f` applied
to (a representative of) the level-`0` class of the degree-`w` component of `x`. -/
noncomputable def degreewiseCompletionLevelZeroLift
    {R : Type v} [CommRing R] {P : Type u} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (q : QuotientComponentProductData G K J alg_mem hmul)
    {N : Type w'} [AddCommGroup N] [Module R N] (f : P →ₗ[R] N) (hf : ∀ x ∈ J 0, f x = 0) :
    degreewiseBulkCoordinateCompletion q →ₗ[R] N :=
  degreewiseCompletionLevelLift q 0 f hf


end HodgeAtoms

namespace HodgeAtoms.BlowupCoefficientRings





end HodgeAtoms.BlowupCoefficientRings
