module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.AlgCat.Basic
public import Mathlib.Algebra.DirectSum.Algebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.graded_algebra_structure

@[expose] public section

open scoped DirectSum

universe u v

variable {R : Type v} [CommRing R]

namespace HodgeAtoms

/-- The graded completion has finite outer degree support. Here `n : ℕ` denotes
the filtration term `J_(n+1)`. Its degree-`w` component is the inverse limit of
the quotient module tower `P_w/(J_(n+1) ∩ P_w)`. The product of
homogeneous summands is the existing coordinatewise quotient product, via
`DirectSum.of_mul_of` and `d.coordinatewiseProduct`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion"]
noncomputable def degreewiseBulkCoordinateCompletion
    {P : Type u} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P}
    {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (d : QuotientComponentProductData G K J alg_mem hmul) : AlgCat R := by
  letI : ∀ w : ℤ, AddCommGroup ↥((d.quotientTower w).lim) :=
    fun _ => Module.addCommMonoidToAddCommGroup R
  letI : DirectSum.GRing (fun w => ↥((d.quotientTower w).lim)) := d.sequenceGRing
  letI : DirectSum.GAlgebra R (fun w => ↥((d.quotientTower w).lim)) := d.sequenceGAlgebra
  exact AlgCat.of R (⨁ w : ℤ, ↥((d.quotientTower w).lim))

end HodgeAtoms
