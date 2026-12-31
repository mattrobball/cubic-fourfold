module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.total_degree_novikov_completion.api.comm_algebra
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Adjoin.Basic

public noncomputable section

namespace HodgeAtoms

variable (K : Type*) [CommRing K] {M : Type*} [AddCommMonoid M]
  (energy : M →+ ℝ) (degree : M →+ ℤ)

/-- The graded completion `K[z][[M]]` of the monoid algebra of `M` over the polynomial ring in a
variable `z` of degree two: the direct sum over total degrees of the energy completions of the
homogeneous pieces, where the monomial of `q` has degree `degree q`. -/
@[blueprint "graded_loop_novikov_algebra"]
abbrev GradedLoopNovikov : Type _ :=
  totalDegreeNovikovCompletion (K := K) (R := Polynomial K) energy
    (AddMonoidAlgebra.gradeBy K (multiplesHom ℤ (2 : ℤ))) degree





end HodgeAtoms
