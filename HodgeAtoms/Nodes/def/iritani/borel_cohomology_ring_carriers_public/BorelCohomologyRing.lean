module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
public import TauCeti.Logic.Function.Extend
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Topology.Algebra.Group.Units

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory MvPolynomial
open scoped TensorProduct

namespace HodgeAtoms

section BorelCup



end BorelCup

section BorelRing

variable {R : Type} [CommRing R] (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]



end BorelRing

section BorelRingApplications

variable (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]

/-- The Borel `T`-equivariant cohomology ring `H^*_T(Y; R)` with coefficients in a commutative
ring `R`. -/
abbrev BorelCohomologyRing (R : Type) [CommRing R] : Type :=
  DirectSum ℕ (fun k : ℕ => (borelCohomology (ModuleCat.of R R) Y k : Type))










end BorelRingApplications

end HodgeAtoms
