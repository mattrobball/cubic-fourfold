module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
public import TauCeti.Logic.Function.Extend
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.BorelCohomologyRing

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






/-- The polynomial model `H^*_T(Y; R)[z]` with total-degree grading
`borelLoopGrading`, in which the variable has degree two. -/
abbrev BorelLoopCohomologyRing (R : Type := ℂ) [CommRing R] : Type :=
  Polynomial (BorelCohomologyRing Y R)





end BorelRingApplications

end HodgeAtoms
