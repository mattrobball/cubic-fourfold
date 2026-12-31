module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.homogeneous_parameter_translation
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
public import TauCeti.Logic.Function.Extend
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom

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










/-- The homogeneously localized equivariant cohomology ring
`H^*_{T×ℂˣ}(Y; R)_loc = R[λ, z]_loc ⊗_{R[λ, z]} H^*_T(Y; R)[z]`, where `T × ℂˣ` acts on `Y`
through projection to `T` and both parameters `λ` and `z` have cohomological degree `2`,
inverting all nonzero homogeneous polynomials in `λ` and `z`. -/
@[blueprint "borel_cohomology_ring"]
abbrev LocalizedBorelLoopCohomology (R : Type) [CommRing R] : Type :=
  HomogeneousParameterLocalization R ⊗[MvPolynomial Bool R] BorelLoopCohomologyRing Y R

end BorelRingApplications

end HodgeAtoms
