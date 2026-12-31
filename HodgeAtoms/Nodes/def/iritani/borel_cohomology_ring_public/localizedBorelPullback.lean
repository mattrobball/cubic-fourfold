module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
public import TauCeti.Logic.Function.Extend
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.LocalizedBorelLoopCohomology
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.borelLoopPullback

public noncomputable section

open CategoryTheory MonoidalCategory MvPolynomial
open scoped TensorProduct

namespace HodgeAtoms

section Pullback

variable {Y Y' : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
  [TopologicalSpace Y'] [MulAction ℂˣ Y'] [ContinuousSMul ℂˣ Y']




/-- Pullback of homogeneously localized equivariant cohomology rings
`H^*_{T×ℂˣ}(Y'; R)_loc → H^*_{T×ℂˣ}(Y; R)_loc`. -/
def localizedBorelPullback {R : Type} [CommRing R] (f : C(Y, Y'))
    (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y) :
    LocalizedBorelLoopCohomology Y' R →ₐ[HomogeneousParameterLocalization R]
      LocalizedBorelLoopCohomology Y R :=
  Algebra.TensorProduct.map
    (AlgHom.id (HomogeneousParameterLocalization R) (HomogeneousParameterLocalization R))
    (borelLoopPullback (R := R) f hf)

end Pullback

end HodgeAtoms
