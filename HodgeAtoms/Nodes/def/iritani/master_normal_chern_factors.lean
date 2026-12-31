module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.NormalCoordinates
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Basic
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.LocalizedBorelLoopCohomology
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Data.Int.Range
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open scoped AlgebraicGeometry BigOperators TensorProduct Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- The image of `λ` in `LocalizedBorelLoopCohomology F ℂ` for any `ℂˣ`-space `F`. -/
def localizedLambda (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F] :
    LocalizedBorelLoopCohomology F ℂ :=
  algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology F ℂ) (MvPolynomial.X true)








end HodgeAtoms
