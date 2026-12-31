module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.NormalCoordinates
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Basic
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open scoped AlgebraicGeometry BigOperators TensorProduct Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)






/-- The normal-bundle Chern factor `λ + c z` on `Z` (weight `+1`, trivial line). -/
def masterNormalFactorZPos (X : Over S) (I : X.left.IdealSheafData) (c : ℤ) :
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
    LocalizedBorelLoopCohomology (ComplexPoint Z[X,I]) ℂ :=
  letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
  localizedLambda (ComplexPoint Z[X,I]) + (c : ℂ) • localizedZ (ComplexPoint Z[X,I])



end HodgeAtoms
