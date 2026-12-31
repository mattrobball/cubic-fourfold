module

public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorZPos
import all HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorZPos
public import HodgeAtoms.Nodes.«def».iritani.localized_borel_loop_degree
import HodgeAtoms.Nodes.«def».iritani.localized_borel_loop_degree.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ.api

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)

/-- Unfolding equation for `masterNormalFactorZPos`. -/
theorem masterNormalFactorZPos_def (X : Over S) (I : X.left.IdealSheafData) (c : ℤ) :
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
    masterNormalFactorZPos X I c =
      localizedLambda (ComplexPoint Z[X,I]) + (c : ℂ) • localizedZ (ComplexPoint Z[X,I]) := by
  rfl

/-- The normal-weight factor `lambda + c z` on `Z` is homogeneous of loop degree `2`. -/
theorem masterNormalFactorZPos_mem_degree (X : Over S) (I : X.left.IdealSheafData) (c : ℤ) :
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
    masterNormalFactorZPos X I c ∈ localizedBorelLoopDegree (ComplexPoint Z[X,I]) ℂ 2 := by
  letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
  have hlam : localizedLambda (ComplexPoint Z[X,I]) ∈
      localizedBorelLoopDegree (ComplexPoint Z[X,I]) ℂ 2 := by
    rw [localizedLambda_def]
    exact localizedBorelLoopDegree_algebraMap_mem (ComplexPoint Z[X,I])
      (MvPolynomial.X true) 1 (MvPolynomial.isHomogeneous_X ℂ true)
  have hz : localizedZ (ComplexPoint Z[X,I]) ∈
      localizedBorelLoopDegree (ComplexPoint Z[X,I]) ℂ 2 := by
    rw [localizedZ_def]
    exact localizedBorelLoopDegree_algebraMap_mem (ComplexPoint Z[X,I])
      (MvPolynomial.X false) 1 (MvPolynomial.isHomogeneous_X ℂ false)
  rw [masterNormalFactorZPos_def]
  exact add_mem hlam (Submodule.smul_mem _ _ hz)

end HodgeAtoms
