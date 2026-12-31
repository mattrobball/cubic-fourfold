module

public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX
import all HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX
public import HodgeAtoms.Nodes.«def».iritani.localized_borel_loop_degree
import HodgeAtoms.Nodes.«def».iritani.localized_borel_loop_degree.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ.api

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

/-- Unfolding equation for `masterNormalFactorX`. -/
theorem masterNormalFactorX_def (X : Over S) (c : ℤ) :
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI : ContinuousSMul ℂˣ (ComplexPoint X) := trivialTorusAction_continuousSMul (ComplexPoint X)
    masterNormalFactorX X c =
      (0 : LocalizedBorelLoopCohomology (ComplexPoint X) ℂ) - localizedLambda (ComplexPoint X) +
        (c : ℂ) • localizedZ (ComplexPoint X) := by
  rfl

/-- The normal-weight factor `-lambda + c z` on `X` is homogeneous of loop degree `2`. -/
theorem masterNormalFactorX_mem_degree (X : Over S) (c : ℤ) :
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI : ContinuousSMul ℂˣ (ComplexPoint X) :=
      trivialTorusAction_continuousSMul (ComplexPoint X)
    masterNormalFactorX X c ∈ localizedBorelLoopDegree (ComplexPoint X) ℂ 2 := by
  letI : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI : ContinuousSMul ℂˣ (ComplexPoint X) :=
    trivialTorusAction_continuousSMul (ComplexPoint X)
  have hlam : localizedLambda (ComplexPoint X) ∈
      localizedBorelLoopDegree (ComplexPoint X) ℂ 2 := by
    rw [localizedLambda_def]
    exact localizedBorelLoopDegree_algebraMap_mem (ComplexPoint X)
      (MvPolynomial.X true) 1 (MvPolynomial.isHomogeneous_X ℂ true)
  have hz : localizedZ (ComplexPoint X) ∈ localizedBorelLoopDegree (ComplexPoint X) ℂ 2 := by
    rw [localizedZ_def]
    exact localizedBorelLoopDegree_algebraMap_mem (ComplexPoint X)
      (MvPolynomial.X false) 1 (MvPolynomial.isHomogeneous_X ℂ false)
  have hneg : (0 : LocalizedBorelLoopCohomology (ComplexPoint X) ℂ) -
      localizedLambda (ComplexPoint X) ∈ localizedBorelLoopDegree (ComplexPoint X) ℂ 2 := by
    simpa using neg_mem hlam
  rw [masterNormalFactorX_def]
  exact add_mem hneg (Submodule.smul_mem _ _ hz)

end HodgeAtoms
