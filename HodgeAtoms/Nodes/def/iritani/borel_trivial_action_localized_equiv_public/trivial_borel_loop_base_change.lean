module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.IsTensorProduct
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.borelLoopIsScalarTower
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_polynomial
import HodgeAtoms.Nodes.«def».iritani.polynomial_pair_base_change
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom.api

public noncomputable section

open CategoryTheory MonoidalCategory MvPolynomial
open scoped TensorProduct

namespace HodgeAtoms

/-- Before localization, both parameters act by polynomial scalar extension. -/
@[blueprint "trivial_borel_loop_base_change"]
theorem trivialBorelLoopBaseChange (F : Type) [TopologicalSpace F] [MulAction ℂˣ F]
    [ContinuousSMul ℂˣ F] (htriv : ∀ (t : ℂˣ) (x : F), t • x = x) :
    IsBaseChange (MvPolynomial Bool ℂ)
      (Polynomial.CAlgHom.comp (ordinaryToBorelCohomology F htriv)).toLinearMap := by
  let S := MvPolynomial Bool ℂ
  let A := OrdinaryCohomologyRing F ℂ
  let B := BorelLoopCohomologyRing F ℂ
  let i := ordinaryToBorelCohomology F htriv
  let e := borelTrivialActionPolynomialEquiv F htriv
  have he := borelTrivialActionPolynomialEquiv_spec F htriv
  let lam : Subring.center (BorelCohomologyRing F ℂ) :=
    ⟨borelLambda F ℂ, Subring.mem_center_iff.mpr (fun x => (borelLambda_comm F ℂ x).symm)⟩
  have hl : algebraMap S B (X true) = Polynomial.C (e Polynomial.X) := by
    rw [show e Polynomial.X = borelLambda F ℂ from he.2]
    exact borelLoopParamCenterHom_X_true F lam
  have hz : algebraMap S B (X false) = Polynomial.X :=
    borelLoopParamCenterHom_X_false F lam
  exact @polynomialPairBaseChange ℂ A (BorelCohomologyRing F ℂ)
    _ _ _ _ _ (borelLoopAlgebra F) (borelLoopIsScalarTower F) i e he.1 hl hz

end HodgeAtoms
