module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom.api

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory MvPolynomial
open scoped TensorProduct

namespace HodgeAtoms



/-- Scalar tower `ℂ → ℂ[λ, z] → H^*_{T×ℂˣ}(Y; ℂ)`. -/
instance borelLoopIsScalarTower (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] :
    IsScalarTower ℂ (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ) :=
  IsScalarTower.of_algebraMap_eq fun c => by
    change Polynomial.C (algebraMap ℂ (BorelCohomologyRing Y ℂ) c) =
      (borelLoopParamCenterHom Y ⟨borelLambda Y ℂ,
        Subring.mem_center_iff.mpr (fun x => (borelLambda_comm Y ℂ x).symm)⟩
        (MvPolynomial.C c)).1
    rw [borelLoopParamCenterHom_C]






end HodgeAtoms
