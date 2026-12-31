module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.complexify_fixed_borel_coefficients
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.complexify_mul
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology.pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.reference_novikov_commutation.change_pullback
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.localizedBorelPullback.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.borelLoopPullback.api
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.pullback
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.complexifyFixedBorelCoefficients_injective
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom.api

public section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

local notation "A" => HomogeneousParameterLocalization ℂ

variable {U F : Type}
  [TopologicalSpace U] [MulAction ℂˣ U] [ContinuousSMul ℂˣ U]
  [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
  (hu : ∀ (t : ℂˣ) (u : U), t • u = u) (hF : ∀ (t : ℂˣ) (x : F), t • x = x)
  (f : ContinuousMap U F) (hf : ∀ (t : ℂˣ) (x : U), f (t • x) = t • f x)

/-- Complexification of fixed cohomology commutes with pullback on spaces with trivial action. -/
theorem complexifyFixedBorelCoefficients_pullback
    (x : A ⊗[ℚ] OrdinaryCohomologyRing F ℚ) :
    localizedBorelPullback (R := ℂ) f hf (complexifyFixedBorelCoefficients F hF x) =
      complexifyFixedBorelCoefficients U hu
        ((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a y =>
    rw [LinearMap.baseChange_tmul, complexifyFixedBorelCoefficients_tmul,
      complexifyFixedBorelCoefficients_tmul, (trivialActionLocalizedHom_spec F hF).1,
      (trivialActionLocalizedHom_spec U hu).1, localizedBorelPullback_eq_lTensor,
      LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, borelLoopPullback_apply, Polynomial.map_C]
    have h := borelCohomologyRingPullback_ordinaryToBorel hu hF f hf
      (DirectSum.map (rationalToComplexCohomology (TopCat.of F)) y)
    have hc := ordinaryCohomologyPullback_change (TopCat.ofHom f) y
    erw [hc] at h
    exact congrArg (fun b => a ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C b) h

include hu in
/-- Vanishing of the restricted Laurent coefficients implies vanishing of the
rational fixed representative on the same test space. -/
theorem seidelSupportPullback {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (g : ContinuousMap F Y) (hg : ∀ (t : ℂˣ) (x : F), g (t • x) = t • g x)
    (x : A ⊗[ℚ] OrdinaryCohomologyRing F ℚ)
    (v : LocalizedBorelLoopCohomology Y ℂ) (a : ℤ → BorelCohomologyRing Y ℂ)
    (hv : BorelLoopExpansionAtInfinity Y ℂ v a)
    (hx : complexifyFixedBorelCoefficients F hF x = localizedBorelPullback (R := ℂ) g hg v)
    (hz : ∀ i, borelCohomologyRingPullback (R := ℂ) f hf
      (borelCohomologyRingPullback (R := ℂ) g hg (a i)) = 0) :
    (ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A x = 0 := by
  apply complexifyFixedBorelCoefficients_injective U hu
  rw [map_zero, ← complexifyFixedBorelCoefficients_pullback hu hF f hf, hx]
  have e := borelLoopExpansionAtInfinity_pullback U hu f hf _ _
    (borelLoopExpansionAtInfinity_pullback F hF g hg v a hv)
  rw [funext hz] at e
  exact borelLoopExpansionAtInfinity_eq_of_same _ _ e (borelLoopExpansionAtInfinity_zero _ _)

end HodgeAtoms
