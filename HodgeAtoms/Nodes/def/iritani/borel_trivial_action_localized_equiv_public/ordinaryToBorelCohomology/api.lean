module

public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
import all HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

/-- On a pure homogeneous ordinary cohomology class of degree `k`, `ordinaryToBorelCohomology`
pulls back along the finite-model projection `E_k ×_T F → F` in degree `k`. -/
theorem ordinaryToBorelCohomology_apply_of
    (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (htriv : ∀ (t : ℂˣ) (x : F), t • x = x) (k : ℕ)
    (a : (TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) :
    ordinaryToBorelCohomology F htriv
        (DirectSum.of (fun q =>
          ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q : Type)) k a) =
      DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ) F q : Type)) k
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (finiteModelProjection F htriv k) k).hom a) := by
  unfold ordinaryToBorelCohomology
  dsimp only
  rw [DirectSum.toAlgebra_apply]
  refine (DirectSum.toSemiring_of _ _ _ k _).trans ?_
  rfl

end HodgeAtoms
