module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.decomposition_of_matrices.cohomology_bases
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_images.restricted_center_shift_nilpotent.scalar_extension_matrix_of_invariant

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open scoped DirectSum

namespace HodgeAtoms

/-- The blowup basis vector of `IsKirwanSliceMatrices.pullbackIntertwining`, read in the cochain
model through the inverse of the cochain comparison, is the image of the vector under the inverse
of the complex Betti comparison of the space. -/
theorem pullbackIntertwining_mapRange_symm (T : TopCat.{0})
    (x : ⨁ r : ℕ, ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) :
    DFinsupp.mapRange (fun q y => (cochainModelComparison ℂ T q).inv.hom y) (fun _ => map_zero _) x =
      (complexBettiToTauCeti T).symm x := by
  have h1 : (complexBettiToTauCeti T).symm =
      DirectSum.congrLinearEquiv (fun n => complexBettiCompare T n) := by
    rw [complexBettiToTauCeti_eq_symm_congr, LinearEquiv.symm_symm]
    rfl
  rw [h1, DirectSum.coe_congrLinearEquiv]
  have h2 : (fun n => (complexBettiCompare T n).toLinearMap) =
      (fun n => (cochainModelComparison ℂ T n).inv.hom) := by
    funext n
    exact LinearMap.ext fun y => rfl
  rw [h2]
  rfl

end HodgeAtoms
