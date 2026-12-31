module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import StacksFrontier.Deformation.ToposThickening.TrivializedThickeningComparison
import StacksFrontier.Cotangent.SheavesOfRings.RingedToposTransitivityTriangleDerived

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms

/-- The pullback of the small étale realization of a Cartesian finite locally free
module along a morphism of Deligne–Mumford stacks, read over the structure sheaf
comparison, is the small étale realization of the Cartesian pullback. -/
theorem bigJFixed_etale_bundle_pullback {X Z : StackInGroupoids.{0}}
    (w : StackInGroupoids.Hom X Z) (hZ : IsDeligneMumford Z) (hX : IsDeligneMumford X)
    (C : StackFiniteLocallyFreeModule Z) :
    Nonempty ((dmModulePullback w hZ hX).obj
        ((SheafOfModules.restrictScalars (structureSheafComparison Z).hom).obj
          (stackFiniteLocallyFree_toEtale C)) ≅
      (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback w C))) := by
  obtain ⟨e⟩ := stackFiniteLocallyFree_toEtale_pullback_iso w hZ hX C
  refine ⟨?_⟩
  rw [dmModulePullback_def]
  exact ((Stacks.SheafOfModules.restrictScalarsCompIso
      (structureSheafComparison X).hom (structureSheafComparison X).inv
      ((structureSheafComparison X).hom ≫ (structureSheafComparison X).inv) rfl _).symm ≪≫
    Stacks.SheafOfModules.restrictScalarsIdIso _
      (structureSheafComparison X).hom_inv_id _).symm ≪≫
    (SheafOfModules.restrictScalars (structureSheafComparison X).hom).mapIso e

end HodgeAtoms
