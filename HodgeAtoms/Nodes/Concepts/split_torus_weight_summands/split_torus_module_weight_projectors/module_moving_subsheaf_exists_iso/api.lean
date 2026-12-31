module

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.api
import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.api

public noncomputable section

open CategoryTheory Limits
open AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

/-- The moving subsheaf is the image of `1 - p`, compatibly with its inclusion. -/
theorem moduleMovingSubsheaf_exists_iso_image {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    (H : DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    (hH : (SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X.toSchPseudofunctor))) H)
    (lin : DmStackModuleLinearization S (splitTorusOver S (ULift.{u} (Fin r))).X hY
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y)
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2) hY)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2) hY)
      H) :
    ∃ e : moduleMovingSubsheaf r Y hY H hH lin ≅
        Limits.image (𝟙 H - moduleWeightProjector r Y hY H hH lin 1),
      e.hom ≫ Limits.image.ι (𝟙 H - moduleWeightProjector r Y hY H hH lin 1) =
        moduleMovingSubsheafInclusion r Y hY H hH lin := by
  refine ⟨Iso.refl _, ?_⟩
  rfl

end HodgeAtoms
