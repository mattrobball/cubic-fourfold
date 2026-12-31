module

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

/-- Vanishing of a character projector forces the corresponding weight subsheaf to vanish. -/
theorem moduleWeightSubsheaf_isZero_of_projector_eq_zero {S : Scheme.{u}} (r : ℕ)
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
      H)
    (χ : TauCeti.SplitTorus.characterGroup (Fin r))
    (h : moduleWeightProjector r Y hY H hH lin χ = 0) :
    IsZero (moduleWeightSubsheaf r Y hY H hH lin χ) := by
  change IsZero (image (moduleWeightProjector r Y hY H hH lin χ))
  rw [IsZero.iff_id_eq_zero, ← cancel_mono (image.ι (moduleWeightProjector r Y hY H hH lin χ)),
    Category.id_comp, zero_comp]
  exact image.ι_zero' h

end HodgeAtoms
