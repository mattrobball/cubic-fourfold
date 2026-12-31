module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.postcomp_slice_coherence
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.postcomp_slice_coherence

public section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms

open HodgeAtoms.Stack

/-- On objects, the strong transformation of target postcomposition is the postcomposition
functor on marked maps over the slice base. -/
theorem markedMapPostcompSlice_app_obj
    {Y Y' : Scheme.{0}} (sY : Y ⟶ Spec (.of ℂ)) (sY' : Y' ⟶ Spec (.of ℂ))
    (e : Y ≅ Y') (he : e.hom ≫ sY' = sY) (n : ℕ)
    (U : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ)
    (η : (markedMapSlicePseudofunctor sY n).obj U) :
    (((markedMapPostcompSlice sY sY' e he n).app U).toFunctor.obj η) =
      (markedMapPostcompApp sY sY' e he n U.as.unop).obj η := by
  rfl

end HodgeAtoms
