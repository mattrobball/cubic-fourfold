module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image

public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- The sectionwise scalar action on `moduleDirectImage` is restriction along the
adjoint of the ringed-topos structure map. -/
theorem moduleDirectImage_smul_app
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S)
    (M : SheafOfModules.{w} (ringCatSheaf S)) (U : Cᵒᵖ)
    (r : (ringCatSheaf R).obj.obj U)
    (m : ((moduleDirectImage φ).obj M).val.obj U) :
    r • m =
      @SMul.smul ((ringCatSheaf ((ringedDirectImage φ.geometric).obj S)).obj.obj U)
        ((moduleDirectImageOverDirectImageRing φ M).val.obj U) _
        ((RingCat.Hom.hom
          (((sheafCompose J (forget₂ CommRingCat RingCat.{w})).map
            (((RingedToposMorphism.ringedInverseDirectAdjunction φ.geometric).homEquiv R S)
              φ.structureMap)).hom.app U)) r) m := by
  dsimp only [moduleDirectImage]
  exact ModuleCat.restrictScalars.smul_def _ r m

end CategoryTheory.Sheaf
