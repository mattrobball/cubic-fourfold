module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_augmentation_mate
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_augmentation_mate
public section
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe w
variable {C D C' D' : Type w} [SmallCategory C] [SmallCategory D] [SmallCategory C'] [SmallCategory D']
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
variable {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
variable {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}}
theorem ringedToposCotangentAugmentationMate_def (f : RingedToposMorphism R S) (f' : RingedToposMorphism R' S') (h : RingedToposMorphism R R') (g : RingedToposMorphism S S') (q : RingedToposMorphism.Iso (f.comp g) (h.comp f')) [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))] [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S'))] :
    ringedToposCotangentAugmentationMate f f' h g q = ((derivedPullbackDirectImageAdjunction.{w} S S' g).derivedAdj).homEquiv _ _ (ringedToposCotangentBaseChange.{w} f f' h g q) := by rfl
end HodgeAtoms.Stack
