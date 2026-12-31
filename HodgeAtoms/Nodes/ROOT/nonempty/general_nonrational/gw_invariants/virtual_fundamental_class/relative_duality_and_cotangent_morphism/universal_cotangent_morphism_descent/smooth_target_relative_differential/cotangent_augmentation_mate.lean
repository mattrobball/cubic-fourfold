module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change

public noncomputable section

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

attribute [local instance] _root_.Child1

/-- The adjoint transpose of cotangent base change under derived pullback
and direct image along the source side of the square. -/
@[blueprint "ringed_topos_cotangent_augmentation_mate"]
def ringedToposCotangentAugmentationMate
    (f : RingedToposMorphism R S) (f' : RingedToposMorphism R' S')
    (h : RingedToposMorphism R R') (g : RingedToposMorphism S S')
    (q : RingedToposMorphism.Iso (f.comp g) (h.comp f'))
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S'))] :
    ringedToposCotangentComplex.{w} f ⟶ (unboundedTotalDirectImage g).obj (ringedToposCotangentComplex.{w} f') :=
  let adj := (derivedPullbackDirectImageAdjunction.{w} S S' g).derivedAdj
  adj.homEquiv _ _ (ringedToposCotangentBaseChange.{w} f f' h g q)

end HodgeAtoms.Stack
