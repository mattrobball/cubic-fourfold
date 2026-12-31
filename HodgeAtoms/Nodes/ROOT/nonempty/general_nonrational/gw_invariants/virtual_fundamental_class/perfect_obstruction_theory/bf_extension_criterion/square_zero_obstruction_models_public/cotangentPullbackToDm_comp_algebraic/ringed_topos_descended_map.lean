module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentPullbackToDm_comp_algebraic.ringed_topos
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso.api.ringedToposCotangentDescendedMap_apply
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The descended cotangent comparison is the descent-pullback comparison
followed by the descended base-change map. -/
theorem descendedMap_eq_descentPullbackHomGen
    {C D D' E : Type (u + 1)} [SmallCategory C] [SmallCategory D] [SmallCategory D']
    [SmallCategory E]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {K' : GrothendieckTopology D'}
    {M : GrothendieckTopology E}
    {R : Sheaf J CommRingCat.{u + 1}} {B : Sheaf K CommRingCat.{u + 1}}
    {B' : Sheaf K' CommRingCat.{u + 1}} {R' : Sheaf M CommRingCat.{u + 1}}
    (ε : Sheaf.RingedToposMorphism R B) (ε' : Sheaf.RingedToposMorphism R' B')
    (η : Sheaf.RingedToposMorphism R R') (p : Sheaf.RingedToposMorphism B B')
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R'))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B'))]
    {T T' : Type (u + 1)} [SmallCategory T] [SmallCategory T']
    {MT : GrothendieckTopology T} {MT' : GrothendieckTopology T'}
    {ST : Sheaf MT CommRingCat.{u + 1}} {ST' : Sheaf MT' CommRingCat.{u + 1}}
    (q : Sheaf.RingedToposMorphism ST ST')
    (F : Sheaf.RingedToposMorphism ST B) (F' : Sheaf.RingedToposMorphism ST' B')
    (e : Sheaf.RingedToposMorphism.Iso (ε.comp p) (η.comp ε'))
    (d : Sheaf.RingedToposMorphism.Iso (F.comp p) (q.comp F'))
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf ST))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf ST'))] :
    ringedToposCotangentDescendedMap ε ε' η p q F F' e d =
      descentPullbackHomGen ε ε' η p e (ringedToposCotangentComplex.{u + 1} F) ≫
        (unboundedTotalDirectImage ε').map
          (ringedToposCotangentBaseChange.{u + 1} F F' q p d) := by
  have hform : descentPullbackHomGen ε ε' η p e (ringedToposCotangentComplex.{u + 1} F) =
      ((CategoryTheory.Sheaf.derivedPullbackDirectImageAdjunction.{u + 1}
        R' B' ε').derivedAdj).homEquiv _
        ((CategoryTheory.Sheaf.ringedToposTotalLeftPullback B B' p).obj
          (ringedToposCotangentComplex.{u + 1} F))
        ((ringedToposDerivedPullbackSquareIso ε ε' η p e).hom.app
            ((unboundedTotalDirectImage ε).obj (ringedToposCotangentComplex.{u + 1} F)) ≫
          (CategoryTheory.Sheaf.ringedToposTotalLeftPullback B B' p).map
            (((CategoryTheory.Sheaf.derivedPullbackDirectImageAdjunction.{u + 1}
              R B ε).derivedAdj).counit.app (ringedToposCotangentComplex.{u + 1} F))) :=
    descentPullbackHomGen_apply ε ε' η p e (ringedToposCotangentComplex.{u + 1} F)
  rw [ringedToposCotangentDescendedMap_apply, hform]
  dsimp only
  rw [← Category.assoc]
  rw [Adjunction.homEquiv_naturality_right]
  rfl

end HodgeAtoms.Stack
