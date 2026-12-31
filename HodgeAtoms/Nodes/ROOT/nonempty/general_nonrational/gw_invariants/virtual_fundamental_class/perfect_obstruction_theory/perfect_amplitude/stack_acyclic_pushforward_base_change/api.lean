module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.proper_direct_image_upper_bound.proper_stack_direct_image_cohomological_bound_homology
import all HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.proper_direct_image_upper_bound.proper_stack_direct_image_cohomological_bound_homology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_k_injective_replacement

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

theorem unboundedTotalDirectImageComparison_app
    {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : Sheaf.RingedToposMorphism R S)
    [HasDerivedCategory (SheafOfModules (ringCatSheaf S))]
    [HasDerivedCategory (SheafOfModules (ringCatSheaf R))]
    [hAdd : (Sheaf.moduleDirectImage φ).Additive]
    (Y : HomotopyCategory (SheafOfModules (ringCatSheaf S)) (ComplexShape.up ℤ)) :
    let hder := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.hasRightDerived_of_kInjectiveReplacement φ
      (fun K => _root_.unbounded_k_injective_replacement _ _ _ K)
    letI : (((Sheaf.moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q).HasRightDerivedFunctor
        (HomologicalComplex.quasiIso (SheafOfModules (ringCatSheaf S)) (ComplexShape.up ℤ))) :=
      hder.choose_spec
    (unboundedTotalDirectImageComparison φ).app Y =
      (DerivedCategory.quotientCompQhIso (SheafOfModules (ringCatSheaf R))).hom.app
          (((Sheaf.moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj Y.as) ≫
        (((Sheaf.moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q
          (HomologicalComplex.quasiIso (SheafOfModules (ringCatSheaf S)) (ComplexShape.up ℤ))).app Y.as ≫
        (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.unboundedTotalDirectImage φ).map
          ((DerivedCategory.quotientCompQhIso (SheafOfModules (ringCatSheaf S))).inv.app Y.as) := by
  dsimp only
  unfold unboundedTotalDirectImageComparison
  rfl

end HodgeAtoms.Stack
