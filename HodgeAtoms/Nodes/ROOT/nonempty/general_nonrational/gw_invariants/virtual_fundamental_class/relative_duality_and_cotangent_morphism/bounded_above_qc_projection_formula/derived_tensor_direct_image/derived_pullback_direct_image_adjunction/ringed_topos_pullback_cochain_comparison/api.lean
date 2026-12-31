module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
public section
open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)
universe w
namespace CategoryTheory.Sheaf
variable {C D : Type w} [SmallCategory C] [SmallCategory D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
variable (φ : RingedToposMorphism R S)
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
/-- The cochain comparison is obtained from the derived counit and quotient comparisons. -/
theorem ringedToposPullbackCochainComparison_app
    (X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ) :
    letI : (modulePullback R S φ).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
    letI : ((modulePullback R S φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose_spec.2
    (ringedToposPullbackCochainComparison R S φ).app X =
      (ringedToposTotalLeftPullback R S φ).map
          ((DerivedCategory.quotientCompQhIso (SheafOfModules.{w} (ringCatSheaf R))).inv.app X) ≫
        (((modulePullback R S φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh).totalLeftDerivedCounit DerivedCategory.Qh
          (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
            (ComplexShape.up ℤ))).app
          ((HomotopyCategory.quotient _ _).obj X) ≫
        DerivedCategory.Qh.map
          (((modulePullback R S φ).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app X) ≫
        (DerivedCategory.quotientCompQhIso (SheafOfModules.{w} (ringCatSheaf S))).hom.app
          (((modulePullback R S φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj X) := by
  simp only [ringedToposPullbackCochainComparison, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Category.id_comp, Category.comp_id]
  rfl
end CategoryTheory.Sheaf
