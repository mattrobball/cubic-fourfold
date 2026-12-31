module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison.api

public section

open CategoryTheory Limits
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

/-- If `c ≫ d` is the identity and `s` is the identity, then `c ≫ s ≫ d ≫ r = r`. -/
theorem comp_cancel_middle {C : Type*} [Category* C] {A B Z : C} (c : A ⟶ B) (d : B ⟶ A)
    (h : c ≫ d = 𝟙 A) (s : B ⟶ B) (hs : s = 𝟙 B) (r : A ⟶ Z) :
    c ≫ s ≫ d ≫ r = r := by
  rw [hs, Category.id_comp, reassoc_of% h]

/-- For an exact functor `P` with a total left derived functor, the canonical map from the
exact extension of `P` to its left derived functor, followed by the derived counit at a
cochain complex, is the canonical comparison of `P` on cochain complexes. -/
theorem exactFunctor_leftDerivedLift_counit
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    (P : C ⥤ D) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    [(P.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))]
    (K : CochainComplex C ℤ) :
    (Functor.leftDerivedLift
        ((P.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalLeftDerived
          DerivedCategory.Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)))
        (Functor.totalLeftDerivedCounit _ _ _)
        (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
        P.mapDerivedCategory P.mapDerivedCategoryFactorsh.hom).app (DerivedCategory.Q.obj K) ≫
      ((P.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalLeftDerived
          DerivedCategory.Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))).map
          ((DerivedCategory.quotientCompQhIso C).inv.app K) ≫
        ((P.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh).totalLeftDerivedCounit DerivedCategory.Qh
          (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))).app
          ((HomotopyCategory.quotient _ _).obj K) ≫
        DerivedCategory.Qh.map
          ((P.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app K) ≫
        (DerivedCategory.quotientCompQhIso D).hom.app
          ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) =
      P.mapDerivedCategoryFactors.hom.app K := by
  erw [← NatTrans.naturality_assoc, Functor.leftDerived_fac_app_assoc]
  rw [Functor.mapDerivedCategoryFactorsh_hom_app]
  simp only [Category.assoc]
  erw [← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp]
  erw [← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp]
  erw [Iso.inv_hom_id_app]
  exact Category.comp_id _

universe w

/-- When module pullback along a morphism of ringed topoi is exact, the cochain comparison of
the derived pullback is inverse to the comparison through the exact extension. -/
theorem ringedToposPullbackCochainComparison_exact
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : Sheaf.RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [(Sheaf.modulePullback R S φ).Additive]
    [PreservesFiniteLimits (Sheaf.modulePullback R S φ)]
    [PreservesFiniteColimits (Sheaf.modulePullback R S φ)]
    [((Sheaf.modulePullback R S φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ))]
    (e : (Sheaf.modulePullback R S φ).mapDerivedCategory ≅
      Sheaf.ringedToposTotalLeftPullback R S φ)
    (he : e.hom = Functor.leftDerivedLift
      (((Sheaf.modulePullback R S φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).totalLeftDerived DerivedCategory.Qh
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)))
      (Functor.totalLeftDerivedCounit _ _ _)
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ))
      (Sheaf.modulePullback R S φ).mapDerivedCategory
      (Sheaf.modulePullback R S φ).mapDerivedCategoryFactorsh.hom)
    (X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ) :
    (Sheaf.ringedToposPullbackCochainComparison R S φ).app X ≫
      (Sheaf.modulePullback R S φ).mapDerivedCategoryFactors.inv.app X ≫
        e.hom.app (DerivedCategory.Q.obj X) =
      𝟙 ((Sheaf.ringedToposTotalLeftPullback R S φ).obj (DerivedCategory.Q.obj X)) := by
  have h : e.hom.app (DerivedCategory.Q.obj X) ≫
      (Sheaf.ringedToposPullbackCochainComparison R S φ).app X =
      (Sheaf.modulePullback R S φ).mapDerivedCategoryFactors.hom.app X := by
    rw [he, Sheaf.ringedToposPullbackCochainComparison_app]
    exact exactFunctor_leftDerivedLift_counit (Sheaf.modulePullback R S φ) X
  have h' : (Sheaf.ringedToposPullbackCochainComparison R S φ).app X =
      e.inv.app (DerivedCategory.Q.obj X) ≫
        (Sheaf.modulePullback R S φ).mapDerivedCategoryFactors.hom.app X := by
    rw [← h]
    exact (e.inv_hom_id_app_assoc _ _).symm
  rw [h', Category.assoc]
  erw [Iso.hom_inv_id_app_assoc]
  exact e.inv_hom_id_app _

end HodgeAtoms.Stack
