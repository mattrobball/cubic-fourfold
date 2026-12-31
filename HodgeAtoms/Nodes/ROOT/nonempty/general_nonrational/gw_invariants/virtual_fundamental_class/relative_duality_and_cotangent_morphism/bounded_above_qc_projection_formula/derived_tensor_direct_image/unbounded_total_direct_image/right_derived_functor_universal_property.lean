module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public meta import HodgeAtoms.Blueprint.Attr

public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}

/-- For a morphism of small ringed topoi, fix the derived-category localizations
and the existence instance used by the existing unbounded total right-derived
direct image. The functor is Mathlib's `totalRightDerived` of the degreewise
existing module direct image followed by localization, and its canonical
`totalRightDerivedUnit` satisfies the full `IsRightDerivedFunctor` universal
property. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.right_derived_functor_universal_property"]
theorem rightDerivedFunctorUniversalProperty
    (φ : CategoryTheory.Sheaf.RingedToposMorphism R S)
    [HasDerivedCategory (SheafOfModules (ringCatSheaf S))]
    [HasDerivedCategory (SheafOfModules (ringCatSheaf R))]
    [hAdd : (CategoryTheory.Sheaf.moduleDirectImage φ).Additive]
    [((@Functor.mapHomologicalComplex ℤ _ _ _ _ _ _
        (CategoryTheory.Sheaf.moduleDirectImage φ)
        (Functor.preservesZeroMorphisms_of_additive
          (CategoryTheory.Sheaf.moduleDirectImage φ)) (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q).HasRightDerivedFunctor
      (HomologicalComplex.quasiIso (SheafOfModules (ringCatSheaf S))
        (ComplexShape.up ℤ)))] :
    let F₀ := @Functor.mapHomologicalComplex ℤ _ _ _ _ _ _
      (CategoryTheory.Sheaf.moduleDirectImage φ)
      (Functor.preservesZeroMorphisms_of_additive
        (CategoryTheory.Sheaf.moduleDirectImage φ)) (ComplexShape.up ℤ)
    let Qₛ : CochainComplex (SheafOfModules (ringCatSheaf S)) ℤ ⥤
        DerivedCategory (SheafOfModules (ringCatSheaf S)) := DerivedCategory.Q
    let Qᵣ : CochainComplex (SheafOfModules (ringCatSheaf R)) ℤ ⥤
        DerivedCategory (SheafOfModules (ringCatSheaf R)) := DerivedCategory.Q
    let F := F₀ ⋙ Qᵣ
    let W := HomologicalComplex.quasiIso (SheafOfModules (ringCatSheaf S))
      (ComplexShape.up ℤ)
    let Rφstar := F.totalRightDerived Qₛ W
    let comparison := F.totalRightDerivedUnit Qₛ W
    Rφstar.IsRightDerivedFunctor comparison W := by
  infer_instance

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
