module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.IsCanonicalNativeZariskiLiftMonoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiLiftComplexes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiLiftLocalization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiModuleLift_flat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.ringed_site_derived_flat_tensor_iso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure.flat_kflat_monoidal_closure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.flat_cochain_localization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.subcategory_localization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_preserves_kflat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions.exists.child1.child1
import TauCeti.Algebra.Homology.Monoidal.KFlat.Resolution
import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone
import TauCeti.Algebra.Homology.HomotopyCofiber
public import StacksFrontier.Homology.MapHomologicalComplexMonoidal
public import Mathlib.CategoryTheory.Localization.Monoidal.Functor
public import StacksFrontier.CategoryTheory.Localization.MonoidalLiftUnique
public import TauCeti.CategoryTheory.Monoidal.Subcategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.ringedSiteLocalizationMonoidal
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import Mathlib.Algebra.Homology.Monoidal

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiLiftAssembly
public noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack
open CategoryTheory.Sheaf MonoidalCategory MonoidalClosed HomologicalComplex
open scoped MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] TauCeti.SheafOfModules.monoidalPreadditive
attribute [local instance] TauCeti.SheafOfModules.monoidalCategory

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace NativeZariskiLiftAssembly
variable (T : Scheme.{0})

/-- The unit comparison of the descended monoidal structure against the canonical unit comparison. -/
theorem descendedMonoidal_ε₀ :
    letI := zariskiHasDerivedCategory T
    letI : MonoidalCategory (DerivedCategory T.Modules) := schemeDerivedMonoidal T
    letI : MonoidalCategory (DerivedCategory
        (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} T).1))) :=
      derived_monoidal_structure (zariskiLiftedCommRingSheaf.{0, 1} T).1
    letI : (nativeZariskiDerivedLift T).Monoidal := descendedMonoidal T
    let P : CochainComplex T.Modules ℤ ⥤ CochainComplex
        (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} T).1)) ℤ :=
      (nativeZariskiModuleLift T).mapHomologicalComplex (ComplexShape.up ℤ)
    ∃ ε₀ : HomologicalComplex.tensorUnit
        (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} T).1)) (ComplexShape.up ℤ) ⟶
        P.obj (HomologicalComplex.tensorUnit T.Modules (ComplexShape.up ℤ)),
      ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_
          (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} T).1)))).inv ≫ ε₀.f 0 =
        (TauCeti.SheafOfModules.sheafificationUnitIso (zariskiLiftedCommRingSheaf.{0, 1} T).1).inv ≫
          (nativeZariskiModuleLift T).map
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ T.Modules)).inv) ∧
      Functor.LaxMonoidal.ε (nativeZariskiDerivedLift T) ≫
          (nativeZariskiDerivedLift T).map (schemeDerivedTensorUnitIso T).hom ≫
          (nativeZariskiModuleLift T).mapDerivedCategoryFactors.hom.app
            (HomologicalComplex.tensorUnit T.Modules (ComplexShape.up ℤ)) =
        (DerivedCategory.quotientCompQhIso
            (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} T).1))).hom.app
            (HomologicalComplex.tensorUnit
              (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} T).1))
              (ComplexShape.up ℤ)) ≫
          DerivedCategory.Q.map ε₀ := by
  letI := zariskiHasDerivedCategory T
  letI : MonoidalCategory (DerivedCategory T.Modules) := schemeDerivedMonoidal T
  letI : MonoidalCategory (DerivedCategory
      (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} T).1))) :=
    derived_monoidal_structure (zariskiLiftedCommRingSheaf.{0, 1} T).1
  letI : (sourceQ T).Monoidal := sourceQ_monoidal T
  letI : (targetQ T).Monoidal := targetQ_monoidal T
  letI : (liftOnFlat T).Monoidal := liftOnFlat_monoidal T
  letI : (nativeZariskiDerivedLift T).Monoidal := descendedMonoidal T
  letI : (nativeZariskiModuleLift T).Monoidal := nativeZariskiModuleLiftMonoidal T
  refine ⟨(Stacks.CategoryTheory.Functor.mapHomologicalComplexUnitIso
    (nativeZariskiModuleLift T)).hom, ?_, ?_⟩
  · have hεF := nativeZariskiModuleLiftMonoidal_ε T
    have h0 := Stacks.CategoryTheory.Functor.mapHomologicalComplexUnitIso_hom_f_zero
      (F := nativeZariskiModuleLift T) (c := ComplexShape.up ℤ)
    rw [hεF] at h0
    have h2 := congrArg (· ≫ (nativeZariskiModuleLift T).map
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ T.Modules)).inv) h0
    rw [Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id] at h2
    have h2' := (Category.comp_id ((Stacks.CategoryTheory.Functor.mapHomologicalComplexUnitIso
      (nativeZariskiModuleLift T)).hom.f 0)).symm.trans h2
    rw [h2']
    rw [← Category.assoc, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  · have hεD : Functor.LaxMonoidal.ε (nativeZariskiDerivedLift T) =
        Functor.LaxMonoidal.ε (liftOnFlat T ⋙ targetQ T) ≫
          (Localization.Lifting.iso (sourceQ T) (sourceW T)
            (liftOnFlat T ⋙ targetQ T) (nativeZariskiDerivedLift T)).inv.app
              (𝟙_ (FlatKFlat T).FullSubcategory) ≫
          (nativeZariskiDerivedLift T).map (Functor.OplaxMonoidal.η (sourceQ T)) :=
      descendedMonoidal_ε T
    rw [hεD]
    have he : Localization.Lifting.iso (sourceQ T) (sourceW T)
        (liftOnFlat T ⋙ targetQ T) (nativeZariskiDerivedLift T) = liftOnFlat_lifting_iso T := rfl
    rw [he]
    rw [Functor.LaxMonoidal.comp_ε (liftOnFlat T) (targetQ T)]
    have hεL : Functor.LaxMonoidal.ε (sourceQ T) = (schemeDerivedTensorUnitIso T).hom :=
      sourceQ_monoidal_ε T
    have hηuL : ((nativeZariskiDerivedLift T).map (Functor.OplaxMonoidal.η (sourceQ T)) ≫
        (nativeZariskiDerivedLift T).map (schemeDerivedTensorUnitIso T).hom) ≫
        (nativeZariskiModuleLift T).mapDerivedCategoryFactors.hom.app
          (HomologicalComplex.tensorUnit T.Modules (ComplexShape.up ℤ)) =
        (nativeZariskiModuleLift T).mapDerivedCategoryFactors.hom.app
          (HomologicalComplex.tensorUnit T.Modules (ComplexShape.up ℤ)) := by
      rw [← CategoryTheory.Functor.map_comp, ← hεL,
        Functor.Monoidal.η_ε (sourceQ T), CategoryTheory.Functor.map_id, Category.id_comp]
    have hηu : (nativeZariskiDerivedLift T).map (Functor.OplaxMonoidal.η (sourceQ T)) ≫
        ((nativeZariskiDerivedLift T).map (schemeDerivedTensorUnitIso T).hom ≫
          (nativeZariskiModuleLift T).mapDerivedCategoryFactors.hom.app
            (HomologicalComplex.tensorUnit T.Modules (ComplexShape.up ℤ))) =
        (nativeZariskiModuleLift T).mapDerivedCategoryFactors.hom.app
          (HomologicalComplex.tensorUnit T.Modules (ComplexShape.up ℤ)) :=
      (Category.assoc _ _ _).symm.trans hηuL
    have hgs : (liftOnFlat_lifting_iso T).hom.app (𝟙_ (FlatKFlat T).FullSubcategory) =
        (nativeZariskiModuleLift T).mapDerivedCategoryFactors.hom.app
          (HomologicalComplex.tensorUnit T.Modules (ComplexShape.up ℤ)) :=
      liftOnFlat_lifting_iso_hom_app T (𝟙_ (FlatKFlat T).FullSubcategory)
    have hcancel : (liftOnFlat_lifting_iso T).inv.app (𝟙_ (FlatKFlat T).FullSubcategory) ≫
        (nativeZariskiModuleLift T).mapDerivedCategoryFactors.hom.app
          (HomologicalComplex.tensorUnit T.Modules (ComplexShape.up ℤ)) = 𝟙 _ := by
      rw [← hgs]
      exact (liftOnFlat_lifting_iso T).inv_hom_id_app _
    conv_lhs => simp only [Category.assoc]
    rw [hηu, hcancel, Category.comp_id]
    rw [targetQ_monoidal_ε T]
    rw [targetQ_map_liftOnFlat_ε T]

end NativeZariskiLiftAssembly

end HodgeAtoms
