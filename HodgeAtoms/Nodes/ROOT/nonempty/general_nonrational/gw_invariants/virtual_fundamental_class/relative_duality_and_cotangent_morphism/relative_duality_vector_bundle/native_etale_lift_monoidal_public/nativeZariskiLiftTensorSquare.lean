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
attribute [local instance] TauCeti.SheafOfModules.monoidalClosed

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace NativeZariskiLiftAssembly
variable (T : Scheme.{0})

/-- The tensorator of the descended monoidal structure against the canonical tensor comparison. -/
theorem descendedMonoidal_μ_μKM (K M : CochainComplex T.Modules ℤ)
    (hK : CochainComplex.IsKFlat K ∧ ∀ i, _root_.Flat T.sheaf (K.X i))
    (hM : CochainComplex.IsKFlat M ∧ ∀ i, _root_.Flat T.sheaf (M.X i)) :
    letI := zariskiHasDerivedCategory T
    letI : MonoidalCategory (DerivedCategory T.Modules) := schemeDerivedMonoidal T
    letI : MonoidalCategory (DerivedCategory
        (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} T).1))) :=
      derived_monoidal_structure (zariskiLiftedCommRingSheaf.{0, 1} T).1
    letI : (nativeZariskiDerivedLift T).Monoidal := descendedMonoidal T
    let P : CochainComplex T.Modules ℤ ⥤ CochainComplex
        (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} T).1)) ℤ :=
      (nativeZariskiModuleLift T).mapHomologicalComplex (ComplexShape.up ℤ)
    ∃ μKM : HomologicalComplex.tensorObj (P.obj K) (P.obj M) ⟶
        P.obj (HomologicalComplex.tensorObj K M),
      (∀ (p q n : ℤ) (hpq : p + q = n),
        HomologicalComplex.ιTensorObj (P.obj K) (P.obj M) p q n hpq ≫ μKM.f n =
          nativeZariskiModuleLiftTensor T (K.X p) (M.X q) ≫
            (nativeZariskiModuleLift T).map
              (HomologicalComplex.ιTensorObj K M p q n hpq)) ∧
      Functor.LaxMonoidal.μ (nativeZariskiDerivedLift T)
          (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj M) ≫
        (nativeZariskiDerivedLift T).map (schemeDerivedFlatTensorIso T K M hK hM).hom ≫
        (nativeZariskiModuleLift T).mapDerivedCategoryFactors.hom.app
          (HomologicalComplex.tensorObj K M) =
      ((nativeZariskiModuleLift T).mapDerivedCategoryFactors.hom.app K ⊗ₘ
        (nativeZariskiModuleLift T).mapDerivedCategoryFactors.hom.app M) ≫
        (ringedSiteDerivedFlatTensorIso.{1, 1} (zariskiLiftedCommRingSheaf.{0, 1} T).1
          (P.obj K) (P.obj M) (liftComplex_mem T K hK) (liftComplex_mem T M hM)).hom ≫
        DerivedCategory.Q.map μKM := by
  letI := zariskiHasDerivedCategory T
  letI : MonoidalCategory (DerivedCategory T.Modules) := schemeDerivedMonoidal T
  letI : MonoidalCategory (DerivedCategory
      (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} T).1))) :=
    derived_monoidal_structure (zariskiLiftedCommRingSheaf.{0, 1} T).1
  letI : (sourceQ T).Monoidal := sourceQ_monoidal T
  letI : (targetQ T).Monoidal := targetQ_monoidal T
  letI : (liftOnFlat T).Monoidal := liftOnFlat_monoidal T
  letI : (nativeZariskiDerivedLift T).Monoidal := descendedMonoidal T
  let X : (FlatKFlat T).FullSubcategory := ⟨K, hK⟩
  let Y : (FlatKFlat T).FullSubcategory := ⟨M, hM⟩
  refine ⟨liftTensorator T K M, fun p q n hpq => liftTensorator_summand T K M p q n hpq, ?_⟩
  have hμ : Functor.LaxMonoidal.μ (nativeZariskiDerivedLift T)
        (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj M) =
      ((Localization.Lifting.iso (sourceQ T) (sourceW T)
          (liftOnFlat T ⋙ targetQ T) (nativeZariskiDerivedLift T)).hom.app X ⊗ₘ
        (Localization.Lifting.iso (sourceQ T) (sourceW T)
          (liftOnFlat T ⋙ targetQ T) (nativeZariskiDerivedLift T)).hom.app Y) ≫
        Functor.LaxMonoidal.μ (liftOnFlat T ⋙ targetQ T) X Y ≫
        (Localization.Lifting.iso (sourceQ T) (sourceW T)
          (liftOnFlat T ⋙ targetQ T) (nativeZariskiDerivedLift T)).inv.app (X ⊗ Y) ≫
        (nativeZariskiDerivedLift T).map (Functor.OplaxMonoidal.δ (sourceQ T) X Y) :=
    descendedMonoidal_μ T X Y
  rw [hμ]
  have he : Localization.Lifting.iso (sourceQ T) (sourceW T)
      (liftOnFlat T ⋙ targetQ T) (nativeZariskiDerivedLift T) = liftOnFlat_lifting_iso T := rfl
  rw [he]
  rw [Functor.LaxMonoidal.comp_μ (liftOnFlat T) (targetQ T) X Y]
  rw [targetQ_monoidal_μ T ((liftOnFlat T).obj X) ((liftOnFlat T).obj Y)]
  rw [targetQ_map_liftOnFlat_μ T K M hK hM]
  have hX : (liftOnFlat_lifting_iso T).hom.app X =
      (nativeZariskiModuleLift T).mapDerivedCategoryFactors.hom.app K :=
    liftOnFlat_lifting_iso_hom_app T X
  have hY : (liftOnFlat_lifting_iso T).hom.app Y =
      (nativeZariskiModuleLift T).mapDerivedCategoryFactors.hom.app M :=
    liftOnFlat_lifting_iso_hom_app T Y
  rw [hX, hY]
  have hs : (schemeDerivedFlatTensorIso T K M hK hM).hom =
      Functor.LaxMonoidal.μ (sourceQ T) X Y :=
    (sourceQ_monoidal_μ T X Y).symm
  have hδL : ((nativeZariskiDerivedLift T).map (Functor.OplaxMonoidal.δ (sourceQ T) X Y) ≫
      (nativeZariskiDerivedLift T).map (schemeDerivedFlatTensorIso T K M hK hM).hom) ≫
      (nativeZariskiModuleLift T).mapDerivedCategoryFactors.hom.app
        (HomologicalComplex.tensorObj K M) =
      (nativeZariskiModuleLift T).mapDerivedCategoryFactors.hom.app
        (HomologicalComplex.tensorObj K M) := by
    rw [← CategoryTheory.Functor.map_comp, hs,
      Functor.Monoidal.δ_μ (sourceQ T) X Y, CategoryTheory.Functor.map_id, Category.id_comp]
  have hδ : (nativeZariskiDerivedLift T).map (Functor.OplaxMonoidal.δ (sourceQ T) X Y) ≫
      ((nativeZariskiDerivedLift T).map (schemeDerivedFlatTensorIso T K M hK hM).hom ≫
        (nativeZariskiModuleLift T).mapDerivedCategoryFactors.hom.app
          (HomologicalComplex.tensorObj K M)) =
      (nativeZariskiModuleLift T).mapDerivedCategoryFactors.hom.app
        (HomologicalComplex.tensorObj K M) :=
    (Category.assoc _ _ _).symm.trans hδL
  have hgs : (liftOnFlat_lifting_iso T).hom.app (X ⊗ Y) =
      (nativeZariskiModuleLift T).mapDerivedCategoryFactors.hom.app
        (HomologicalComplex.tensorObj K M) :=
    liftOnFlat_lifting_iso_hom_app T (X ⊗ Y)
  have hcancel : (liftOnFlat_lifting_iso T).inv.app (X ⊗ Y) ≫
      (nativeZariskiModuleLift T).mapDerivedCategoryFactors.hom.app
        (HomologicalComplex.tensorObj K M) = 𝟙 _ := by
    rw [← hgs]
    exact (liftOnFlat_lifting_iso T).inv_hom_id_app _
  conv_lhs => simp only [Category.assoc]
  rw [hδ, hcancel, Category.comp_id]
  rfl

end NativeZariskiLiftAssembly

end HodgeAtoms
