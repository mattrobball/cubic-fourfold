module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.IsCanonicalNativeZariskiLiftMonoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiLiftComplexes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiLiftLocalization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiModuleLift_flat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.ringed_site_derived_flat_tensor_iso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedSingleTensorIso.api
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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiLiftCanonicalApi.api
public import StacksFrontier.Homology.MapHomologicalComplexMonoidal
public import Mathlib.CategoryTheory.Localization.Monoidal.Functor
public import StacksFrontier.CategoryTheory.Localization.MonoidalLiftUnique
public import TauCeti.CategoryTheory.Monoidal.Subcategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.ringedSiteLocalizationMonoidal
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import Mathlib.Algebra.Homology.Monoidal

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

/-- The lift as a functor between the flat-term K-flat subcategories. -/
abbrev liftOnFlat :
    (FlatKFlat T).FullSubcategory ⥤ (FlatKFlatZ T).FullSubcategory :=
  (FlatKFlatZ T).lift ((FlatKFlat T).ι ⋙ liftComplex T)
    (fun K => liftComplex_mem T K.obj K.property)

instance monoidalCategoryCochainSource (T : Scheme.{0}) :
    MonoidalCategory (CochainComplex T.Modules ℤ) :=
  HomologicalComplex.monoidalCategory T.Modules (ComplexShape.up ℤ)

/-- The degreewise lift is monoidal. -/
@[instance_reducible]
def liftComplex_monoidal : (liftComplex T).Monoidal := by
  letI : (nativeZariskiModuleLift T).Monoidal := Classical.choose (nativeZariskiModuleLift_monoidal_exists T)
  haveI : ∀ ι : Type, PreservesColimitsOfShape (Discrete ι) (nativeZariskiModuleLift T) :=
    fun ι => nativeZariskiModuleLift_preservesCoproducts T
  exact Stacks.CategoryTheory.Functor.mapHomologicalComplexMonoidal (nativeZariskiModuleLift T)

/-- The lift restricted to flat-term K-flat complexes is monoidal. -/
@[instance_reducible]
def liftOnFlat_monoidal : (liftOnFlat T).Monoidal := by
  letI : (liftComplex T).Monoidal := liftComplex_monoidal T
  exact ObjectProperty.monoidalLift (FlatKFlatZ T) ((FlatKFlat T).ι ⋙ liftComplex T)
    (fun K => liftComplex_mem T K.obj K.property)

/-! ### The quotient functors on the flat-term K-flat categories -/

/-- The source localization functor: quotient of flat-term K-flat complexes on `T`. -/
abbrev sourceQ : (FlatKFlat T).FullSubcategory ⥤ DerivedCategory T.Modules :=
  (FlatKFlat T).ι ⋙ DerivedCategory.Q

/-- The target localization functor: quotient of flat-term K-flat complexes on the lifted site. -/
abbrev targetQ :
    (FlatKFlatZ T).FullSubcategory ⥤
      DerivedCategory (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} T).1)) :=
  (FlatKFlatZ T).ι ⋙ DerivedCategory.Q

/-- The source quasi-isomorphism property. -/
abbrev sourceW : MorphismProperty (FlatKFlat T).FullSubcategory :=
  (HomologicalComplex.quasiIso T.Modules (ComplexShape.up ℤ)).inverseImage (FlatKFlat T).ι

/-- The target quasi-isomorphism property. -/
abbrev targetW : MorphismProperty (FlatKFlatZ T).FullSubcategory :=
  (HomologicalComplex.quasiIso (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} T).1))
    (ComplexShape.up ℤ)).inverseImage (FlatKFlatZ T).ι

/-- The source flat-term K-flat localization is monoidal. -/
@[instance_reducible]
noncomputable def sourceQ_monoidal :
    letI : MonoidalCategory (DerivedCategory T.Modules) := schemeDerivedMonoidal T
    (sourceQ T).Monoidal :=
  SchemeFlatCochain.quotientMonoidal T.sheaf

/-- The target flat-term K-flat localization is monoidal. -/
@[instance_reducible]
noncomputable def targetQ_monoidal :
    letI : MonoidalCategory (DerivedCategory (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} T).1))) :=
      derived_monoidal_structure (zariskiLiftedCommRingSheaf.{0, 1} T).1
    (targetQ T).Monoidal :=
  SchemeFlatCochain.quotientMonoidal (zariskiLiftedCommRingSheaf.{0, 1} T).1

/-- The tensorator of the source localization is the canonical tensor comparison. -/
theorem sourceQ_monoidal_μ (X Y : (FlatKFlat T).FullSubcategory) :
    letI : MonoidalCategory (DerivedCategory T.Modules) := schemeDerivedMonoidal T
    letI : (sourceQ T).Monoidal := sourceQ_monoidal T
    Functor.LaxMonoidal.μ (sourceQ T) X Y =
      (ringedSiteDerivedFlatTensorIso.{0, 1} T.sheaf X.obj Y.obj X.property Y.property).hom :=
  (ringedSiteDerivedFlatTensorIso_hom.{0, 1} T.sheaf X.obj Y.obj X.property Y.property).symm

/-- The unit comparison of the source localization is the canonical tensor unit isomorphism. -/
theorem sourceQ_monoidal_ε :
    letI : MonoidalCategory (DerivedCategory T.Modules) := schemeDerivedMonoidal T
    letI : (sourceQ T).Monoidal := sourceQ_monoidal T
    Functor.LaxMonoidal.ε (sourceQ T) = (schemeDerivedTensorUnitIso T).hom := by
  exact (schemeDerivedTensorUnitIso_hom_eq T).symm

/-- The tensorator of the target localization is the canonical tensor comparison. -/
theorem targetQ_monoidal_μ (X Y : (FlatKFlatZ T).FullSubcategory) :
    letI : MonoidalCategory (DerivedCategory
        (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} T).1))) :=
      derived_monoidal_structure (zariskiLiftedCommRingSheaf.{0, 1} T).1
    letI : (targetQ T).Monoidal := targetQ_monoidal T
    Functor.LaxMonoidal.μ (targetQ T) X Y =
      (ringedSiteDerivedFlatTensorIso.{1, 1} (zariskiLiftedCommRingSheaf.{0, 1} T).1
        X.obj Y.obj X.property Y.property).hom :=
  (ringedSiteDerivedFlatTensorIso_hom.{1, 1} (zariskiLiftedCommRingSheaf.{0, 1} T).1
    X.obj Y.obj X.property Y.property).symm

/-- The unit comparison of the target localization is the canonical tensor unit isomorphism. -/
theorem targetQ_monoidal_ε :
    letI : MonoidalCategory (DerivedCategory
        (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} T).1))) :=
      derived_monoidal_structure (zariskiLiftedCommRingSheaf.{0, 1} T).1
    letI : (targetQ T).Monoidal := targetQ_monoidal T
    Functor.LaxMonoidal.ε (targetQ T) =
      (DerivedCategory.quotientCompQhIso
        (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} T).1))).hom.app
        (HomologicalComplex.tensorUnit
          (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} T).1))
          (ComplexShape.up ℤ)) := by
  letI := zariskiHasDerivedCategory T
  letI : MonoidalCategory (DerivedCategory
      (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} T).1))) :=
    derived_monoidal_structure (zariskiLiftedCommRingSheaf.{0, 1} T).1
  letI : (targetQ T).Monoidal := targetQ_monoidal T
  let R := (zariskiLiftedCommRingSheaf.{0, 1} T).1
  let A := SheafOfModules.{1} (ringCatSheaf R)
  letI : MonoidalCategory (CochainComplex A ℤ) := (SchemeFlatCochain.sourceData R).monoidal
  letI : (SchemeFlatCochain.sourceData R).flatKFlat.IsMonoidal :=
    flat_kflat_monoidal_closure R
  letI : HasDerivedCategory.{1} A := zariskiHasDerivedCategory T
  letI := SchemeFlatCochain.localizationMonoidal R
  have hεL0 : Functor.LaxMonoidal.ε ((SchemeFlatCochain.localizationData R).functor) = 𝟙 _ := rfl
  have htr := Functor.Monoidal.transport_ε
    (F := (SchemeFlatCochain.localizationData R).functor)
    (G := (SchemeFlatCochain.sourceData R).flatKFlat.ι ⋙ DerivedCategory.Q (C := A))
    (i := Functor.isoWhiskerLeft (SchemeFlatCochain.sourceData R).flatKFlat.ι
      (DerivedCategory.quotientCompQhIso A))
  rw [hεL0, Category.id_comp] at htr
  exact htr

/-- The source flat-term K-flat localization `sourceQ` is a localization at `sourceW`. -/
instance sourceQ_isLocalization : (sourceQ T).IsLocalization (sourceW T) := by
  have h := flatSubcategoryQ_isLocalization.{0, 1} (R := T.sheaf)
  exact h

/-- The target flat-term K-flat localization `targetQ` is a localization at `targetW`. -/
instance targetQ_isLocalization : (targetQ T).IsLocalization (targetW T) := by
  letI : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} T).1)) :=
    zariskiHasDerivedCategory T
  have h := flatSubcategoryQ_isLocalization.{1, 1} (R := (zariskiLiftedCommRingSheaf.{0, 1} T).1)
  exact h


/-! ### The lifting isomorphism -/

/-- The derived lift of the flat-term K-flat lift is the native Zariski derived lift. -/
noncomputable def liftOnFlat_factor :
    (liftOnFlat T) ⋙ targetQ T ≅
      (FlatKFlat T).ι ⋙ liftComplex T ⋙ DerivedCategory.Q :=
  Iso.refl _

/-- The lifting isomorphism for the native Zariski module lift. -/
noncomputable def liftOnFlat_lifting_iso :
    sourceQ T ⋙ nativeZariskiDerivedLift T ≅ liftOnFlat T ⋙ targetQ T := by
  refine (Functor.isoWhiskerLeft (FlatKFlat T).ι
    (nativeZariskiModuleLift T).mapDerivedCategoryFactors).trans ?_
  exact (liftOnFlat_factor T).symm

/-- The lifting condition holds. -/
noncomputable instance liftOnFlat_lifting :
    Localization.Lifting (sourceQ T) (sourceW T) (liftOnFlat T ⋙ targetQ T)
      (nativeZariskiDerivedLift T) :=
  ⟨(liftOnFlat_lifting_iso T)⟩

/-! ### The descended monoidal structure -/

/-- The descended monoidal structure on the native Zariski derived lift. -/
@[instance_reducible]
noncomputable def descendedMonoidal :
    letI := zariskiHasDerivedCategory T
    letI : MonoidalCategory (DerivedCategory T.Modules) := schemeDerivedMonoidal T
    letI : MonoidalCategory (DerivedCategory (SheafOfModules.{1}
        (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} T).1))) :=
      derived_monoidal_structure (zariskiLiftedCommRingSheaf.{0, 1} T).1
    (nativeZariskiDerivedLift T).Monoidal := by
  letI := zariskiHasDerivedCategory T
  letI : MonoidalCategory (DerivedCategory T.Modules) := schemeDerivedMonoidal T
  letI : MonoidalCategory (DerivedCategory (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} T).1))) :=
    derived_monoidal_structure (zariskiLiftedCommRingSheaf.{0, 1} T).1
  letI : (sourceQ T).Monoidal := sourceQ_monoidal T
  letI : (targetQ T).Monoidal := targetQ_monoidal T
  letI : (liftOnFlat T).Monoidal := liftOnFlat_monoidal T
  exact Localization.Monoidal.functorMonoidalOfComp (sourceQ T) (sourceW T)
    (nativeZariskiDerivedLift T) (liftOnFlat T ⋙ targetQ T)

/-- The tensorator of the descended monoidal structure. -/
theorem descendedMonoidal_μ (X Y : (FlatKFlat T).FullSubcategory) :
    letI := zariskiHasDerivedCategory T
    letI : MonoidalCategory (DerivedCategory T.Modules) := schemeDerivedMonoidal T
    letI : MonoidalCategory (DerivedCategory
        (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} T).1))) :=
      derived_monoidal_structure (zariskiLiftedCommRingSheaf.{0, 1} T).1
    letI : (sourceQ T).Monoidal := sourceQ_monoidal T
    letI : (targetQ T).Monoidal := targetQ_monoidal T
    letI : (liftOnFlat T).Monoidal := liftOnFlat_monoidal T
    letI : (nativeZariskiDerivedLift T).Monoidal := descendedMonoidal T
    Functor.LaxMonoidal.μ (nativeZariskiDerivedLift T)
        ((sourceQ T).obj X) ((sourceQ T).obj Y) =
      ((Localization.Lifting.iso (sourceQ T) (sourceW T)
          (liftOnFlat T ⋙ targetQ T) (nativeZariskiDerivedLift T)).hom.app X ⊗ₘ
        (Localization.Lifting.iso (sourceQ T) (sourceW T)
          (liftOnFlat T ⋙ targetQ T) (nativeZariskiDerivedLift T)).hom.app Y) ≫
        Functor.LaxMonoidal.μ (liftOnFlat T ⋙ targetQ T) X Y ≫
        (Localization.Lifting.iso (sourceQ T) (sourceW T)
          (liftOnFlat T ⋙ targetQ T) (nativeZariskiDerivedLift T)).inv.app (X ⊗ Y) ≫
        (nativeZariskiDerivedLift T).map (Functor.OplaxMonoidal.δ (sourceQ T) X Y) := by
  letI := zariskiHasDerivedCategory T
  letI : MonoidalCategory (DerivedCategory T.Modules) := schemeDerivedMonoidal T
  letI : MonoidalCategory (DerivedCategory
      (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} T).1))) :=
    derived_monoidal_structure (zariskiLiftedCommRingSheaf.{0, 1} T).1
  letI : (sourceQ T).Monoidal := sourceQ_monoidal T
  letI : (targetQ T).Monoidal := targetQ_monoidal T
  letI : (liftOnFlat T).Monoidal := liftOnFlat_monoidal T
  letI : (nativeZariskiDerivedLift T).Monoidal := descendedMonoidal T
  exact Localization.Monoidal.functorMonoidalOfComp_μ (sourceQ T) (sourceW T)
    (nativeZariskiDerivedLift T) (liftOnFlat T ⋙ targetQ T) X Y

/-- The unit comparison of the descended monoidal structure. -/
theorem descendedMonoidal_ε :
    letI := zariskiHasDerivedCategory T
    letI : MonoidalCategory (DerivedCategory T.Modules) := schemeDerivedMonoidal T
    letI : MonoidalCategory (DerivedCategory
        (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} T).1))) :=
      derived_monoidal_structure (zariskiLiftedCommRingSheaf.{0, 1} T).1
    letI : (sourceQ T).Monoidal := sourceQ_monoidal T
    letI : (targetQ T).Monoidal := targetQ_monoidal T
    letI : (liftOnFlat T).Monoidal := liftOnFlat_monoidal T
    letI : (nativeZariskiDerivedLift T).Monoidal := descendedMonoidal T
    Functor.LaxMonoidal.ε (nativeZariskiDerivedLift T) =
      Functor.LaxMonoidal.ε (liftOnFlat T ⋙ targetQ T) ≫
        (Localization.Lifting.iso (sourceQ T) (sourceW T)
          (liftOnFlat T ⋙ targetQ T) (nativeZariskiDerivedLift T)).inv.app
            (𝟙_ (FlatKFlat T).FullSubcategory) ≫
        (nativeZariskiDerivedLift T).map (Functor.OplaxMonoidal.η (sourceQ T)) := by
  letI := zariskiHasDerivedCategory T
  letI : MonoidalCategory (DerivedCategory T.Modules) := schemeDerivedMonoidal T
  letI : MonoidalCategory (DerivedCategory
      (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} T).1))) :=
    derived_monoidal_structure (zariskiLiftedCommRingSheaf.{0, 1} T).1
  letI : (sourceQ T).Monoidal := sourceQ_monoidal T
  letI : (targetQ T).Monoidal := targetQ_monoidal T
  letI : (liftOnFlat T).Monoidal := liftOnFlat_monoidal T
  letI : (nativeZariskiDerivedLift T).Monoidal := descendedMonoidal T
  exact Localization.Monoidal.functorMonoidalOfComp_ε (sourceQ T) (sourceW T)
    (nativeZariskiDerivedLift T) (liftOnFlat T ⋙ targetQ T)

/-- The tensorator of the degreewise lift on flat-term complexes. -/
noncomputable def liftTensorator (K M : CochainComplex T.Modules ℤ) :
    HomologicalComplex.tensorObj ((liftComplex T).obj K) ((liftComplex T).obj M) ⟶
      (liftComplex T).obj (HomologicalComplex.tensorObj K M) := by
  letI : (liftComplex T).Monoidal := liftComplex_monoidal T
  exact (Functor.Monoidal.μIso (liftComplex T) K M).hom

/-- On summands, the lifted tensorator is the canonical module-lift tensor comparison. -/
theorem liftTensorator_summand (K M : CochainComplex T.Modules ℤ)
    (p q n : ℤ) (hpq : p + q = n) :
    HomologicalComplex.ιTensorObj ((liftComplex T).obj K) ((liftComplex T).obj M) p q n hpq ≫
      (liftTensorator T K M).f n =
      nativeZariskiModuleLiftTensor T (K.X p) (M.X q) ≫
        (nativeZariskiModuleLift T).map
          (HomologicalComplex.ιTensorObj K M p q n hpq) := by
  letI : (nativeZariskiModuleLift T).Monoidal :=
    Classical.choose (nativeZariskiModuleLift_monoidal_exists T)
  haveI : ∀ ι : Type, PreservesColimitsOfShape (Discrete ι) (nativeZariskiModuleLift T) :=
    fun ι => nativeZariskiModuleLift_preservesCoproducts T
  have hμ : ∀ (X Y : T.Modules),
      Functor.LaxMonoidal.μ (nativeZariskiModuleLift T) X Y =
        nativeZariskiModuleLiftTensor T X Y :=
    (Classical.choose_spec (nativeZariskiModuleLift_monoidal_exists T)).1
  have hsum := Stacks.CategoryTheory.Functor.ι_mapHomologicalComplexTensorator_hom
    (F := nativeZariskiModuleLift T) K M p q n hpq
  have h1 : liftTensorator T K M =
      (Stacks.CategoryTheory.Functor.mapHomologicalComplexTensorator
        (nativeZariskiModuleLift T) K M).hom := rfl
  rw [h1, hsum, hμ]

/-- The component of the lifting isomorphism is the derived-category factor of the module lift. -/
theorem liftOnFlat_lifting_iso_hom_app (Z : (FlatKFlat T).FullSubcategory) :
    (liftOnFlat_lifting_iso T).hom.app Z =
      (nativeZariskiModuleLift T).mapDerivedCategoryFactors.hom.app Z.obj := by
  have hcat : (liftOnFlat_lifting_iso T).hom.app Z =
      ((Functor.isoWhiskerLeft (FlatKFlat T).ι
        (nativeZariskiModuleLift T).mapDerivedCategoryFactors).hom).app Z ≫
          (liftOnFlat_factor T).symm.hom.app Z := rfl
  rw [hcat]
  unfold liftOnFlat_factor
  rw [Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Iso.refl_symm, Iso.refl_hom,
    NatTrans.id_app]
  exact Category.comp_id _

/-- The monoidal structure on the module lift, from the existence theorem. -/
@[instance_reducible]
noncomputable def nativeZariskiModuleLiftMonoidal : (nativeZariskiModuleLift T).Monoidal :=
  Classical.choose (nativeZariskiModuleLift_monoidal_exists T)

attribute [local instance] liftComplex_monoidal liftOnFlat_monoidal sourceQ_monoidal targetQ_monoidal
attribute [local instance] nativeZariskiModuleLiftMonoidal

/-- The tensorator of the chosen monoidal structure on the module lift. -/
theorem nativeZariskiModuleLiftMonoidal_μ (M N : T.Modules) :
    Functor.LaxMonoidal.μ (nativeZariskiModuleLift T) M N =
      nativeZariskiModuleLiftTensor T M N :=
  (Classical.choose_spec (nativeZariskiModuleLift_monoidal_exists T)).1 M N

/-- The unit comparison of the chosen monoidal structure on the module lift. -/
theorem nativeZariskiModuleLiftMonoidal_ε :
    Functor.LaxMonoidal.ε (nativeZariskiModuleLift T) =
      (TauCeti.SheafOfModules.sheafificationUnitIso
        (zariskiLiftedCommRingSheaf.{0, 1} T).1).inv :=
  (Classical.choose_spec (nativeZariskiModuleLift_monoidal_exists T)).2

/-- The target quotient of the lifted tensorator is the derived quotient map of the tensorator. -/
theorem targetQ_map_liftOnFlat_μ (K M : CochainComplex T.Modules ℤ) (hK : FlatKFlat T K) (hM : FlatKFlat T M) :
    (targetQ T).map (Functor.LaxMonoidal.μ (liftOnFlat T) ⟨K, hK⟩ ⟨M, hM⟩) =
      DerivedCategory.Q.map (liftTensorator T K M) := by
  have h1 : Functor.LaxMonoidal.μ (liftOnFlat T) ⟨K, hK⟩ ⟨M, hM⟩ =
      ObjectProperty.homMk
        (Functor.LaxMonoidal.μ ((FlatKFlat T).ι ⋙ liftComplex T) ⟨K, hK⟩ ⟨M, hM⟩) := rfl
  rw [h1, Functor.LaxMonoidal.comp_μ, ObjectProperty.ι_μ, CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

/-- The target quotient of the lifted unit comparison is the derived quotient map of the cochain unit of the module lift. -/
theorem targetQ_map_liftOnFlat_ε :
    (targetQ T).map (Functor.LaxMonoidal.ε (liftOnFlat T)) =
      DerivedCategory.Q.map
        (Stacks.CategoryTheory.Functor.mapHomologicalComplexUnitIso
          (nativeZariskiModuleLift T)).hom := by
  have h1 : Functor.LaxMonoidal.ε (liftOnFlat T) =
      ObjectProperty.homMk (Functor.LaxMonoidal.ε ((FlatKFlat T).ι ⋙ liftComplex T)) := rfl
  rw [h1, Functor.LaxMonoidal.comp_ε, ObjectProperty.ι_ε, CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

end NativeZariskiLiftAssembly

end HodgeAtoms

