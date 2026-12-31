module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedMonoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor
public import TauCeti.Algebra.Homology.Monoidal.Summand
public import TauCeti.Algebra.Homology.Monoidal.Preadditive
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Symmetry
public import TauCeti.Algebra.Homology.Monoidal.Braiding
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.Localization.Monoidal.Braided
public import Mathlib.CategoryTheory.Localization.Predicate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_braided.schemeDerivedPullbackBraidedSteps

public noncomputable section

open CategoryTheory AlgebraicGeometry HomologicalComplex MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] _root_.HodgeAtoms.instHasLeftDerivedFunctorHomologicalComplexIntModulesUpDerivedCategoryCompMapHomologicalComplexPullbackQQuasiIso_hodgeAtoms

set_option synthInstance.maxSize 512

universe u w


theorem schemeDerivedPullbackBraided_hg {S' S : Scheme.{u}} (g : S' ⟶ S) :
    let AY := SheafOfModules.{u} (ringCatSheaf S.sheaf)
    let AX := SheafOfModules.{u} (ringCatSheaf S'.sheaf)
    let F : AY ⥤ AX := Scheme.Modules.pullback g
    let P : CochainComplex AY ℤ ⥤ CochainComplex AX ℤ :=
      (Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℤ)
    let W := HomologicalComplex.quasiIso AY (ComplexShape.up ℤ)
    letI : (P ⋙ DerivedCategory.Q).HasLeftDerivedFunctor W :=
      (Scheme.Modules.hasAbsoluteLeftDerivedPullback g).choose
    let L := (P ⋙ DerivedCategory.Q).totalLeftDerived DerivedCategory.Q W
    letI : MonoidalCategory (DerivedCategory AY) := schemeDerivedMonoidal S
    letI : MonoidalCategory (DerivedCategory AX) := schemeDerivedMonoidal S'
    letI : SymmetricCategory (DerivedCategory AY) := derived_symmetric_monoidal_tensor S.sheaf
    letI : SymmetricCategory (DerivedCategory AX) := derived_symmetric_monoidal_tensor S'.sheaf
    letI : (L).OplaxMonoidal := schemeDerivedPullbackOplax g
    letI : MonoidalPreadditive (SheafOfModules.{u} (ringCatSheaf S.sheaf)) := inferInstance
    letI : MonoidalPreadditive (SheafOfModules.{u} (ringCatSheaf S'.sheaf)) := inferInstance
    letI : Functor.Additive (Scheme.Modules.pullback g) := inferInstance
    letI : CategoryTheory.Limits.PreservesColimitsOfSize.{0, 0} (Scheme.Modules.pullback g) :=
      (Scheme.Modules.pullbackPushforwardAdjunction g).leftAdjoint_preservesColimits
    letI : CategoryTheory.Limits.PreservesColimitsOfSize.{0, 0} F :=
      (Scheme.Modules.pullbackPushforwardAdjunction g).leftAdjoint_preservesColimits
    letI : MonoidalCategory (CochainComplex AY ℤ) :=
      (SchemeFlatCochain.sourceData S.sheaf).monoidal
    letI : MonoidalCategory (CochainComplex AX ℤ) :=
      (SchemeFlatCochain.sourceData S'.sheaf).monoidal
    letI : MonoidalPreadditive
        (CochainComplex (SheafOfModules.{u} (ringCatSheaf S.sheaf)) ℤ) :=
      HomologicalComplex.monoidalPreadditive
    letI : MonoidalPreadditive
        (CochainComplex (SheafOfModules.{u} (ringCatSheaf S'.sheaf)) ℤ) :=
      HomologicalComplex.monoidalPreadditive
    letI : F.OplaxMonoidal := Scheme.Modules.pullbackOplaxMonoidal g
    let CY := (SchemeFlatCochain.sourceData S.sheaf).flatKFlat
    let CX := (SchemeFlatCochain.sourceData S'.sheaf).flatKFlat
    letI : CY.IsMonoidal := flat_kflat_monoidal_closure S.sheaf
    letI : CX.IsMonoidal := flat_kflat_monoidal_closure S'.sheaf
    letI : ((HomologicalComplex.quasiIso AY (ComplexShape.up ℤ)).inverseImage
        CY.ι).IsMonoidal :=
      flat_kflat_quasi_isomorphisms_monoidal S.sheaf
    letI : ((HomologicalComplex.quasiIso AX (ComplexShape.up ℤ)).inverseImage
        CX.ι).IsMonoidal :=
      flat_kflat_quasi_isomorphisms_monoidal S'.sheaf
    ∀ (h : ∀ K : CY.FullSubcategory, CX (P.obj K.obj))
      (mg : (CX.lift (CY.ι ⋙ P) h).OplaxMonoidal)
      (htensor : ∀ (K M : CY.FullSubcategory) (p q n : ℤ) (hpq : p + q = n),
        F.map (ιTensorObj K.obj M.obj p q n hpq) ≫
            (Functor.OplaxMonoidal.δ (CX.lift (CY.ι ⋙ P) h) K M).hom.f n =
          Functor.OplaxMonoidal.δ F (K.obj.X p) (M.obj.X q) ≫
            ιTensorObj ((CX.lift (CY.ι ⋙ P) h).obj K).obj
              ((CX.lift (CY.ι ⋙ P) h).obj M).obj p q n hpq),
    ∀ K M : CY.FullSubcategory,
      (CX.lift (CY.ι ⋙ P) h).map (β_ K M).hom ≫
          Functor.OplaxMonoidal.δ (CX.lift (CY.ι ⋙ P) h) M K =
        Functor.OplaxMonoidal.δ (CX.lift (CY.ι ⋙ P) h) K M ≫
          (β_ ((CX.lift (CY.ι ⋙ P) h).obj K) ((CX.lift (CY.ι ⋙ P) h).obj M)).hom :=
  let AY := SheafOfModules.{u} (ringCatSheaf S.sheaf)
  let AX := SheafOfModules.{u} (ringCatSheaf S'.sheaf)
  let F : AY ⥤ AX := Scheme.Modules.pullback g
  let P : CochainComplex AY ℤ ⥤ CochainComplex AX ℤ :=
    (Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℤ)
  let W := HomologicalComplex.quasiIso AY (ComplexShape.up ℤ)
  letI : (P ⋙ DerivedCategory.Q).HasLeftDerivedFunctor W :=
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback g).choose
  let L := (P ⋙ DerivedCategory.Q).totalLeftDerived DerivedCategory.Q W
  letI : MonoidalCategory (DerivedCategory AY) := schemeDerivedMonoidal S
  letI : MonoidalCategory (DerivedCategory AX) := schemeDerivedMonoidal S'
  letI : SymmetricCategory (DerivedCategory AY) := derived_symmetric_monoidal_tensor S.sheaf
  letI : SymmetricCategory (DerivedCategory AX) := derived_symmetric_monoidal_tensor S'.sheaf
  letI : (L).OplaxMonoidal := schemeDerivedPullbackOplax g
  letI : MonoidalPreadditive (SheafOfModules.{u} (ringCatSheaf S.sheaf)) := inferInstance
  letI : MonoidalPreadditive (SheafOfModules.{u} (ringCatSheaf S'.sheaf)) := inferInstance
  letI : Functor.Additive (Scheme.Modules.pullback g) := inferInstance
  letI : CategoryTheory.Limits.PreservesColimitsOfSize.{0, 0} (Scheme.Modules.pullback g) :=
    (Scheme.Modules.pullbackPushforwardAdjunction g).leftAdjoint_preservesColimits
  letI : MonoidalCategory (CochainComplex AY ℤ) :=
    (SchemeFlatCochain.sourceData S.sheaf).monoidal
  letI : MonoidalCategory (CochainComplex AX ℤ) :=
    (SchemeFlatCochain.sourceData S'.sheaf).monoidal
  letI : MonoidalPreadditive
      (CochainComplex (SheafOfModules.{u} (ringCatSheaf S.sheaf)) ℤ) :=
    HomologicalComplex.monoidalPreadditive
  letI : MonoidalPreadditive
      (CochainComplex (SheafOfModules.{u} (ringCatSheaf S'.sheaf)) ℤ) :=
    HomologicalComplex.monoidalPreadditive
  letI : F.OplaxMonoidal := Scheme.Modules.pullbackOplaxMonoidal g
  let CY := (SchemeFlatCochain.sourceData S.sheaf).flatKFlat
  let CX := (SchemeFlatCochain.sourceData S'.sheaf).flatKFlat
  letI : CY.IsMonoidal := flat_kflat_monoidal_closure S.sheaf
  letI : CX.IsMonoidal := flat_kflat_monoidal_closure S'.sheaf
  letI : ((HomologicalComplex.quasiIso AY (ComplexShape.up ℤ)).inverseImage
      CY.ι).IsMonoidal :=
    flat_kflat_quasi_isomorphisms_monoidal S.sheaf
  letI : ((HomologicalComplex.quasiIso AX (ComplexShape.up ℤ)).inverseImage
      CX.ι).IsMonoidal :=
    flat_kflat_quasi_isomorphisms_monoidal S'.sheaf
  fun h mg htensor K M => by
    letI : (CX.lift (CY.ι ⋙ P) h).OplaxMonoidal := mg
    apply ObjectProperty.hom_ext
    apply HomologicalComplex.hom_ext
    intro n
    have hPC : CategoryTheory.Limits.PreservesColimit
        (Discrete.functor (fun pq : { pq : ℤ × ℤ // pq.1 + pq.2 = n } ↦
          K.obj.X pq.val.1 ⊗ M.obj.X pq.val.2)) F :=
      (Adjunction.leftAdjoint_preservesColimits
        (Scheme.Modules.pullbackPushforwardAdjunction g) :
        CategoryTheory.Limits.PreservesColimitsOfSize.{0, 0} F).preservesColimitsOfShape.preservesColimit
    haveI := hPC
    refine Functor.map_tensorObj_hom_ext F (K := K.obj) (E := M.obj) (n := n) ?_
    intro p q hpq
    have e1 : ((CX.lift (CY.ι ⋙ P) h).map (β_ K M).hom ≫ Functor.OplaxMonoidal.δ (CX.lift (CY.ι ⋙ P) h) M K).hom.f n =
        ((CX.lift (CY.ι ⋙ P) h).map (β_ K M).hom).hom.f n ≫ (Functor.OplaxMonoidal.δ (CX.lift (CY.ι ⋙ P) h) M K).hom.f n := rfl
    have e2 : (Functor.OplaxMonoidal.δ (CX.lift (CY.ι ⋙ P) h) K M ≫ (β_ ((CX.lift (CY.ι ⋙ P) h).obj K) ((CX.lift (CY.ι ⋙ P) h).obj M)).hom).hom.f n =
        (Functor.OplaxMonoidal.δ (CX.lift (CY.ι ⋙ P) h) K M).hom.f n ≫
          (β_ ((CX.lift (CY.ι ⋙ P) h).obj K) ((CX.lift (CY.ι ⋙ P) h).obj M)).hom.hom.f n := rfl
    rw [e1, e2,
      schemeDerivedPullbackBraided_stepL g h mg htensor K M p q n hpq,
      schemeDerivedPullbackBraided_stepR g h mg htensor K M p q n hpq]
/-- Propagating the braiding identity from localized objects in the second variable
to all objects. -/
theorem schemeDerivedPullbackBraided_red1 {S' S : Scheme.{u}} (g : S' ⟶ S) :
    let AY := SheafOfModules.{u} (ringCatSheaf S.sheaf)
    let AX := SheafOfModules.{u} (ringCatSheaf S'.sheaf)
    let F : AY ⥤ AX := Scheme.Modules.pullback g
    let P : CochainComplex AY ℤ ⥤ CochainComplex AX ℤ :=
      (Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℤ)
    let W := HomologicalComplex.quasiIso AY (ComplexShape.up ℤ)
    letI : (P ⋙ DerivedCategory.Q).HasLeftDerivedFunctor W :=
      (Scheme.Modules.hasAbsoluteLeftDerivedPullback g).choose
    let L := (P ⋙ DerivedCategory.Q).totalLeftDerived DerivedCategory.Q W
    letI : MonoidalCategory (DerivedCategory AY) := schemeDerivedMonoidal S
    letI : MonoidalCategory (DerivedCategory AX) := schemeDerivedMonoidal S'
    letI : SymmetricCategory (DerivedCategory AY) := derived_symmetric_monoidal_tensor S.sheaf
    letI : SymmetricCategory (DerivedCategory AX) := derived_symmetric_monoidal_tensor S'.sheaf
    letI : (L).OplaxMonoidal := schemeDerivedPullbackOplax g
    letI : MonoidalCategory (DerivedCategory S.Modules) := schemeDerivedMonoidal S
    letI : MonoidalCategory (DerivedCategory S'.Modules) := schemeDerivedMonoidal S'
    letI : SymmetricCategory (DerivedCategory S.Modules) :=
      derived_symmetric_monoidal_tensor S.sheaf
    letI : SymmetricCategory (DerivedCategory S'.Modules) :=
      derived_symmetric_monoidal_tensor S'.sheaf
    letI : MonoidalPreadditive (SheafOfModules.{u} (ringCatSheaf S.sheaf)) := inferInstance
    letI : MonoidalPreadditive (SheafOfModules.{u} (ringCatSheaf S'.sheaf)) := inferInstance
    letI : Functor.Additive (Scheme.Modules.pullback g) := inferInstance
    letI : CategoryTheory.Limits.PreservesColimitsOfSize.{0, 0} (Scheme.Modules.pullback g) :=
      (Scheme.Modules.pullbackPushforwardAdjunction g).leftAdjoint_preservesColimits
    letI : CategoryTheory.Limits.PreservesColimitsOfSize.{0, 0} F :=
      (Scheme.Modules.pullbackPushforwardAdjunction g).leftAdjoint_preservesColimits
    letI : MonoidalCategory (CochainComplex AY ℤ) :=
      (SchemeFlatCochain.sourceData S.sheaf).monoidal
    letI : MonoidalCategory (CochainComplex AX ℤ) :=
      (SchemeFlatCochain.sourceData S'.sheaf).monoidal
    letI : MonoidalPreadditive
        (CochainComplex (SheafOfModules.{u} (ringCatSheaf S.sheaf)) ℤ) :=
      HomologicalComplex.monoidalPreadditive
    letI : MonoidalPreadditive
        (CochainComplex (SheafOfModules.{u} (ringCatSheaf S'.sheaf)) ℤ) :=
      HomologicalComplex.monoidalPreadditive
    letI : F.OplaxMonoidal := Scheme.Modules.pullbackOplaxMonoidal g
    let CY := (SchemeFlatCochain.sourceData S.sheaf).flatKFlat
    let CX := (SchemeFlatCochain.sourceData S'.sheaf).flatKFlat
    letI : CY.IsMonoidal := flat_kflat_monoidal_closure S.sheaf
    letI : CX.IsMonoidal := flat_kflat_monoidal_closure S'.sheaf
    letI : ((HomologicalComplex.quasiIso AY (ComplexShape.up ℤ)).inverseImage
        CY.ι).IsMonoidal :=
      flat_kflat_quasi_isomorphisms_monoidal S.sheaf
    letI : ((HomologicalComplex.quasiIso AX (ComplexShape.up ℤ)).inverseImage
        CX.ι).IsMonoidal :=
      flat_kflat_quasi_isomorphisms_monoidal S'.sheaf
    let QY : CY.FullSubcategory ⥤ DerivedCategory S.Modules :=
      (SchemeFlatCochain.localizationData S.sheaf).functor
    let QX : CX.FullSubcategory ⥤ DerivedCategory S'.Modules :=
      (SchemeFlatCochain.localizationData S'.sheaf).functor
    letI : QY.Monoidal := SchemeFlatCochain.ringedSiteLocalizationMonoidal S.sheaf
    letI : QX.Monoidal := SchemeFlatCochain.ringedSiteLocalizationMonoidal S'.sheaf
    letI : QY.IsLocalization
        ((HomologicalComplex.quasiIso AY (ComplexShape.up ℤ)).inverseImage CY.ι) :=
      (SchemeFlatCochain.localizationData S.sheaf).isLocalization
    letI : QX.IsLocalization
        ((HomologicalComplex.quasiIso AX (ComplexShape.up ℤ)).inverseImage CX.ι) :=
      (SchemeFlatCochain.localizationData S'.sheaf).isLocalization
  ∀ (Z : DerivedCategory S.Modules)
      (m : ∀ (x : CY.FullSubcategory),
        L.map (β_ (QY.obj x) Z).hom ≫ Functor.OplaxMonoidal.δ L Z (QY.obj x) =
          Functor.OplaxMonoidal.δ L (QY.obj x) Z ≫
            (β_ (L.obj (QY.obj x)) (L.obj Z)).hom),
      ∀ (A : DerivedCategory S.Modules),
        L.map (β_ A Z).hom ≫ Functor.OplaxMonoidal.δ L Z A =
          Functor.OplaxMonoidal.δ L A Z ≫ (β_ (L.obj A) (L.obj Z)).hom :=
  let AY := SheafOfModules.{u} (ringCatSheaf S.sheaf)
  let AX := SheafOfModules.{u} (ringCatSheaf S'.sheaf)
  let F : AY ⥤ AX := Scheme.Modules.pullback g
  let P : CochainComplex AY ℤ ⥤ CochainComplex AX ℤ :=
    (Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℤ)
  let W := HomologicalComplex.quasiIso AY (ComplexShape.up ℤ)
  letI : (P ⋙ DerivedCategory.Q).HasLeftDerivedFunctor W :=
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback g).choose
  let L := (P ⋙ DerivedCategory.Q).totalLeftDerived DerivedCategory.Q W
  letI : MonoidalCategory (DerivedCategory AY) := schemeDerivedMonoidal S
  letI : MonoidalCategory (DerivedCategory AX) := schemeDerivedMonoidal S'
  letI : SymmetricCategory (DerivedCategory AY) := derived_symmetric_monoidal_tensor S.sheaf
  letI : SymmetricCategory (DerivedCategory AX) := derived_symmetric_monoidal_tensor S'.sheaf
  letI : (L).OplaxMonoidal := schemeDerivedPullbackOplax g
  letI : MonoidalCategory (DerivedCategory S.Modules) := schemeDerivedMonoidal S
  letI : MonoidalCategory (DerivedCategory S'.Modules) := schemeDerivedMonoidal S'
  letI : SymmetricCategory (DerivedCategory S.Modules) :=
    derived_symmetric_monoidal_tensor S.sheaf
  letI : SymmetricCategory (DerivedCategory S'.Modules) :=
    derived_symmetric_monoidal_tensor S'.sheaf
  letI : MonoidalPreadditive (SheafOfModules.{u} (ringCatSheaf S.sheaf)) := inferInstance
  letI : MonoidalPreadditive (SheafOfModules.{u} (ringCatSheaf S'.sheaf)) := inferInstance
  letI : Functor.Additive (Scheme.Modules.pullback g) := inferInstance
  letI : CategoryTheory.Limits.PreservesColimitsOfSize.{0, 0} (Scheme.Modules.pullback g) :=
    (Scheme.Modules.pullbackPushforwardAdjunction g).leftAdjoint_preservesColimits
  letI : MonoidalCategory (CochainComplex AY ℤ) :=
    (SchemeFlatCochain.sourceData S.sheaf).monoidal
  letI : MonoidalCategory (CochainComplex AX ℤ) :=
    (SchemeFlatCochain.sourceData S'.sheaf).monoidal
  letI : MonoidalPreadditive
      (CochainComplex (SheafOfModules.{u} (ringCatSheaf S.sheaf)) ℤ) :=
    HomologicalComplex.monoidalPreadditive
  letI : MonoidalPreadditive
      (CochainComplex (SheafOfModules.{u} (ringCatSheaf S'.sheaf)) ℤ) :=
    HomologicalComplex.monoidalPreadditive
  letI : F.OplaxMonoidal := Scheme.Modules.pullbackOplaxMonoidal g
  let CY := (SchemeFlatCochain.sourceData S.sheaf).flatKFlat
  let CX := (SchemeFlatCochain.sourceData S'.sheaf).flatKFlat
  letI : CY.IsMonoidal := flat_kflat_monoidal_closure S.sheaf
  letI : CX.IsMonoidal := flat_kflat_monoidal_closure S'.sheaf
  letI : ((HomologicalComplex.quasiIso AY (ComplexShape.up ℤ)).inverseImage
      CY.ι).IsMonoidal :=
    flat_kflat_quasi_isomorphisms_monoidal S.sheaf
  letI : ((HomologicalComplex.quasiIso AX (ComplexShape.up ℤ)).inverseImage
      CX.ι).IsMonoidal :=
    flat_kflat_quasi_isomorphisms_monoidal S'.sheaf
  let QY : CY.FullSubcategory ⥤ DerivedCategory S.Modules :=
    (SchemeFlatCochain.localizationData S.sheaf).functor
  let QX : CX.FullSubcategory ⥤ DerivedCategory S'.Modules :=
    (SchemeFlatCochain.localizationData S'.sheaf).functor
  letI : QY.Monoidal := SchemeFlatCochain.ringedSiteLocalizationMonoidal S.sheaf
  letI : QX.Monoidal := SchemeFlatCochain.ringedSiteLocalizationMonoidal S'.sheaf
  letI : QY.IsLocalization
      ((HomologicalComplex.quasiIso AY (ComplexShape.up ℤ)).inverseImage CY.ι) :=
    (SchemeFlatCochain.localizationData S.sheaf).isLocalization
  letI : QX.IsLocalization
      ((HomologicalComplex.quasiIso AX (ComplexShape.up ℤ)).inverseImage CX.ι) :=
    (SchemeFlatCochain.localizationData S'.sheaf).isLocalization
  fun Z m A => by
    let τ : (MonoidalCategory.tensorRight Z ⋙ L) ⟶
        (L ⋙ MonoidalCategory.tensorLeft (L.obj Z)) :=
      { app := fun W => L.map (β_ W Z).hom ≫ Functor.OplaxMonoidal.δ L Z W
        naturality := by
          intro W W' f
          show L.map (f ▷ Z) ≫ L.map (β_ W' Z).hom ≫
              Functor.OplaxMonoidal.δ L Z W' =
            (L.map (β_ W Z).hom ≫ Functor.OplaxMonoidal.δ L Z W) ≫
              L.obj Z ◁ L.map f
          have key : (f ▷ Z) ≫ (β_ W' Z).hom = (β_ W Z).hom ≫ Z ◁ f :=
            BraidedCategory.braiding_naturality_left f Z
          have hMap : L.map (f ▷ Z) ≫ L.map (β_ W' Z).hom =
              L.map ((f ▷ Z) ≫ (β_ W' Z).hom) :=
            (Functor.map_comp L (f ▷ Z) (β_ W' Z).hom).symm
          have hMapkey : L.map ((f ▷ Z) ≫ (β_ W' Z).hom) =
              L.map ((β_ W Z).hom ≫ Z ◁ f) :=
            congrArg L.map key
          have hMap2 : L.map ((β_ W Z).hom ≫ Z ◁ f) =
              L.map (β_ W Z).hom ≫ L.map (Z ◁ f) :=
            Functor.map_comp L (β_ W Z).hom (Z ◁ f)
          have hδ : L.map (Z ◁ f) ≫ Functor.OplaxMonoidal.δ L Z W' =
              Functor.OplaxMonoidal.δ L Z W ≫ L.obj Z ◁ L.map f :=
            (Functor.OplaxMonoidal.δ_natural_right L Z f).symm
          rw [← Category.assoc (L.map (f ▷ Z)) (L.map (β_ W' Z).hom)
                (Functor.OplaxMonoidal.δ L Z W'),
            hMap, hMapkey, hMap2,
            Category.assoc (L.map (β_ W Z).hom) (L.map (Z ◁ f))
              (Functor.OplaxMonoidal.δ L Z W'),
            hδ]
          simp only [Category.assoc] }
    let τ' : (MonoidalCategory.tensorRight Z ⋙ L) ⟶
        (L ⋙ MonoidalCategory.tensorLeft (L.obj Z)) :=
      { app := fun W => Functor.OplaxMonoidal.δ L W Z ≫
          (β_ (L.obj W) (L.obj Z)).hom
        naturality := by
          intro W W' f
          show L.map (f ▷ Z) ≫ Functor.OplaxMonoidal.δ L W' Z ≫
              (β_ (L.obj W') (L.obj Z)).hom =
            (Functor.OplaxMonoidal.δ L W Z ≫
              (β_ (L.obj W) (L.obj Z)).hom) ≫
              (L.obj Z ◁ L.map f)
          have hδ : L.map (f ▷ Z) ≫ Functor.OplaxMonoidal.δ L W' Z =
              Functor.OplaxMonoidal.δ L W Z ≫ L.map f ▷ L.obj Z :=
            (Functor.OplaxMonoidal.δ_natural_left L f Z).symm
          rw [← Category.assoc (L.map (f ▷ Z))
                (Functor.OplaxMonoidal.δ L W' Z)
                (β_ (L.obj W') (L.obj Z)).hom]
          rw [hδ,
            Category.assoc (Functor.OplaxMonoidal.δ L W Z)
              (L.map f ▷ L.obj Z) (β_ (L.obj W') (L.obj Z)).hom,
            BraidedCategory.braiding_naturality_left (L.map f) (L.obj Z)]
          simp only [Category.assoc] }
    have h : τ = τ' := Localization.natTrans_ext QY
      ((HomologicalComplex.quasiIso AY (ComplexShape.up ℤ)).inverseImage CY.ι)
      (fun x => m x)
    exact NatTrans.congr_app h A


set_option backward.isDefEq.respectTransparency false in
/-- Propagating the braiding identity from localized objects in the first variable
to all objects. -/
theorem schemeDerivedPullbackBraided_red2 {S' S : Scheme.{u}} (g : S' ⟶ S) :
    let AY := SheafOfModules.{u} (ringCatSheaf S.sheaf)
    let AX := SheafOfModules.{u} (ringCatSheaf S'.sheaf)
    let F : AY ⥤ AX := Scheme.Modules.pullback g
    let P : CochainComplex AY ℤ ⥤ CochainComplex AX ℤ :=
      (Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℤ)
    let W := HomologicalComplex.quasiIso AY (ComplexShape.up ℤ)
    letI : (P ⋙ DerivedCategory.Q).HasLeftDerivedFunctor W :=
      (Scheme.Modules.hasAbsoluteLeftDerivedPullback g).choose
    let L := (P ⋙ DerivedCategory.Q).totalLeftDerived DerivedCategory.Q W
    letI : MonoidalCategory (DerivedCategory AY) := schemeDerivedMonoidal S
    letI : MonoidalCategory (DerivedCategory AX) := schemeDerivedMonoidal S'
    letI : SymmetricCategory (DerivedCategory AY) := derived_symmetric_monoidal_tensor S.sheaf
    letI : SymmetricCategory (DerivedCategory AX) := derived_symmetric_monoidal_tensor S'.sheaf
    letI : (L).OplaxMonoidal := schemeDerivedPullbackOplax g
    letI : MonoidalCategory (DerivedCategory S.Modules) := schemeDerivedMonoidal S
    letI : MonoidalCategory (DerivedCategory S'.Modules) := schemeDerivedMonoidal S'
    letI : SymmetricCategory (DerivedCategory S.Modules) :=
      derived_symmetric_monoidal_tensor S.sheaf
    letI : SymmetricCategory (DerivedCategory S'.Modules) :=
      derived_symmetric_monoidal_tensor S'.sheaf
    letI : MonoidalPreadditive (SheafOfModules.{u} (ringCatSheaf S.sheaf)) := inferInstance
    letI : MonoidalPreadditive (SheafOfModules.{u} (ringCatSheaf S'.sheaf)) := inferInstance
    letI : Functor.Additive (Scheme.Modules.pullback g) := inferInstance
    letI : CategoryTheory.Limits.PreservesColimitsOfSize.{0, 0} (Scheme.Modules.pullback g) :=
      (Scheme.Modules.pullbackPushforwardAdjunction g).leftAdjoint_preservesColimits
    letI : CategoryTheory.Limits.PreservesColimitsOfSize.{0, 0} F :=
      (Scheme.Modules.pullbackPushforwardAdjunction g).leftAdjoint_preservesColimits
    letI : MonoidalCategory (CochainComplex AY ℤ) :=
      (SchemeFlatCochain.sourceData S.sheaf).monoidal
    letI : MonoidalCategory (CochainComplex AX ℤ) :=
      (SchemeFlatCochain.sourceData S'.sheaf).monoidal
    letI : MonoidalPreadditive
        (CochainComplex (SheafOfModules.{u} (ringCatSheaf S.sheaf)) ℤ) :=
      HomologicalComplex.monoidalPreadditive
    letI : MonoidalPreadditive
        (CochainComplex (SheafOfModules.{u} (ringCatSheaf S'.sheaf)) ℤ) :=
      HomologicalComplex.monoidalPreadditive
    letI : F.OplaxMonoidal := Scheme.Modules.pullbackOplaxMonoidal g
    let CY := (SchemeFlatCochain.sourceData S.sheaf).flatKFlat
    let CX := (SchemeFlatCochain.sourceData S'.sheaf).flatKFlat
    letI : CY.IsMonoidal := flat_kflat_monoidal_closure S.sheaf
    letI : CX.IsMonoidal := flat_kflat_monoidal_closure S'.sheaf
    letI : ((HomologicalComplex.quasiIso AY (ComplexShape.up ℤ)).inverseImage
        CY.ι).IsMonoidal :=
      flat_kflat_quasi_isomorphisms_monoidal S.sheaf
    letI : ((HomologicalComplex.quasiIso AX (ComplexShape.up ℤ)).inverseImage
        CX.ι).IsMonoidal :=
      flat_kflat_quasi_isomorphisms_monoidal S'.sheaf
    let QY : CY.FullSubcategory ⥤ DerivedCategory S.Modules :=
      (SchemeFlatCochain.localizationData S.sheaf).functor
    let QX : CX.FullSubcategory ⥤ DerivedCategory S'.Modules :=
      (SchemeFlatCochain.localizationData S'.sheaf).functor
    letI : QY.Monoidal := SchemeFlatCochain.ringedSiteLocalizationMonoidal S.sheaf
    letI : QX.Monoidal := SchemeFlatCochain.ringedSiteLocalizationMonoidal S'.sheaf
    letI : QY.IsLocalization
        ((HomologicalComplex.quasiIso AY (ComplexShape.up ℤ)).inverseImage CY.ι) :=
      (SchemeFlatCochain.localizationData S.sheaf).isLocalization
    letI : QX.IsLocalization
        ((HomologicalComplex.quasiIso AX (ComplexShape.up ℤ)).inverseImage CX.ι) :=
      (SchemeFlatCochain.localizationData S'.sheaf).isLocalization
  ∀ (W : DerivedCategory S.Modules)
      (m : ∀ (y : CY.FullSubcategory),
        L.map (β_ W (QY.obj y)).hom ≫ Functor.OplaxMonoidal.δ L (QY.obj y) W =
          Functor.OplaxMonoidal.δ L W (QY.obj y) ≫
            (β_ (L.obj W) (L.obj (QY.obj y))).hom),
      ∀ (Y : DerivedCategory S.Modules),
        L.map (β_ W Y).hom ≫ Functor.OplaxMonoidal.δ L Y W =
          Functor.OplaxMonoidal.δ L W Y ≫ (β_ (L.obj W) (L.obj Y)).hom :=
  let AY := SheafOfModules.{u} (ringCatSheaf S.sheaf)
  let AX := SheafOfModules.{u} (ringCatSheaf S'.sheaf)
  let F : AY ⥤ AX := Scheme.Modules.pullback g
  let P : CochainComplex AY ℤ ⥤ CochainComplex AX ℤ :=
    (Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℤ)
  let W := HomologicalComplex.quasiIso AY (ComplexShape.up ℤ)
  letI : (P ⋙ DerivedCategory.Q).HasLeftDerivedFunctor W :=
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback g).choose
  let L := (P ⋙ DerivedCategory.Q).totalLeftDerived DerivedCategory.Q W
  letI : MonoidalCategory (DerivedCategory AY) := schemeDerivedMonoidal S
  letI : MonoidalCategory (DerivedCategory AX) := schemeDerivedMonoidal S'
  letI : SymmetricCategory (DerivedCategory AY) := derived_symmetric_monoidal_tensor S.sheaf
  letI : SymmetricCategory (DerivedCategory AX) := derived_symmetric_monoidal_tensor S'.sheaf
  letI : (L).OplaxMonoidal := schemeDerivedPullbackOplax g
  letI : MonoidalCategory (DerivedCategory S.Modules) := schemeDerivedMonoidal S
  letI : MonoidalCategory (DerivedCategory S'.Modules) := schemeDerivedMonoidal S'
  letI : SymmetricCategory (DerivedCategory S.Modules) :=
    derived_symmetric_monoidal_tensor S.sheaf
  letI : SymmetricCategory (DerivedCategory S'.Modules) :=
    derived_symmetric_monoidal_tensor S'.sheaf
  letI : MonoidalPreadditive (SheafOfModules.{u} (ringCatSheaf S.sheaf)) := inferInstance
  letI : MonoidalPreadditive (SheafOfModules.{u} (ringCatSheaf S'.sheaf)) := inferInstance
  letI : Functor.Additive (Scheme.Modules.pullback g) := inferInstance
  letI : CategoryTheory.Limits.PreservesColimitsOfSize.{0, 0} (Scheme.Modules.pullback g) :=
    (Scheme.Modules.pullbackPushforwardAdjunction g).leftAdjoint_preservesColimits
  letI : MonoidalCategory (CochainComplex AY ℤ) :=
    (SchemeFlatCochain.sourceData S.sheaf).monoidal
  letI : MonoidalCategory (CochainComplex AX ℤ) :=
    (SchemeFlatCochain.sourceData S'.sheaf).monoidal
  letI : MonoidalPreadditive
      (CochainComplex (SheafOfModules.{u} (ringCatSheaf S.sheaf)) ℤ) :=
    HomologicalComplex.monoidalPreadditive
  letI : MonoidalPreadditive
      (CochainComplex (SheafOfModules.{u} (ringCatSheaf S'.sheaf)) ℤ) :=
    HomologicalComplex.monoidalPreadditive
  letI : F.OplaxMonoidal := Scheme.Modules.pullbackOplaxMonoidal g
  let CY := (SchemeFlatCochain.sourceData S.sheaf).flatKFlat
  let CX := (SchemeFlatCochain.sourceData S'.sheaf).flatKFlat
  letI : CY.IsMonoidal := flat_kflat_monoidal_closure S.sheaf
  letI : CX.IsMonoidal := flat_kflat_monoidal_closure S'.sheaf
  letI : ((HomologicalComplex.quasiIso AY (ComplexShape.up ℤ)).inverseImage
      CY.ι).IsMonoidal :=
    flat_kflat_quasi_isomorphisms_monoidal S.sheaf
  letI : ((HomologicalComplex.quasiIso AX (ComplexShape.up ℤ)).inverseImage
      CX.ι).IsMonoidal :=
    flat_kflat_quasi_isomorphisms_monoidal S'.sheaf
  let QY : CY.FullSubcategory ⥤ DerivedCategory S.Modules :=
    (SchemeFlatCochain.localizationData S.sheaf).functor
  let QX : CX.FullSubcategory ⥤ DerivedCategory S'.Modules :=
    (SchemeFlatCochain.localizationData S'.sheaf).functor
  letI : QY.Monoidal := SchemeFlatCochain.ringedSiteLocalizationMonoidal S.sheaf
  letI : QX.Monoidal := SchemeFlatCochain.ringedSiteLocalizationMonoidal S'.sheaf
  letI : QY.IsLocalization
      ((HomologicalComplex.quasiIso AY (ComplexShape.up ℤ)).inverseImage CY.ι) :=
    (SchemeFlatCochain.localizationData S.sheaf).isLocalization
  letI : QX.IsLocalization
      ((HomologicalComplex.quasiIso AX (ComplexShape.up ℤ)).inverseImage CX.ι) :=
    (SchemeFlatCochain.localizationData S'.sheaf).isLocalization
  fun W m Y => by
    let τ : (MonoidalCategory.tensorLeft W ⋙ L) ⟶
        (L ⋙ MonoidalCategory.tensorRight (L.obj W)) :=
      { app := fun Y => L.map (β_ W Y).hom ≫ Functor.OplaxMonoidal.δ L Y W
        naturality := by
          intro Y Y' g
          show L.map (W ◁ g) ≫ L.map (β_ W Y').hom ≫
              Functor.OplaxMonoidal.δ L Y' W =
            (L.map (β_ W Y).hom ≫ Functor.OplaxMonoidal.δ L Y W) ≫
              L.map g ▷ L.obj W
          rw [← Category.assoc (L.map (W ◁ g)) (L.map (β_ W Y').hom)
                (Functor.OplaxMonoidal.δ L Y' W),
            ← Functor.map_comp, BraidedCategory.braiding_naturality_right W g,
            Functor.map_comp,
            Category.assoc (L.map (β_ W Y).hom) (L.map (g ▷ W))
              (Functor.OplaxMonoidal.δ L Y' W),
            ← Functor.OplaxMonoidal.δ_natural_left L g W]
          simp only [Category.assoc] }
    let τ' : (MonoidalCategory.tensorLeft W ⋙ L) ⟶
        (L ⋙ MonoidalCategory.tensorRight (L.obj W)) :=
      { app := fun Y => Functor.OplaxMonoidal.δ L W Y ≫
          (β_ (L.obj W) (L.obj Y)).hom
        naturality := by
          intro Y Y' g
          show L.map (W ◁ g) ≫ Functor.OplaxMonoidal.δ L W Y' ≫
              (β_ (L.obj W) (L.obj Y')).hom =
            (Functor.OplaxMonoidal.δ L W Y ≫
              (β_ (L.obj W) (L.obj Y)).hom) ≫
              (L.map g ▷ L.obj W)
          rw [← Category.assoc (L.map (W ◁ g))
                (Functor.OplaxMonoidal.δ L W Y')
                (β_ (L.obj W) (L.obj Y')).hom,
            ← Functor.OplaxMonoidal.δ_natural_right L W g,
            Category.assoc (Functor.OplaxMonoidal.δ L W Y)
              (L.obj W ◁ L.map g) (β_ (L.obj W) (L.obj Y')).hom,
            BraidedCategory.braiding_naturality_right (L.obj W) (L.map g)]
          simp only [Category.assoc] }
    have h : τ = τ' := Localization.natTrans_ext QY
      ((HomologicalComplex.quasiIso AY (ComplexShape.up ℤ)).inverseImage CY.ι)
      (fun y => m y)
    exact NatTrans.congr_app h Y


