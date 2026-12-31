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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_braided.schemeDerivedPullbackBraidedLemmas

public noncomputable section

open CategoryTheory AlgebraicGeometry HomologicalComplex MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] _root_.HodgeAtoms.instHasLeftDerivedFunctorHomologicalComplexIntModulesUpDerivedCategoryCompMapHomologicalComplexPullbackQQuasiIso_hodgeAtoms

set_option synthInstance.maxSize 512

universe u w


set_option backward.isDefEq.respectTransparency false in
/-- The localized comparison morphism is natural in the full subcategory: it commutes
with the action of any morphism of the full subcategory. -/
theorem schemeDerivedPullbackBraided_hcnat {S' S : Scheme.{u}} (g : S' ⟶ S)
    (h : ∀ K : ((SchemeFlatCochain.sourceData S.sheaf).flatKFlat).FullSubcategory,
          (SchemeFlatCochain.sourceData S'.sheaf).flatKFlat
            (((Scheme.Modules.pullback g).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj K.obj)) :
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
    letI hLop : (L).OplaxMonoidal := schemeDerivedPullbackOplax g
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
    letI hQYmon : QY.Monoidal := SchemeFlatCochain.ringedSiteLocalizationMonoidal S.sheaf
    letI : QX.Monoidal := SchemeFlatCochain.ringedSiteLocalizationMonoidal S'.sheaf
    letI : QY.IsLocalization
        ((HomologicalComplex.quasiIso AY (ComplexShape.up ℤ)).inverseImage CY.ι) :=
      (SchemeFlatCochain.localizationData S.sheaf).isLocalization
    letI : QX.IsLocalization
        ((HomologicalComplex.quasiIso AX (ComplexShape.up ℤ)).inverseImage CX.ι) :=
      (SchemeFlatCochain.localizationData S'.sheaf).isLocalization
    let G := CX.lift (CY.ι ⋙ P) h
    let a := (P ⋙ DerivedCategory.Q).totalLeftDerivedCounit DerivedCategory.Q W
    let c : ∀ K : CY.FullSubcategory, (QY ⋙ L).obj K ⟶ (G ⋙ QX).obj K := fun K =>
      L.map ((DerivedCategory.quotientCompQhIso AY).hom.app K.obj) ≫
        a.app K.obj ≫ (DerivedCategory.quotientCompQhIso AX).inv.app (P.obj K.obj)
    ∀ (A B : CY.FullSubcategory) (φ : A ⟶ B),
      (QY ⋙ L).map φ ≫ c B = c A ≫ (G ⋙ QX).map φ :=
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
  let G := CX.lift (CY.ι ⋙ P) h
  let a := (P ⋙ DerivedCategory.Q).totalLeftDerivedCounit DerivedCategory.Q W
  let c : ∀ K : CY.FullSubcategory, (QY ⋙ L).obj K ⟶ (G ⋙ QX).obj K := fun K =>
    L.map ((DerivedCategory.quotientCompQhIso AY).hom.app K.obj) ≫
      a.app K.obj ≫ (DerivedCategory.quotientCompQhIso AX).inv.app (P.obj K.obj)
  fun A B φ => by
    have hnat1 : DerivedCategory.Qh.map
          ((HomotopyCategory.quotient AY (ComplexShape.up ℤ)).map φ.hom) ≫
          (DerivedCategory.quotientCompQhIso AY).hom.app B.obj =
        (DerivedCategory.quotientCompQhIso AY).hom.app A.obj ≫
          DerivedCategory.Q.map φ.hom :=
      DerivedCategory.quotientCompQhIso_hom_naturality φ.hom
    have hnat2 : DerivedCategory.Q.map (P.map φ.hom) ≫
          (DerivedCategory.quotientCompQhIso AX).inv.app (P.obj B.obj) =
        (DerivedCategory.quotientCompQhIso AX).inv.app (P.obj A.obj) ≫
          DerivedCategory.Qh.map ((HomotopyCategory.quotient AX (ComplexShape.up ℤ)).map
            (P.map φ.hom)) :=
      DerivedCategory.quotientCompQhIso_inv_naturality (P.map φ.hom)
    have hnat3 : L.map (DerivedCategory.Q.map φ.hom) ≫ a.app B.obj =
        a.app A.obj ≫ DerivedCategory.Q.map (P.map φ.hom) :=
      a.naturality φ.hom
    have hQY : (QY ⋙ L).map φ =
        L.map (DerivedCategory.Qh.map
          ((HomotopyCategory.quotient AY (ComplexShape.up ℤ)).map φ.hom)) := rfl
    have hQX : (G ⋙ QX).map φ =
        DerivedCategory.Qh.map
          ((HomotopyCategory.quotient AX (ComplexShape.up ℤ)).map
            (P.map φ.hom)) := rfl
    show (QY ⋙ L).map φ ≫
        (L.map ((DerivedCategory.quotientCompQhIso AY).hom.app B.obj) ≫
          a.app B.obj ≫
          (DerivedCategory.quotientCompQhIso AX).inv.app (P.obj B.obj)) =
      (L.map ((DerivedCategory.quotientCompQhIso AY).hom.app A.obj) ≫
          a.app A.obj ≫
          (DerivedCategory.quotientCompQhIso AX).inv.app (P.obj A.obj)) ≫
        (G ⋙ QX).map φ
    simp only [hQY, hQX, ← Category.assoc]
    rw [← Functor.map_comp, hnat1, Functor.map_comp,
      show (L.map ((DerivedCategory.quotientCompQhIso AY).hom.app A.obj) ≫
            L.map (DerivedCategory.Q.map φ.hom)) ≫ a.app B.obj =
          L.map ((DerivedCategory.quotientCompQhIso AY).hom.app A.obj) ≫
            (L.map (DerivedCategory.Q.map φ.hom) ≫ a.app B.obj)
        from Category.assoc _ _ _,
      hnat3,
      show (L.map ((DerivedCategory.quotientCompQhIso AY).hom.app A.obj) ≫
            (a.app A.obj ≫ DerivedCategory.Q.map (P.map φ.hom))) ≫
            (DerivedCategory.quotientCompQhIso AX).inv.app (P.obj B.obj) =
          L.map ((DerivedCategory.quotientCompQhIso AY).hom.app A.obj) ≫
            ((a.app A.obj ≫ DerivedCategory.Q.map (P.map φ.hom)) ≫
              (DerivedCategory.quotientCompQhIso AX).inv.app (P.obj B.obj))
        from Category.assoc _ _ _,
      show (a.app A.obj ≫ DerivedCategory.Q.map (P.map φ.hom)) ≫
            (DerivedCategory.quotientCompQhIso AX).inv.app (P.obj B.obj) =
          a.app A.obj ≫ (DerivedCategory.Q.map (P.map φ.hom) ≫
            (DerivedCategory.quotientCompQhIso AX).inv.app (P.obj B.obj))
        from Category.assoc _ _ _,
      hnat2]
    simp only [Category.assoc]


set_option backward.isDefEq.respectTransparency false in
/-- The localized braiding equation pushed across the comparison `c`, first variable:
carrier for the statement of `schemeDerivedPullbackBraided_hL`. -/
abbrev schemeDerivedPullbackBraided_hLProp {S' S : Scheme.{u}} (g : S' ⟶ S)
    (h : ∀ K : ((SchemeFlatCochain.sourceData S.sheaf).flatKFlat).FullSubcategory,
          (SchemeFlatCochain.sourceData S'.sheaf).flatKFlat
            (((Scheme.Modules.pullback g).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj K.obj)) : Prop :=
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
    letI hLop : (L).OplaxMonoidal := schemeDerivedPullbackOplax g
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
    letI hQYmon : QY.Monoidal := SchemeFlatCochain.ringedSiteLocalizationMonoidal S.sheaf
    letI : QX.Monoidal := SchemeFlatCochain.ringedSiteLocalizationMonoidal S'.sheaf
    letI : QY.IsLocalization
        ((HomologicalComplex.quasiIso AY (ComplexShape.up ℤ)).inverseImage CY.ι) :=
      (SchemeFlatCochain.localizationData S.sheaf).isLocalization
    letI : QX.IsLocalization
        ((HomologicalComplex.quasiIso AX (ComplexShape.up ℤ)).inverseImage CX.ι) :=
      (SchemeFlatCochain.localizationData S'.sheaf).isLocalization
    let G := CX.lift (CY.ι ⋙ P) h
    let a := (P ⋙ DerivedCategory.Q).totalLeftDerivedCounit DerivedCategory.Q W
    let c : ∀ K : CY.FullSubcategory, (QY ⋙ L).obj K ⟶ (G ⋙ QX).obj K := fun K =>
      L.map ((DerivedCategory.quotientCompQhIso AY).hom.app K.obj) ≫
        a.app K.obj ≫ (DerivedCategory.quotientCompQhIso AX).inv.app (P.obj K.obj)
    letI : (QY ⋙ L).OplaxMonoidal :=
      Functor.OplaxMonoidal.comp QY L
    ∀ (mg : G.OplaxMonoidal), letI := mg;
    ∀ (htensor : ∀ (K M : CY.FullSubcategory) (p q n : ℤ) (hpq : p + q = n),
        F.map (ιTensorObj K.obj M.obj p q n hpq) ≫
            (Functor.OplaxMonoidal.δ G K M).hom.f n =
          Functor.OplaxMonoidal.δ F (K.obj.X p) (M.obj.X q) ≫
            ιTensorObj (G.obj K).obj (G.obj M).obj p q n hpq)
      (hmonTensor : ∀ K M : CY.FullSubcategory,
        Functor.OplaxMonoidal.δ (QY ⋙ L) K M ≫ (c K ⊗ₘ c M) =
          c (K ⊗ M) ≫ Functor.OplaxMonoidal.δ (G ⋙ QX) K M)
      (x y : CY.FullSubcategory),
      L.map (β_ (QY.obj x) (QY.obj y)).hom ≫
          Functor.OplaxMonoidal.δ L (QY.obj y) (QY.obj x) ≫ (c y ⊗ₘ c x) =
        L.map (Functor.LaxMonoidal.μ QY x y) ≫ c (x ⊗ y) ≫
          QX.map (Functor.OplaxMonoidal.δ G x y) ≫
          QX.map (β_ (G.obj x) (G.obj y)).hom ≫
          Functor.OplaxMonoidal.δ QX (G.obj y) (G.obj x)

set_option backward.isDefEq.respectTransparency false in
/-- The localized braiding identity pushed across the comparison `c` in the first
variable: both sides reduce to the same composite of braidings. -/
theorem schemeDerivedPullbackBraided_hL {S' S : Scheme.{u}} (g : S' ⟶ S)
    (h : ∀ K : ((SchemeFlatCochain.sourceData S.sheaf).flatKFlat).FullSubcategory,
          (SchemeFlatCochain.sourceData S'.sheaf).flatKFlat
            (((Scheme.Modules.pullback g).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj K.obj)) :
    schemeDerivedPullbackBraided_hLProp g h :=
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
    letI hLop : (L).OplaxMonoidal := schemeDerivedPullbackOplax g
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
    letI hQYmon : QY.Monoidal := SchemeFlatCochain.ringedSiteLocalizationMonoidal S.sheaf
    letI : QX.Monoidal := SchemeFlatCochain.ringedSiteLocalizationMonoidal S'.sheaf
    letI : QY.IsLocalization
        ((HomologicalComplex.quasiIso AY (ComplexShape.up ℤ)).inverseImage CY.ι) :=
      (SchemeFlatCochain.localizationData S.sheaf).isLocalization
    letI : QX.IsLocalization
        ((HomologicalComplex.quasiIso AX (ComplexShape.up ℤ)).inverseImage CX.ι) :=
      (SchemeFlatCochain.localizationData S'.sheaf).isLocalization
    let G := CX.lift (CY.ι ⋙ P) h
    let a := (P ⋙ DerivedCategory.Q).totalLeftDerivedCounit DerivedCategory.Q W
    let c : ∀ K : CY.FullSubcategory, (QY ⋙ L).obj K ⟶ (G ⋙ QX).obj K := fun K =>
      L.map ((DerivedCategory.quotientCompQhIso AY).hom.app K.obj) ≫
        a.app K.obj ≫ (DerivedCategory.quotientCompQhIso AX).inv.app (P.obj K.obj)
  fun mg htensor hmonTensor x y => by
    letI : G.OplaxMonoidal := mg
    have hmonTensor' {K M : CY.FullSubcategory} :
        Functor.OplaxMonoidal.δ (QY ⋙ L) K M ≫ (c K ⊗ₘ c M) =
          c (K ⊗ M) ≫ Functor.OplaxMonoidal.δ (G ⋙ QX) K M :=
      hmonTensor K M
    have hcnat : ∀ (A B : CY.FullSubcategory) (φ : A ⟶ B),
        (QY ⋙ L).map φ ≫ c B = c A ≫ (G ⋙ QX).map φ :=
      schemeDerivedPullbackBraided_hcnat g h
    have hG : ∀ K M : CY.FullSubcategory,
        G.map (β_ K M).hom ≫ Functor.OplaxMonoidal.δ G M K =
          Functor.OplaxMonoidal.δ G K M ≫ (β_ (G.obj K) (G.obj M)).hom :=
      schemeDerivedPullbackBraided_hg g h mg htensor
    have hβQY : (β_ (QY.obj x) (QY.obj y)).hom =
        Functor.LaxMonoidal.μ QY x y ≫ QY.map (β_ x y).hom ≫
          Functor.OplaxMonoidal.δ QY y x :=
      Localization.Monoidal.β_hom_app QY
        ((HomologicalComplex.quasiIso AY (ComplexShape.up ℤ)).inverseImage CY.ι)
        (Iso.refl _) x y
    rw [hβQY, Functor.map_comp, Functor.map_comp,
      Category.assoc (L.map (Functor.LaxMonoidal.μ QY x y))
        (L.map (QY.map (β_ x y).hom) ≫ L.map (Functor.OplaxMonoidal.δ QY y x))
        (Functor.OplaxMonoidal.δ L (QY.obj y) (QY.obj x) ≫ (c y ⊗ₘ c x)),
      Category.assoc (L.map (QY.map (β_ x y).hom))
        (L.map (Functor.OplaxMonoidal.δ QY y x))
        (Functor.OplaxMonoidal.δ L (QY.obj y) (QY.obj x) ≫ (c y ⊗ₘ c x)),
      ← Category.assoc (L.map (Functor.OplaxMonoidal.δ QY y x))
        (Functor.OplaxMonoidal.δ L (QY.obj y) (QY.obj x)) (c y ⊗ₘ c x),
      ← Functor.OplaxMonoidal.comp_δ QY L y x,
      hmonTensor',
      show L.map (QY.map (β_ x y).hom) =
        (QY ⋙ L).map (β_ x y).hom from rfl,
      ← Category.assoc ((QY ⋙ L).map (β_ x y).hom) (c (y ⊗ x))
        (Functor.OplaxMonoidal.δ (G ⋙ QX) y x),
      hcnat (x ⊗ y) (y ⊗ x) (β_ x y).hom,
      show (G ⋙ QX).map (β_ x y).hom =
        QX.map (G.map (β_ x y).hom) from rfl,
      Functor.OplaxMonoidal.comp_δ G QX y x,
      Category.assoc (c (x ⊗ y)) (QX.map (G.map (β_ x y).hom))
        (QX.map (Functor.OplaxMonoidal.δ G y x) ≫
          Functor.OplaxMonoidal.δ QX (G.obj y) (G.obj x)),
      ← Category.assoc (QX.map (G.map (β_ x y).hom))
        (QX.map (Functor.OplaxMonoidal.δ G y x))
        (Functor.OplaxMonoidal.δ QX (G.obj y) (G.obj x)),
      ← Functor.map_comp, hG, Functor.map_comp]
    rw [Category.assoc (QX.map (Functor.OplaxMonoidal.δ G x y))
        (QX.map (β_ (G.obj x) (G.obj y)).hom)
        (Functor.OplaxMonoidal.δ QX (G.obj y) (G.obj x))]


set_option backward.isDefEq.respectTransparency false in
/-- The localized braiding equation pushed across the comparison `c`, second variable:
carrier for the statement of `schemeDerivedPullbackBraided_hR`. -/
abbrev schemeDerivedPullbackBraided_hRProp {S' S : Scheme.{u}} (g : S' ⟶ S)
    (h : ∀ K : ((SchemeFlatCochain.sourceData S.sheaf).flatKFlat).FullSubcategory,
          (SchemeFlatCochain.sourceData S'.sheaf).flatKFlat
            (((Scheme.Modules.pullback g).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj K.obj)) : Prop :=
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
    letI hLop : (L).OplaxMonoidal := schemeDerivedPullbackOplax g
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
    letI hQYmon : QY.Monoidal := SchemeFlatCochain.ringedSiteLocalizationMonoidal S.sheaf
    letI : QX.Monoidal := SchemeFlatCochain.ringedSiteLocalizationMonoidal S'.sheaf
    letI : QY.IsLocalization
        ((HomologicalComplex.quasiIso AY (ComplexShape.up ℤ)).inverseImage CY.ι) :=
      (SchemeFlatCochain.localizationData S.sheaf).isLocalization
    letI : QX.IsLocalization
        ((HomologicalComplex.quasiIso AX (ComplexShape.up ℤ)).inverseImage CX.ι) :=
      (SchemeFlatCochain.localizationData S'.sheaf).isLocalization
    let G := CX.lift (CY.ι ⋙ P) h
    let a := (P ⋙ DerivedCategory.Q).totalLeftDerivedCounit DerivedCategory.Q W
    let c : ∀ K : CY.FullSubcategory, (QY ⋙ L).obj K ⟶ (G ⋙ QX).obj K := fun K =>
      L.map ((DerivedCategory.quotientCompQhIso AY).hom.app K.obj) ≫
        a.app K.obj ≫ (DerivedCategory.quotientCompQhIso AX).inv.app (P.obj K.obj)
    letI : (QY ⋙ L).OplaxMonoidal :=
      Functor.OplaxMonoidal.comp QY L
    ∀ (mg : G.OplaxMonoidal), letI := mg;
    ∀ (htensor : ∀ (K M : CY.FullSubcategory) (p q n : ℤ) (hpq : p + q = n),
        F.map (ιTensorObj K.obj M.obj p q n hpq) ≫
            (Functor.OplaxMonoidal.δ G K M).hom.f n =
          Functor.OplaxMonoidal.δ F (K.obj.X p) (M.obj.X q) ≫
            ιTensorObj (G.obj K).obj (G.obj M).obj p q n hpq)
      (hmonTensor : ∀ K M : CY.FullSubcategory,
        Functor.OplaxMonoidal.δ (QY ⋙ L) K M ≫ (c K ⊗ₘ c M) =
          c (K ⊗ M) ≫ Functor.OplaxMonoidal.δ (G ⋙ QX) K M)
      (x y : CY.FullSubcategory),
      Functor.OplaxMonoidal.δ L (QY.obj x) (QY.obj y) ≫
          (β_ (L.obj (QY.obj x)) (L.obj (QY.obj y))).hom ≫
          (c y ⊗ₘ c x) =
        L.map (Functor.LaxMonoidal.μ QY x y) ≫ c (x ⊗ y) ≫
          QX.map (Functor.OplaxMonoidal.δ G x y) ≫
          QX.map (β_ (G.obj x) (G.obj y)).hom ≫
          Functor.OplaxMonoidal.δ QX (G.obj y) (G.obj x)

set_option backward.isDefEq.respectTransparency false in
/-- The localized braiding identity pushed across the comparison `c` in the second
variable: both sides reduce to the same composite of braidings. -/
theorem schemeDerivedPullbackBraided_hR {S' S : Scheme.{u}} (g : S' ⟶ S)
    (h : ∀ K : ((SchemeFlatCochain.sourceData S.sheaf).flatKFlat).FullSubcategory,
          (SchemeFlatCochain.sourceData S'.sheaf).flatKFlat
            (((Scheme.Modules.pullback g).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj K.obj)) :
    schemeDerivedPullbackBraided_hRProp g h :=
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
    letI hLop : (L).OplaxMonoidal := schemeDerivedPullbackOplax g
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
    letI hQYmon : QY.Monoidal := SchemeFlatCochain.ringedSiteLocalizationMonoidal S.sheaf
    letI : QX.Monoidal := SchemeFlatCochain.ringedSiteLocalizationMonoidal S'.sheaf
    letI : QY.IsLocalization
        ((HomologicalComplex.quasiIso AY (ComplexShape.up ℤ)).inverseImage CY.ι) :=
      (SchemeFlatCochain.localizationData S.sheaf).isLocalization
    letI : QX.IsLocalization
        ((HomologicalComplex.quasiIso AX (ComplexShape.up ℤ)).inverseImage CX.ι) :=
      (SchemeFlatCochain.localizationData S'.sheaf).isLocalization
    let G := CX.lift (CY.ι ⋙ P) h
    let a := (P ⋙ DerivedCategory.Q).totalLeftDerivedCounit DerivedCategory.Q W
    let c : ∀ K : CY.FullSubcategory, (QY ⋙ L).obj K ⟶ (G ⋙ QX).obj K := fun K =>
      L.map ((DerivedCategory.quotientCompQhIso AY).hom.app K.obj) ≫
        a.app K.obj ≫ (DerivedCategory.quotientCompQhIso AX).inv.app (P.obj K.obj)
  fun mg htensor hmonTensor x y => by
    letI : G.OplaxMonoidal := mg
    have hmonTensor' {K M : CY.FullSubcategory} :
        Functor.OplaxMonoidal.δ (QY ⋙ L) K M ≫ (c K ⊗ₘ c M) =
          c (K ⊗ M) ≫ Functor.OplaxMonoidal.δ (G ⋙ QX) K M :=
      hmonTensor K M
    haveI hδQY : IsIso (Functor.OplaxMonoidal.δ QY x y) :=
      ⟨⟨Functor.LaxMonoidal.μ QY x y,
        Functor.Monoidal.δ_μ QY x y, Functor.Monoidal.μ_δ QY x y⟩⟩
    have hinv : inv (L.map (Functor.OplaxMonoidal.δ QY x y)) =
        L.map (Functor.LaxMonoidal.μ QY x y) := by
      rw [← Functor.map_inv L,
        IsIso.inv_eq_of_hom_inv_id (Functor.Monoidal.δ_μ QY x y)]
    haveI hδQX : IsIso (Functor.OplaxMonoidal.δ QX (G.obj x) (G.obj y)) :=
      ⟨⟨Functor.LaxMonoidal.μ QX (G.obj x) (G.obj y),
        Functor.Monoidal.δ_μ QX (G.obj x) (G.obj y),
        Functor.Monoidal.μ_δ QX (G.obj x) (G.obj y)⟩⟩
    have hμinvΔ : Functor.LaxMonoidal.μ QX (G.obj x) (G.obj y) =
        inv (Functor.OplaxMonoidal.δ QX (G.obj x) (G.obj y)) :=
      (IsIso.inv_eq_of_hom_inv_id (Functor.Monoidal.δ_μ QX (G.obj x) (G.obj y))).symm
    have hβU : (β_ ((G ⋙ QX).obj x) ((G ⋙ QX).obj y)).hom =
        Functor.LaxMonoidal.μ QX (G.obj x) (G.obj y) ≫
          QX.map (β_ (G.obj x) (G.obj y)).hom ≫
          Functor.OplaxMonoidal.δ QX (G.obj y) (G.obj x) :=
      Localization.Monoidal.β_hom_app QX
        ((HomologicalComplex.quasiIso AX (ComplexShape.up ℤ)).inverseImage CX.ι)
        (Iso.refl _) (G.obj x) (G.obj y)
    have hβU' : (β_ ((G ⋙ QX).obj x) ((G ⋙ QX).obj y)).hom =
        inv (Functor.OplaxMonoidal.δ QX (G.obj x) (G.obj y)) ≫
          QX.map (β_ (G.obj x) (G.obj y)).hom ≫
            Functor.OplaxMonoidal.δ QX (G.obj y) (G.obj x) := by
      rw [hβU, hμinvΔ]
    have hswap : (β_ (L.obj (QY.obj x)) (L.obj (QY.obj y))).hom ≫ (c y ⊗ₘ c x) =
        (c x ⊗ₘ c y) ≫ (β_ ((G ⋙ QX).obj x) ((G ⋙ QX).obj y)).hom :=
      (BraidedCategory.braiding_naturality (c x) (c y)).symm
    have key1 : Functor.OplaxMonoidal.δ L (QY.obj x) (QY.obj y) ≫
          (c x ⊗ₘ c y) =
        inv (L.map (Functor.OplaxMonoidal.δ QY x y)) ≫
          c (x ⊗ y) ≫ Functor.OplaxMonoidal.δ (G ⋙ QX) x y := by
      have h1 : L.map (Functor.OplaxMonoidal.δ QY x y) ≫
            (Functor.OplaxMonoidal.δ L (QY.obj x) (QY.obj y) ≫
              (c x ⊗ₘ c y)) =
          c (x ⊗ y) ≫ Functor.OplaxMonoidal.δ (G ⋙ QX) x y := by
        rw [← Category.assoc, ← Functor.OplaxMonoidal.comp_δ]
        exact hmonTensor'
      calc Functor.OplaxMonoidal.δ L (QY.obj x) (QY.obj y) ≫
            (c x ⊗ₘ c y) =
          inv (L.map (Functor.OplaxMonoidal.δ QY x y)) ≫
            (L.map (Functor.OplaxMonoidal.δ QY x y) ≫
              (Functor.OplaxMonoidal.δ L (QY.obj x) (QY.obj y) ≫
                (c x ⊗ₘ c y))) := by
            simp only [← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
        _ = inv (L.map (Functor.OplaxMonoidal.δ QY x y)) ≫
              c (x ⊗ y) ≫ Functor.OplaxMonoidal.δ (G ⋙ QX) x y := by rw [h1]
    conv_lhs =>
      rw [hswap,
        ← Category.assoc
          (Functor.OplaxMonoidal.δ L (QY.obj x) (QY.obj y))
          (c x ⊗ₘ c y)
          ((β_ ((G ⋙ QX).obj x) ((G ⋙ QX).obj y)).hom),
        key1, hinv, Functor.OplaxMonoidal.comp_δ G QX x y, hβU',
        ← Category.assoc (L.map (Functor.LaxMonoidal.μ QY x y)) (c (x ⊗ y))
          (QX.map (Functor.OplaxMonoidal.δ G x y) ≫
            Functor.OplaxMonoidal.δ QX (G.obj x) (G.obj y)),
        Category.assoc (L.map (Functor.LaxMonoidal.μ QY x y) ≫ c (x ⊗ y))
          (QX.map (Functor.OplaxMonoidal.δ G x y) ≫
            Functor.OplaxMonoidal.δ QX (G.obj x) (G.obj y))
          (inv (Functor.OplaxMonoidal.δ QX (G.obj x) (G.obj y)) ≫
            QX.map (β_ (G.obj x) (G.obj y)).hom ≫
              Functor.OplaxMonoidal.δ QX (G.obj y) (G.obj x)),
        Category.assoc (QX.map (Functor.OplaxMonoidal.δ G x y))
          (Functor.OplaxMonoidal.δ QX (G.obj x) (G.obj y))
          (inv (Functor.OplaxMonoidal.δ QX (G.obj x) (G.obj y)) ≫
            QX.map (β_ (G.obj x) (G.obj y)).hom ≫
              Functor.OplaxMonoidal.δ QX (G.obj y) (G.obj x)),
        IsIso.hom_inv_id_assoc (Functor.OplaxMonoidal.δ QX (G.obj x) (G.obj y))
          (QX.map (β_ (G.obj x) (G.obj y)).hom ≫
            Functor.OplaxMonoidal.δ QX (G.obj y) (G.obj x)),
        ← Category.assoc (QX.map (Functor.OplaxMonoidal.δ G x y))
          (QX.map (β_ (G.obj x) (G.obj y)).hom)
          (Functor.OplaxMonoidal.δ QX (G.obj y) (G.obj x)),
        Category.assoc (L.map (Functor.LaxMonoidal.μ QY x y)) (c (x ⊗ y))
          ((QX.map (Functor.OplaxMonoidal.δ G x y) ≫
              QX.map (β_ (G.obj x) (G.obj y)).hom) ≫
            Functor.OplaxMonoidal.δ QX (G.obj y) (G.obj x))]
    rw [Category.assoc (QX.map (Functor.OplaxMonoidal.δ G x y))
        (QX.map (β_ (G.obj x) (G.obj y)).hom)
        (Functor.OplaxMonoidal.δ QX (G.obj y) (G.obj x))]


/-- The braiding on derived categories is determined by its values on localized
objects, first in one variable, then in the other: carrier. -/
abbrev schemeDerivedPullbackBraided_himProp {S' S : Scheme.{u}} (g : S' ⟶ S) : Prop :=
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
    letI hLop : (L).OplaxMonoidal := schemeDerivedPullbackOplax g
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
    letI hQYmon : QY.Monoidal := SchemeFlatCochain.ringedSiteLocalizationMonoidal S.sheaf
    letI : QX.Monoidal := SchemeFlatCochain.ringedSiteLocalizationMonoidal S'.sheaf
    letI : QY.IsLocalization
        ((HomologicalComplex.quasiIso AY (ComplexShape.up ℤ)).inverseImage CY.ι) :=
      (SchemeFlatCochain.localizationData S.sheaf).isLocalization
    letI : QX.IsLocalization
        ((HomologicalComplex.quasiIso AX (ComplexShape.up ℤ)).inverseImage CX.ι) :=
      (SchemeFlatCochain.localizationData S'.sheaf).isLocalization
  ∀ x y : CY.FullSubcategory,
      L.map (β_ (QY.obj x) (QY.obj y)).hom ≫ Functor.OplaxMonoidal.δ L (QY.obj y) (QY.obj x) =
        Functor.OplaxMonoidal.δ L (QY.obj x) (QY.obj y) ≫
          (β_ (L.obj (QY.obj x)) (L.obj (QY.obj y))).hom


set_option backward.isDefEq.respectTransparency false in
/-- The braiding on derived categories is determined by its values on localized
objects, first in one variable, then in the other. -/
theorem schemeDerivedPullbackBraided_him {S' S : Scheme.{u}} (g : S' ⟶ S) :
    schemeDerivedPullbackBraided_himProp g :=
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
    letI hLop : (L).OplaxMonoidal := schemeDerivedPullbackOplax g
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
    letI hQYmon : QY.Monoidal := SchemeFlatCochain.ringedSiteLocalizationMonoidal S.sheaf
    letI : QX.Monoidal := SchemeFlatCochain.ringedSiteLocalizationMonoidal S'.sheaf
    letI : QY.IsLocalization
        ((HomologicalComplex.quasiIso AY (ComplexShape.up ℤ)).inverseImage CY.ι) :=
      (SchemeFlatCochain.localizationData S.sheaf).isLocalization
    letI : QX.IsLocalization
        ((HomologicalComplex.quasiIso AX (ComplexShape.up ℤ)).inverseImage CX.ι) :=
      (SchemeFlatCochain.localizationData S'.sheaf).isLocalization
  fun x y => by
    obtain ⟨h, g', htensor, hunit, hc, hmonTensor, hmonUnit⟩ :=
      (schemeDerivedPullbackOplaxMonoidal g).choose_spec
    let G := CX.lift (CY.ι ⋙ P) h
    let a := (P ⋙ DerivedCategory.Q).totalLeftDerivedCounit DerivedCategory.Q W
    let c := fun K : CY.FullSubcategory =>
      L.map ((DerivedCategory.quotientCompQhIso AY).hom.app K.obj) ≫
        a.app K.obj ≫ (DerivedCategory.quotientCompQhIso AX).inv.app (P.obj K.obj)
    letI : G.OplaxMonoidal := g'
    haveI hcX : IsIso (c x) := hc x
    haveI hcY : IsIso (c y) := hc y
    have hL : L.map (β_ (QY.obj x) (QY.obj y)).hom ≫
          Functor.OplaxMonoidal.δ L (QY.obj y) (QY.obj x) ≫ (c y ⊗ₘ c x) =
        L.map (Functor.LaxMonoidal.μ QY x y) ≫ c (x ⊗ y) ≫
          QX.map (Functor.OplaxMonoidal.δ G x y) ≫
          QX.map (β_ (G.obj x) (G.obj y)).hom ≫
          Functor.OplaxMonoidal.δ QX (G.obj y) (G.obj x) :=
      schemeDerivedPullbackBraided_hL g h g' htensor hmonTensor x y
    have hR : Functor.OplaxMonoidal.δ L (QY.obj x) (QY.obj y) ≫
          (β_ (L.obj (QY.obj x)) (L.obj (QY.obj y))).hom ≫ (c y ⊗ₘ c x) =
        L.map (Functor.LaxMonoidal.μ QY x y) ≫ c (x ⊗ y) ≫
          QX.map (Functor.OplaxMonoidal.δ G x y) ≫
          QX.map (β_ (G.obj x) (G.obj y)).hom ≫
          Functor.OplaxMonoidal.δ QX (G.obj y) (G.obj x) :=
      schemeDerivedPullbackBraided_hR g h g' htensor hmonTensor x y
    have hkey := hL.trans hR.symm
    have hcan := congrArg (fun φ => φ ≫ inv (c y ⊗ₘ c x)) hkey
    simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at hcan
    exact hcan
