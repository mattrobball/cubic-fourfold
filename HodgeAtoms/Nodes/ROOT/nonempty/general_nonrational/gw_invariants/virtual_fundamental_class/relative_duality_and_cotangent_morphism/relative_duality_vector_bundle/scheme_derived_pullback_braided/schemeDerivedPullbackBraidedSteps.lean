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

public noncomputable section

open CategoryTheory AlgebraicGeometry HomologicalComplex MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] _root_.HodgeAtoms.instHasLeftDerivedFunctorHomologicalComplexIntModulesUpDerivedCategoryCompMapHomologicalComplexPullbackQQuasiIso_hodgeAtoms

set_option synthInstance.maxSize 512

universe u w

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Left summand of the Koszul-rule step in the localized lift braiding:
both sides expand to the same wedge-signed summand. -/
theorem schemeDerivedPullbackBraided_stepL {S' S : Scheme.{u}} (g : S' ⟶ S) :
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
    ∀ (K M : CY.FullSubcategory) (p q n : ℤ) (hpq : p + q = n),
    F.map (ιTensorObj K.obj M.obj p q n hpq) ≫
        (((CX.lift (CY.ι ⋙ P) h).map (β_ K M).hom).hom.f n ≫ (Functor.OplaxMonoidal.δ (CX.lift (CY.ι ⋙ P) h) M K).hom.f n) =
      ComplexShape.σ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) p q •
        (Functor.OplaxMonoidal.δ F (K.obj.X p) (M.obj.X q) ≫
          (β_ (F.obj (K.obj.X p)) (F.obj (M.obj.X q))).hom ≫
          ιTensorObj ((CX.lift (CY.ι ⋙ P) h).obj M).obj ((CX.lift (CY.ι ⋙ P) h).obj K).obj q p n (by omega)) :=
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
  fun h mg htensor K M p q n hpq => by
    letI : (CX.lift (CY.ι ⋙ P) h).OplaxMonoidal := mg
    have hGmap {A B : CY.FullSubcategory} (φ : A ⟶ B) (n : ℤ) :
        ((CX.lift (CY.ι ⋙ P) h).map φ).hom.f n = F.map (φ.hom.f n) := rfl
    have hβ {Q' : ObjectProperty (CochainComplex AY ℤ)} [Q'.IsMonoidal]
        (K M : Q'.FullSubcategory) :
        (β_ K M).hom.hom = (HomologicalComplex.tensorBraiding K.obj M.obj).hom := by
      have hmap := Functor.map_braiding Q'.ι K M
      simp only [ObjectProperty.ι_map, ObjectProperty.ι_μ, ObjectProperty.ι_δ,
        Category.id_comp, Category.comp_id, TauCeti.braiding_eq_tensorBraiding] at hmap
      exact hmap
    have hβK := hβ K M
    simp only [← Category.assoc]
    rw [hGmap, hβK, ← Functor.map_comp,
      HomologicalComplex.ιTensorObj_tensorBraiding_hom_f,
      Functor.map_units_smul, Functor.map_comp, Linear.units_smul_comp]
    simp only [Category.assoc]
    rw [htensor M K q p n (by omega)]
    simp only [← Category.assoc]
    rw [AlgebraicGeometry.Scheme.Modules.pullback_map_braiding_hom_comp_δ
        g (K.obj.X p) (M.obj.X q)]
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Right summand of the Koszul-rule step in the localized lift braiding:
apply the summand rule to the target complex directly. -/
theorem schemeDerivedPullbackBraided_stepR {S' S : Scheme.{u}} (g : S' ⟶ S) :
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
    ∀ (K M : CY.FullSubcategory) (p q n : ℤ) (hpq : p + q = n),
    F.map (ιTensorObj K.obj M.obj p q n hpq) ≫
        ((Functor.OplaxMonoidal.δ (CX.lift (CY.ι ⋙ P) h) K M).hom.f n ≫ (β_ ((CX.lift (CY.ι ⋙ P) h).obj K) ((CX.lift (CY.ι ⋙ P) h).obj M)).hom.hom.f n) =
      ComplexShape.σ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) p q •
        (Functor.OplaxMonoidal.δ F (K.obj.X p) (M.obj.X q) ≫
          (β_ (F.obj (K.obj.X p)) (F.obj (M.obj.X q))).hom ≫
          ιTensorObj ((CX.lift (CY.ι ⋙ P) h).obj M).obj ((CX.lift (CY.ι ⋙ P) h).obj K).obj q p n (by omega)) :=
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
  fun h mg htensor K M p q n hpq => by
    letI : (CX.lift (CY.ι ⋙ P) h).OplaxMonoidal := mg
    have hβ' {Q' : ObjectProperty (CochainComplex AX ℤ)} [Q'.IsMonoidal]
        (K M : Q'.FullSubcategory) :
        (β_ K M).hom.hom = (HomologicalComplex.tensorBraiding K.obj M.obj).hom := by
      have hmap := Functor.map_braiding Q'.ι K M
      simp only [ObjectProperty.ι_map, ObjectProperty.ι_μ, ObjectProperty.ι_δ,
        Category.id_comp, Category.comp_id, TauCeti.braiding_eq_tensorBraiding] at hmap
      exact hmap
    have hβG := hβ' ((CX.lift (CY.ι ⋙ P) h).obj K) ((CX.lift (CY.ι ⋙ P) h).obj M)
    have hβf : (β_ ((CX.lift (CY.ι ⋙ P) h).obj K) ((CX.lift (CY.ι ⋙ P) h).obj M)).hom.hom.f n =
        (HomologicalComplex.tensorBraiding ((CX.lift (CY.ι ⋙ P) h).obj K).obj ((CX.lift (CY.ι ⋙ P) h).obj M).obj).hom.f n :=
      congrArg (fun φ => φ.f n) hβG
    simp only [← Category.assoc]
    rw [htensor K M p q n hpq, hβf]
    simp only [Category.assoc]
    rw [HomologicalComplex.ιTensorObj_tensorBraiding_hom_f,
      Linear.comp_units_smul]
    show (ComplexShape.up ℤ).σ (ComplexShape.up ℤ) (ComplexShape.up ℤ) p q •
        (Functor.OplaxMonoidal.δ F (K.obj.X p) (M.obj.X q) ≫
          (β_ (F.obj (K.obj.X p)) (F.obj (M.obj.X q))).hom ≫
            ιTensorObj ((CX.lift (CY.ι ⋙ P) h).obj M).obj ((CX.lift (CY.ι ⋙ P) h).obj K).obj q p n (by omega)) =
      (ComplexShape.up ℤ).σ (ComplexShape.up ℤ) (ComplexShape.up ℤ) p q •
        (Functor.OplaxMonoidal.δ F (K.obj.X p) (M.obj.X q) ≫
          (β_ (F.obj (K.obj.X p)) (F.obj (M.obj.X q))).hom ≫
            ιTensorObj ((CX.lift (CY.ι ⋙ P) h).obj M).obj ((CX.lift (CY.ι ⋙ P) h).obj K).obj q p n (by omega))
    rfl
