module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedMonoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.schemeDerivedPullbackOplaxMonoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.ringed_site_derived_flat_tensor_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.localizationMonoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.ringedSiteLocalizationMonoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure.flat_kflat_monoidal_closure

public noncomputable section

open CategoryTheory AlgebraicGeometry HomologicalComplex MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] _root_.HodgeAtoms.instHasLeftDerivedFunctorHomologicalComplexIntModulesUpDerivedCategoryCompMapHomologicalComplexPullbackQQuasiIso_hodgeAtoms

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))

local notation "α[" f "]" => Functor.totalLeftDerivedCounit
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))

/-- The localization tensorators on flat-term K-flat complexes are compatible with the
oplax tensorator of derived scheme pullback. -/
theorem schemeDerivedPullback_flatTensorIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    let AY := SheafOfModules.{u} (ringCatSheaf Y.sheaf)
    let AX := SheafOfModules.{u} (ringCatSheaf X.sheaf)
    let P := (Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)
    let CY := (SchemeFlatCochain.sourceData Y.sheaf).flatKFlat
    let CX := (SchemeFlatCochain.sourceData X.sheaf).flatKFlat
    letI : MonoidalCategory (DerivedCategory Y.Modules) := schemeDerivedMonoidal Y
    letI : MonoidalCategory (DerivedCategory X.Modules) := schemeDerivedMonoidal X
    letI : MonoidalCategory (CochainComplex AY ℤ) := (SchemeFlatCochain.sourceData Y.sheaf).monoidal
    letI : MonoidalCategory (CochainComplex AX ℤ) := (SchemeFlatCochain.sourceData X.sheaf).monoidal
    letI : CY.IsMonoidal := flat_kflat_monoidal_closure Y.sheaf
    letI : CX.IsMonoidal := flat_kflat_monoidal_closure X.sheaf
    letI : (L[f]).OplaxMonoidal := schemeDerivedPullbackOplax f
    let spec := (schemeDerivedPullbackOplaxMonoidal f).choose_spec
    let h := spec.choose
    let g0 := spec.choose_spec.choose
    let G := CX.lift (CY.ι ⋙ P) h
    letI : G.OplaxMonoidal := g0
    ∀ (K M : CY.FullSubcategory),
      Functor.OplaxMonoidal.δ L[f] (DerivedCategory.Q.obj K.obj) (DerivedCategory.Q.obj M.obj) ≫
        (α[f].app K.obj ⊗ₘ α[f].app M.obj) ≫
        (schemeDerivedFlatTensorIso X (P.obj K.obj) (P.obj M.obj) (h K) (h M)).hom =
      L[f].map (schemeDerivedFlatTensorIso Y K.obj M.obj K.property M.property).hom ≫
        α[f].app (HomologicalComplex.tensorObj K.obj M.obj) ≫
        DerivedCategory.Q.map (Functor.OplaxMonoidal.δ G K M).hom :=
  let AY := SheafOfModules.{u} (ringCatSheaf Y.sheaf)
  let AX := SheafOfModules.{u} (ringCatSheaf X.sheaf)
  let P : CochainComplex AY ℤ ⥤ CochainComplex AX ℤ :=
    (Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)
  let CY := (SchemeFlatCochain.sourceData Y.sheaf).flatKFlat
  let CX := (SchemeFlatCochain.sourceData X.sheaf).flatKFlat
  letI : MonoidalCategory (DerivedCategory Y.Modules) := schemeDerivedMonoidal Y
  letI : MonoidalCategory (DerivedCategory X.Modules) := schemeDerivedMonoidal X
  letI : MonoidalCategory (DerivedCategory AY) := derived_monoidal_structure Y.sheaf
  letI : MonoidalCategory (DerivedCategory AX) := derived_monoidal_structure X.sheaf
  letI : MonoidalCategory (CochainComplex AY ℤ) := (SchemeFlatCochain.sourceData Y.sheaf).monoidal
  letI : MonoidalCategory (CochainComplex AX ℤ) := (SchemeFlatCochain.sourceData X.sheaf).monoidal
  letI : CY.IsMonoidal := flat_kflat_monoidal_closure Y.sheaf
  letI : CX.IsMonoidal := flat_kflat_monoidal_closure X.sheaf
  letI : (L[f]).OplaxMonoidal := schemeDerivedPullbackOplax f
  let spec := (schemeDerivedPullbackOplaxMonoidal f).choose_spec
  let h := spec.choose
  let g0 := spec.choose_spec.choose
  let G := CX.lift (CY.ι ⋙ P) h
  letI : G.OplaxMonoidal := g0
  fun K M => by
    letI : (P ⋙ DerivedCategory.Q).HasLeftDerivedFunctor
        (HomologicalComplex.quasiIso AY (ComplexShape.up ℤ)) :=
      (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
    let Ld := Functor.totalLeftDerived (P ⋙ DerivedCategory.Q) DerivedCategory.Q
      (HomologicalComplex.quasiIso AY (ComplexShape.up ℤ))
    let aD := Functor.totalLeftDerivedCounit (P ⋙ DerivedCategory.Q) DerivedCategory.Q
      (HomologicalComplex.quasiIso AY (ComplexShape.up ℤ))
    letI : Ld.OplaxMonoidal := schemeDerivedPullbackOplax f
    let QY : CY.FullSubcategory ⥤ DerivedCategory AY :=
      (SchemeFlatCochain.localizationData Y.sheaf).functor
    let QX : CX.FullSubcategory ⥤ DerivedCategory AX :=
      (SchemeFlatCochain.localizationData X.sheaf).functor
    letI : QY.Monoidal := SchemeFlatCochain.ringedSiteLocalizationMonoidal Y.sheaf
    letI : QX.Monoidal := SchemeFlatCochain.ringedSiteLocalizationMonoidal X.sheaf
    let qY := DerivedCategory.quotientCompQhIso AY
    let qX := DerivedCategory.quotientCompQhIso AX
    let QYq : CY.FullSubcategory ⥤ DerivedCategory AY := CY.ι ⋙ DerivedCategory.Q
    let QXq : CX.FullSubcategory ⥤ DerivedCategory AX := CX.ι ⋙ DerivedCategory.Q
    letI : QYq.Monoidal := SchemeFlatCochain.quotientMonoidal Y.sheaf
    letI : QXq.Monoidal := SchemeFlatCochain.quotientMonoidal X.sheaf
    let eY : QY ≅ QYq := Functor.isoWhiskerLeft CY.ι qY
    let eX : QX ≅ QXq := Functor.isoWhiskerLeft CX.ι qX
    have heYhom : ∀ A : CY.FullSubcategory, eY.hom.app A = qY.hom.app A.obj := fun _ => rfl
    have heYinv : ∀ A : CY.FullSubcategory, eY.inv.app A = qY.inv.app A.obj := fun _ => rfl
    have heXhom : ∀ A : CX.FullSubcategory, eX.hom.app A = qX.hom.app A.obj := fun _ => rfl
    have heXinv : ∀ A : CX.FullSubcategory, eX.inv.app A = qX.inv.app A.obj := fun _ => rfl
    have hftY : (schemeDerivedFlatTensorIso Y K.obj M.obj K.property M.property).hom =
        Functor.LaxMonoidal.μ QYq K M := by
      change (ringedSiteDerivedFlatTensorIso Y.sheaf K.obj M.obj K.property M.property).hom =
        Functor.LaxMonoidal.μ (CY.ι ⋙ DerivedCategory.Q) K M
      exact ringedSiteDerivedFlatTensorIso_hom Y.sheaf K.obj M.obj K.property M.property
    have hftX : (schemeDerivedFlatTensorIso X (P.obj K.obj) (P.obj M.obj) (h K) (h M)).hom =
        Functor.LaxMonoidal.μ QXq ⟨P.obj K.obj, h K⟩ ⟨P.obj M.obj, h M⟩ := by
      change (ringedSiteDerivedFlatTensorIso X.sheaf (P.obj K.obj) (P.obj M.obj)
          (h K) (h M)).hom =
        Functor.LaxMonoidal.μ (CX.ι ⋙ DerivedCategory.Q)
          ⟨P.obj K.obj, h K⟩ ⟨P.obj M.obj, h M⟩
      exact ringedSiteDerivedFlatTensorIso_hom X.sheaf (P.obj K.obj) (P.obj M.obj) (h K) (h M)
    have hcompat := (spec.choose_spec.choose_spec).2.2.2.1 K M
    have hGobj : ∀ A : CY.FullSubcategory, (G.obj A).obj = P.obj A.obj := fun _ => rfl
    have hTobj : (K ⊗ M).obj = HomologicalComplex.tensorObj K.obj M.obj := rfl
    have hcompat' :
        (Ld.map (Functor.OplaxMonoidal.δ QY K M) ≫
            Functor.OplaxMonoidal.δ Ld (QY.obj K) (QY.obj M)) ≫
          ((Ld.map (qY.hom.app K.obj) ≫ aD.app K.obj ≫
              qX.inv.app (P.obj K.obj)) ⊗ₘ
           (Ld.map (qY.hom.app M.obj) ≫ aD.app M.obj ≫
              qX.inv.app (P.obj M.obj))) =
        (Ld.map (qY.hom.app (K ⊗ M).obj) ≫
            aD.app (K ⊗ M).obj ≫
            qX.inv.app (P.obj (K ⊗ M).obj)) ≫
          (QX.map (Functor.OplaxMonoidal.δ G K M) ≫
            Functor.OplaxMonoidal.δ QX (G.obj K) (G.obj M)) := by
      dsimp only [Ld, aD] at hcompat ⊢
      simpa only [Functor.OplaxMonoidal.comp_δ, QY, QX, qY, qX, P] using hcompat
    have hδYmove :
        Functor.OplaxMonoidal.δ QY K M ≫
            (qY.hom.app K.obj ⊗ₘ qY.hom.app M.obj) =
          qY.hom.app (K ⊗ M).obj ≫ Functor.OplaxMonoidal.δ QYq K M := by
      have htr := Functor.Monoidal.transport_δ eY K M
      rw [htr, heYinv (K ⊗ M), heYhom K, heYhom M]
      rw [← Category.assoc, Iso.hom_inv_id_app qY (K ⊗ M).obj, Category.id_comp]
    have hδXmove :
        eX.inv.app (G.obj K ⊗ G.obj M) ≫
            Functor.OplaxMonoidal.δ QX (G.obj K) (G.obj M) =
          Functor.OplaxMonoidal.δ QXq (G.obj K) (G.obj M) ≫
            (eX.inv.app (G.obj K) ⊗ₘ eX.inv.app (G.obj M)) := by
      have htr := Functor.Monoidal.transport_δ eX (G.obj K) (G.obj M)
      have hcomp : (eX.hom.app (G.obj K) ⊗ₘ eX.hom.app (G.obj M)) ≫
          (eX.inv.app (G.obj K) ⊗ₘ eX.inv.app (G.obj M)) = 𝟙 _ := by
        rw [CategoryTheory.MonoidalCategory.tensorHom_comp_tensorHom]
        simp only [Iso.hom_inv_id_app]
        exact CategoryTheory.MonoidalCategory.id_tensorHom_id _ _
      rw [htr]
      simp only [Category.assoc]
      rw [hcomp, Category.comp_id]
    have hδnat :
        Functor.OplaxMonoidal.δ Ld (QY.obj K) (QY.obj M) ≫
            (Ld.map (qY.hom.app K.obj) ⊗ₘ Ld.map (qY.hom.app M.obj)) =
          Ld.map (qY.hom.app K.obj ⊗ₘ qY.hom.app M.obj) ≫
            Functor.OplaxMonoidal.δ Ld (QYq.obj K) (QYq.obj M) := by
      have h := Functor.OplaxMonoidal.δ_natural Ld (eY.hom.app K) (eY.hom.app M)
      simpa only [heYhom K, heYhom M] using h
    have hLHSrewrite :
        Functor.OplaxMonoidal.δ (QY ⋙ Ld) K M ≫
          ((Ld.map (qY.hom.app K.obj) ≫ aD.app K.obj ≫
              qX.inv.app (P.obj K.obj)) ⊗ₘ
           (Ld.map (qY.hom.app M.obj) ≫ aD.app M.obj ≫
              qX.inv.app (P.obj M.obj))) =
        Ld.map (qY.hom.app (K ⊗ M).obj) ≫
          Ld.map (Functor.OplaxMonoidal.δ QYq K M) ≫
          Functor.OplaxMonoidal.δ Ld (QYq.obj K) (QYq.obj M) ≫
          (aD.app K.obj ⊗ₘ aD.app M.obj) ≫
          (qX.inv.app (P.obj K.obj) ⊗ₘ qX.inv.app (P.obj M.obj)) := by
      have htensor :
          ((Ld.map (qY.hom.app K.obj) ≫ aD.app K.obj ≫
              qX.inv.app (P.obj K.obj)) ⊗ₘ
           (Ld.map (qY.hom.app M.obj) ≫ aD.app M.obj ≫
              qX.inv.app (P.obj M.obj))) =
          (Ld.map (qY.hom.app K.obj) ⊗ₘ Ld.map (qY.hom.app M.obj)) ≫
            ((aD.app K.obj ⊗ₘ aD.app M.obj) ≫
              (qX.inv.app (P.obj K.obj) ⊗ₘ qX.inv.app (P.obj M.obj))) := by
        simp only [CategoryTheory.MonoidalCategory.tensorHom_comp_tensorHom]
      calc
        Functor.OplaxMonoidal.δ (QY ⋙ Ld) K M ≫
            ((Ld.map (qY.hom.app K.obj) ≫ aD.app K.obj ≫
              qX.inv.app (P.obj K.obj)) ⊗ₘ
             (Ld.map (qY.hom.app M.obj) ≫ aD.app M.obj ≫
              qX.inv.app (P.obj M.obj)))
            = (Ld.map (Functor.OplaxMonoidal.δ QY K M) ≫
                Functor.OplaxMonoidal.δ Ld (QY.obj K) (QY.obj M)) ≫
              ((Ld.map (qY.hom.app K.obj) ≫ aD.app K.obj ≫
                qX.inv.app (P.obj K.obj)) ⊗ₘ
               (Ld.map (qY.hom.app M.obj) ≫ aD.app M.obj ≫
                qX.inv.app (P.obj M.obj))) := by
          rw [Functor.OplaxMonoidal.comp_δ QY Ld K M]
        _ = (Ld.map (Functor.OplaxMonoidal.δ QY K M) ≫
                Functor.OplaxMonoidal.δ Ld (QY.obj K) (QY.obj M)) ≫
              ((Ld.map (qY.hom.app K.obj) ⊗ₘ Ld.map (qY.hom.app M.obj)) ≫
                ((aD.app K.obj ⊗ₘ aD.app M.obj) ≫
                  (qX.inv.app (P.obj K.obj) ⊗ₘ qX.inv.app (P.obj M.obj)))) := by
          rw [htensor]
        _ = Ld.map (Functor.OplaxMonoidal.δ QY K M) ≫
              (Functor.OplaxMonoidal.δ Ld (QY.obj K) (QY.obj M) ≫
                (Ld.map (qY.hom.app K.obj) ⊗ₘ Ld.map (qY.hom.app M.obj))) ≫
              ((aD.app K.obj ⊗ₘ aD.app M.obj) ≫
                (qX.inv.app (P.obj K.obj) ⊗ₘ qX.inv.app (P.obj M.obj))) := by
          simp only [Category.assoc]
        _ = Ld.map (Functor.OplaxMonoidal.δ QY K M) ≫
              (Ld.map (qY.hom.app K.obj ⊗ₘ qY.hom.app M.obj) ≫
                Functor.OplaxMonoidal.δ Ld (QYq.obj K) (QYq.obj M)) ≫
              ((aD.app K.obj ⊗ₘ aD.app M.obj) ≫
                (qX.inv.app (P.obj K.obj) ⊗ₘ qX.inv.app (P.obj M.obj))) := by
          rw [hδnat]
        _ = (Ld.map (Functor.OplaxMonoidal.δ QY K M) ≫
              Ld.map (qY.hom.app K.obj ⊗ₘ qY.hom.app M.obj)) ≫
              Functor.OplaxMonoidal.δ Ld (QYq.obj K) (QYq.obj M) ≫
              (aD.app K.obj ⊗ₘ aD.app M.obj) ≫
              (qX.inv.app (P.obj K.obj) ⊗ₘ qX.inv.app (P.obj M.obj)) := by
          simp only [Category.assoc]
        _ = Ld.map (Functor.OplaxMonoidal.δ QY K M ≫
              (qY.hom.app K.obj ⊗ₘ qY.hom.app M.obj)) ≫
              Functor.OplaxMonoidal.δ Ld (QYq.obj K) (QYq.obj M) ≫
              (aD.app K.obj ⊗ₘ aD.app M.obj) ≫
              (qX.inv.app (P.obj K.obj) ⊗ₘ qX.inv.app (P.obj M.obj)) := by
          rw [Functor.map_comp]
        _ = Ld.map (qY.hom.app (K ⊗ M).obj ≫
              Functor.OplaxMonoidal.δ QYq K M) ≫
              (Functor.OplaxMonoidal.δ Ld (QYq.obj K) (QYq.obj M) ≫
              (aD.app K.obj ⊗ₘ aD.app M.obj) ≫
              (qX.inv.app (P.obj K.obj) ⊗ₘ qX.inv.app (P.obj M.obj))) := by
          rw [hδYmove]
        _ = Ld.map (qY.hom.app (K ⊗ M).obj) ≫
              Ld.map (Functor.OplaxMonoidal.δ QYq K M) ≫
              Functor.OplaxMonoidal.δ Ld (QYq.obj K) (QYq.obj M) ≫
              (aD.app K.obj ⊗ₘ aD.app M.obj) ≫
              (qX.inv.app (P.obj K.obj) ⊗ₘ qX.inv.app (P.obj M.obj)) := by
          rw [Functor.map_comp]
          simp only [Category.assoc]
    have hRHSrewrite :
        (Ld.map (qY.hom.app (K ⊗ M).obj) ≫
            aD.app (K ⊗ M).obj ≫
            qX.inv.app (P.obj (K ⊗ M).obj)) ≫
          (QX.map (Functor.OplaxMonoidal.δ G K M) ≫
            Functor.OplaxMonoidal.δ QX (G.obj K) (G.obj M)) =
        Ld.map (qY.hom.app (K ⊗ M).obj) ≫
          aD.app (K ⊗ M).obj ≫
          DerivedCategory.Q.map (Functor.OplaxMonoidal.δ G K M).hom ≫
          Functor.OplaxMonoidal.δ QXq (G.obj K) (G.obj M) ≫
          (qX.inv.app (P.obj K.obj) ⊗ₘ qX.inv.app (P.obj M.obj)) := by
      let fG : G.obj (K ⊗ M) ⟶ G.obj K ⊗ G.obj M :=
        Functor.OplaxMonoidal.δ G K M
      have hnat := eX.inv.naturality fG
      have hnat' :
          qX.inv.app (P.obj (K ⊗ M).obj) ≫ QX.map fG =
            QXq.map fG ≫ eX.inv.app (G.obj K ⊗ G.obj M) := by
        change eX.inv.app (G.obj (K ⊗ M)) ≫ QX.map fG =
          QXq.map fG ≫ eX.inv.app (G.obj K ⊗ G.obj M)
        exact hnat.symm
      have hmapG : QXq.map fG =
          DerivedCategory.Q.map (Functor.OplaxMonoidal.δ G K M).hom := rfl
      calc
        (Ld.map (qY.hom.app (K ⊗ M).obj) ≫
            aD.app (K ⊗ M).obj ≫
            qX.inv.app (P.obj (K ⊗ M).obj)) ≫
          (QX.map (Functor.OplaxMonoidal.δ G K M) ≫
            Functor.OplaxMonoidal.δ QX (G.obj K) (G.obj M))
            = Ld.map (qY.hom.app (K ⊗ M).obj) ≫
                aD.app (K ⊗ M).obj ≫
                ((qX.inv.app (P.obj (K ⊗ M).obj) ≫ QX.map fG) ≫
                  Functor.OplaxMonoidal.δ QX (G.obj K) (G.obj M)) := by
          simp only [Category.assoc, fG]
        _ = Ld.map (qY.hom.app (K ⊗ M).obj) ≫
                aD.app (K ⊗ M).obj ≫
                ((QXq.map fG ≫ eX.inv.app (G.obj K ⊗ G.obj M)) ≫
                  Functor.OplaxMonoidal.δ QX (G.obj K) (G.obj M)) := by
          rw [hnat']
        _ = Ld.map (qY.hom.app (K ⊗ M).obj) ≫
                aD.app (K ⊗ M).obj ≫
                QXq.map fG ≫
                (eX.inv.app (G.obj K ⊗ G.obj M) ≫
                  Functor.OplaxMonoidal.δ QX (G.obj K) (G.obj M)) := by
          simp only [Category.assoc]
        _ = Ld.map (qY.hom.app (K ⊗ M).obj) ≫
                aD.app (K ⊗ M).obj ≫
                QXq.map fG ≫
                Functor.OplaxMonoidal.δ QXq (G.obj K) (G.obj M) ≫
                (eX.inv.app (G.obj K) ⊗ₘ eX.inv.app (G.obj M)) := by
          rw [hδXmove]
        _ = Ld.map (qY.hom.app (K ⊗ M).obj) ≫
                aD.app (K ⊗ M).obj ≫
                DerivedCategory.Q.map (Functor.OplaxMonoidal.δ G K M).hom ≫
                Functor.OplaxMonoidal.δ QXq (G.obj K) (G.obj M) ≫
                (qX.inv.app (P.obj K.obj) ⊗ₘ qX.inv.app (P.obj M.obj)) := by
          rw [hmapG]
          rfl
    have hmid0 :
        Ld.map (qY.hom.app (K ⊗ M).obj) ≫
          Ld.map (Functor.OplaxMonoidal.δ QYq K M) ≫
          Functor.OplaxMonoidal.δ Ld (QYq.obj K) (QYq.obj M) ≫
          (aD.app K.obj ⊗ₘ aD.app M.obj) ≫
          (qX.inv.app (P.obj K.obj) ⊗ₘ qX.inv.app (P.obj M.obj)) =
        Ld.map (qY.hom.app (K ⊗ M).obj) ≫
          aD.app (K ⊗ M).obj ≫
          DerivedCategory.Q.map (Functor.OplaxMonoidal.δ G K M).hom ≫
          Functor.OplaxMonoidal.δ QXq (G.obj K) (G.obj M) ≫
          (qX.inv.app (P.obj K.obj) ⊗ₘ qX.inv.app (P.obj M.obj)) := by
      rw [← hLHSrewrite, ← hRHSrewrite]
      exact hcompat'
    haveI : IsIso (qY.hom.app (K ⊗ M).obj) := by infer_instance
    haveI : IsIso (Ld.map (qY.hom.app (K ⊗ M).obj)) := by infer_instance
    have hmid1 :=
      (cancel_epi (Ld.map (qY.hom.app (K ⊗ M).obj))).mp hmid0
    haveI : IsIso (qX.inv.app (P.obj K.obj)) := by infer_instance
    haveI : IsIso (qX.inv.app (P.obj M.obj)) := by infer_instance
    haveI : IsIso (qX.inv.app (P.obj K.obj) ⊗ₘ qX.inv.app (P.obj M.obj)) := by
      infer_instance
    have hmid :
        Ld.map (Functor.OplaxMonoidal.δ QYq K M) ≫
          Functor.OplaxMonoidal.δ Ld (QYq.obj K) (QYq.obj M) ≫
          (aD.app K.obj ⊗ₘ aD.app M.obj) =
        aD.app (K ⊗ M).obj ≫
          DerivedCategory.Q.map (Functor.OplaxMonoidal.δ G K M).hom ≫
          Functor.OplaxMonoidal.δ QXq (G.obj K) (G.obj M) := by
      rw [← cancel_mono
        (qX.inv.app (P.obj K.obj) ⊗ₘ qX.inv.app (P.obj M.obj))]
      simpa only [Category.assoc, QYq, CategoryTheory.Functor.comp_obj,
        CategoryTheory.ObjectProperty.ι_obj] using hmid1
    have hμδY : Ld.map (Functor.LaxMonoidal.μ QYq K M) ≫
        Ld.map (Functor.OplaxMonoidal.δ QYq K M) =
        𝟙 (Ld.obj (QYq.obj K ⊗ QYq.obj M)) := by
      rw [← Functor.map_comp, Functor.Monoidal.μ_δ]
      exact CategoryTheory.Functor.map_id Ld _
    have hfinal :
        Functor.OplaxMonoidal.δ Ld (QYq.obj K) (QYq.obj M) ≫
          (aD.app K.obj ⊗ₘ aD.app M.obj) ≫
          Functor.LaxMonoidal.μ QXq (G.obj K) (G.obj M) =
        Ld.map (Functor.LaxMonoidal.μ QYq K M) ≫
          aD.app (K ⊗ M).obj ≫
          DerivedCategory.Q.map (Functor.OplaxMonoidal.δ G K M).hom := by
      calc
        Functor.OplaxMonoidal.δ Ld (QYq.obj K) (QYq.obj M) ≫
            (aD.app K.obj ⊗ₘ aD.app M.obj) ≫
            Functor.LaxMonoidal.μ QXq (G.obj K) (G.obj M)
            = 𝟙 _ ≫
                Functor.OplaxMonoidal.δ Ld (QYq.obj K) (QYq.obj M) ≫
                (aD.app K.obj ⊗ₘ aD.app M.obj) ≫
                Functor.LaxMonoidal.μ QXq (G.obj K) (G.obj M) := by
          rw [Category.id_comp]
        _ = (Ld.map (Functor.LaxMonoidal.μ QYq K M) ≫
                Ld.map (Functor.OplaxMonoidal.δ QYq K M)) ≫
              Functor.OplaxMonoidal.δ Ld (QYq.obj K) (QYq.obj M) ≫
              (aD.app K.obj ⊗ₘ aD.app M.obj) ≫
              Functor.LaxMonoidal.μ QXq (G.obj K) (G.obj M) := by
          rw [hμδY]
        _ = Ld.map (Functor.LaxMonoidal.μ QYq K M) ≫
              (Ld.map (Functor.OplaxMonoidal.δ QYq K M) ≫
                Functor.OplaxMonoidal.δ Ld (QYq.obj K) (QYq.obj M) ≫
                (aD.app K.obj ⊗ₘ aD.app M.obj)) ≫
              Functor.LaxMonoidal.μ QXq (G.obj K) (G.obj M) := by
          simp only [Category.assoc]
        _ = Ld.map (Functor.LaxMonoidal.μ QYq K M) ≫
              (aD.app (K ⊗ M).obj ≫
                DerivedCategory.Q.map (Functor.OplaxMonoidal.δ G K M).hom ≫
                Functor.OplaxMonoidal.δ QXq (G.obj K) (G.obj M)) ≫
              Functor.LaxMonoidal.μ QXq (G.obj K) (G.obj M) := by
          rw [hmid]
        _ = Ld.map (Functor.LaxMonoidal.μ QYq K M) ≫
              aD.app (K ⊗ M).obj ≫
              DerivedCategory.Q.map (Functor.OplaxMonoidal.δ G K M).hom ≫
              (Functor.OplaxMonoidal.δ QXq (G.obj K) (G.obj M) ≫
                Functor.LaxMonoidal.μ QXq (G.obj K) (G.obj M)) := by
          simp only [Category.assoc]
        _ = Ld.map (Functor.LaxMonoidal.μ QYq K M) ≫
              aD.app (K ⊗ M).obj ≫
              DerivedCategory.Q.map (Functor.OplaxMonoidal.δ G K M).hom := by
          rw [Functor.Monoidal.δ_μ QXq (G.obj K) (G.obj M)]
          change Ld.map (Functor.LaxMonoidal.μ QYq K M) ≫
              aD.app (K ⊗ M).obj ≫
              DerivedCategory.Q.map (Functor.OplaxMonoidal.δ G K M).hom ≫
              𝟙 (DerivedCategory.Q.obj ((G.obj K ⊗ G.obj M).obj)) =
            Ld.map (Functor.LaxMonoidal.μ QYq K M) ≫
              aD.app (K ⊗ M).obj ≫
              DerivedCategory.Q.map (Functor.OplaxMonoidal.δ G K M).hom
          rw [Category.comp_id]
    rw [hftX, hftY]
    exact hfinal

end HodgeAtoms
