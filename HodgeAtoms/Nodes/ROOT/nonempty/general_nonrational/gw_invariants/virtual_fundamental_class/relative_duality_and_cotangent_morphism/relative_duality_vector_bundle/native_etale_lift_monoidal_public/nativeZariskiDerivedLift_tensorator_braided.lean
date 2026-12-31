module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiLiftCanonicalApi.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiPresheafLiftTensor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.ringed_site_derived_flat_tensor_iso.braided
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.exists
public import TauCeti.Algebra.Homology.Monoidal.Braiding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeEtaleCompositeMonoidal
import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal

public noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack
open CategoryTheory.Sheaf MonoidalCategory MonoidalClosed HomologicalComplex
open scoped MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

/-- Compatibility of the chosen tensorators with the Koszul braiding at the cochain level. -/
theorem nativeZariskiDerivedLift_tensorator_braided (T : Scheme.{0})
    (K M : CochainComplex T.Modules ℤ) :
    let R := (zariskiLiftedCommRingSheaf.{0, 1} T).1
    let F := nativeZariskiModuleLift T
    letI : F.Additive := (nativeZariskiModuleLift_exact T).1
    let P : CochainComplex T.Modules ℤ ⥤
        CochainComplex (SheafOfModules.{1} (ringCatSheaf R)) ℤ :=
      F.mapHomologicalComplex (ComplexShape.up ℤ)
    letI : MonoidalCategory T.Modules :=
      AlgebraicGeometry.Scheme.Modules.instMonoidalCategory T
    letI : MonoidalPreadditive T.Modules :=
      AlgebraicGeometry.Scheme.Modules.instMonoidalPreadditive T
    letI : SymmetricCategory T.Modules :=
      AlgebraicGeometry.Scheme.Modules.instSymmetricCategory T
    letI : MonoidalCategory (SheafOfModules.{1} (ringCatSheaf R)) :=
      TauCeti.SheafOfModules.monoidalCategory R
    letI : MonoidalPreadditive (SheafOfModules.{1} (ringCatSheaf R)) :=
      TauCeti.SheafOfModules.monoidalPreadditive R
    letI : SymmetricCategory (SheafOfModules.{1} (ringCatSheaf R)) :=
      TauCeti.SheafOfModules.symmetricCategory R
    letI : MonoidalCategory (CochainComplex T.Modules ℤ) :=
      (SchemeFlatCochain.sourceData T.sheaf).monoidal
    letI : SymmetricCategory (CochainComplex T.Modules ℤ) :=
      TauCeti.koszulSymmetricCategory T.Modules
    letI : MonoidalCategory
        (CochainComplex (SheafOfModules.{1} (ringCatSheaf R)) ℤ) :=
      (SchemeFlatCochain.sourceData R).monoidal
    letI : SymmetricCategory
        (CochainComplex (SheafOfModules.{1} (ringCatSheaf R)) ℤ) :=
      TauCeti.koszulSymmetricCategory (SheafOfModules.{1} (ringCatSheaf R))
    ∀ (μKM : HomologicalComplex.tensorObj (P.obj K) (P.obj M) ⟶
        P.obj (HomologicalComplex.tensorObj K M))
      (μMK : HomologicalComplex.tensorObj (P.obj M) (P.obj K) ⟶
        P.obj (HomologicalComplex.tensorObj M K)),
      (∀ (p q n : ℤ) (hpq : p + q = n),
        ιTensorObj (P.obj K) (P.obj M) p q n hpq ≫ μKM.f n =
          nativeZariskiModuleLiftTensor T (K.X p) (M.X q) ≫
            F.map (ιTensorObj K M p q n hpq)) →
      (∀ (p q n : ℤ) (hpq : p + q = n),
        ιTensorObj (P.obj M) (P.obj K) p q n hpq ≫ μMK.f n =
          nativeZariskiModuleLiftTensor T (M.X p) (K.X q) ≫
            F.map (ιTensorObj M K p q n hpq)) →
      μKM ≫ P.map (β_ K M).hom = (β_ (P.obj K) (P.obj M)).hom ≫ μMK := by
  intro R F P μKM μMK hμKMι hμMKι
  letI : F.Additive := (nativeZariskiModuleLift_exact T).1
  letI : MonoidalCategory T.Modules :=
    AlgebraicGeometry.Scheme.Modules.instMonoidalCategory T
  letI : MonoidalPreadditive T.Modules :=
    AlgebraicGeometry.Scheme.Modules.instMonoidalPreadditive T
  letI : SymmetricCategory T.Modules :=
    AlgebraicGeometry.Scheme.Modules.instSymmetricCategory T
  letI : MonoidalCategory (SheafOfModules.{1} (ringCatSheaf R)) :=
    TauCeti.SheafOfModules.monoidalCategory R
  letI : MonoidalPreadditive (SheafOfModules.{1} (ringCatSheaf R)) :=
    TauCeti.SheafOfModules.monoidalPreadditive R
  letI : SymmetricCategory (SheafOfModules.{1} (ringCatSheaf R)) :=
    TauCeti.SheafOfModules.symmetricCategory R
  letI : MonoidalCategory (CochainComplex T.Modules ℤ) :=
    (SchemeFlatCochain.sourceData T.sheaf).monoidal
  letI : SymmetricCategory (CochainComplex T.Modules ℤ) :=
    TauCeti.koszulSymmetricCategory T.Modules
  letI : MonoidalCategory
      (CochainComplex (SheafOfModules.{1} (ringCatSheaf R)) ℤ) :=
    (SchemeFlatCochain.sourceData R).monoidal
  letI : SymmetricCategory
      (CochainComplex (SheafOfModules.{1} (ringCatSheaf R)) ℤ) :=
    TauCeti.koszulSymmetricCategory (SheafOfModules.{1} (ringCatSheaf R))
  have hμKMι' : ∀ (p q n : ℤ) (hpq : p + q = n),
      ιTensorObj (P.obj K) (P.obj M) p q n hpq ≫ μKM.f n =
        nativeZariskiModuleLiftTensor T (K.X p) (M.X q) ≫
          F.map (ιTensorObj K M p q n hpq) :=
    fun p q n hpq => hμKMι p q n hpq
  have hμMKι' : ∀ (p q n : ℤ) (hpq : p + q = n),
      ιTensorObj (P.obj M) (P.obj K) p q n hpq ≫ μMK.f n =
        nativeZariskiModuleLiftTensor T (M.X p) (K.X q) ≫
          F.map (ιTensorObj M K p q n hpq) :=
    fun p q n hpq => hμMKι p q n hpq
  ext n : 1
  refine HomologicalComplex.mapBifunctor.hom_ext
    (K₁ := P.obj K) (K₂ := P.obj M)
    (F := curriedTensor (SheafOfModules.{1} (ringCatSheaf R))) (c := ComplexShape.up ℤ)
    (c₁ := ComplexShape.up ℤ) (c₂ := ComplexShape.up ℤ)
    (fun p q (hpq : p + q = n) => ?_)
  have hpq' : q + p = n := by omega
  have hβK : ιTensorObj K M p q n hpq ≫ (β_ K M).hom.f n =
      ((p * q).negOnePow : ℤˣ) •
        ((β_ (K.X p) (M.X q)).hom ≫ ιTensorObj M K q p n hpq') := by
    have hβhom : (β_ K M).hom = (HomologicalComplex.tensorBraiding K M).hom :=
      congrArg Iso.hom (TauCeti.braiding_eq_tensorBraiding (C := T.Modules) K M)
    rw [hβhom, ← ComplexShape.σ_up_ℤ p q]
    exact HomologicalComplex.ιTensorObj_tensorBraiding_hom_f K M p q n hpq
  have hβP : ιTensorObj (P.obj K) (P.obj M) p q n hpq ≫
        (β_ (P.obj K) (P.obj M)).hom.f n =
      ((p * q).negOnePow : ℤˣ) •
        ((β_ ((P.obj K).X p) ((P.obj M).X q)).hom ≫
          ιTensorObj (P.obj M) (P.obj K) q p n hpq') := by
    have hβhom : (β_ (P.obj K) (P.obj M)).hom =
        (HomologicalComplex.tensorBraiding (P.obj K) (P.obj M)).hom :=
      congrArg Iso.hom
        (TauCeti.braiding_eq_tensorBraiding (C := SheafOfModules.{1} (ringCatSheaf R)) (P.obj K) (P.obj M))
    rw [hβhom, ← ComplexShape.σ_up_ℤ p q]
    exact HomologicalComplex.ιTensorObj_tensorBraiding_hom_f (P.obj K) (P.obj M)
      p q n hpq
  have hL : ιTensorObj (P.obj K) (P.obj M) p q n hpq ≫
        (μKM ≫ P.map (β_ K M).hom).f n =
      ((p * q).negOnePow : ℤ) •
        ((β_ (F.obj (K.X p)) (F.obj (M.X q))).hom ≫
          nativeZariskiModuleLiftTensor T (M.X q) (K.X p) ≫
            F.map (ιTensorObj M K q p n hpq')) := by
    calc
      ιTensorObj (P.obj K) (P.obj M) p q n hpq ≫
            (μKM ≫ P.map (β_ K M).hom).f n
          = ιTensorObj (P.obj K) (P.obj M) p q n hpq ≫
              μKM.f n ≫ (P.map (β_ K M).hom).f n := by
                rw [HomologicalComplex.comp_f]
      _ = (ιTensorObj (P.obj K) (P.obj M) p q n hpq ≫ μKM.f n) ≫
            (P.map (β_ K M).hom).f n := by rw [Category.assoc]
      _ = (nativeZariskiModuleLiftTensor T (K.X p) (M.X q) ≫
            F.map (ιTensorObj K M p q n hpq)) ≫
              (P.map (β_ K M).hom).f n := by
                rw [hμKMι' p q n hpq]
      _ = nativeZariskiModuleLiftTensor T (K.X p) (M.X q) ≫
            F.map (ιTensorObj K M p q n hpq) ≫
              (P.map (β_ K M).hom).f n := by rw [Category.assoc]
      _ = nativeZariskiModuleLiftTensor T (K.X p) (M.X q) ≫
            F.map (ιTensorObj K M p q n hpq) ≫
              F.map ((β_ K M).hom.f n) := by
                rw [CategoryTheory.Functor.mapHomologicalComplex_map_f]
      _ = nativeZariskiModuleLiftTensor T (K.X p) (M.X q) ≫
            F.map (ιTensorObj K M p q n hpq ≫ (β_ K M).hom.f n) := by
                rw [← F.map_comp]
      _ = nativeZariskiModuleLiftTensor T (K.X p) (M.X q) ≫
            F.map (((p * q).negOnePow : ℤˣ) •
              ((β_ (K.X p) (M.X q)).hom ≫ ιTensorObj M K q p n hpq')) := by
                rw [hβK]
      _ = nativeZariskiModuleLiftTensor T (K.X p) (M.X q) ≫
            (((p * q).negOnePow : ℤ) •
              F.map ((β_ (K.X p) (M.X q)).hom ≫
                ιTensorObj M K q p n hpq')) := by
                rw [Units.smul_def, F.map_zsmul]
      _ = ((p * q).negOnePow : ℤ) •
            (nativeZariskiModuleLiftTensor T (K.X p) (M.X q) ≫
              F.map ((β_ (K.X p) (M.X q)).hom ≫
                ιTensorObj M K q p n hpq')) := by
                rw [Preadditive.comp_zsmul]
      _ = ((p * q).negOnePow : ℤ) •
            ((β_ (F.obj (K.X p)) (F.obj (M.X q))).hom ≫
              nativeZariskiModuleLiftTensor T (M.X q) (K.X p) ≫
                F.map (ιTensorObj M K q p n hpq')) := by
                rw [F.map_comp, ← Category.assoc,
                  nativeZariskiModuleLiftTensor_braided (T := T) (K.X p) (M.X q),
                  Category.assoc]
  have hR : ιTensorObj (P.obj K) (P.obj M) p q n hpq ≫
        ((β_ (P.obj K) (P.obj M)).hom ≫ μMK).f n =
      ((p * q).negOnePow : ℤ) •
        ((β_ (F.obj (K.X p)) (F.obj (M.X q))).hom ≫
          nativeZariskiModuleLiftTensor T (M.X q) (K.X p) ≫
            F.map (ιTensorObj M K q p n hpq')) := by
    calc
      ιTensorObj (P.obj K) (P.obj M) p q n hpq ≫
            ((β_ (P.obj K) (P.obj M)).hom ≫ μMK).f n
          = ιTensorObj (P.obj K) (P.obj M) p q n hpq ≫
              (β_ (P.obj K) (P.obj M)).hom.f n ≫ μMK.f n := by
                rw [HomologicalComplex.comp_f]
      _ = (ιTensorObj (P.obj K) (P.obj M) p q n hpq ≫
            (β_ (P.obj K) (P.obj M)).hom.f n) ≫ μMK.f n := by
                rw [Category.assoc]
      _ = (((p * q).negOnePow : ℤˣ) •
            ((β_ ((P.obj K).X p) ((P.obj M).X q)).hom ≫
              ιTensorObj (P.obj M) (P.obj K) q p n hpq')) ≫ μMK.f n := by
                rw [hβP]
      _ = ((p * q).negOnePow : ℤ) •
            (((β_ ((P.obj K).X p) ((P.obj M).X q)).hom ≫
              ιTensorObj (P.obj M) (P.obj K) q p n hpq') ≫ μMK.f n) := by
                rw [Units.smul_def, Preadditive.zsmul_comp]
      _ = ((p * q).negOnePow : ℤ) •
            ((β_ (F.obj (K.X p)) (F.obj (M.X q))).hom ≫
              (ιTensorObj (P.obj M) (P.obj K) q p n hpq' ≫ μMK.f n)) := rfl
      _ = ((p * q).negOnePow : ℤ) •
            ((β_ (F.obj (K.X p)) (F.obj (M.X q))).hom ≫
              nativeZariskiModuleLiftTensor T (M.X q) (K.X p) ≫
                F.map (ιTensorObj M K q p n hpq')) := by
                rw [hμMKι' q p n hpq']
  exact hL.trans hR.symm


end HodgeAtoms
