module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedSingleTensorIso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedSingleTensorIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.ringed_site_derived_flat_tensor_iso.api
import TauCeti.Algebra.Homology.Monoidal.Summand
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.tensor_flat_terms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.tensor_kflat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.unit_flat_terms
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.localizationMonoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure.flat_kflat_monoidal_closure

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open MonoidalCategory
open HomologicalComplex (single singleObjXSelf ιTensorObj)

namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false


attribute [local instance] HasDerivedCategory.standard

set_option synthInstance.maxSize 512 in
/-- Bifunctoriality of the comparison for the tensor of two flat single complexes. -/
theorem schemeDerivedSingleTensorIso_naturality (X : Scheme.{0})
    {M N M' N' : X.Modules} (n : ℤ) (f : M ⟶ M') (g : N ⟶ N')
    (hM : _root_.Flat X.sheaf M) (hN : _root_.Flat X.sheaf N)
    (hM' : _root_.Flat X.sheaf M') (hN' : _root_.Flat X.sheaf N') :
    letI : MonoidalCategory (DerivedCategory X.Modules) := schemeDerivedMonoidal X
    ((DerivedCategory.singleFunctor X.Modules 0).map f ⊗ₘ
        (DerivedCategory.singleFunctor X.Modules n).map g) ≫
        (schemeDerivedSingleTensorIso X M' N' n hM' hN').hom =
      (schemeDerivedSingleTensorIso X M N n hM hN).hom ≫
        (DerivedCategory.singleFunctor X.Modules n).map (f ⊗ₘ g) := by
  letI : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  letI : MonoidalCategory (DerivedCategory X.Modules) := schemeDerivedMonoidal X
  let c := ComplexShape.up ℤ
  let K := single X.Modules c 0
  let T := single X.Modules c n
  let e (A B : X.Modules) : HomologicalComplex.tensorObj (K.obj A) (T.obj B) ≅
      T.obj (A ⊗ B) :=
    ((curriedTensor X.Modules).mapBifunctorSingleRowZeroNatIso A).app (T.obj B) ≪≫
      (HomologicalComplex.singleMapHomologicalComplex (tensorLeft A) c n).app B
  have entry (A B : X.Modules) : (e A B).inv.f n =
      (singleObjXSelf c n (A ⊗ B)).hom ≫
        ((singleObjXSelf c 0 A).inv ⊗ₘ (singleObjXSelf c n B).inv) ≫
          ιTensorObj (K.obj A) (T.obj B) 0 n n (zero_add n) := by
    dsimp only [e, Iso.trans_inv, Iso.app_inv, HomologicalComplex.comp_f]
    rw [HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
      Functor.mapBifunctorSingleRowZeroNatIso_inv_app_f, Category.assoc, tensorHom_def',
      Category.assoc]
    rfl
  have hei : (e M N).inv ≫ HomologicalComplex.tensorHom (K.map f) (T.map g) =
      T.map (f ⊗ₘ g) ≫ (e M' N').inv := by
    apply HomologicalComplex.hom_ext
    intro i
    by_cases hi : i = n
    · subst i
      rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, entry, entry, Category.assoc,
        Category.assoc, HomologicalComplex.ι_tensorHom]
      dsimp only [K, T]
      simp only [HomologicalComplex.single_map_f_self, Category.assoc, Iso.inv_hom_id_assoc,
        ← Category.assoc (tensorHom _ _) (tensorHom _ _), tensorHom_comp_tensorHom]
    · exact (HomologicalComplex.isZero_single_obj_X c n (M ⊗ N) i hi).eq_of_src _ _
  have he : HomologicalComplex.tensorHom (K.map f) (T.map g) ≫ (e M' N').hom =
      (e M N).hom ≫ T.map (f ⊗ₘ g) := by
    rw [← cancel_epi (e M N).inv, ← Category.assoc, hei, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, Iso.inv_hom_id_assoc]
  have ht := ringedSiteDerivedFlatTensorIso_naturality X.sheaf (K.map f) (T.map g)
    (schemeSingleIsFlatKFlat X M 0 hM) (schemeSingleIsFlatKFlat X N n hN)
    (schemeSingleIsFlatKFlat X M' 0 hM') (schemeSingleIsFlatKFlat X N' n hN')
  change (DerivedCategory.Q.map (K.map f) ⊗ₘ DerivedCategory.Q.map (T.map g)) ≫
      (ringedSiteDerivedFlatTensorIso X.sheaf (K.obj M') (T.obj N')
        (schemeSingleIsFlatKFlat X M' 0 hM') (schemeSingleIsFlatKFlat X N' n hN')).hom ≫
        DerivedCategory.Q.map (e M' N').hom =
    ((ringedSiteDerivedFlatTensorIso X.sheaf (K.obj M) (T.obj N)
      (schemeSingleIsFlatKFlat X M 0 hM) (schemeSingleIsFlatKFlat X N n hN)).hom ≫
        DerivedCategory.Q.map (e M N).hom) ≫ DerivedCategory.Q.map (T.map (f ⊗ₘ g))
  refine ((reassoc_of% ht) (DerivedCategory.Q.map (e M' N').hom)).trans ?_
  have hm := congrArg (fun k => DerivedCategory.Q.map k) he
  rw [Functor.map_comp, Functor.map_comp] at hm
  rw [Category.assoc]
  exact congrArg (fun k => (ringedSiteDerivedFlatTensorIso X.sheaf (K.obj M) (T.obj N)
    (schemeSingleIsFlatKFlat X M 0 hM) (schemeSingleIsFlatKFlat X N n hN)).hom ≫ k) hm

private theorem eqToHomTensorHomEqToHomAux {C : Type*} [Category C] [MonoidalCategory C]
    {X X' Y Y' : C} (h : X = X') (h' : Y = Y') :
    (eqToHom h ⊗ₘ eqToHom h') = eqToHom (congrArg₂ (· ⊗ ·) h h') := by
  subst h
  subst h'
  simp

set_option synthInstance.maxSize 512 in
/-- The unit comparison for singles is the localization functor's unit iso. -/
theorem schemeDerivedTensorUnitIso_hom_eq (X : Scheme.{0}) :
    letI : MonoidalCategory (DerivedCategory
        (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))) :=
      schemeDerivedMonoidal X
    letI : MonoidalCategory (DerivedCategory
        (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))) :=
      derived_monoidal_structure X.sheaf
    letI : MonoidalCategory (CochainComplex
        (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)) ℤ) :=
      (SchemeFlatCochain.sourceData X.sheaf).monoidal
    letI : (SchemeFlatCochain.sourceData X.sheaf).flatKFlat.IsMonoidal :=
      flat_kflat_monoidal_closure X.sheaf
    letI : (((SchemeFlatCochain.sourceData X.sheaf).flatKFlat).ι ⋙
        DerivedCategory.Q (C := SheafOfModules
          (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))).Monoidal :=
      SchemeFlatCochain.quotientMonoidal X.sheaf
    (schemeDerivedTensorUnitIso X).hom =
      (Functor.Monoidal.εIso (((SchemeFlatCochain.sourceData X.sheaf).flatKFlat).ι ⋙
        DerivedCategory.Q (C := SheafOfModules
          (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)))).hom := by
  letI : MonoidalCategory (DerivedCategory
      (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))) :=
    schemeDerivedMonoidal X
  letI : MonoidalCategory (DerivedCategory
      (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))) :=
    derived_monoidal_structure X.sheaf
  letI : MonoidalCategory (CochainComplex
      (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)) ℤ) :=
    (SchemeFlatCochain.sourceData X.sheaf).monoidal
  letI : (SchemeFlatCochain.sourceData X.sheaf).flatKFlat.IsMonoidal :=
    flat_kflat_monoidal_closure X.sheaf
  letI : (((SchemeFlatCochain.sourceData X.sheaf).flatKFlat).ι ⋙
      DerivedCategory.Q (C := SheafOfModules
        (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))).Monoidal :=
    SchemeFlatCochain.quotientMonoidal X.sheaf
  letI : ((SchemeFlatCochain.localizationData X.sheaf).functor).Monoidal :=
    SchemeFlatCochain.localizationMonoidal X.sheaf
  have hεL : Functor.LaxMonoidal.ε
      ((SchemeFlatCochain.localizationData X.sheaf).functor) = 𝟙 _ := rfl
  have htr := Functor.Monoidal.transport_ε
    (F := (SchemeFlatCochain.localizationData X.sheaf).functor)
    (G := ((SchemeFlatCochain.sourceData X.sheaf).flatKFlat).ι ⋙ DerivedCategory.Q)
    (i := Functor.isoWhiskerLeft (SchemeFlatCochain.sourceData X.sheaf).flatKFlat.ι
      (DerivedCategory.quotientCompQhIso
        (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))))
  simp only [schemeDerivedTensorUnitIso, Functor.Monoidal.εIso_hom]
  rw [htr, hεL]
  simp
  rfl

set_option synthInstance.maxSize 512 in
/-- Associator coherence for the single-complex tensor comparison in degree zero. -/
theorem schemeDerivedSingleTensorIso_assoc_coherence (X : Scheme.{0})
    {M N P : X.Modules} (hM : _root_.Flat X.sheaf M) (hN : _root_.Flat X.sheaf N)
    (hP : _root_.Flat X.sheaf P) (hMN : _root_.Flat X.sheaf (M ⊗ N))
    (hNP : _root_.Flat X.sheaf (N ⊗ P)) :
    letI : MonoidalCategory (DerivedCategory X.Modules) := schemeDerivedMonoidal X
    ((schemeDerivedSingleTensorIso X M N 0 hM hN).hom ⊗ₘ
        𝟙 ((DerivedCategory.singleFunctor X.Modules 0).obj P)) ≫
        (schemeDerivedSingleTensorIso X (M ⊗ N) P 0 hMN hP).hom ≫
        (DerivedCategory.singleFunctor X.Modules 0).map (α_ M N P).hom =
      (α_ ((DerivedCategory.singleFunctor X.Modules 0).obj M)
          ((DerivedCategory.singleFunctor X.Modules 0).obj N)
          ((DerivedCategory.singleFunctor X.Modules 0).obj P)).hom ≫
        (𝟙 ((DerivedCategory.singleFunctor X.Modules 0).obj M) ⊗ₘ
          (schemeDerivedSingleTensorIso X N P 0 hN hP).hom) ≫
        (schemeDerivedSingleTensorIso X M (N ⊗ P) 0 hM hNP).hom := by
  letI : MonoidalCategory (DerivedCategory X.Modules) := schemeDerivedMonoidal X
  letI : MonoidalPreadditive X.Modules :=
    TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  letI : MonoidalCategory (DerivedCategory
      (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))) :=
    derived_monoidal_structure X.sheaf
  letI : MonoidalCategory (CochainComplex X.Modules ℤ) :=
    HomologicalComplex.monoidalCategory X.Modules (ComplexShape.up ℤ)
  let K (A : X.Modules) : CochainComplex X.Modules ℤ :=
    (CochainComplex.singleFunctor X.Modules 0).obj A
  let rZ (A B : X.Modules) :
      HomologicalComplex.tensorObj (K A) (K B) ≅ K (A ⊗ B) :=
    ((curriedTensor X.Modules).mapBifunctorSingleRowZeroNatIso A).app (K B) ≪≫
      (HomologicalComplex.singleMapHomologicalComplex (tensorLeft A)
        (ComplexShape.up ℤ) 0).app B
  have hKf (A : X.Modules) (hA : _root_.Flat X.sheaf A) :
      CochainComplex.IsKFlat (K A) ∧ ∀ i, _root_.Flat X.sheaf ((K A).X i) :=
    schemeSingleIsFlatKFlat X A 0 hA
  have hKM : CochainComplex.IsKFlat (HomologicalComplex.tensorObj (K M) (K N)) ∧
      ∀ i, _root_.Flat X.sheaf ((HomologicalComplex.tensorObj (K M) (K N)).X i) :=
    ⟨tensor_kflat X.sheaf _ _ (hKf M hM).1 (hKf N hN).1,
      fun i => tensor_flat_terms X.sheaf _ _ (hKf M hM).2 (hKf N hN).2 i⟩
  have hMP : CochainComplex.IsKFlat (HomologicalComplex.tensorObj (K N) (K P)) ∧
      ∀ i, _root_.Flat X.sheaf ((HomologicalComplex.tensorObj (K N) (K P)).X i) :=
    ⟨tensor_kflat X.sheaf _ _ (hKf N hN).1 (hKf P hP).1,
      fun i => tensor_flat_terms X.sheaf _ _ (hKf N hN).2 (hKf P hP).2 i⟩
  have hzK (A : X.Modules) (i : ℤ) (hi : i ≠ 0) : Limits.IsZero ((K A).X i) :=
    HomologicalComplex.isZero_single_obj_X _ 0 A i hi
  have hzTens : ∀ {A B : X.Modules}, Limits.IsZero A → Limits.IsZero (A ⊗ B) := by
    intro A B hA
    rw [Limits.IsZero.iff_id_eq_zero] at hA ⊢
    calc 𝟙 (A ⊗ B) = 𝟙 A ⊗ₘ 𝟙 B := by rw [id_tensorHom_id]
      _ = 0 := by rw [hA]; simp
  have hC : (HomologicalComplex.tensorHom (rZ M N).hom (𝟙 (K P))) ≫
        (rZ (M ⊗ N) P).hom ≫
        (CochainComplex.singleFunctor X.Modules 0).map (α_ M N P).hom =
      (α_ (K M) (K N) (K P)).hom ≫
        (HomologicalComplex.tensorHom (𝟙 (K M)) (rZ N P).hom) ≫
        (rZ M (N ⊗ P)).hom := by
    apply HomologicalComplex.hom_ext
    intro i
    by_cases hi : i = 0
    · subst hi
      apply CategoryTheory.Functor.map_tensorObj_hom_ext (𝟭 _)
      intro p q hpq
      by_cases hp : p = 0
      · subst hp
        have hq : q = 0 := by simpa using hpq
        subst hq
        apply CategoryTheory.Functor.map_tensorObj_hom_ext (tensorRight ((K P).X 0))
        intro a b hab
        by_cases ha : a = 0
        · subst ha
          have hb : b = 0 := by simpa using hab
          subst hb
          simp only [rZ, Iso.trans_hom, CochainComplex.singleFunctor,
            CategoryTheory.Functor.id_obj,
            CategoryTheory.Functor.id_map,
            HomologicalComplex.id_f, tensorHom_id, HomologicalComplex.comp_f, Category.assoc,
            HomologicalComplex.ι_tensorHom, HomologicalComplex.ι_ι_associator_hom,
            CategoryTheory.Functor.ι_mapBifunctorSingleRowZeroNatIso_hom_app_f,
            HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
            HomologicalComplex.single_map_f_self]
          show (ιTensorObj (K M) (K N) 0 0 0 hab ▷ (K P).X 0) ≫ _ =
            (ιTensorObj (K M) (K N) 0 0 0 hab ▷ (K P).X 0) ≫
              ((K M ⊗ K N).ιTensorObj (K P) 0 0 0 hpq) ≫ _
          rw [reassoc_of% (HomologicalComplex.ι_ι_associator_hom (K M) (K N) (K P)
            0 0 0 0 0 0 rfl rfl rfl rfl)]
          simp [-MonoidalCategory.associator_naturality_left,
            -MonoidalCategory.associator_naturality_middle,
            -MonoidalCategory.associator_naturality_right,
            -MonoidalCategory.associator_naturality,
            ← MonoidalCategory.comp_whiskerRight_assoc, -Category.assoc,
            HomologicalComplex.ι_whiskerRight,
            CategoryTheory.Functor.ι_mapBifunctorSingleRowZeroNatIso_hom_app_f,
            HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
            HomologicalComplex.single_map_f_self,
            CategoryTheory.MonoidalCategory.curriedTensor_map_app,
            HomologicalComplex.single_obj_X_self]
          try rw [reassoc_of% (MonoidalCategory.associator_naturality
            (singleObjXSelf (ComplexShape.up ℤ) 0 M).hom
            (singleObjXSelf (ComplexShape.up ℤ) 0 N).hom
            (singleObjXSelf (ComplexShape.up ℤ) 0 P).hom)]
          simp [K, CochainComplex.singleFunctor, HomologicalComplex.ιTensorObj]
          simp only [← MonoidalCategory.comp_whiskerRight_assoc,
            ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc,
            CategoryTheory.Functor.ι_mapBifunctorSingleRowZeroNatIso_hom_app_f,
            CategoryTheory.Functor.ι_mapBifunctorSingleRowZeroNatIso_hom_app_f_assoc,
            CategoryTheory.MonoidalCategory.curriedTensor_map_app,
            CategoryTheory.MonoidalCategory.tensorHom_comp_tensorHom_assoc,
            MonoidalCategory.associator_naturality, MonoidalCategory.associator_naturality_left,
            MonoidalCategory.associator_naturality_middle,
            MonoidalCategory.associator_naturality_right]
          simp only [HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq,
            eqToHomTensorHomEqToHomAux, eqToHom_trans, Category.assoc]
          simp [HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq,
            eqToHomTensorHomEqToHomAux]
          rw [show ((single X.Modules (ComplexShape.up ℤ) 0).obj M).X 0 ◁
                𝟙 (((single X.Modules (ComplexShape.up ℤ) 0).obj (N ⊗ P)).X 0) =
              𝟙 _ from MonoidalCategory.whiskerLeft_id _ _]
          erw [Category.id_comp, Category.comp_id]
        · exact (hzTens (hzTens (hzK M a ha))).eq_of_src _ _
      · have hzTp : Limits.IsZero ((HomologicalComplex.tensorObj (K M) (K N)).X p) := by
          apply (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
            (M ⊗ N) p hp).of_iso
          exact CategoryTheory.asIso ((rZ M N).hom.f p)
        exact (hzTens hzTp).eq_of_src _ _
    · exact (HomologicalComplex.isZero_single_obj_X _ 0 (M ⊗ (N ⊗ P)) i hi).eq_of_tgt _ _
  have hRing := ringedSiteDerivedFlatTensorIso_assoc_coherence X.sheaf
    (hKf M hM) (hKf N hN) (hKf P hP) hKM hMP
  have ht1 := ringedSiteDerivedFlatTensorIso_naturality X.sheaf (rZ M N).hom (𝟙 (K P))
    hKM (hKf P hP) (hKf (M ⊗ N) hMN) (hKf P hP)
  have ht2 := ringedSiteDerivedFlatTensorIso_naturality X.sheaf (𝟙 (K M)) (rZ N P).hom
    (hKf M hM) hMP (hKf M hM) (hKf (N ⊗ P) hNP)
  rw [show (DerivedCategory.Q (C := SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))).map (𝟙 (K P)) = 𝟙 _ from CategoryTheory.Functor.map_id _ _] at ht1
  rw [show (DerivedCategory.Q (C := SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))).map (𝟙 (K M)) = 𝟙 _ from CategoryTheory.Functor.map_id _ _] at ht2
  have heMN : (schemeDerivedSingleTensorIso X M N 0 hM hN).hom =
      (ringedSiteDerivedFlatTensorIso X.sheaf (K M) (K N)
        (schemeSingleIsFlatKFlat X M 0 hM) (schemeSingleIsFlatKFlat X N 0 hN)).hom ≫
        DerivedCategory.Q.map (rZ M N).hom := by
    delta schemeDerivedSingleTensorIso schemeDerivedFlatTensorIso
    rfl
  have heMNP : (schemeDerivedSingleTensorIso X (M ⊗ N) P 0 hMN hP).hom =
      (ringedSiteDerivedFlatTensorIso X.sheaf (K (M ⊗ N)) (K P)
        (schemeSingleIsFlatKFlat X (M ⊗ N) 0 hMN)
        (schemeSingleIsFlatKFlat X P 0 hP)).hom ≫
        DerivedCategory.Q.map (rZ (M ⊗ N) P).hom := by
    delta schemeDerivedSingleTensorIso schemeDerivedFlatTensorIso
    rfl
  have heNP : (schemeDerivedSingleTensorIso X N P 0 hN hP).hom =
      (ringedSiteDerivedFlatTensorIso X.sheaf (K N) (K P)
        (schemeSingleIsFlatKFlat X N 0 hN) (schemeSingleIsFlatKFlat X P 0 hP)).hom ≫
        DerivedCategory.Q.map (rZ N P).hom := by
    delta schemeDerivedSingleTensorIso schemeDerivedFlatTensorIso
    rfl
  have heMNP' : (schemeDerivedSingleTensorIso X M (N ⊗ P) 0 hM hNP).hom =
      (ringedSiteDerivedFlatTensorIso X.sheaf (K M) (K (N ⊗ P))
        (schemeSingleIsFlatKFlat X M 0 hM)
        (schemeSingleIsFlatKFlat X (N ⊗ P) 0 hNP)).hom ≫
        DerivedCategory.Q.map (rZ M (N ⊗ P)).hom := by
    delta schemeDerivedSingleTensorIso schemeDerivedFlatTensorIso
    rfl
  rw [heMN, heMNP, heNP, heMNP']
  rw [show (DerivedCategory.singleFunctor X.Modules 0).map (α_ M N P).hom =
      DerivedCategory.Q.map ((CochainComplex.singleFunctor X.Modules 0).map
        (α_ M N P).hom) from rfl]
  have hsplitL : (((ringedSiteDerivedFlatTensorIso X.sheaf (K M) (K N)
          (schemeSingleIsFlatKFlat X M 0 hM) (schemeSingleIsFlatKFlat X N 0 hN)).hom ≫
        DerivedCategory.Q.map (rZ M N).hom) ⊗ₘ
        (𝟙 ((DerivedCategory.singleFunctor X.Modules 0).obj P) ≫
          𝟙 ((DerivedCategory.singleFunctor X.Modules 0).obj P))) =
      ((ringedSiteDerivedFlatTensorIso X.sheaf (K M) (K N)
          (schemeSingleIsFlatKFlat X M 0 hM) (schemeSingleIsFlatKFlat X N 0 hN)).hom ⊗ₘ
        𝟙 ((DerivedCategory.singleFunctor X.Modules 0).obj P)) ≫
        (DerivedCategory.Q.map (rZ M N).hom ⊗ₘ
          𝟙 ((DerivedCategory.singleFunctor X.Modules 0).obj P)) :=
    (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).symm
  have hsplitR : ((𝟙 ((DerivedCategory.singleFunctor X.Modules 0).obj M) ≫
        𝟙 ((DerivedCategory.singleFunctor X.Modules 0).obj M)) ⊗ₘ
        ((ringedSiteDerivedFlatTensorIso X.sheaf (K N) (K P)
          (schemeSingleIsFlatKFlat X N 0 hN) (schemeSingleIsFlatKFlat X P 0 hP)).hom ≫
          DerivedCategory.Q.map (rZ N P).hom)) =
      (𝟙 ((DerivedCategory.singleFunctor X.Modules 0).obj M) ⊗ₘ
        (ringedSiteDerivedFlatTensorIso X.sheaf (K N) (K P)
          (schemeSingleIsFlatKFlat X N 0 hN) (schemeSingleIsFlatKFlat X P 0 hP)).hom) ≫
        (𝟙 ((DerivedCategory.singleFunctor X.Modules 0).obj M) ⊗ₘ
          DerivedCategory.Q.map (rZ N P).hom) :=
    (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).symm
  rw [← Category.comp_id (𝟙 ((DerivedCategory.singleFunctor X.Modules 0).obj P)),
    hsplitL,
    ← Category.comp_id (𝟙 ((DerivedCategory.singleFunctor X.Modules 0).obj M)),
    hsplitR]
  show (((ringedSiteDerivedFlatTensorIso X.sheaf (K M) (K N)
          (schemeSingleIsFlatKFlat X M 0 hM) (schemeSingleIsFlatKFlat X N 0 hN)).hom ⊗ₘ
          𝟙 (DerivedCategory.Q.obj (K P))) ≫
        (DerivedCategory.Q.map (rZ M N).hom ⊗ₘ 𝟙 (DerivedCategory.Q.obj (K P)))) ≫
      ((ringedSiteDerivedFlatTensorIso X.sheaf (K (M ⊗ N)) (K P)
          (schemeSingleIsFlatKFlat X (M ⊗ N) 0 hMN)
          (schemeSingleIsFlatKFlat X P 0 hP)).hom ≫
        DerivedCategory.Q.map (rZ (M ⊗ N) P).hom) ≫
        DerivedCategory.Q.map ((CochainComplex.singleFunctor X.Modules 0).map
          (α_ M N P).hom) =
    (α_ (DerivedCategory.Q.obj (K M)) (DerivedCategory.Q.obj (K N))
        (DerivedCategory.Q.obj (K P))).hom ≫
      ((𝟙 (DerivedCategory.Q.obj (K M)) ⊗ₘ
          (ringedSiteDerivedFlatTensorIso X.sheaf (K N) (K P)
            (schemeSingleIsFlatKFlat X N 0 hN)
            (schemeSingleIsFlatKFlat X P 0 hP)).hom) ≫
        (𝟙 (DerivedCategory.Q.obj (K M)) ⊗ₘ
          DerivedCategory.Q.map (rZ N P).hom)) ≫
      (ringedSiteDerivedFlatTensorIso X.sheaf (K M) (K (N ⊗ P))
        (schemeSingleIsFlatKFlat X M 0 hM)
        (schemeSingleIsFlatKFlat X (N ⊗ P) 0 hNP)).hom ≫
      DerivedCategory.Q.map (rZ M (N ⊗ P)).hom
  simp only [Category.assoc]
  rw [reassoc_of% ht1, reassoc_of% ht2]
  simp only [← Functor.map_comp, Category.assoc]
  erw [hC]
  simp only [Functor.map_comp, Category.assoc]
  erw [reassoc_of% hRing]
  rfl

set_option synthInstance.maxSize 512 in
/-- Left unitor coherence for the single-complex tensor comparison in degree zero. -/
theorem schemeDerivedSingleTensorIso_leftUnitor_coherence (X : Scheme.{0})
    {M : X.Modules} (hM : _root_.Flat X.sheaf M)
    (hO : _root_.Flat X.sheaf (𝟙_ X.Modules)) :
    letI : MonoidalCategory (DerivedCategory X.Modules) := schemeDerivedMonoidal X
    letI : MonoidalCategory (DerivedCategory
        (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))) :=
      derived_monoidal_structure X.sheaf
    letI : MonoidalCategory (CochainComplex
        (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)) ℤ) :=
      (SchemeFlatCochain.sourceData X.sheaf).monoidal
    letI : (SchemeFlatCochain.sourceData X.sheaf).flatKFlat.IsMonoidal :=
      flat_kflat_monoidal_closure X.sheaf
    letI : (((SchemeFlatCochain.sourceData X.sheaf).flatKFlat).ι ⋙
        DerivedCategory.Q (C := SheafOfModules
          (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))).Monoidal :=
      SchemeFlatCochain.quotientMonoidal X.sheaf
    ((schemeDerivedTensorUnitIso X).hom ⊗ₘ
        𝟙 ((DerivedCategory.singleFunctor X.Modules 0).obj M)) ≫
        (schemeDerivedSingleTensorIso X (𝟙_ X.Modules) M 0 hO hM).hom ≫
        (DerivedCategory.singleFunctor X.Modules 0).map (λ_ M).hom =
      (λ_ ((DerivedCategory.singleFunctor X.Modules 0).obj M)).hom := by
  letI : MonoidalCategory (DerivedCategory X.Modules) := schemeDerivedMonoidal X
  letI : MonoidalCategory (DerivedCategory
      (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))) :=
    derived_monoidal_structure X.sheaf
  letI : MonoidalCategory (CochainComplex
      (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)) ℤ) :=
    (SchemeFlatCochain.sourceData X.sheaf).monoidal
  letI : (SchemeFlatCochain.sourceData X.sheaf).flatKFlat.IsMonoidal :=
    flat_kflat_monoidal_closure X.sheaf
  letI : (((SchemeFlatCochain.sourceData X.sheaf).flatKFlat).ι ⋙
      DerivedCategory.Q (C := SheafOfModules
        (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))).Monoidal :=
    SchemeFlatCochain.quotientMonoidal X.sheaf
  let K (A : X.Modules) : CochainComplex X.Modules ℤ :=
    (CochainComplex.singleFunctor X.Modules 0).obj A
  let rZ (A B : X.Modules) :
      HomologicalComplex.tensorObj (K A) (K B) ≅ K (A ⊗ B) :=
    ((curriedTensor X.Modules).mapBifunctorSingleRowZeroNatIso A).app (K B) ≪≫
      (HomologicalComplex.singleMapHomologicalComplex (tensorLeft A)
        (ComplexShape.up ℤ) 0).app B
  have hKf (A : X.Modules) (hA : _root_.Flat X.sheaf A) :
      CochainComplex.IsKFlat (K A) ∧ ∀ i, _root_.Flat X.sheaf ((K A).X i) :=
    schemeSingleIsFlatKFlat X A 0 hA
  have h1K : CochainComplex.IsKFlat (HomologicalComplex.tensorUnit
        (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))
        (ComplexShape.up ℤ)) ∧
      ∀ i, _root_.Flat X.sheaf ((HomologicalComplex.tensorUnit
        (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))
        (ComplexShape.up ℤ)).X i) :=
    ⟨(hKf (𝟙_ X.Modules) hO).1, unit_flat_terms X.sheaf⟩
  have h1 : CochainComplex.IsKFlat (HomologicalComplex.tensorObj
        (HomologicalComplex.tensorUnit
          (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))
          (ComplexShape.up ℤ)) (K M)) ∧
      ∀ i, _root_.Flat X.sheaf ((HomologicalComplex.tensorObj
        (HomologicalComplex.tensorUnit
          (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))
          (ComplexShape.up ℤ)) (K M)).X i) :=
    ⟨tensor_kflat X.sheaf _ _ (hKf (𝟙_ X.Modules) hO).1 (hKf M hM).1,
      fun i => tensor_flat_terms X.sheaf _ _ (hKf (𝟙_ X.Modules) hO).2 (hKf M hM).2 i⟩
  have hzK (A : X.Modules) (i : ℤ) (hi : i ≠ 0) : Limits.IsZero ((K A).X i) :=
    HomologicalComplex.isZero_single_obj_X _ 0 A i hi
  have hzTens : ∀ {A B : X.Modules}, Limits.IsZero A → Limits.IsZero (A ⊗ B) := by
    intro A B hA
    rw [Limits.IsZero.iff_id_eq_zero] at hA ⊢
    calc 𝟙 (A ⊗ B) = 𝟙 A ⊗ₘ 𝟙 B := by rw [id_tensorHom_id]
      _ = 0 := by rw [hA]; simp
  have hC1 : (λ_ (K M)).hom = (rZ (𝟙_ X.Modules) M).hom ≫
      (CochainComplex.singleFunctor X.Modules 0).map (λ_ M).hom := by
    apply HomologicalComplex.hom_ext
    intro i
    by_cases hi : i = 0
    · subst hi
      apply CategoryTheory.Functor.map_tensorObj_hom_ext (𝟭 _)
      intro p q hpq
      by_cases hp : p = 0
      · subst hp
        have hq : q = 0 := by simpa using hpq
        subst hq
        simp only [rZ, Iso.trans_hom, CochainComplex.singleFunctor,
          HomologicalComplex.tensorUnit,
          CategoryTheory.Functor.id_obj,
          CategoryTheory.Functor.id_map,
          HomologicalComplex.id_f, HomologicalComplex.comp_f, Category.assoc,
          HomologicalComplex.ι_tensorHom, HomologicalComplex.ι_leftUnitor_hom_f]
        show _ = ιTensorObj ((HomologicalComplex.single X.Modules
            (ComplexShape.up ℤ) 0).obj (𝟙_ X.Modules)) (K M) 0 0 0 hpq ≫ _ ≫ _ ≫ _
        simp [-MonoidalCategory.id_whiskerLeft, -MonoidalCategory.whiskerLeft_comp,
          HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
          HomologicalComplex.single_map_f_self,
          ← MonoidalCategory.leftUnitor_naturality]
        rfl
      · exact (hzTens (hzK (𝟙_ X.Modules) p hp)).eq_of_src _ _
    · exact (HomologicalComplex.isZero_single_obj_X _ 0 M i hi).eq_of_tgt _ _
  have hRing1 := ringedSiteDerivedFlatTensorIso_leftUnitor_coherence X.sheaf
    (hKf M hM) h1K h1
  have hε := schemeDerivedTensorUnitIso_hom_eq X
  have he : (schemeDerivedSingleTensorIso X (𝟙_ X.Modules) M 0 hO hM).hom =
      (ringedSiteDerivedFlatTensorIso X.sheaf (K (𝟙_ X.Modules)) (K M)
        (schemeSingleIsFlatKFlat X (𝟙_ X.Modules) 0 hO)
        (schemeSingleIsFlatKFlat X M 0 hM)).hom ≫
        DerivedCategory.Q.map (rZ (𝟙_ X.Modules) M).hom := by
    delta schemeDerivedSingleTensorIso schemeDerivedFlatTensorIso
    rfl
  letI : MonoidalCategory (DerivedCategory X.Modules) :=
    derived_monoidal_structure X.sheaf
  rw [he]
  rw [show (DerivedCategory.singleFunctor X.Modules 0).map (λ_ M).hom =
      DerivedCategory.Q.map ((CochainComplex.singleFunctor X.Modules 0).map
        (λ_ M).hom) from rfl]
  show ((schemeDerivedTensorUnitIso X).hom ⊗ₘ
        𝟙 (DerivedCategory.Q.obj (K M))) ≫
      (((ringedSiteDerivedFlatTensorIso X.sheaf (K (𝟙_ X.Modules)) (K M)
        (schemeSingleIsFlatKFlat X (𝟙_ X.Modules) 0 hO)
        (schemeSingleIsFlatKFlat X M 0 hM)).hom ≫
      DerivedCategory.Q.map (rZ (𝟙_ X.Modules) M).hom) ≫
      DerivedCategory.Q.map ((CochainComplex.singleFunctor X.Modules 0).map
        (λ_ M).hom)) =
    (λ_ (DerivedCategory.Q.obj (K M))).hom
  simp only [hε, tensorHom_id, Category.assoc, ← Functor.map_comp,
    ← congrArg DerivedCategory.Q.map hC1]
  exact hRing1.symm

set_option synthInstance.maxSize 512 in
/-- Right unitor coherence for the single-complex tensor comparison in degree zero. -/
theorem schemeDerivedSingleTensorIso_rightUnitor_coherence (X : Scheme.{0})
    {M : X.Modules} (hM : _root_.Flat X.sheaf M)
    (hO : _root_.Flat X.sheaf (𝟙_ X.Modules)) :
    letI : MonoidalCategory (DerivedCategory X.Modules) := schemeDerivedMonoidal X
    letI : MonoidalCategory (DerivedCategory
        (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))) :=
      derived_monoidal_structure X.sheaf
    letI : MonoidalCategory (CochainComplex
        (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)) ℤ) :=
      (SchemeFlatCochain.sourceData X.sheaf).monoidal
    letI : (SchemeFlatCochain.sourceData X.sheaf).flatKFlat.IsMonoidal :=
      flat_kflat_monoidal_closure X.sheaf
    letI : (((SchemeFlatCochain.sourceData X.sheaf).flatKFlat).ι ⋙
        DerivedCategory.Q (C := SheafOfModules
          (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))).Monoidal :=
      SchemeFlatCochain.quotientMonoidal X.sheaf
    (𝟙 ((DerivedCategory.singleFunctor X.Modules 0).obj M) ⊗ₘ
        (schemeDerivedTensorUnitIso X).hom) ≫
        (schemeDerivedSingleTensorIso X M (𝟙_ X.Modules) 0 hM hO).hom ≫
        (DerivedCategory.singleFunctor X.Modules 0).map (ρ_ M).hom =
      (ρ_ ((DerivedCategory.singleFunctor X.Modules 0).obj M)).hom := by
  letI : MonoidalCategory (DerivedCategory X.Modules) := schemeDerivedMonoidal X
  letI : MonoidalCategory (DerivedCategory
      (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))) :=
    derived_monoidal_structure X.sheaf
  letI : MonoidalCategory (CochainComplex
      (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)) ℤ) :=
    (SchemeFlatCochain.sourceData X.sheaf).monoidal
  letI : (SchemeFlatCochain.sourceData X.sheaf).flatKFlat.IsMonoidal :=
    flat_kflat_monoidal_closure X.sheaf
  letI : (((SchemeFlatCochain.sourceData X.sheaf).flatKFlat).ι ⋙
      DerivedCategory.Q (C := SheafOfModules
        (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))).Monoidal :=
    SchemeFlatCochain.quotientMonoidal X.sheaf
  let K (A : X.Modules) : CochainComplex X.Modules ℤ :=
    (CochainComplex.singleFunctor X.Modules 0).obj A
  let rZ (A B : X.Modules) :
      HomologicalComplex.tensorObj (K A) (K B) ≅ K (A ⊗ B) :=
    ((curriedTensor X.Modules).mapBifunctorSingleRowZeroNatIso A).app (K B) ≪≫
      (HomologicalComplex.singleMapHomologicalComplex (tensorLeft A)
        (ComplexShape.up ℤ) 0).app B
  have hKf (A : X.Modules) (hA : _root_.Flat X.sheaf A) :
      CochainComplex.IsKFlat (K A) ∧ ∀ i, _root_.Flat X.sheaf ((K A).X i) :=
    schemeSingleIsFlatKFlat X A 0 hA
  have h1K : CochainComplex.IsKFlat (HomologicalComplex.tensorUnit
        (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))
        (ComplexShape.up ℤ)) ∧
      ∀ i, _root_.Flat X.sheaf ((HomologicalComplex.tensorUnit
        (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))
        (ComplexShape.up ℤ)).X i) :=
    ⟨(hKf (𝟙_ X.Modules) hO).1, unit_flat_terms X.sheaf⟩
  have hK1 : CochainComplex.IsKFlat (HomologicalComplex.tensorObj (K M)
        (HomologicalComplex.tensorUnit
          (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))
          (ComplexShape.up ℤ))) ∧
      ∀ i, _root_.Flat X.sheaf ((HomologicalComplex.tensorObj (K M)
        (HomologicalComplex.tensorUnit
          (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))
          (ComplexShape.up ℤ))).X i) :=
    ⟨tensor_kflat X.sheaf _ _ (hKf M hM).1 (hKf (𝟙_ X.Modules) hO).1,
      fun i => tensor_flat_terms X.sheaf _ _ (hKf M hM).2 (hKf (𝟙_ X.Modules) hO).2 i⟩
  have hzK (A : X.Modules) (i : ℤ) (hi : i ≠ 0) : Limits.IsZero ((K A).X i) :=
    HomologicalComplex.isZero_single_obj_X _ 0 A i hi
  have hzTens : ∀ {A B : X.Modules}, Limits.IsZero A → Limits.IsZero (A ⊗ B) := by
    intro A B hA
    rw [Limits.IsZero.iff_id_eq_zero] at hA ⊢
    calc 𝟙 (A ⊗ B) = 𝟙 A ⊗ₘ 𝟙 B := by rw [id_tensorHom_id]
      _ = 0 := by rw [hA]; simp
  have hzTensR : ∀ {A B : X.Modules}, Limits.IsZero B → Limits.IsZero (A ⊗ B) := by
    intro A B hB
    rw [Limits.IsZero.iff_id_eq_zero] at hB ⊢
    calc 𝟙 (A ⊗ B) = 𝟙 A ⊗ₘ 𝟙 B := by rw [id_tensorHom_id]
      _ = 0 := by rw [hB]; simp
  have hC2 : (ρ_ (K M)).hom = (rZ M (𝟙_ X.Modules)).hom ≫
      (CochainComplex.singleFunctor X.Modules 0).map (ρ_ M).hom := by
    apply HomologicalComplex.hom_ext
    intro i
    by_cases hi : i = 0
    · subst hi
      apply CategoryTheory.Functor.map_tensorObj_hom_ext (𝟭 _)
      intro p q hpq
      by_cases hq : q = 0
      · subst hq
        have hp : p = 0 := by simpa using hpq
        subst hp
        simp only [rZ, Iso.trans_hom, CochainComplex.singleFunctor,
          HomologicalComplex.tensorUnit,
          CategoryTheory.Functor.id_obj,
          CategoryTheory.Functor.id_map,
          HomologicalComplex.id_f, HomologicalComplex.comp_f, Category.assoc,
          HomologicalComplex.ι_tensorHom, HomologicalComplex.ι_rightUnitor_hom_f]
        show _ = ιTensorObj (K M) ((HomologicalComplex.single X.Modules
            (ComplexShape.up ℤ) 0).obj (𝟙_ X.Modules)) 0 0 0 hpq ≫
          (((curriedTensor X.Modules).mapBifunctorSingleRowZeroNatIso M).hom.app
            ((HomologicalComplex.single X.Modules (ComplexShape.up ℤ) 0).obj
              (𝟙_ X.Modules))).f 0 ≫
          ((HomologicalComplex.singleMapHomologicalComplex (tensorLeft M)
            (ComplexShape.up ℤ) 0).hom.app (𝟙_ X.Modules)).f 0 ≫ _ ≫ _ ≫ _
        simp only [CategoryTheory.Functor.ι_mapBifunctorSingleRowZeroNatIso_hom_app_f_assoc,
          HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
          HomologicalComplex.single_map_f_self]
        rw [show (tensorLeft M).map
            (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ X.Modules)).hom =
          𝟙 M ⊗ₘ (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ X.Modules)).hom from by simp]
        simp only [CategoryTheory.MonoidalCategory.curriedTensor_map_app,
          ← tensorHom_id, CategoryTheory.MonoidalCategory.tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id,
          Category.comp_id, Category.id_comp, Category.assoc]
        rw [← MonoidalCategory.rightUnitor_naturality]
        simp only [tensorHom_comp_tensorHom, Iso.hom_inv_id, id_tensorHom,
          id_whiskerLeft, Category.comp_id]
        simp only [K, CochainComplex.singleFunctor, HomologicalComplex.ιTensorObj, Category.assoc,
          CategoryTheory.Functor.ι_mapBifunctorSingleRowZeroNatIso_hom_app_f_assoc,
          CategoryTheory.MonoidalCategory.curriedTensor_map_app,
          HomologicalComplex.single_obj_X_self, ← tensorHom_id, CategoryTheory.MonoidalCategory.tensorHom_comp_tensorHom_assoc,
          ← id_tensorHom, Iso.inv_hom_id, Iso.hom_inv_id, Category.id_comp, Category.comp_id]
        simp only [HomologicalComplex.single_obj_X_self, Category.id_comp, Category.comp_id,
          eqToHom_refl, Iso.inv_hom_id, Iso.hom_inv_id]
        simp only [HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq,
          eqToHomTensorHomEqToHomAux, eqToHom_trans,
          id_tensorHom_id, Category.id_comp, Category.comp_id, Category.assoc,
          ← eqToHom_refl]
        simp
        rfl
      · exact (hzTensR (hzK (𝟙_ X.Modules) q hq)).eq_of_src _ _
    · exact (HomologicalComplex.isZero_single_obj_X _ 0 M i hi).eq_of_tgt _ _
  have hRing2 := ringedSiteDerivedFlatTensorIso_rightUnitor_coherence X.sheaf
    (hKf M hM) h1K hK1
  have hε := schemeDerivedTensorUnitIso_hom_eq X
  have he : (schemeDerivedSingleTensorIso X M (𝟙_ X.Modules) 0 hM hO).hom =
      (ringedSiteDerivedFlatTensorIso X.sheaf (K M) (K (𝟙_ X.Modules))
        (schemeSingleIsFlatKFlat X M 0 hM)
        (schemeSingleIsFlatKFlat X (𝟙_ X.Modules) 0 hO)).hom ≫
        DerivedCategory.Q.map (rZ M (𝟙_ X.Modules)).hom := by
    delta schemeDerivedSingleTensorIso schemeDerivedFlatTensorIso
    rfl
  letI : MonoidalCategory (DerivedCategory X.Modules) :=
    derived_monoidal_structure X.sheaf
  rw [he]
  rw [show (DerivedCategory.singleFunctor X.Modules 0).map (ρ_ M).hom =
      DerivedCategory.Q.map ((CochainComplex.singleFunctor X.Modules 0).map
        (ρ_ M).hom) from rfl]
  show (𝟙 (DerivedCategory.Q.obj (K M)) ⊗ₘ
        (schemeDerivedTensorUnitIso X).hom) ≫
      (((ringedSiteDerivedFlatTensorIso X.sheaf (K M) (K (𝟙_ X.Modules))
        (schemeSingleIsFlatKFlat X M 0 hM)
        (schemeSingleIsFlatKFlat X (𝟙_ X.Modules) 0 hO)).hom ≫
      DerivedCategory.Q.map (rZ M (𝟙_ X.Modules)).hom) ≫
      DerivedCategory.Q.map ((CochainComplex.singleFunctor X.Modules 0).map
        (ρ_ M).hom)) =
    (ρ_ (DerivedCategory.Q.obj (K M))).hom
  simp only [hε, id_tensorHom, Category.assoc, ← Functor.map_comp,
    ← congrArg DerivedCategory.Q.map hC2]
  exact hRing2.symm

end HodgeAtoms
