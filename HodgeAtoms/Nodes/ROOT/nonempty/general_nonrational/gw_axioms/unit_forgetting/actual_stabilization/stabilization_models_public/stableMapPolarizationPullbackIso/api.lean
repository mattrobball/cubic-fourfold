module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.stableMapPolarizationPullbackIso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.stableMapPolarizationPullbackIso
public import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Coherence
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Bicategory
open TauCeti TauCeti.AlgebraicGeometry
open MonoidalCategory MonoidalClosed

universe u

namespace HodgeAtoms.Stack

/-- The identification of a pulled-back marking ideal along a composite is the composite of the
identifications along the two maps. -/
private lemma stableMapPolarizationPullbackIso_comp_ideal
    {T T' T'' : Scheme.{u}} {kb : T' ⟶ T} {ka : T'' ⟶ T'}
    (J : T.IdealSheafData) (J' : T'.IdealSheafData) (J'' : T''.IdealSheafData)
    (hI : J.comap kb = J') (hI' : J'.comap ka = J'') (hIab : J.comap (ka ≫ kb) = J'')
    (hC : J.IsEffectiveCartier) (hC' : J'.IsEffectiveCartier) (hC'' : J''.IsEffectiveCartier)
    [IsIso (J.pullbackSheafHom kb)] [IsIso (J'.pullbackSheafHom ka)]
    [IsIso (J.pullbackSheafHom (ka ≫ kb))] :
    asIso (J.pullbackSheafHom (ka ≫ kb)) ≪≫
        eqToIso (congrArg Scheme.IdealSheafData.sheaf hIab) =
      ((Scheme.Modules.pullbackComp ka kb).app J.sheaf).symm ≪≫
        (Scheme.Modules.pullback ka).mapIso
          (asIso (J.pullbackSheafHom kb) ≪≫ eqToIso (congrArg Scheme.IdealSheafData.sheaf hI)) ≪≫
        (asIso (J'.pullbackSheafHom ka) ≪≫ eqToIso (congrArg Scheme.IdealSheafData.sheaf hI')) := by
  haveI : IsIso (J.pullbackSheafHom kb) :=
    Scheme.IdealSheafData.isIso_pullbackSheafHom J kb hC (hI.symm ▸ hC')
  haveI : IsIso (J'.pullbackSheafHom ka) :=
    Scheme.IdealSheafData.isIso_pullbackSheafHom J' ka hC' (hI'.symm ▸ hC'')
  haveI : IsIso (J.pullbackSheafHom (ka ≫ kb)) :=
    Scheme.IdealSheafData.isIso_pullbackSheafHom J (ka ≫ kb) hC (hIab.symm ▸ hC'')
  let eB : (Scheme.Modules.pullback kb).obj J.sheaf ≅ J'.sheaf :=
    asIso (J.pullbackSheafHom kb) ≪≫ eqToIso (congrArg Scheme.IdealSheafData.sheaf hI)
  let eA : (Scheme.Modules.pullback ka).obj J'.sheaf ≅ J''.sheaf :=
    asIso (J'.pullbackSheafHom ka) ≪≫ eqToIso (congrArg Scheme.IdealSheafData.sheaf hI')
  let eAB : (Scheme.Modules.pullback (ka ≫ kb)).obj J.sheaf ≅ J''.sheaf :=
    asIso (J.pullbackSheafHom (ka ≫ kb)) ≪≫
      eqToIso (congrArg Scheme.IdealSheafData.sheaf hIab)
  have hnat : (Scheme.Modules.pullbackComp ka kb).inv.app J.sheaf ≫
      (Scheme.Modules.pullback ka).map ((Scheme.Modules.pullback kb).map J.sheafι) =
      (Scheme.Modules.pullback (ka ≫ kb)).map J.sheafι ≫
        (Scheme.Modules.pullbackComp ka kb).inv.app (SheafOfModules.unit T.ringCatSheaf) :=
    ((Scheme.Modules.pullbackComp ka kb).inv.naturality J.sheafι).symm
  have e1 : eqToHom (congrArg Scheme.IdealSheafData.sheaf hI') ≫ J''.sheafι =
      (J'.comap ka).sheafι := by
    simp only [← Scheme.IdealSheafData.sheafιUnit_def]
    exact Scheme.IdealSheafData.eqToHom_sheafιUnit hI'
  have e2 : eqToHom (congrArg Scheme.IdealSheafData.sheaf hI) ≫ J'.sheafι =
      (J.comap kb).sheafι := by
    simp only [← Scheme.IdealSheafData.sheafιUnit_def]
    exact Scheme.IdealSheafData.eqToHom_sheafιUnit hI
  have eab : eqToHom (congrArg Scheme.IdealSheafData.sheaf hIab) ≫ J''.sheafι =
      (J.comap (ka ≫ kb)).sheafι := by
    simp only [← Scheme.IdealSheafData.sheafιUnit_def]
    exact Scheme.IdealSheafData.eqToHom_sheafιUnit hIab
  apply Iso.ext
  rw [← cancel_mono J''.sheafι]
  simp only [eAB, eB, eA, Iso.trans_hom, Iso.symm_hom, asIso_hom, eqToIso.hom,
    Functor.mapIso_hom, Functor.map_comp, Iso.app_inv, Category.assoc]
  rw [Category.assoc (J.pullbackSheafHom (ka ≫ kb))
    (eqToHom (congrArg Scheme.IdealSheafData.sheaf hIab)) J''.sheafι]
  rw [eab, Scheme.IdealSheafData.pullbackSheafHom_sheafι]
  rw [Category.assoc ((Scheme.Modules.pullbackComp ka kb).inv.app J.sheaf)
    ((Scheme.Modules.pullback ka).map (J.pullbackSheafHom kb) ≫
      (Scheme.Modules.pullback ka).map (eqToHom (congrArg Scheme.IdealSheafData.sheaf hI)) ≫
      J'.pullbackSheafHom ka ≫ eqToHom (congrArg Scheme.IdealSheafData.sheaf hI')) J''.sheafι]
  rw [Category.assoc ((Scheme.Modules.pullback ka).map (J.pullbackSheafHom kb))
    ((Scheme.Modules.pullback ka).map (eqToHom (congrArg Scheme.IdealSheafData.sheaf hI)) ≫
      J'.pullbackSheafHom ka ≫ eqToHom (congrArg Scheme.IdealSheafData.sheaf hI')) J''.sheafι]
  rw [Category.assoc ((Scheme.Modules.pullback ka).map
      (eqToHom (congrArg Scheme.IdealSheafData.sheaf hI)))
    (J'.pullbackSheafHom ka ≫ eqToHom (congrArg Scheme.IdealSheafData.sheaf hI')) J''.sheafι]
  rw [Category.assoc (J'.pullbackSheafHom ka)
    (eqToHom (congrArg Scheme.IdealSheafData.sheaf hI')) J''.sheafι]
  rw [e1, Scheme.IdealSheafData.pullbackSheafHom_sheafι]
  have hmerge1 : (Scheme.Modules.pullback ka).map
        (eqToHom (congrArg Scheme.IdealSheafData.sheaf hI)) ≫
      (Scheme.Modules.pullback ka).map J'.sheafι ≫
        (Scheme.Modules.pullbackObjUnitIso ka).hom =
    (Scheme.Modules.pullback ka).map
        (eqToHom (congrArg Scheme.IdealSheafData.sheaf hI) ≫ J'.sheafι) ≫
      (Scheme.Modules.pullbackObjUnitIso ka).hom :=
    (Functor.map_comp_assoc _ _ _ _).symm
  rw [hmerge1, e2]
  have hmerge2 : (Scheme.Modules.pullback ka).map (J.pullbackSheafHom kb) ≫
      (Scheme.Modules.pullback ka).map (J.comap kb).sheafι ≫
        (Scheme.Modules.pullbackObjUnitIso ka).hom =
    (Scheme.Modules.pullback ka).map (J.pullbackSheafHom kb ≫ (J.comap kb).sheafι) ≫
      (Scheme.Modules.pullbackObjUnitIso ka).hom :=
    (Functor.map_comp_assoc _ _ _ _).symm
  rw [hmerge2, Scheme.IdealSheafData.pullbackSheafHom_sheafι]
  have hsplit : (Scheme.Modules.pullback ka).map
        ((Scheme.Modules.pullback kb).map J.sheafι ≫
          (Scheme.Modules.pullbackObjUnitIso kb).hom) =
    (Scheme.Modules.pullback ka).map ((Scheme.Modules.pullback kb).map J.sheafι) ≫
      (Scheme.Modules.pullback ka).map (Scheme.Modules.pullbackObjUnitIso kb).hom :=
    Functor.map_comp _ _ _
  rw [hsplit]
  rw [Category.assoc ((Scheme.Modules.pullback ka).map ((Scheme.Modules.pullback kb).map J.sheafι))
    ((Scheme.Modules.pullback ka).map (Scheme.Modules.pullbackObjUnitIso kb).hom)
    (Scheme.Modules.pullbackObjUnitIso ka).hom]
  have hnatStep : (Scheme.Modules.pullbackComp ka kb).inv.app J.sheaf ≫
      (Scheme.Modules.pullback ka).map ((Scheme.Modules.pullback kb).map J.sheafι) ≫
        (Scheme.Modules.pullback ka).map (Scheme.Modules.pullbackObjUnitIso kb).hom ≫
        (Scheme.Modules.pullbackObjUnitIso ka).hom =
    (Scheme.Modules.pullback (ka ≫ kb)).map J.sheafι ≫
      (Scheme.Modules.pullbackComp ka kb).inv.app (SheafOfModules.unit T.ringCatSheaf) ≫
        (Scheme.Modules.pullback ka).map (Scheme.Modules.pullbackObjUnitIso kb).hom ≫
        (Scheme.Modules.pullbackObjUnitIso ka).hom := by
    erw [← Category.assoc, hnat, Category.assoc]
  rw [hnatStep]
  have hunit : (Scheme.Modules.pullbackComp ka kb).inv.app
        (SheafOfModules.unit T.ringCatSheaf) ≫
      (Scheme.Modules.pullback ka).map (Scheme.Modules.pullbackObjUnitIso kb).hom ≫
        (Scheme.Modules.pullbackObjUnitIso ka).hom =
    (Scheme.Modules.pullbackObjUnitIso (ka ≫ kb)).hom :=
    Scheme.Modules.pullbackObjUnitIso_comp ka kb
  rw [hunit]

/-- The dualizing base-change isomorphism along a pasted Cartesian square is the composite of
the two isomorphisms. -/
private lemma stableMapPolarizationPullbackIso_comp_dualizing
    {S S' S'' C C' C'' : Scheme.{u}} {f : C ⟶ S} {f' : C' ⟶ S'} {f'' : C'' ⟶ S''}
    {gb : S' ⟶ S} {kb : C' ⟶ C} {ga : S'' ⟶ S'} {ka : C'' ⟶ C'}
    (hf : PrestableFamily f) (hf' : PrestableFamily f')
    (sq : IsPullback kb f' f gb) (sq' : IsPullback ka f'' f' ga) :
    schemeNodalDualizingLineBaseChangeIso hf (sq'.paste_horiz sq) =
      ((Scheme.Modules.pullbackComp ka kb).app
        (@schemeNodalDualizingLine S S C (𝟙 S) f f (Category.comp_id f) hf)).symm ≪≫
        (Scheme.Modules.pullback ka).mapIso
          (schemeNodalDualizingLineBaseChangeIso hf sq) ≪≫
        schemeNodalDualizingLineBaseChangeIso hf' sq' := by
  have h := (ExistsUnique.exists schemeNodalDualizingLine_baseChange).choose_spec
  exact (h.2.2.2.2.1 hf sq sq').1


/-- The divisor factor along a composite pullback is the composite of the two factors. -/
private lemma stableMapPolarizationPullbackIso_comp_divisor
    {T T' T'' : Scheme.{u}} {kb : T' ⟶ T} {ka : T'' ⟶ T'}
    (J : T.IdealSheafData) (J' : T'.IdealSheafData) (J'' : T''.IdealSheafData)
    (eB : (Scheme.Modules.pullback kb).obj J.sheaf ≅ J'.sheaf)
    (eA : (Scheme.Modules.pullback ka).obj J'.sheaf ≅ J''.sheaf)
    (eAB : (Scheme.Modules.pullback (ka ≫ kb)).obj J.sheaf ≅ J''.sheaf)
    (hideal : eAB = ((Scheme.Modules.pullbackComp ka kb).app J.sheaf).symm ≪≫
      (Scheme.Modules.pullback ka).mapIso eB ≪≫ eA)
    (hC : J.IsEffectiveCartier) (hC' : J'.IsEffectiveCartier) (hC'' : J''.IsEffectiveCartier) :
    (Scheme.Modules.pullbackComp ka kb).inv.app ((ihom J.sheaf).obj (𝟙_ T.Modules)) ≫
      (Scheme.Modules.pullback ka).map
        ((FiniteLocallyFreeSheaf.pullbackIhomIso ⟨J.sheaf, by
            rw [← hC.toInvertibleSheaf_obj]
            exact ((InvertibleSheaf.toFiniteLocallyFree T).obj hC.toInvertibleSheaf).property⟩ kb).app
          (𝟙_ T.Modules) ≪≫
        (ihom ((Scheme.Modules.pullback kb).obj J.sheaf)).mapIso
          (Scheme.Modules.pullbackObjUnitIso kb) ≪≫
        (MonoidalClosed.internalHom.mapIso eB.symm.op).app (𝟙_ T'.Modules)).hom ≫
      ((FiniteLocallyFreeSheaf.pullbackIhomIso ⟨J'.sheaf, by
            rw [← hC'.toInvertibleSheaf_obj]
            exact ((InvertibleSheaf.toFiniteLocallyFree T').obj hC'.toInvertibleSheaf).property⟩ ka).app
          (𝟙_ T'.Modules) ≪≫
        (ihom ((Scheme.Modules.pullback ka).obj J'.sheaf)).mapIso
          (Scheme.Modules.pullbackObjUnitIso ka) ≪≫
        (MonoidalClosed.internalHom.mapIso eA.symm.op).app (𝟙_ T''.Modules)).hom =
    ((FiniteLocallyFreeSheaf.pullbackIhomIso ⟨J.sheaf, by
          rw [← hC.toInvertibleSheaf_obj]
          exact ((InvertibleSheaf.toFiniteLocallyFree T).obj hC.toInvertibleSheaf).property⟩ (ka ≫ kb)).app
        (𝟙_ T.Modules) ≪≫
      (ihom ((Scheme.Modules.pullback (ka ≫ kb)).obj J.sheaf)).mapIso
        (Scheme.Modules.pullbackObjUnitIso (ka ≫ kb)) ≪≫
      (MonoidalClosed.internalHom.mapIso eAB.symm.op).app (𝟙_ T''.Modules)).hom := by
  let idealJ : FiniteLocallyFreeSheaf T := ⟨J.sheaf, by
    rw [← hC.toInvertibleSheaf_obj]
    exact ((InvertibleSheaf.toFiniteLocallyFree T).obj hC.toInvertibleSheaf).property⟩
  let idealJ' : FiniteLocallyFreeSheaf T' := ⟨J'.sheaf, by
    rw [← hC'.toInvertibleSheaf_obj]
    exact ((InvertibleSheaf.toFiniteLocallyFree T').obj hC'.toInvertibleSheaf).property⟩
  let divisorB : (Scheme.Modules.pullback kb).obj ((ihom J.sheaf).obj (𝟙_ T.Modules)) ≅
      (ihom J'.sheaf).obj (𝟙_ T'.Modules) :=
    (FiniteLocallyFreeSheaf.pullbackIhomIso idealJ kb).app (𝟙_ T.Modules) ≪≫
      (ihom ((Scheme.Modules.pullback kb).obj J.sheaf)).mapIso
        (Scheme.Modules.pullbackObjUnitIso kb) ≪≫
      (MonoidalClosed.internalHom.mapIso eB.symm.op).app (𝟙_ T'.Modules)
  let divisorA : (Scheme.Modules.pullback ka).obj ((ihom J'.sheaf).obj (𝟙_ T'.Modules)) ≅
      (ihom J''.sheaf).obj (𝟙_ T''.Modules) :=
    (FiniteLocallyFreeSheaf.pullbackIhomIso idealJ' ka).app (𝟙_ T'.Modules) ≪≫
      (ihom ((Scheme.Modules.pullback ka).obj J'.sheaf)).mapIso
        (Scheme.Modules.pullbackObjUnitIso ka) ≪≫
      (MonoidalClosed.internalHom.mapIso eA.symm.op).app (𝟙_ T''.Modules)
  let divisorAB : (Scheme.Modules.pullback (ka ≫ kb)).obj ((ihom J.sheaf).obj (𝟙_ T.Modules)) ≅
      (ihom J''.sheaf).obj (𝟙_ T''.Modules) :=
    (FiniteLocallyFreeSheaf.pullbackIhomIso idealJ (ka ≫ kb)).app (𝟙_ T.Modules) ≪≫
      (ihom ((Scheme.Modules.pullback (ka ≫ kb)).obj J.sheaf)).mapIso
        (Scheme.Modules.pullbackObjUnitIso (ka ≫ kb)) ≪≫
      (MonoidalClosed.internalHom.mapIso eAB.symm.op).app (𝟙_ T''.Modules)
  have step3 : ∀ {W : Scheme.{u}} {M M' : W.Modules} (e : M ≅ M'),
      ((MonoidalClosed.internalHom.mapIso e.symm.op).app (𝟙_ W.Modules)).hom =
        (MonoidalClosed.pre e.inv).app (𝟙_ W.Modules) := by
    intro W M M' e
    simp [MonoidalClosed.internalHom]
  have hpre : (MonoidalClosed.pre ((Scheme.Modules.pullback ka).map eB.inv)).app
        ((Scheme.Modules.pullback ka).obj (𝟙_ T'.Modules)) ≫
      (ihom ((Scheme.Modules.pullback ka).obj J'.sheaf)).map
        (Scheme.Modules.pullbackObjUnitIso ka).hom ≫
      (MonoidalClosed.pre eA.inv).app (𝟙_ T''.Modules) =
    (ihom ((Scheme.Modules.pullback ka).obj ((Scheme.Modules.pullback kb).obj J.sheaf))).map
        (Scheme.Modules.pullbackObjUnitIso ka).hom ≫
      (MonoidalClosed.pre ((Scheme.Modules.pullback ka).map eB.inv)).app (𝟙_ T''.Modules) ≫
      (MonoidalClosed.pre eA.inv).app (𝟙_ T''.Modules) := by
    simp only [← Category.assoc, MonoidalClosed.pre_comm_ihom_map]
  have hinv : eAB.inv = eA.inv ≫ (Scheme.Modules.pullback ka).map eB.inv ≫
      (Scheme.Modules.pullbackComp ka kb).hom.app J.sheaf := by
    simp [hideal]
  have stepB : divisorB.hom =
      ((FiniteLocallyFreeSheaf.pullbackIhomIso idealJ kb).app (𝟙_ T.Modules)).hom ≫
        ((ihom ((Scheme.Modules.pullback kb).obj J.sheaf)).mapIso
          (Scheme.Modules.pullbackObjUnitIso kb)).hom ≫
        ((MonoidalClosed.internalHom.mapIso eB.symm.op).app (𝟙_ T'.Modules)).hom := rfl
  have stepA : divisorA.hom =
      ((FiniteLocallyFreeSheaf.pullbackIhomIso idealJ' ka).app (𝟙_ T'.Modules)).hom ≫
        ((ihom ((Scheme.Modules.pullback ka).obj J'.sheaf)).mapIso
          (Scheme.Modules.pullbackObjUnitIso ka)).hom ≫
        ((MonoidalClosed.internalHom.mapIso eA.symm.op).app (𝟙_ T''.Modules)).hom := rfl
  have stepAB : divisorAB.hom =
      ((FiniteLocallyFreeSheaf.pullbackIhomIso idealJ (ka ≫ kb)).app (𝟙_ T.Modules)).hom ≫
        ((ihom ((Scheme.Modules.pullback (ka ≫ kb)).obj J.sheaf)).mapIso
          (Scheme.Modules.pullbackObjUnitIso (ka ≫ kb))).hom ≫
        ((MonoidalClosed.internalHom.mapIso eAB.symm.op).app (𝟙_ T''.Modules)).hom := rfl
  show (Scheme.Modules.pullbackComp ka kb).inv.app ((ihom J.sheaf).obj (𝟙_ T.Modules)) ≫
      (Scheme.Modules.pullback ka).map divisorB.hom ≫ divisorA.hom = divisorAB.hom
  rw [stepB, stepA, stepAB, step3, step3, step3, Iso.app_hom, Iso.app_hom, Iso.app_hom,
    FiniteLocallyFreeSheaf.pullbackIhomIso_hom, FiniteLocallyFreeSheaf.pullbackIhomIso_hom,
    FiniteLocallyFreeSheaf.pullbackIhomIso_hom, Functor.mapIso_hom, Functor.mapIso_hom,
    Functor.mapIso_hom]
  have hmap1 : (Scheme.Modules.pullback ka).map
        (((Scheme.Modules.pullback kb).ihomComparison idealJ.obj).app (𝟙_ T.Modules) ≫
          (ihom ((Scheme.Modules.pullback kb).obj J.sheaf)).map
            (Scheme.Modules.pullbackObjUnitIso kb).hom ≫
          (MonoidalClosed.pre eB.inv).app (𝟙_ T'.Modules)) =
    (Scheme.Modules.pullback ka).map
        (((Scheme.Modules.pullback kb).ihomComparison idealJ.obj).app (𝟙_ T.Modules)) ≫
      (Scheme.Modules.pullback ka).map
        ((ihom ((Scheme.Modules.pullback kb).obj J.sheaf)).map
            (Scheme.Modules.pullbackObjUnitIso kb).hom ≫
          (MonoidalClosed.pre eB.inv).app (𝟙_ T'.Modules)) :=
    Functor.map_comp _ _ _
  have hmap2 : (Scheme.Modules.pullback ka).map
        ((ihom ((Scheme.Modules.pullback kb).obj J.sheaf)).map
            (Scheme.Modules.pullbackObjUnitIso kb).hom ≫
          (MonoidalClosed.pre eB.inv).app (𝟙_ T'.Modules)) =
    (Scheme.Modules.pullback ka).map
        ((ihom ((Scheme.Modules.pullback kb).obj J.sheaf)).map
          (Scheme.Modules.pullbackObjUnitIso kb).hom) ≫
      (Scheme.Modules.pullback ka).map
        ((MonoidalClosed.pre eB.inv).app (𝟙_ T'.Modules)) :=
    Functor.map_comp _ _ _
  have stepMapPre : (Scheme.Modules.pullback ka).map
        ((MonoidalClosed.pre eB.inv).app (𝟙_ T'.Modules)) ≫
      ((Scheme.Modules.pullback ka).ihomComparison idealJ'.obj).app (𝟙_ T'.Modules) ≫
        (ihom ((Scheme.Modules.pullback ka).obj J'.sheaf)).map
          (Scheme.Modules.pullbackObjUnitIso ka).hom ≫
        (MonoidalClosed.pre eA.inv).app (𝟙_ T''.Modules) =
    ((Scheme.Modules.pullback ka).ihomComparison
        ((Scheme.Modules.pullback kb).obj J.sheaf)).app (𝟙_ T'.Modules) ≫
      (MonoidalClosed.pre ((Scheme.Modules.pullback ka).map eB.inv)).app
        ((Scheme.Modules.pullback ka).obj (𝟙_ T'.Modules)) ≫
      (ihom ((Scheme.Modules.pullback ka).obj J'.sheaf)).map
        (Scheme.Modules.pullbackObjUnitIso ka).hom ≫
        (MonoidalClosed.pre eA.inv).app (𝟙_ T''.Modules) :=
    CategoryTheory.Functor.map_pre_app_comp_ihomComparison_app_assoc _ _ _ _
  have stepMerge : ((Scheme.Modules.pullback ka).map
        (((Scheme.Modules.pullback kb).ihomComparison idealJ.obj).app (𝟙_ T.Modules)) ≫
      (Scheme.Modules.pullback ka).map
        ((ihom ((Scheme.Modules.pullback kb).obj J.sheaf)).map
          (Scheme.Modules.pullbackObjUnitIso kb).hom)) ≫
      ((Scheme.Modules.pullback ka).ihomComparison
          ((Scheme.Modules.pullback kb).obj J.sheaf)).app (𝟙_ T'.Modules) ≫
      (ihom ((Scheme.Modules.pullback ka).obj
          ((Scheme.Modules.pullback kb).obj J.sheaf))).map
        (Scheme.Modules.pullbackObjUnitIso ka).hom ≫
      (MonoidalClosed.pre ((Scheme.Modules.pullback ka).map eB.inv)).app (𝟙_ T''.Modules) ≫
      (MonoidalClosed.pre eA.inv).app (𝟙_ T''.Modules) =
    (Scheme.Modules.pullback ka).map
        (((Scheme.Modules.pullback kb).ihomComparison idealJ.obj).app (𝟙_ T.Modules) ≫
          (ihom ((Scheme.Modules.pullback kb).obj J.sheaf)).map
            (Scheme.Modules.pullbackObjUnitIso kb).hom) ≫
      ((Scheme.Modules.pullback ka).ihomComparison
          ((Scheme.Modules.pullback kb).obj J.sheaf)).app (𝟙_ T'.Modules) ≫
      (ihom ((Scheme.Modules.pullback ka).obj
          ((Scheme.Modules.pullback kb).obj J.sheaf))).map
        (Scheme.Modules.pullbackObjUnitIso ka).hom ≫
      (MonoidalClosed.pre ((Scheme.Modules.pullback ka).map eB.inv)).app (𝟙_ T''.Modules) ≫
      (MonoidalClosed.pre eA.inv).app (𝟙_ T''.Modules) := by
    rw [Category.assoc]
    exact (Functor.map_comp_assoc _ _ _ _).symm
  have stepPull : (Scheme.Modules.pullbackComp ka kb).inv.app
        ((ihom J.sheaf).obj (𝟙_ T.Modules)) ≫
      (Scheme.Modules.pullback ka).map
        (((Scheme.Modules.pullback kb).ihomComparison idealJ.obj).app (𝟙_ T.Modules) ≫
          (ihom ((Scheme.Modules.pullback kb).obj J.sheaf)).map
            (Scheme.Modules.pullbackObjUnitIso kb).hom) ≫
      ((Scheme.Modules.pullback ka).ihomComparison
          ((Scheme.Modules.pullback kb).obj J.sheaf)).app (𝟙_ T'.Modules) ≫
      (ihom ((Scheme.Modules.pullback ka).obj
          ((Scheme.Modules.pullback kb).obj J.sheaf))).map
        (Scheme.Modules.pullbackObjUnitIso ka).hom ≫
      (MonoidalClosed.pre ((Scheme.Modules.pullback ka).map eB.inv)).app (𝟙_ T''.Modules) ≫
      (MonoidalClosed.pre eA.inv).app (𝟙_ T''.Modules) =
    ((Scheme.Modules.pullback (ka ≫ kb)).ihomComparison idealJ.obj).app (𝟙_ T.Modules) ≫
      (ihom ((Scheme.Modules.pullback (ka ≫ kb)).obj J.sheaf)).map
        (Scheme.Modules.pullbackObjUnitIso (ka ≫ kb)).hom ≫
      (MonoidalClosed.pre ((Scheme.Modules.pullbackComp ka kb).hom.app J.sheaf)).app
        (𝟙_ T''.Modules) ≫
      (MonoidalClosed.pre ((Scheme.Modules.pullback ka).map eB.inv)).app (𝟙_ T''.Modules) ≫
      (MonoidalClosed.pre eA.inv).app (𝟙_ T''.Modules) :=
    AlgebraicGeometry.Scheme.Hom.pullback_ihomComparison_app_unit_comp_assoc _ _ _ _
  erw [hmap1, hmap2]
  erw [Category.assoc ((Scheme.Modules.pullback ka).map
        (((Scheme.Modules.pullback kb).ihomComparison idealJ.obj).app (𝟙_ T.Modules)) ≫
      (Scheme.Modules.pullback ka).map
        ((ihom ((Scheme.Modules.pullback kb).obj J.sheaf)).map
          (Scheme.Modules.pullbackObjUnitIso kb).hom))
    ((Scheme.Modules.pullback ka).map ((MonoidalClosed.pre eB.inv).app (𝟙_ T'.Modules)))
    (((Scheme.Modules.pullback ka).ihomComparison idealJ'.obj).app (𝟙_ T'.Modules) ≫
      (ihom ((Scheme.Modules.pullback ka).obj J'.sheaf)).map
        (Scheme.Modules.pullbackObjUnitIso ka).hom ≫
      (MonoidalClosed.pre eA.inv).app (𝟙_ T''.Modules))]
  rw [stepMapPre, hpre, stepMerge, stepPull]
  simp only [hinv, MonoidalClosed.pre_map, NatTrans.comp_app]
  rw [Category.assoc ((MonoidalClosed.pre ((Scheme.Modules.pullbackComp ka kb).hom.app J.sheaf)).app
      (𝟙_ T''.Modules))
    ((MonoidalClosed.pre ((Scheme.Modules.pullback ka).map eB.inv)).app (𝟙_ T''.Modules))
    ((MonoidalClosed.pre eA.inv).app (𝟙_ T''.Modules))]
  rfl

/-- The hyperplane factor along a composite pullback is the composite of the two factors. -/
private lemma stableMapPolarizationPullbackIso_comp_hyperplane
    {A B C' D : Scheme.{u}} (k₁ : A ⟶ B) (k₂ : B ⟶ C') (f : C' ⟶ D)
    {f' : B ⟶ D} {f'' : A ⟶ D} (hf : k₂ ≫ f = f') (hf' : k₁ ≫ f' = f'') (N : D.Modules) :
    (Scheme.Modules.pullbackComp (k₁ ≫ k₂) f).hom.app N ≫
      eqToHom (congrArg (fun j => (Scheme.Modules.pullback j).obj N)
        ((Category.assoc k₁ k₂ f).trans ((congrArg (k₁ ≫ ·) hf).trans hf'))) =
    (Scheme.Modules.pullbackComp k₁ k₂).inv.app ((Scheme.Modules.pullback f).obj N) ≫
      (Scheme.Modules.pullback k₁).map
        ((Scheme.Modules.pullbackComp k₂ f).hom.app N ≫
          eqToHom (congrArg (fun j => (Scheme.Modules.pullback j).obj N) hf)) ≫
      ((Scheme.Modules.pullbackComp k₁ f').hom.app N ≫
        eqToHom (congrArg (fun j => (Scheme.Modules.pullback j).obj N) hf')) := by
  subst hf
  subst hf'
  have key := congrArg (fun z => z.app N) (Scheme.Modules.pseudofunctor_associativity k₁ k₂ f)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.whiskerLeft_app, eqToHom_app, Category.id_comp] at key
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  rw [← cancel_epi ((Scheme.Modules.pullbackComp k₁ k₂).hom.app
      ((Scheme.Modules.pullback f).obj N)),
    ← cancel_epi ((Scheme.Modules.pullbackComp k₁ (k₂ ≫ f)).inv.app N ≫
      (Scheme.Modules.pullback k₁).map ((Scheme.Modules.pullbackComp k₂ f).inv.app N))]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.inv_hom_id_app_assoc,
    Category.id_comp, Category.comp_id]
  rw [reassoc_of% key]
  simp [← Functor.map_comp_assoc, eqToHom_trans]

/-- Tensor coherence for the expanded polarization comparison along a composite pullback:
the composite-factor form equals the successive-factor form. -/
private lemma stableMapPolarizationPullbackIso_comp_tensor_coherence
    {T T' T'' : Scheme.{u}} {kb : T' ⟶ T} {ka : T'' ⟶ T'}
    {ω Dd Y P : T.Modules} {ω' Dd' Y' : T'.Modules}
    {ω'' Dd'' Y'' P'' : T''.Modules} {Q : T''.Modules}
    (e0 : Q ⟶ (Scheme.Modules.pullback (ka ≫ kb)).obj P)
    (s : P ⟶ (ω ⊗ Dd) ⊗ Y) (t'' : (ω'' ⊗ Dd'') ⊗ Y'' ⟶ P'')
    (dualB : (Scheme.Modules.pullback kb).obj ω ⟶ ω')
    (dualA : (Scheme.Modules.pullback ka).obj ω' ⟶ ω'')
    (dualAB : (Scheme.Modules.pullback (ka ≫ kb)).obj ω ⟶ ω'')
    (hdual : dualAB = (Scheme.Modules.pullbackComp ka kb).inv.app ω ≫
      (Scheme.Modules.pullback ka).map dualB ≫ dualA)
    (divB : (Scheme.Modules.pullback kb).obj Dd ⟶ Dd')
    (divA : (Scheme.Modules.pullback ka).obj Dd' ⟶ Dd'')
    (divAB : (Scheme.Modules.pullback (ka ≫ kb)).obj Dd ⟶ Dd'')
    (hdiv : divAB = (Scheme.Modules.pullbackComp ka kb).inv.app Dd ≫
      (Scheme.Modules.pullback ka).map divB ≫ divA)
    (hyperB : (Scheme.Modules.pullback kb).obj Y ⟶ Y')
    (hyperA : (Scheme.Modules.pullback ka).obj Y' ⟶ Y'')
    (hyperAB : (Scheme.Modules.pullback (ka ≫ kb)).obj Y ⟶ Y'')
    (hhyper : hyperAB = (Scheme.Modules.pullbackComp ka kb).inv.app Y ≫
      (Scheme.Modules.pullback ka).map hyperB ≫ hyperA) :
    e0 ≫ (Scheme.Modules.pullback (ka ≫ kb)).map s ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (ka ≫ kb)) (ω ⊗ Dd) Y ≫
        ((Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (ka ≫ kb)) ω Dd ≫
            (dualAB ⊗ₘ divAB)) ⊗ₘ hyperAB) ≫ t'' =
      e0 ≫ (Scheme.Modules.pullback (ka ≫ kb)).map s ≫
        (Scheme.Modules.pullbackComp ka kb).inv.app ((ω ⊗ Dd) ⊗ Y) ≫
        (Scheme.Modules.pullback ka).map
          (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback kb) (ω ⊗ Dd) Y) ≫
        (Scheme.Modules.pullback ka).map
          ((Functor.OplaxMonoidal.δ (Scheme.Modules.pullback kb) ω Dd ≫
              (dualB ⊗ₘ divB)) ⊗ₘ hyperB) ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback ka) (ω' ⊗ Dd') Y' ≫
        ((Functor.OplaxMonoidal.δ (Scheme.Modules.pullback ka) ω' Dd' ≫
            (dualA ⊗ₘ divA)) ⊗ₘ hyperA) ≫ t'' := by
  have hδ : ∀ {X Y Z : Scheme.{u}} (a : Z ⟶ Y) (b : Y ⟶ X) (M N : X.Modules),
      Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (a ≫ b)) M N ≫
          ((Scheme.Modules.pullbackComp a b).inv.app M ⊗ₘ
            (Scheme.Modules.pullbackComp a b).inv.app N) =
        (Scheme.Modules.pullbackComp a b).inv.app (M ⊗ N) ≫
          (Scheme.Modules.pullback a).map
            (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback b) M N) ≫
          Functor.OplaxMonoidal.δ (Scheme.Modules.pullback a)
            ((Scheme.Modules.pullback b).obj M) ((Scheme.Modules.pullback b).obj N) := by
    intro X Y Z a b M N
    rw [← cancel_epi ((Scheme.Modules.pullbackComp a b).hom.app (M ⊗ N))]
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Category.id_comp]
    rw [TauCeti.AlgebraicGeometry.pullbackComp_hom_app_comp_δ_assoc]
    simp [tensorHom_comp_tensorHom]
  have hδa : ∀ {X Y Z : Scheme.{u}} (a : Z ⟶ Y) (b : Y ⟶ X) (M N : X.Modules)
      {P : Z.Modules}
      (h : ((Scheme.Modules.pullback a).obj ((Scheme.Modules.pullback b).obj M) ⊗
        (Scheme.Modules.pullback a).obj ((Scheme.Modules.pullback b).obj N)) ⟶ P),
      Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (a ≫ b)) M N ≫
          ((Scheme.Modules.pullbackComp a b).inv.app M ⊗ₘ
            (Scheme.Modules.pullbackComp a b).inv.app N) ≫ h =
        (Scheme.Modules.pullbackComp a b).inv.app (M ⊗ N) ≫
          (Scheme.Modules.pullback a).map
            (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback b) M N) ≫
          Functor.OplaxMonoidal.δ (Scheme.Modules.pullback a)
            ((Scheme.Modules.pullback b).obj M) ((Scheme.Modules.pullback b).obj N) ≫ h := by
    intro X Y Z a b M N P h
    rw [← Category.assoc, hδ a b M N]
    simp only [Category.assoc]
  have htens : ∀ {W : Scheme.{u}} {A B C D E F : W.Modules} (a : A ⟶ B) (b : B ⟶ C)
      (c : D ⟶ E) (d : E ⟶ F), (a ≫ b) ⊗ₘ (c ≫ d) = (a ⊗ₘ c) ≫ (b ⊗ₘ d) := by
    intro W A B C D E F a b c d
    rw [tensorHom_comp_tensorHom]
  rw [hdual, hdiv, hhyper]
  rw [htens ((Scheme.Modules.pullbackComp ka kb).inv.app ω)
    (((Scheme.Modules.pullback ka).map dualB) ≫ dualA)
    ((Scheme.Modules.pullbackComp ka kb).inv.app Dd)
    (((Scheme.Modules.pullback ka).map divB) ≫ divA)]
  rw [hδa ka kb ω Dd]
  rw [htens ((Scheme.Modules.pullbackComp ka kb).inv.app (ω ⊗ Dd))
    ((Scheme.Modules.pullback ka).map
        (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback kb) ω Dd) ≫
      Functor.OplaxMonoidal.δ (Scheme.Modules.pullback ka)
        ((Scheme.Modules.pullback kb).obj ω) ((Scheme.Modules.pullback kb).obj Dd) ≫
      (((Scheme.Modules.pullback ka).map dualB ≫ dualA) ⊗ₘ
        ((Scheme.Modules.pullback ka).map divB ≫ divA)))
    ((Scheme.Modules.pullbackComp ka kb).inv.app Y)
    (((Scheme.Modules.pullback ka).map hyperB) ≫ hyperA)]
  simp only [Category.assoc]
  rw [hδa ka kb (ω ⊗ Dd) Y]
  rw [← Functor.OplaxMonoidal.δ_natural_assoc]
  rw [tensorHom_comp_tensorHom_assoc]
  rw [(Scheme.Modules.pullback ka).map_comp]
  simp only [Category.assoc]
  rw [← Functor.OplaxMonoidal.δ_natural_assoc]
  rw [tensorHom_comp_tensorHom]

/-- The canonical polarization pullback comparison along a pasted Cartesian square is the
composite of the comparisons along the two squares, through the pullback-composition
isomorphism. -/
theorem stableMapPolarizationPullbackIso_comp
    {S S' S'' Y : Scheme.{u}} {n : ℕ}
    (C : PointedPrestableFamily S n) (C' : PointedPrestableFamily S' n)
    (C'' : PointedPrestableFamily S'' n)
    {gb : S' ⟶ S} {kb : C'.total ⟶ C.total} {f : C.total ⟶ Y} {f' : C'.total ⟶ Y}
    (sq : IsPullback kb C'.toBase C.toBase gb)
    (hmark : ∀ i, C'.marking i ≫ kb = gb ≫ C.marking i) (hf : kb ≫ f = f')
    {ga : S'' ⟶ S'} {ka : C''.total ⟶ C'.total} {f'' : C''.total ⟶ Y}
    (sq' : IsPullback ka C''.toBase C'.toBase ga)
    (hmark' : ∀ i, C''.marking i ≫ ka = ga ≫ C'.marking i) (hf' : ka ≫ f' = f'')
    (H : InvertibleSheaf Y) :
    stableMapPolarizationPullbackIso C C'' (sq'.paste_horiz sq)
        (fun i => by
          rw [← Category.assoc, hmark' i, Category.assoc, hmark i, ← Category.assoc])
        ((Category.assoc ka kb f).trans ((congrArg (ka ≫ ·) hf).trans hf')) H =
      ((InvertibleSheaf.pullbackComp ka kb).app (stableMapPolarization C f H)).symm ≪≫
        (InvertibleSheaf.pullback ka).mapIso
          (stableMapPolarizationPullbackIso C C' sq hmark hf H) ≪≫
        stableMapPolarizationPullbackIso C' C'' sq' hmark' hf' H := by
  let I : C.total.IdealSheafData := ∏ i, (C.marking i).ker
  let I' : C'.total.IdealSheafData := ∏ i, (C'.marking i).ker
  let I'' : C''.total.IdealSheafData := ∏ i, (C''.marking i).ker
  have hI : I.comap kb = I' := by
    dsimp only [I, I']
    rw [Scheme.IdealSheafData.comap_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    apply (Scheme.IdealSheafData.ker_eq_comap_of_isPullback (g := gb) (C.marking i) ?_).symm
    refine IsPullback.of_right ?_ (hmark i) sq.flip
    simpa only [PointedPrestableFamily.marking_comp_toBase] using IsPullback.id_horiz gb
  have hI' : I'.comap ka = I'' := by
    dsimp only [I', I'']
    rw [Scheme.IdealSheafData.comap_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    apply (Scheme.IdealSheafData.ker_eq_comap_of_isPullback (g := ga) (C'.marking i) ?_).symm
    refine IsPullback.of_right ?_ (hmark' i) sq'.flip
    simpa only [PointedPrestableFamily.marking_comp_toBase] using IsPullback.id_horiz ga
  have hIab : I.comap (ka ≫ kb) = I'' := by
    rw [Scheme.IdealSheafData.comap_comp, hI, hI']
  have hCartierC : I.IsEffectiveCartier :=
    C.isRelativeEffectiveCartier_prod_ker_marking.isEffectiveCartier
  have hCartierC' : I'.IsEffectiveCartier :=
    C'.isRelativeEffectiveCartier_prod_ker_marking.isEffectiveCartier
  have hCartierC'' : I''.IsEffectiveCartier :=
    C''.isRelativeEffectiveCartier_prod_ker_marking.isEffectiveCartier
  haveI : IsIso (I.pullbackSheafHom kb) :=
    Scheme.IdealSheafData.isIso_pullbackSheafHom I kb hCartierC (hI.symm ▸ hCartierC')
  haveI : IsIso (I'.pullbackSheafHom ka) :=
    Scheme.IdealSheafData.isIso_pullbackSheafHom I' ka hCartierC' (hI'.symm ▸ hCartierC'')
  haveI : IsIso (I.pullbackSheafHom (ka ≫ kb)) :=
    Scheme.IdealSheafData.isIso_pullbackSheafHom I (ka ≫ kb) hCartierC (hIab.symm ▸ hCartierC'')
  let eB : (Scheme.Modules.pullback kb).obj I.sheaf ≅ I'.sheaf :=
    asIso (I.pullbackSheafHom kb) ≪≫ eqToIso (congrArg Scheme.IdealSheafData.sheaf hI)
  let eA : (Scheme.Modules.pullback ka).obj I'.sheaf ≅ I''.sheaf :=
    asIso (I'.pullbackSheafHom ka) ≪≫ eqToIso (congrArg Scheme.IdealSheafData.sheaf hI')
  let eAB : (Scheme.Modules.pullback (ka ≫ kb)).obj I.sheaf ≅ I''.sheaf :=
    asIso (I.pullbackSheafHom (ka ≫ kb)) ≪≫
      eqToIso (congrArg Scheme.IdealSheafData.sheaf hIab)
  have hideal : eAB = ((Scheme.Modules.pullbackComp ka kb).app I.sheaf).symm ≪≫
      (Scheme.Modules.pullback ka).mapIso eB ≪≫ eA :=
    stableMapPolarizationPullbackIso_comp_ideal I I' I'' hI hI' hIab
      hCartierC hCartierC' hCartierC''
  have hdualHom := congrArg Iso.hom
    (stableMapPolarizationPullbackIso_comp_dualizing C.prestableFamily C'.prestableFamily sq sq')
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom] at hdualHom
  let H3 : InvertibleSheaf Y :=
    InvertibleSheaf.tensorProduct (InvertibleSheaf.tensorProduct H H) H
  let ωC : InvertibleSheaf C.total :=
    (schemeNodalDualizingDescent (𝟙 S) C.toBase C.toBase (Category.comp_id C.toBase)).1
  let ωC' : InvertibleSheaf C'.total :=
    (schemeNodalDualizingDescent (𝟙 S') C'.toBase C'.toBase (Category.comp_id C'.toBase)).1
  let ωC'' : InvertibleSheaf C''.total :=
    (schemeNodalDualizingDescent (𝟙 S'') C''.toBase C''.toBase (Category.comp_id C''.toBase)).1
  let DC : InvertibleSheaf C.total := InvertibleSheaf.dual hCartierC.toInvertibleSheaf
  let DC' : InvertibleSheaf C'.total := InvertibleSheaf.dual hCartierC'.toInvertibleSheaf
  let DC'' : InvertibleSheaf C''.total := InvertibleSheaf.dual hCartierC''.toInvertibleSheaf
  let AC : InvertibleSheaf C.total := (InvertibleSheaf.pullback f).obj H3
  let AC' : InvertibleSheaf C'.total := (InvertibleSheaf.pullback f').obj H3
  let AC'' : InvertibleSheaf C''.total := (InvertibleSheaf.pullback f'').obj H3
  let srcC : (stableMapPolarization C f H).obj ≅
      (ωC.obj ⊗ (ihom I.sheaf).obj (𝟙_ C.total.Modules)) ⊗ AC.obj :=
    InvertibleSheaf.tensorProductObjIso (InvertibleSheaf.tensorProduct ωC DC) AC ≪≫
      ((InvertibleSheaf.tensorProductObjIso ωC DC ≪≫
        (Iso.refl ωC.obj ⊗ᵢ eqToIso ((InvertibleSheaf.dual_obj hCartierC.toInvertibleSheaf).trans
          (congrArg (fun M : C.total.Modules => M.dual) hCartierC.toInvertibleSheaf_obj)))) ⊗ᵢ
        eqToIso (InvertibleSheaf.pullback_obj_obj f H3))
  let srcC' : (stableMapPolarization C' f' H).obj ≅
      (ωC'.obj ⊗ (ihom I'.sheaf).obj (𝟙_ C'.total.Modules)) ⊗ AC'.obj :=
    InvertibleSheaf.tensorProductObjIso (InvertibleSheaf.tensorProduct ωC' DC') AC' ≪≫
      ((InvertibleSheaf.tensorProductObjIso ωC' DC' ≪≫
        (Iso.refl ωC'.obj ⊗ᵢ eqToIso ((InvertibleSheaf.dual_obj hCartierC'.toInvertibleSheaf).trans
          (congrArg (fun M : C'.total.Modules => M.dual) hCartierC'.toInvertibleSheaf_obj)))) ⊗ᵢ
        eqToIso (InvertibleSheaf.pullback_obj_obj f' H3))
  let srcC'' : (stableMapPolarization C'' f'' H).obj ≅
      (ωC''.obj ⊗ (ihom I''.sheaf).obj (𝟙_ C''.total.Modules)) ⊗ AC''.obj :=
    InvertibleSheaf.tensorProductObjIso (InvertibleSheaf.tensorProduct ωC'' DC'') AC'' ≪≫
      ((InvertibleSheaf.tensorProductObjIso ωC'' DC'' ≪≫
        (Iso.refl ωC''.obj ⊗ᵢ
          eqToIso ((InvertibleSheaf.dual_obj hCartierC''.toInvertibleSheaf).trans
            (congrArg (fun M : C''.total.Modules => M.dual) hCartierC''.toInvertibleSheaf_obj)))) ⊗ᵢ
        eqToIso (InvertibleSheaf.pullback_obj_obj f'' H3))
  have hcanB : (stableMapPolarizationPullbackIso C C' sq hmark hf H).hom.hom =
      eqToHom (InvertibleSheaf.pullback_obj_obj kb (stableMapPolarization C f H)) ≫
        (Scheme.Modules.pullback kb).map srcC.hom ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback kb)
          (ωC.obj ⊗ (ihom I.sheaf).obj (𝟙_ C.total.Modules)) AC.obj ≫
        ((Functor.OplaxMonoidal.δ (Scheme.Modules.pullback kb) ωC.obj
            ((ihom I.sheaf).obj (𝟙_ C.total.Modules)) ≫
            ((schemeNodalDualizingLineBaseChangeIso C.prestableFamily sq).hom ⊗ₘ
              ((FiniteLocallyFreeSheaf.pullbackIhomIso ⟨I.sheaf, by
                  rw [← hCartierC.toInvertibleSheaf_obj]
                  exact ((InvertibleSheaf.toFiniteLocallyFree C.total).obj
                    hCartierC.toInvertibleSheaf).property⟩ kb).app (𝟙_ C.total.Modules) ≪≫
                (ihom ((Scheme.Modules.pullback kb).obj I.sheaf)).mapIso
                  (Scheme.Modules.pullbackObjUnitIso kb) ≪≫
                (MonoidalClosed.internalHom.mapIso eB.symm.op).app
                  (𝟙_ C'.total.Modules)).hom)) ⊗ₘ
          ((Scheme.Modules.pullbackComp kb f).app H3.obj ≪≫
            eqToIso (congrArg (fun j => (Scheme.Modules.pullback j).obj H3.obj) hf)).hom) ≫
        srcC'.inv := rfl
  have hcanA : (stableMapPolarizationPullbackIso C' C'' sq' hmark' hf' H).hom.hom =
      eqToHom (InvertibleSheaf.pullback_obj_obj ka (stableMapPolarization C' f' H)) ≫
        (Scheme.Modules.pullback ka).map srcC'.hom ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback ka)
          (ωC'.obj ⊗ (ihom I'.sheaf).obj (𝟙_ C'.total.Modules)) AC'.obj ≫
        ((Functor.OplaxMonoidal.δ (Scheme.Modules.pullback ka) ωC'.obj
            ((ihom I'.sheaf).obj (𝟙_ C'.total.Modules)) ≫
            ((schemeNodalDualizingLineBaseChangeIso C'.prestableFamily sq').hom ⊗ₘ
              ((FiniteLocallyFreeSheaf.pullbackIhomIso ⟨I'.sheaf, by
                  rw [← hCartierC'.toInvertibleSheaf_obj]
                  exact ((InvertibleSheaf.toFiniteLocallyFree C'.total).obj
                    hCartierC'.toInvertibleSheaf).property⟩ ka).app (𝟙_ C'.total.Modules) ≪≫
                (ihom ((Scheme.Modules.pullback ka).obj I'.sheaf)).mapIso
                  (Scheme.Modules.pullbackObjUnitIso ka) ≪≫
                (MonoidalClosed.internalHom.mapIso eA.symm.op).app
                  (𝟙_ C''.total.Modules)).hom)) ⊗ₘ
          ((Scheme.Modules.pullbackComp ka f').app H3.obj ≪≫
            eqToIso (congrArg (fun j => (Scheme.Modules.pullback j).obj H3.obj) hf')).hom) ≫
        srcC''.inv := rfl
  have hcanAB : (stableMapPolarizationPullbackIso C C'' (sq'.paste_horiz sq)
        (fun i => by
          rw [← Category.assoc, hmark' i, Category.assoc, hmark i, ← Category.assoc])
        ((Category.assoc ka kb f).trans ((congrArg (ka ≫ ·) hf).trans hf')) H).hom.hom =
      eqToHom (InvertibleSheaf.pullback_obj_obj (ka ≫ kb) (stableMapPolarization C f H)) ≫
        (Scheme.Modules.pullback (ka ≫ kb)).map srcC.hom ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (ka ≫ kb))
          (ωC.obj ⊗ (ihom I.sheaf).obj (𝟙_ C.total.Modules)) AC.obj ≫
        ((Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (ka ≫ kb)) ωC.obj
            ((ihom I.sheaf).obj (𝟙_ C.total.Modules)) ≫
            ((schemeNodalDualizingLineBaseChangeIso C.prestableFamily
              (sq'.paste_horiz sq)).hom ⊗ₘ
              ((FiniteLocallyFreeSheaf.pullbackIhomIso ⟨I.sheaf, by
                  rw [← hCartierC.toInvertibleSheaf_obj]
                  exact ((InvertibleSheaf.toFiniteLocallyFree C.total).obj
                    hCartierC.toInvertibleSheaf).property⟩ (ka ≫ kb)).app
                (𝟙_ C.total.Modules) ≪≫
                (ihom ((Scheme.Modules.pullback (ka ≫ kb)).obj I.sheaf)).mapIso
                  (Scheme.Modules.pullbackObjUnitIso (ka ≫ kb)) ≪≫
                (MonoidalClosed.internalHom.mapIso eAB.symm.op).app
                  (𝟙_ C''.total.Modules)).hom)) ⊗ₘ
          ((Scheme.Modules.pullbackComp (ka ≫ kb) f).app H3.obj ≪≫
            eqToIso (congrArg (fun j => (Scheme.Modules.pullback j).obj H3.obj)
              ((Category.assoc ka kb f).trans ((congrArg (ka ≫ ·) hf).trans hf')))).hom) ≫
        srcC''.inv := rfl
  apply Iso.ext
  apply ObjectProperty.hom_ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_inv, eqToIso.hom, Functor.mapIso_hom,
    ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.eqToHom_hom,
    InvertibleSheaf.pullbackComp_inv_app_hom, InvertibleSheaf.pullback_map]
  rw [hcanAB, hcanB, hcanA]
  have hna : ∀ {X Y Z : Scheme.{u}} (a : Z ⟶ Y) (b : Y ⟶ X) {M N : X.Modules} (φ : M ⟶ N)
      {P : Z.Modules} (h : (Scheme.Modules.pullback a).obj ((Scheme.Modules.pullback b).obj N) ⟶ P),
      (Scheme.Modules.pullbackComp a b).inv.app M ≫
          (Scheme.Modules.pullback a).map ((Scheme.Modules.pullback b).map φ) ≫ h =
        (Scheme.Modules.pullback (a ≫ b)).map φ ≫
          (Scheme.Modules.pullbackComp a b).inv.app N ≫ h := by
    intro X Y Z a b M N φ P h
    have hnat : (Scheme.Modules.pullbackComp a b).inv.app M ≫
        (Scheme.Modules.pullback a).map ((Scheme.Modules.pullback b).map φ) =
      (Scheme.Modules.pullback (a ≫ b)).map φ ≫
        (Scheme.Modules.pullbackComp a b).inv.app N :=
      ((Scheme.Modules.pullbackComp a b).inv.naturality φ).symm
    rw [← Category.assoc, hnat, Category.assoc]
  have hmid : ∀ {P : C''.total.Modules}
      (h : (Scheme.Modules.pullback ka).obj
        ((ωC'.obj ⊗ (ihom I'.sheaf).obj (𝟙_ C'.total.Modules)) ⊗ AC'.obj) ⟶ P),
      (Scheme.Modules.pullback ka).map srcC'.inv ≫
        (Scheme.Modules.pullback ka).map srcC'.hom ≫ h = h := by
    intro P h
    rw [← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  simp only [Category.assoc, Functor.map_comp, Functor.comp_obj, eqToHom_map,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [hna ka kb srcC.hom]
  erw [(Scheme.Modules.pullback ka).map_comp _ srcC'.inv]
  simp only [Category.assoc]
  erw [hmid]
  have hhyp : (((Scheme.Modules.pullbackComp (ka ≫ kb) f).app H3.obj ≪≫
        eqToIso (congrArg (fun j => (Scheme.Modules.pullback j).obj H3.obj)
          ((Category.assoc ka kb f).trans ((congrArg (ka ≫ ·) hf).trans hf')))).hom) =
      (Scheme.Modules.pullbackComp ka kb).inv.app AC.obj ≫
        (Scheme.Modules.pullback ka).map
          (((Scheme.Modules.pullbackComp kb f).app H3.obj ≪≫
            eqToIso (congrArg (fun j => (Scheme.Modules.pullback j).obj H3.obj) hf)).hom) ≫
        (((Scheme.Modules.pullbackComp ka f').app H3.obj ≪≫
          eqToIso (congrArg (fun j => (Scheme.Modules.pullback j).obj H3.obj) hf')).hom) :=
    stableMapPolarizationPullbackIso_comp_hyperplane ka kb f hf hf' H3.obj
  exact stableMapPolarizationPullbackIso_comp_tensor_coherence
    (eqToHom (InvertibleSheaf.pullback_obj_obj (ka ≫ kb) (stableMapPolarization C f H)))
    srcC.hom srcC''.inv
    (schemeNodalDualizingLineBaseChangeIso C.prestableFamily sq).hom
    (schemeNodalDualizingLineBaseChangeIso C'.prestableFamily sq').hom
    (schemeNodalDualizingLineBaseChangeIso C.prestableFamily (sq'.paste_horiz sq)).hom
    hdualHom
    ((FiniteLocallyFreeSheaf.pullbackIhomIso ⟨I.sheaf, by
                  rw [← hCartierC.toInvertibleSheaf_obj]
                  exact ((InvertibleSheaf.toFiniteLocallyFree C.total).obj
                    hCartierC.toInvertibleSheaf).property⟩ kb).app (𝟙_ C.total.Modules) ≪≫
                (ihom ((Scheme.Modules.pullback kb).obj I.sheaf)).mapIso
                  (Scheme.Modules.pullbackObjUnitIso kb) ≪≫
                (MonoidalClosed.internalHom.mapIso eB.symm.op).app
                  (𝟙_ C'.total.Modules)).hom ((FiniteLocallyFreeSheaf.pullbackIhomIso ⟨I'.sheaf, by
                  rw [← hCartierC'.toInvertibleSheaf_obj]
                  exact ((InvertibleSheaf.toFiniteLocallyFree C'.total).obj
                    hCartierC'.toInvertibleSheaf).property⟩ ka).app (𝟙_ C'.total.Modules) ≪≫
                (ihom ((Scheme.Modules.pullback ka).obj I'.sheaf)).mapIso
                  (Scheme.Modules.pullbackObjUnitIso ka) ≪≫
                (MonoidalClosed.internalHom.mapIso eA.symm.op).app
                  (𝟙_ C''.total.Modules)).hom ((FiniteLocallyFreeSheaf.pullbackIhomIso ⟨I.sheaf, by
                  rw [← hCartierC.toInvertibleSheaf_obj]
                  exact ((InvertibleSheaf.toFiniteLocallyFree C.total).obj
                    hCartierC.toInvertibleSheaf).property⟩ (ka ≫ kb)).app
                (𝟙_ C.total.Modules) ≪≫
                (ihom ((Scheme.Modules.pullback (ka ≫ kb)).obj I.sheaf)).mapIso
                  (Scheme.Modules.pullbackObjUnitIso (ka ≫ kb)) ≪≫
                (MonoidalClosed.internalHom.mapIso eAB.symm.op).app
                  (𝟙_ C''.total.Modules)).hom
    (stableMapPolarizationPullbackIso_comp_divisor I I' I'' eB eA eAB hideal
      hCartierC hCartierC' hCartierC'').symm
    (((Scheme.Modules.pullbackComp kb f).app H3.obj ≪≫
            eqToIso (congrArg (fun j => (Scheme.Modules.pullback j).obj H3.obj) hf)).hom) (((Scheme.Modules.pullbackComp ka f').app H3.obj ≪≫
          eqToIso (congrArg (fun j => (Scheme.Modules.pullback j).obj H3.obj) hf')).hom) (((Scheme.Modules.pullbackComp (ka ≫ kb) f).app H3.obj ≪≫
            eqToIso (congrArg (fun j => (Scheme.Modules.pullback j).obj H3.obj)
              ((Category.assoc ka kb f).trans ((congrArg (ka ≫ ·) hf).trans hf')))).hom)
    hhyp

end HodgeAtoms.Stack
