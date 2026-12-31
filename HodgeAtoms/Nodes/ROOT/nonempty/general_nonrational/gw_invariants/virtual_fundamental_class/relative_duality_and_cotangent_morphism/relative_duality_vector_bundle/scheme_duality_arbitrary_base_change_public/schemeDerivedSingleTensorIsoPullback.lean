module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedSingleTensorIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedSingleTensorIsoPullback.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedSingleTensorIsoPullback.FlatTensorNaturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedSingleTensorIsoPullbackCochain
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedPullbackFlatTensor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedMonoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.schemeDerivedPullbackOplaxMonoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison.api
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed
open Scheme.Modules (derivedStructureSheaf derivedPullbackStructureSheafIso)
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] _root_.HodgeAtoms.instHasLeftDerivedFunctorHomologicalComplexIntModulesUpDerivedCategoryCompMapHomologicalComplexPullbackQQuasiIso_hodgeAtoms

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))

local notation "α[" f "]" => Functor.totalLeftDerivedCounit
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))

/-- The derived single-complex tensor comparison commutes with the oplax tensorator of derived
pullback. -/
theorem schemeDerivedSingleTensorIso_pullback (C C' : Scheme.{0}) (g' : C' ⟶ C)
    {M N : C.Modules} (n : ℤ) (hM : _root_.Flat C.sheaf M) (hN : _root_.Flat C.sheaf N)
    (hM' : _root_.Flat C'.sheaf ((Scheme.Modules.pullback g').obj M))
    (hN' : _root_.Flat C'.sheaf ((Scheme.Modules.pullback g').obj N)) :
    letI : MonoidalCategory (DerivedCategory C.Modules) := schemeDerivedMonoidal C
    letI : MonoidalCategory (DerivedCategory C'.Modules) := schemeDerivedMonoidal C'
    letI : (L[g']).OplaxMonoidal := schemeDerivedPullbackOplax g'
    L[g'].map (schemeDerivedSingleTensorIso C M N n hM hN).hom ≫
        derivedSingleCochainComparison (Scheme.Modules.pullback g') L[g'] α[g'] n (M ⊗ N) ≫
          (DerivedCategory.singleFunctor C'.Modules n).map
            (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g') M N) =
      Functor.OplaxMonoidal.δ L[g'] ((DerivedCategory.singleFunctor C.Modules 0).obj M)
          ((DerivedCategory.singleFunctor C.Modules n).obj N) ≫
        (derivedSingleCochainComparison (Scheme.Modules.pullback g') L[g'] α[g'] 0 M ⊗ₘ
          derivedSingleCochainComparison (Scheme.Modules.pullback g') L[g'] α[g'] n N) ≫
          (schemeDerivedSingleTensorIso C' ((Scheme.Modules.pullback g').obj M)
            ((Scheme.Modules.pullback g').obj N) n hM' hN').hom := by
  letI : MonoidalCategory (DerivedCategory C.Modules) := schemeDerivedMonoidal C
  letI : MonoidalCategory (DerivedCategory C'.Modules) := schemeDerivedMonoidal C'
  letI : (L[g']).OplaxMonoidal := schemeDerivedPullbackOplax g'
  letI : MonoidalPreadditive C.Modules := TauCeti.SheafOfModules.monoidalPreadditive C.sheaf
  letI : MonoidalPreadditive C'.Modules := TauCeti.SheafOfModules.monoidalPreadditive C'.sheaf
  let c := ComplexShape.up ℤ
  let F : C.Modules ⥤ C'.Modules := Scheme.Modules.pullback g'
  letI : F.PreservesZeroMorphisms :=
    (inferInstance : (Scheme.Modules.pullback g').PreservesZeroMorphisms)
  letI : F.OplaxMonoidal := Scheme.Modules.pullbackOplaxMonoidal g'
  let P : CochainComplex C.Modules ℤ ⥤ CochainComplex C'.Modules ℤ :=
    F.mapHomologicalComplex c
  let CY := (SchemeFlatCochain.sourceData C.sheaf).flatKFlat
  let CX := (SchemeFlatCochain.sourceData C'.sheaf).flatKFlat
  letI : MonoidalCategory
      (CochainComplex (SheafOfModules.{0} (ringCatSheaf C.sheaf)) ℤ) :=
    (SchemeFlatCochain.sourceData C.sheaf).monoidal
  letI : MonoidalCategory
      (CochainComplex (SheafOfModules.{0} (ringCatSheaf C'.sheaf)) ℤ) :=
    (SchemeFlatCochain.sourceData C'.sheaf).monoidal
  letI : CY.IsMonoidal := flat_kflat_monoidal_closure C.sheaf
  letI : CX.IsMonoidal := flat_kflat_monoidal_closure C'.sheaf
  let K : CochainComplex C.Modules ℤ :=
    (CochainComplex.singleFunctor C.Modules 0).obj M
  let T : CochainComplex C.Modules ℤ :=
    (CochainComplex.singleFunctor C.Modules n).obj N
  let S : CochainComplex C.Modules ℤ :=
    (CochainComplex.singleFunctor C.Modules n).obj (M ⊗ N)
  let r : HomologicalComplex.tensorObj K T ≅ S :=
    ((curriedTensor C.Modules).mapBifunctorSingleRowZeroNatIso M).app T ≪≫
      (HomologicalComplex.singleMapHomologicalComplex (tensorLeft M) c n).app N
  let K' : CochainComplex C'.Modules ℤ :=
    (CochainComplex.singleFunctor C'.Modules 0).obj (F.obj M)
  let T' : CochainComplex C'.Modules ℤ :=
    (CochainComplex.singleFunctor C'.Modules n).obj (F.obj N)
  let r' : HomologicalComplex.tensorObj K' T' ≅
      (CochainComplex.singleFunctor C'.Modules n).obj (F.obj M ⊗ F.obj N) :=
    ((curriedTensor C'.Modules).mapBifunctorSingleRowZeroNatIso (F.obj M)).app T' ≪≫
      (HomologicalComplex.singleMapHomologicalComplex (tensorLeft (F.obj M)) c n).app
        (F.obj N)
  let hK := schemeSingleIsFlatKFlat C M 0 hM
  let hT := schemeSingleIsFlatKFlat C N n hN
  let hK' := schemeSingleIsFlatKFlat C' (F.obj M) 0 hM'
  let hT' := schemeSingleIsFlatKFlat C' (F.obj N) n hN'
  let Kf : CY.FullSubcategory := ⟨K, (hK : CY K)⟩
  let Tf : CY.FullSubcategory := ⟨T, (hT : CY T)⟩
  let spec := (schemeDerivedPullbackOplaxMonoidal g').choose_spec
  let h := spec.choose
  let g0 := spec.choose_spec.choose
  let G := CX.lift (CY.ι ⋙ P) h
  letI : G.OplaxMonoidal := g0
  let hδ := (spec.choose_spec.choose_spec).1
  let ftI := (schemeDerivedFlatTensorIso C K T hK hT).hom
  let ftP := (schemeDerivedFlatTensorIso C' (P.obj K) (P.obj T) (h Kf) (h Tf)).hom
  let ftKM := (schemeDerivedFlatTensorIso C' K' T' hK' hT').hom
  let s0 := (HomologicalComplex.singleMapHomologicalComplex F c 0).hom.app M
  let sn := (HomologicalComplex.singleMapHomologicalComplex F c n).hom.app N
  let sMn := (HomologicalComplex.singleMapHomologicalComplex F c n).hom.app (M ⊗ N)
  let δF := Functor.OplaxMonoidal.δ F M N
  let tensorS := HomologicalComplex.tensorHom s0 sn
  let δG := (Functor.OplaxMonoidal.δ G Kf Tf).hom
  let δL := Functor.OplaxMonoidal.δ L[g'] (DerivedCategory.Q.obj K)
    (DerivedCategory.Q.obj T)
  let aK := α[g'].app K
  let aT := α[g'].app T
  let aTens := α[g'].app (HomologicalComplex.tensorObj K T)
  let aMN := α[g'].app S
  let dsc0 := derivedSingleCochainComparison F L[g'] α[g'] 0 M
  let dscN := derivedSingleCochainComparison F L[g'] α[g'] n N
  let dscMN := derivedSingleCochainComparison F L[g'] α[g'] n (M ⊗ N)
  have hstI := schemeDerivedSingleTensorIso_hom_eq C M N n hM hN
  have hstI' := schemeDerivedSingleTensorIso_hom_eq C' (F.obj M) (F.obj N) n hM' hN'
  have hstI_loc : (schemeDerivedSingleTensorIso C M N n hM hN).hom =
      ftI ≫ DerivedCategory.Q.map r.hom := by
    dsimp only [ftI, r, K, T, S, hK, hT]
    exact hstI
  have hstI'_loc :
      (schemeDerivedSingleTensorIso C' (F.obj M) (F.obj N) n hM' hN').hom =
        ftKM ≫ DerivedCategory.Q.map r'.hom := by
    dsimp only [ftKM, r', K', T', hK', hT']
    exact hstI'
  have hdsc0 : dsc0 = aK ≫ DerivedCategory.Q.map s0 := by
    dsimp only [dsc0, aK, s0, F, c, K]
    exact derivedSingleCochainComparison_eq_public (Scheme.Modules.pullback g') L[g'] α[g'] 0 M
  have hdscN : dscN = aT ≫ DerivedCategory.Q.map sn := by
    dsimp only [dscN, aT, sn, F, c, T]
    exact derivedSingleCochainComparison_eq_public (Scheme.Modules.pullback g') L[g'] α[g'] n N
  have hdscMN : dscMN = aMN ≫ DerivedCategory.Q.map sMn := by
    dsimp only [dscMN, aMN, sMn, F, c, S]
    exact derivedSingleCochainComparison_eq_public (Scheme.Modules.pullback g') L[g'] α[g'] n
      (M ⊗ N)
  have hmapδF :
      (DerivedCategory.singleFunctor C'.Modules n).map δF =
        DerivedCategory.Q.map ((CochainComplex.singleFunctor C'.Modules n).map δF) := by
    rw [← DerivedCategory.Q_map_single_map _ n δF]
  have hcoch : P.map r.hom ≫ sMn ≫
        (CochainComplex.singleFunctor C'.Modules n).map δF =
      δG ≫ tensorS ≫ r'.hom := by
    exact schemeDerivedSingleTensorIso_pullback_cochain C C' g' (M := M) (N := N)
      n hM hN h g0 hδ
  have hmaster : δL ≫ (aK ⊗ₘ aT) ≫ ftP =
      L[g'].map ftI ≫ aTens ≫ DerivedCategory.Q.map δG := by
    dsimp only [δL, aK, aT, aTens, ftI, ftP, δG, Kf, Tf, K, T]
    exact schemeDerivedPullback_flatTensorIso g' Kf Tf
  have hnat : (DerivedCategory.Q.map s0 ⊗ₘ DerivedCategory.Q.map sn) ≫ ftKM =
      ftP ≫ DerivedCategory.Q.map tensorS := by
    dsimp only [ftP, ftKM, tensorS, F, c, K, T]
    exact schemeDerivedFlatTensorIso_naturality C' s0 sn (h Kf) (h Tf) hK' hT'
  have hnatα :
      L[g'].map (DerivedCategory.Q.map r.hom) ≫ aMN =
        aTens ≫ DerivedCategory.Q.map (P.map r.hom) := by
    dsimp only [aMN, aTens, S]
    simpa only [Functor.comp_map] using (α[g']).naturality r.hom
  have hαnat :
      L[g'].map (DerivedCategory.Q.map r.hom) ≫ aMN ≫ DerivedCategory.Q.map sMn ≫
          DerivedCategory.Q.map ((CochainComplex.singleFunctor C'.Modules n).map δF) =
        aTens ≫ DerivedCategory.Q.map (P.map r.hom) ≫ DerivedCategory.Q.map sMn ≫
          DerivedCategory.Q.map ((CochainComplex.singleFunctor C'.Modules n).map δF) := by
    rw [← Category.assoc, hnatα, Category.assoc]
  have hQmap :
      DerivedCategory.Q.map (P.map r.hom) ≫ DerivedCategory.Q.map sMn ≫
          DerivedCategory.Q.map ((CochainComplex.singleFunctor C'.Modules n).map δF) =
        DerivedCategory.Q.map (P.map r.hom ≫ sMn ≫
          (CochainComplex.singleFunctor C'.Modules n).map δF) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
  have hLHS_final :
      L[g'].map (schemeDerivedSingleTensorIso C M N n hM hN).hom ≫ dscMN ≫
          (DerivedCategory.singleFunctor C'.Modules n).map δF =
        L[g'].map ftI ≫ aTens ≫ DerivedCategory.Q.map (δG ≫ tensorS ≫ r'.hom) := by
    rw [hstI_loc, hdscMN, hmapδF, Functor.map_comp]
    simp only [Category.assoc]
    rw [hαnat, hQmap, hcoch]
  have hnat_step :
      (DerivedCategory.Q.map s0 ⊗ₘ DerivedCategory.Q.map sn) ≫
          ftKM ≫ DerivedCategory.Q.map r'.hom =
        ftP ≫ DerivedCategory.Q.map tensorS ≫ DerivedCategory.Q.map r'.hom := by
    rw [← Category.assoc, hnat, Category.assoc]
  have hRHS :
      δL ≫ (dsc0 ⊗ₘ dscN) ≫
          (schemeDerivedSingleTensorIso C' (F.obj M) (F.obj N) n hM' hN').hom =
        δL ≫ (aK ⊗ₘ aT) ≫ ftP ≫ DerivedCategory.Q.map tensorS ≫
          DerivedCategory.Q.map r'.hom := by
    rw [hstI'_loc, hdsc0, hdscN, ← MonoidalCategory.tensorHom_comp_tensorHom]
    rw [Category.assoc, hnat_step]
  have hRHS_final :
      δL ≫ (aK ⊗ₘ aT) ≫ ftP ≫ DerivedCategory.Q.map tensorS ≫
          DerivedCategory.Q.map r'.hom =
        L[g'].map ftI ≫ aTens ≫ DerivedCategory.Q.map (δG ≫ tensorS ≫ r'.hom) := by
    calc
      δL ≫ (aK ⊗ₘ aT) ≫ ftP ≫ DerivedCategory.Q.map tensorS ≫
          DerivedCategory.Q.map r'.hom
          = (δL ≫ (aK ⊗ₘ aT) ≫ ftP) ≫
              (DerivedCategory.Q.map tensorS ≫ DerivedCategory.Q.map r'.hom) := by
            simp only [Category.assoc]
      _ = (L[g'].map ftI ≫ aTens ≫ DerivedCategory.Q.map δG) ≫
              (DerivedCategory.Q.map tensorS ≫ DerivedCategory.Q.map r'.hom) := by
            rw [hmaster]
      _ = L[g'].map ftI ≫ aTens ≫ DerivedCategory.Q.map
              (δG ≫ tensorS ≫ r'.hom) := by
            simp only [Category.assoc, Functor.map_comp]
  change L[g'].map (schemeDerivedSingleTensorIso C M N n hM hN).hom ≫
      dscMN ≫ (DerivedCategory.singleFunctor C'.Modules n).map δF =
    δL ≫ (dsc0 ⊗ₘ dscN) ≫
      (schemeDerivedSingleTensorIso C' (F.obj M) (F.obj N) n hM' hN').hom
  rw [hLHS_final, hRHS, hRHS_final]

end HodgeAtoms
