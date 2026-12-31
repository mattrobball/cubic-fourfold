module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedMonoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.schemeDerivedPullbackOplaxMonoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeSingleIsFlatKFlat

public noncomputable section

open CategoryTheory AlgebraicGeometry HomologicalComplex MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

attribute [local instance] HasDerivedCategory.standard

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

/-- The inverse-oriented cochain-level compatibility between the single-row tensor
comparison and the oplax-monoidal structure of pullback of flat-term K-flat complexes. -/
theorem schemeDerivedSingleTensorIso_pullback_cochain_inv (C C' : Scheme.{0}) (g' : C' ⟶ C)
    {M N : C.Modules} (n : ℤ) (hM : _root_.Flat C.sheaf M) (hN : _root_.Flat C.sheaf N) :
    let AY := SheafOfModules.{0} (ringCatSheaf C.sheaf)
    let AX := SheafOfModules.{0} (ringCatSheaf C'.sheaf)
    let c := ComplexShape.up ℤ
    let F : AY ⥤ AX := Scheme.Modules.pullback g'
    letI : F.PreservesZeroMorphisms :=
      (inferInstance : (Scheme.Modules.pullback g').PreservesZeroMorphisms)
    letI : F.OplaxMonoidal := Scheme.Modules.pullbackOplaxMonoidal g'
    let P : CochainComplex AY ℤ ⥤ CochainComplex AX ℤ :=
      F.mapHomologicalComplex c
    let CY := (SchemeFlatCochain.sourceData C.sheaf).flatKFlat
    let CX := (SchemeFlatCochain.sourceData C'.sheaf).flatKFlat
    letI : MonoidalCategory (CochainComplex AY ℤ) :=
      (SchemeFlatCochain.sourceData C.sheaf).monoidal
    letI : MonoidalCategory (CochainComplex AX ℤ) :=
      (SchemeFlatCochain.sourceData C'.sheaf).monoidal
    letI : CY.IsMonoidal := flat_kflat_monoidal_closure C.sheaf
    letI : CX.IsMonoidal := flat_kflat_monoidal_closure C'.sheaf
    ∀ (h : ∀ K : CY.FullSubcategory, CX (P.obj K.obj))
      (g0 : (CX.lift (CY.ι ⋙ P) h).OplaxMonoidal)
      (hδ : ∀ (K M : CY.FullSubcategory) (p q n : ℤ) (hpq : p + q = n),
        F.map (HomologicalComplex.ιTensorObj K.obj M.obj p q n hpq) ≫
          (Functor.OplaxMonoidal.δ (CX.lift (CY.ι ⋙ P) h) K M).hom.f n =
        Functor.OplaxMonoidal.δ F (K.obj.X p) (M.obj.X q) ≫
          HomologicalComplex.ιTensorObj ((CX.lift (CY.ι ⋙ P) h).obj K).obj
            ((CX.lift (CY.ι ⋙ P) h).obj M).obj p q n hpq),
      let K : CochainComplex C.Modules ℤ :=
        (CochainComplex.singleFunctor C.Modules 0).obj M
      let T : CochainComplex C.Modules ℤ :=
        (CochainComplex.singleFunctor C.Modules n).obj N
      let r : HomologicalComplex.tensorObj K T ≅
          (CochainComplex.singleFunctor C.Modules n).obj (M ⊗ N) :=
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
      let G := CX.lift (CY.ι ⋙ P) h
      letI : G.OplaxMonoidal := g0
      let Kf : CY.FullSubcategory := ⟨K, (schemeSingleIsFlatKFlat C M 0 hM : CY K)⟩
      let Tf : CY.FullSubcategory := ⟨T, (schemeSingleIsFlatKFlat C N n hN : CY T)⟩
      let s0 := (HomologicalComplex.singleMapHomologicalComplex F c 0).hom.app M
      let sn := (HomologicalComplex.singleMapHomologicalComplex F c n).hom.app N
      let sMn := (HomologicalComplex.singleMapHomologicalComplex F c n).hom.app (M ⊗ N)
      let δF := Functor.OplaxMonoidal.δ F M N
      let δG := (Functor.OplaxMonoidal.δ G Kf Tf).hom
      let tensorS := HomologicalComplex.tensorHom s0 sn
      let u0 := (HomologicalComplex.singleObjXSelf c 0 M).inv
      let un := (HomologicalComplex.singleObjXSelf c n N).inv
      let u0' := (HomologicalComplex.singleObjXSelf c 0 (F.obj M)).inv
      let un' := (HomologicalComplex.singleObjXSelf c n (F.obj N)).inv
      let v := (HomologicalComplex.singleObjXSelf c n (M ⊗ N)).hom
      let v' := (HomologicalComplex.singleObjXSelf c n (F.obj M ⊗ F.obj N)).hom
      let ιKT := HomologicalComplex.ιTensorObj K T 0 n n (zero_add n)
      let ιK'T' := HomologicalComplex.ιTensorObj K' T' 0 n n (zero_add n)
      sMn ≫ (CochainComplex.singleFunctor C'.Modules n).map δF ≫ r'.inv =
        P.map r.inv ≫ δG ≫ tensorS := by
  intro AY AX c F P CY CX h g0 hδ K T r K' T' r' G Kf Tf
    s0 sn sMn δF δG tensorS u0 un u0' un' v v' ιKT ιK'T'
  letI : F.PreservesZeroMorphisms :=
    (inferInstance : (Scheme.Modules.pullback g').PreservesZeroMorphisms)
  letI : F.OplaxMonoidal := Scheme.Modules.pullbackOplaxMonoidal g'
  letI : MonoidalCategory (CochainComplex AY ℤ) :=
    (SchemeFlatCochain.sourceData C.sheaf).monoidal
  letI : MonoidalCategory (CochainComplex AX ℤ) :=
    (SchemeFlatCochain.sourceData C'.sheaf).monoidal
  letI : CY.IsMonoidal := flat_kflat_monoidal_closure C.sheaf
  letI : CX.IsMonoidal := flat_kflat_monoidal_closure C'.sheaf
  letI : G.OplaxMonoidal := g0
  have hr_inv : r.inv.f n = v ≫ (u0 ⊗ₘ un) ≫ ιKT := by
    dsimp only [r, Iso.trans_inv, Iso.app_inv, HomologicalComplex.comp_f]
    rw [HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
      Functor.mapBifunctorSingleRowZeroNatIso_inv_app_f, Category.assoc,
      tensorHom_def', Category.assoc]
    rfl
  have hr'_inv : r'.inv.f n = v' ≫ (u0' ⊗ₘ un') ≫ ιK'T' := by
    dsimp only [r', Iso.trans_inv, Iso.app_inv, HomologicalComplex.comp_f]
    rw [HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
      Functor.mapBifunctorSingleRowZeroNatIso_inv_app_f, Category.assoc,
      tensorHom_def', Category.assoc]
    rfl
  have hc0 : F.map u0 ≫ s0.f 0 = u0' := by
    dsimp only [u0, s0, u0']
    rw [HomologicalComplex.singleMapHomologicalComplex_hom_app_self, ← Category.assoc,
      ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  have hcn : F.map un ≫ sn.f n = un' := by
    dsimp only [un, sn, un']
    rw [HomologicalComplex.singleMapHomologicalComplex_hom_app_self, ← Category.assoc,
      ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : i = n
  · subst i
    have hL : (sMn ≫ (CochainComplex.singleFunctor C'.Modules n).map δF ≫ r'.inv).f n =
        F.map v ≫ δF ≫ (u0' ⊗ₘ un') ≫ ιK'T' := by
      simp only [HomologicalComplex.comp_f]
      dsimp only [sMn]
      rw [HomologicalComplex.singleMapHomologicalComplex_hom_app_self]
      change F.map v ≫ (HomologicalComplex.singleObjXSelf c n (F.obj (M ⊗ N))).inv ≫
          ((HomologicalComplex.single C'.Modules c n).map δF).f n ≫ (r'.inv).f n = _
      rw [HomologicalComplex.single_map_f_self, hr'_inv]
      dsimp only [v']
      simp only [Category.assoc]
      simp only [Iso.inv_hom_id_assoc]
    have hR : (P.map r.inv ≫ δG ≫ tensorS).f n =
        F.map v ≫ δF ≫ (u0' ⊗ₘ un') ≫ ιK'T' := by
      simp only [HomologicalComplex.comp_f]
      change F.map (r.inv.f n) ≫ δG.f n ≫ tensorS.f n = _
      rw [hr_inv]
      simp only [Functor.map_comp, Category.assoc]
      have hδKT :
          F.map ιKT ≫ δG.f n =
            Functor.OplaxMonoidal.δ F (K.X 0) (T.X n) ≫
              HomologicalComplex.ιTensorObj (P.obj K) (P.obj T) 0 n n (zero_add n) :=
        hδ Kf Tf 0 n n (zero_add n)
      have hstep :
          F.map ιKT ≫ δG.f n ≫ tensorS.f n =
            Functor.OplaxMonoidal.δ F (K.X 0) (T.X n) ≫
              HomologicalComplex.ιTensorObj (P.obj K) (P.obj T) 0 n n (zero_add n) ≫
              tensorS.f n := by
        rw [← Category.assoc, hδKT]
        simp only [Category.assoc]
      rw [hstep]
      have hT :
          HomologicalComplex.ιTensorObj (P.obj K) (P.obj T) 0 n n (zero_add n) ≫
              tensorS.f n = (s0.f 0 ⊗ₘ sn.f n) ≫ ιK'T' := by
        dsimp only [tensorS, ιK'T']
        exact HomologicalComplex.ι_tensorHom s0 sn 0 n n (zero_add n)
      rw [hT]
      have hstep2 :
          F.map (u0 ⊗ₘ un) ≫ Functor.OplaxMonoidal.δ F (K.X 0) (T.X n) ≫
              (s0.f 0 ⊗ₘ sn.f n) ≫ ιK'T' =
            δF ≫ (F.map u0 ⊗ₘ F.map un) ≫ (s0.f 0 ⊗ₘ sn.f n) ≫ ιK'T' := by
        rw [← Category.assoc, ← Functor.OplaxMonoidal.δ_natural F u0 un]
        simp only [Category.assoc]
        rfl
      rw [hstep2]
      have hstep3 :
          (F.map u0 ⊗ₘ F.map un) ≫ (s0.f 0 ⊗ₘ sn.f n) ≫ ιK'T' =
            ((F.map u0 ≫ s0.f 0) ⊗ₘ (F.map un ≫ sn.f n)) ≫ ιK'T' := by
        rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]
      rw [hstep3, hc0, hcn]
    rw [hL, hR]
  · have hz : Limits.IsZero
        ((P.obj ((CochainComplex.singleFunctor C.Modules n).obj (M ⊗ N))).X i) :=
      F.map_isZero (HomologicalComplex.isZero_single_obj_X c n (M ⊗ N) i hi)
    exact hz.eq_of_src _ _

/-- The cochain-level compatibility between the single-row tensor comparison and the
oplax-monoidal structure of pullback of flat-term K-flat complexes. -/
theorem schemeDerivedSingleTensorIso_pullback_cochain (C C' : Scheme.{0}) (g' : C' ⟶ C)
    {M N : C.Modules} (n : ℤ) (hM : _root_.Flat C.sheaf M) (hN : _root_.Flat C.sheaf N) :
    let AY := SheafOfModules.{0} (ringCatSheaf C.sheaf)
    let AX := SheafOfModules.{0} (ringCatSheaf C'.sheaf)
    let c := ComplexShape.up ℤ
    let F : AY ⥤ AX := Scheme.Modules.pullback g'
    letI : F.PreservesZeroMorphisms :=
      (inferInstance : (Scheme.Modules.pullback g').PreservesZeroMorphisms)
    letI : F.OplaxMonoidal := Scheme.Modules.pullbackOplaxMonoidal g'
    let P : CochainComplex AY ℤ ⥤ CochainComplex AX ℤ :=
      F.mapHomologicalComplex c
    let CY := (SchemeFlatCochain.sourceData C.sheaf).flatKFlat
    let CX := (SchemeFlatCochain.sourceData C'.sheaf).flatKFlat
    letI : MonoidalCategory (CochainComplex AY ℤ) :=
      (SchemeFlatCochain.sourceData C.sheaf).monoidal
    letI : MonoidalCategory (CochainComplex AX ℤ) :=
      (SchemeFlatCochain.sourceData C'.sheaf).monoidal
    letI : CY.IsMonoidal := flat_kflat_monoidal_closure C.sheaf
    letI : CX.IsMonoidal := flat_kflat_monoidal_closure C'.sheaf
    ∀ (h : ∀ K : CY.FullSubcategory, CX (P.obj K.obj))
      (g0 : (CX.lift (CY.ι ⋙ P) h).OplaxMonoidal)
      (hδ : ∀ (K M : CY.FullSubcategory) (p q n : ℤ) (hpq : p + q = n),
        F.map (HomologicalComplex.ιTensorObj K.obj M.obj p q n hpq) ≫
          (Functor.OplaxMonoidal.δ (CX.lift (CY.ι ⋙ P) h) K M).hom.f n =
        Functor.OplaxMonoidal.δ F (K.obj.X p) (M.obj.X q) ≫
          HomologicalComplex.ιTensorObj ((CX.lift (CY.ι ⋙ P) h).obj K).obj
            ((CX.lift (CY.ι ⋙ P) h).obj M).obj p q n hpq),
      let K : CochainComplex C.Modules ℤ :=
        (CochainComplex.singleFunctor C.Modules 0).obj M
      let T : CochainComplex C.Modules ℤ :=
        (CochainComplex.singleFunctor C.Modules n).obj N
      let r : HomologicalComplex.tensorObj K T ≅
          (CochainComplex.singleFunctor C.Modules n).obj (M ⊗ N) :=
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
      let G := CX.lift (CY.ι ⋙ P) h
      letI : G.OplaxMonoidal := g0
      let Kf : CY.FullSubcategory := ⟨K, (schemeSingleIsFlatKFlat C M 0 hM : CY K)⟩
      let Tf : CY.FullSubcategory := ⟨T, (schemeSingleIsFlatKFlat C N n hN : CY T)⟩
      let s0 := (HomologicalComplex.singleMapHomologicalComplex F c 0).hom.app M
      let sn := (HomologicalComplex.singleMapHomologicalComplex F c n).hom.app N
      let sMn := (HomologicalComplex.singleMapHomologicalComplex F c n).hom.app (M ⊗ N)
      let δF := Functor.OplaxMonoidal.δ F M N
      let δG := (Functor.OplaxMonoidal.δ G Kf Tf).hom
      let tensorS := HomologicalComplex.tensorHom s0 sn
      let u0 := (HomologicalComplex.singleObjXSelf c 0 M).inv
      let un := (HomologicalComplex.singleObjXSelf c n N).inv
      let u0' := (HomologicalComplex.singleObjXSelf c 0 (F.obj M)).inv
      let un' := (HomologicalComplex.singleObjXSelf c n (F.obj N)).inv
      let v := (HomologicalComplex.singleObjXSelf c n (M ⊗ N)).hom
      let v' := (HomologicalComplex.singleObjXSelf c n (F.obj M ⊗ F.obj N)).hom
      let ιKT := HomologicalComplex.ιTensorObj K T 0 n n (zero_add n)
      let ιK'T' := HomologicalComplex.ιTensorObj K' T' 0 n n (zero_add n)
      P.map r.hom ≫ sMn ≫ (CochainComplex.singleFunctor C'.Modules n).map δF =
        δG ≫ tensorS ≫ r'.hom := by
  intro AY AX c F P CY CX h g0 hδ K T r K' T' r' G Kf Tf
    s0 sn sMn δF δG tensorS u0 un u0' un' v v' ιKT ιK'T'
  have hinv : sMn ≫ (CochainComplex.singleFunctor C'.Modules n).map δF ≫ r'.inv =
      P.map r.inv ≫ δG ≫ tensorS :=
    schemeDerivedSingleTensorIso_pullback_cochain_inv C C' g' (M := M) (N := N)
      n hM hN h g0 hδ
  let Z := P.map r.hom ≫ sMn ≫ (CochainComplex.singleFunctor C'.Modules n).map δF
  let Y0 := δG ≫ tensorS
  change Z = Y0 ≫ r'.hom
  have hZ : Z ≫ r'.inv = Y0 := by
    dsimp only [Z, Y0]
    simp only [Category.assoc]
    rw [hinv]
    rw [← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  calc
    Z = (Z ≫ r'.inv) ≫ r'.hom := by
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = Y0 ≫ r'.hom := congrArg (fun t => t ≫ r'.hom) hZ

end HodgeAtoms
