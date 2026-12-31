module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.goodTruncationArrowMapIso.obstruction_point_class.picard_class.value.total
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.slice.boundary.section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.slice.boundary.locally
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.slice.chart_dual_comparison.lift

/-!
# When the class of a cone point is the class of a given section
-/

public section

set_option autoImplicit false
set_option synthInstance.maxSize 512

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans BigOperators

namespace HodgeAtoms.Stack

universe u u' v'

/-- The value of a composite whose middle map is the identity on the section. -/
private theorem value_of_middle {D : Type (u + 1)} [SmallCategory D] {K : GrothendieckTopology D} {V : D}
    {F F' : Sheaf K AddCommGrpCat.{u + 1}} {A A' : Sheaf (K.over V) AddCommGrpCat.{u + 1}} (b : A ⟶ A')
    (i : A' ⟶ (K.overPullback AddCommGrpCat.{u + 1} V).obj F) (Φ : F ⟶ F') (W : Over V) (m : A.obj.obj (op W))
    (c : F.obj.obj (op W.left)) (hc : i.hom.app (op W) (b.hom.app (op W) m) = c) :
    (b ≫ i ≫ (K.overPullback AddCommGrpCat.{u + 1} V).map Φ).hom.app (op W) m = Φ.hom.app (op W.left) c := by
  subst hc
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- In the situation of the class of a point of a normal cone chart, let `c` be a class which the dual of `e` sends to the
class of a section `t` of the pullback of the dual of the term of `P` in degree minus one. Then the class of the image of the
point is `c` exactly when, locally, minus the sum of the products of the values of `m` on the image `g` of a frame with
the pullbacks of the dual frame differs from `t` by the image of a section of the pullback of the dual of the term of `P` in
degree zero. -/
theorem normalChartPicardRoof_picardStackClass_eq_iff
    {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (U : C) (V : D)
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasWeakSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{u + 1}] [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{u + 1}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [∀ W : Over V, HasWeakSheafify ((K.over V).over W) (Type (u + 1))]
    [∀ W : Over V, ((K.over V).over W).WEqualsLocallyBijective (Type (u + 1))]
    (R : Sheaf J CommRingCat.{u + 1}) (T : Sheaf K CommRingCat.{u + 1})
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf T))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (R.over U)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (T.over V)))]
    (v : Sheaf.RingedToposMorphism R T)
    (rEt : Sheaf.RingedToposMorphism R (R.over U))
    (rFl : Sheaf.RingedToposMorphism T (T.over V))
    (vSlice : Sheaf.RingedToposMorphism (R.over U) (T.over V))
    (square : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp rEt vSlice) (Sheaf.RingedToposMorphism.comp v rFl))
    (restrictionEt : Sheaf.modulePullback R (R.over U) rEt ≅
      SheafOfModules.overFunctor (ringCatSheaf R) U)
    (restrictionFl : Sheaf.modulePullback T (T.over V) rFl ≅
      SheafOfModules.overFunctor (ringCatSheaf T) V)
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{u + 1} (ringCatSheaf R) U)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{u + 1} (ringCatSheaf R) U)]
    [(SheafOfModules.overFunctor.{u + 1} (ringCatSheaf R) U).Additive]
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{u + 1} (ringCatSheaf T) V)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{u + 1} (ringCatSheaf T) V)]
    [(SheafOfModules.overFunctor.{u + 1} (ringCatSheaf T) V).Additive]
    [(Sheaf.modulePullback R T v).Additive]
    [(Sheaf.modulePullback (R.over U) (T.over V) vSlice).Additive]
    [(Sheaf.modulePullback R (R.over U) rEt).Additive]
    [(Sheaf.modulePullback T (T.over V) rFl).Additive]
    [∀ W : D, HasWeakSheafify (K.over W) (Type (u + 1))]
    [∀ W : D, (K.over W).WEqualsLocallyBijective (Type (u + 1))]
    (P : CochainComplex (SheafOfModules.{u + 1} (ringCatSheaf R)) ℤ)
    {A L : DerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R))} (e : DerivedCategory.Q.obj P ⟶ A)
    (φ : A ⟶ L)
    (Krep : CochainComplex (SheafOfModules.{u + 1} (ringCatSheaf T)) ℤ)
    {M G : SheafOfModules.{u + 1} (ringCatSheaf (T.over V))} (dFl : M ⟶ G)
    {M' G' : SheafOfModules.{u + 1} (ringCatSheaf (T.over V))} {d' : M' ⟶ G'} (s : Arrow.mk dFl ⟶ Arrow.mk d')
    (sEt : Arrow.mk ((Sheaf.moduleDirectImage vSlice).map dFl) ⟶ Arrow.mk ((Sheaf.moduleDirectImage vSlice).map d'))
    (hl : sEt.left = (Sheaf.moduleDirectImage vSlice).map s.left)
    (hr : sEt.right = (Sheaf.moduleDirectImage vSlice).map s.right)
    [HasSheafify K AddCommGrpCat.{u + 1}] [HasSheafify (K.over V) AddCommGrpCat.{u + 1}]
    [HasDerivedCategory.{u + 1} (Sheaf K AddCommGrpCat.{u + 1})]
    (eEt : rEt.geometric.L ≅ J.overPullback (Type (u + 1)) U)
    (eFl : rFl.geometric.L ≅ K.overPullback (Type (u + 1)) V)
    (hEt : isNormalizedSliceRestriction R U rEt eEt restrictionEt)
    (hFl : isNormalizedSliceRestriction T V rFl eFl restrictionFl) (he : IsIso e)
    (hreal : IsIso (pullbackDualRealization R T v P))
    (hdual : IsIso (chartDualComparison U V R T v rEt rFl vSlice square restrictionEt restrictionFl (P.X (-1)))) :
    letI := derived_monoidal_structure T
    letI := derived_monoidal_structure (T.over V)
    letI := (derivedSheafMonoidalClosed T).some
    letI := (derivedSheafMonoidalClosed (T.over V)).some
    let overEt := SheafOfModules.overFunctor.{u + 1} (ringCatSheaf R) U
    let overFl : SheafOfModules.{u + 1} (ringCatSheaf T) ⥤ SheafOfModules.{u + 1} (ringCatSheaf (T.over V)) :=
      SheafOfModules.overFunctor.{u + 1} (ringCatSheaf T) V
    let Dglobal : (DerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R)))ᵒᵖ ⥤
        DerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf T)) :=
      (Sheaf.ringedToposTotalLeftPullback R T v).op ⋙ (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
    let restrictEt := overEt.mapDerivedCategory
      (C₁ := SheafOfModules.{u + 1} (ringCatSheaf R))
      (C₂ := SheafOfModules.{u + 1} (ringCatSheaf (R.over U)))
    let cochainEt := NatIso.mapHomologicalComplex restrictionEt (ComplexShape.up ℤ)
    let cochainFl := NatIso.mapHomologicalComplex restrictionFl (ComplexShape.up ℤ)
    let σ := (Sheaf.modulePullbackCompIso v rFl).symm ≪≫
      (Sheaf.modulePullbackTwoIso.{u + 1} (R := R) (S := T.over V) (f := rEt.comp vSlice)
        (f' := v.comp rFl) square).symm ≪≫ Sheaf.modulePullbackCompIso rEt vSlice
    let Fv := (Sheaf.modulePullback R T v).mapHomologicalComplex (ComplexShape.up ℤ)
    let Fs := (Sheaf.modulePullback (R.over U) (T.over V) vSlice).mapHomologicalComplex
      (ComplexShape.up ℤ)
    let PU := (overEt.mapHomologicalComplex (ComplexShape.up ℤ)).obj P
    let ψ : (overFl.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (Fv.obj ((sheafCochainDual R).obj (op P))) ⟶ Fs.obj ((sheafCochainDual (R.over U)).obj (op PU)) :=
      cochainFl.inv.app (Fv.obj ((sheafCochainDual R).obj (op P))) ≫
        (mapCochainSquare σ.hom).app ((sheafCochainDual R).obj (op P)) ≫
          Fs.map (pullbackCochainDualComparison R (R.over U) rEt P) ≫
            Fs.map ((sheafCochainDual (R.over U)).map (cochainEt.app P).inv.op)
    let Pet := (cochainDoubleFunctor (SheafOfModules.{u + 1} (ringCatSheaf (R.over U))) (-1)).obj
      (Arrow.mk ((Sheaf.moduleDirectImage vSlice).map d'))
    let toPet : DerivedCategory.Q.obj ((cochainDoubleFunctor (SheafOfModules.{u + 1} (ringCatSheaf (R.over U))) (-1)).obj
        (Arrow.mk ((Sheaf.moduleDirectImage vSlice).map dFl))) ⟶ DerivedCategory.Q.obj Pet :=
      DerivedCategory.Q.map ((cochainDoubleFunctor (SheafOfModules.{u + 1} (ringCatSheaf (R.over U))) (-1)).map
        sEt)
    let dualArrow : Arrow (SheafOfModules.{u + 1} (ringCatSheaf (T.over V))) :=
      Arrow.mk ((MonoidalClosed.internalHom.flip.obj
        (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf (T.over V))))).map dFl.op)
    let dualArrow' : Arrow (SheafOfModules.{u + 1} (ringCatSheaf (T.over V))) :=
      Arrow.mk ((MonoidalClosed.internalHom.flip.obj
        (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf (T.over V))))).map d'.op)
    let forget : SheafOfModules.{u + 1} (ringCatSheaf (T.over V)) ⥤ Sheaf (K.over V) AddCommGrpCat.{u + 1} :=
      SheafOfModules.toSheaf (ringCatSheaf (T.over V))
    let forgetGlobal : SheafOfModules.{u + 1} (ringCatSheaf T) ⥤ Sheaf K AddCommGrpCat.{u + 1} :=
      SheafOfModules.toSheaf (ringCatSheaf T)
    let R₁ := K.overPullback AddCommGrpCat.{u + 1} V
    let PD := Fv.obj ((sheafCochainDual R).obj (op P))
    let additiveComplex := (forgetGlobal.mapHomologicalComplex (ComplexShape.up ℤ)).obj Krep
    let PicRestriction := (Over.forget V).op.toPseudofunctor.comp
      (picardStackOfComplex K additiveComplex)
    let ad := forget.mapArrow.obj dualArrow
    let pulledL := (Sheaf.ringedToposTotalLeftPullback R T v).obj L
    let chosenDual : DerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf T)) :=
      (@ihom _ _ _ pulledL ((derivedSheafMonoidalClosedData T).closed pulledL)).obj (𝟙_ _)
    let Dchosen : (DerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R)))ᵒᵖ ⥤
        DerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf T)) :=
      (Sheaf.ringedToposTotalLeftPullback R T v).op ⋙
        (@MonoidalClosed.internalHom _ _ _ (derivedSheafMonoidalClosedData T)).flip.obj (𝟙_ _)
    let pulledA := (Sheaf.ringedToposTotalLeftPullback R T v).obj A
    let dualComparisonA : Dchosen.obj (op A) ≅ Dglobal.obj (op A) := by
      exact ((@ihom.adjunction _ _ _ pulledA
        ((derivedSheafMonoidalClosedData T).closed pulledA)).rightAdjointUniq
          (@ihom.adjunction _ _ _ pulledA
            ((derivedSheafMonoidalClosed T).some.closed pulledA))).app (𝟙_ _)
    let dualR := MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf R)))
    let x : (Sheaf.modulePullback R T v).obj (dualR.obj (op (P.X (-1)))) ⟶ PD.X 1 :=
      (Sheaf.modulePullback R T v).map (CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) 1 :
        ((sheafCochainDual R).obj (op P)).X 1 ≅ dualR.obj (op (P.X (-1)))).inv
    ∀ (hx : x ≫ PD.d 1 2 = 0) (restrictedLinear : StructureSheafLinearPicardStack (K.over V) (T.over V) PicRestriction)
      (comparison : abelianQuotientStack (K.over V) ad.left ad.right ad.hom ⟶ PicRestriction)
      (chart : NormalChartTransitivityData ((Sheaf.moduleDirectImage vSlice).map dFl)
        (restrictEt.obj L))
      (_ : normalChartPicardRoof U V R T v rEt rFl vSlice square restrictionEt restrictionFl L Krep
        dFl dualArrow restrictedLinear comparison chart)
        (f : PU ⟶ Pet)
          (_ : (overEt.mapDerivedCategoryFactors
              (C₂ := SheafOfModules.{u + 1} (ringCatSheaf (R.over U)))).hom.app P ≫
                DerivedCategory.Q.map f = restrictEt.map (e ≫ φ) ≫ chart.conormalMap ≫ toPet)
          (_ : IsIso (ψ ≫ pullbackCochainDualComparison (R.over U) (T.over V) vSlice PU))
        (g : overEt.obj (P.X (-1)) ⟶ (Sheaf.moduleDirectImage vSlice).obj M')
        (_ : f.f (-1) ≫ (HomologicalComplex.doubleXIso₀ ((Sheaf.moduleDirectImage vSlice).map d')
          (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)).hom = g)
        (sg : overFl ⋙ forget ≅ forgetGlobal ⋙ R₁) (_ : ∀ M, sg.hom.app M = 𝟙 _)
              {Pic PicA : Pseudofunctor (LocallyDiscrete Dᵒᵖ) Cat}
        {Dg : @CochainComplex (Sheaf K AddCommGrpCat.{u + 1}) _
          (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf K AddCommGrpCat.{u + 1})).toPreadditive) ℤ _ _ → PicardStackDiagram Dᵒᵖ}
        {h : ∀ N, (Dg N).Transition}
        {maps : PicardStackDiagram.LocalizedMaps Dg h
          (DerivedCategory.Q (C := Sheaf K AddCommGrpCat.{u + 1})).obj}
        {chain : ∀ {N N'}, (N ⟶ N') → (Dg N).Hom (Dg N') (h N) (h N')}
        (_ : IsDerivedPicardAssignment K
          (transportedGoodTruncationArrow (A := Sheaf K AddCommGrpCat.{u + 1})
            (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf K AddCommGrpCat.{u + 1})).toPreadditive))
          DerivedCategory.Q Dg h (@maps) (@chain))
        {Dg' : @CochainComplex (Sheaf K AddCommGrpCat.{u + 1}) _
          (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf K AddCommGrpCat.{u + 1})).toPreadditive) ℤ _ _ → PicardStackDiagram Dᵒᵖ}
        {h' : ∀ N, (Dg' N).Transition}
        {maps' : PicardStackDiagram.LocalizedMaps Dg' h'
          (DerivedCategory.Q (C := Sheaf K AddCommGrpCat.{u + 1})).obj}
        {chain' : ∀ {N N'}, (N ⟶ N') → (Dg' N).Hom (Dg' N') (h' N) (h' N')}
        (_ : IsDerivedPicardAssignment K
          (transportedGoodTruncationArrow (A := Sheaf K AddCommGrpCat.{u + 1})
            (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf K AddCommGrpCat.{u + 1})).toPreadditive))
          DerivedCategory.Q Dg' h' (@maps') (@chain'))
        (_ : Pic = (PicardStackDiagram.ofArrow K
          ((transportedGoodTruncationArrow (A := Sheaf K AddCommGrpCat.{u + 1})
            (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf K AddCommGrpCat.{u + 1})).toPreadditive)).obj
              (DerivedCategory.Q.objPreimage (forgetGlobal.mapDerivedCategory.obj chosenDual)))).diagram)
        (hA : PicA = (PicardStackDiagram.ofArrow K
          ((transportedGoodTruncationArrow (A := Sheaf K AddCommGrpCat.{u + 1})
            (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf K AddCommGrpCat.{u + 1})).toPreadditive)).obj
              (DerivedCategory.Q.objPreimage (forgetGlobal.mapDerivedCategory.obj (Dchosen.obj (op A)))))).diagram)
        (hRep : Krep = (DerivedCategory.Q (C := SheafOfModules.{u + 1} (ringCatSheaf T))).objPreimage chosenDual)
        (α : picardStackOfComplex K additiveComplex ⟶ Pic)
        (_ : HEq α (maps ((forgetGlobal.mapDerivedCategoryFactors.symm.app Krep) ≪≫
          forgetGlobal.mapDerivedCategory.mapIso
            (eqToIso (congrArg (DerivedCategory.Q (C := SheafOfModules.{u + 1} (ringCatSheaf T))).obj hRep) ≪≫
              DerivedCategory.Q.objObjPreimageIso chosenDual) ≪≫
          (DerivedCategory.Q.objObjPreimageIso (forgetGlobal.mapDerivedCategory.obj chosenDual)).symm).hom).toStrongTrans)
        (α' : Pic ⟶ PicA)
        (_ : HEq α' (maps' ((DerivedCategory.Q.objObjPreimageIso (forgetGlobal.mapDerivedCategory.obj chosenDual)).hom ≫
          forgetGlobal.mapDerivedCategory.map (Dchosen.map φ.op) ≫
            (DerivedCategory.Q.objObjPreimageIso (forgetGlobal.mapDerivedCategory.obj (Dchosen.obj (op A)))).inv)).toStrongTrans)
        {Zc : Type u'} [Category.{v'} Zc] {Tt : Zc ⥤ Pic.CoGrothendieck}
        {Gt : Zc ⥤ (abelianQuotientStack (K.over V) ad.left ad.right ad.hom).CoGrothendieck}
        (N : Tt ≅ Gt ⋙ Pseudofunctor.CoGrothendieck.map comparison ⋙
          (sliceTotalComparison (picardStackOfComplex K additiveComplex) V ⋙
            CostructuredArrow.proj (Pseudofunctor.CoGrothendieck.forget (picardStackOfComplex K additiveComplex)) V) ⋙
              Pseudofunctor.CoGrothendieck.map α) (z : Zc)
        (ρ : (Tt.obj z).base ⟶ (Gt.obj z).base.left) (_ : ρ = (N.hom.app z).base)
        (m : (forget.obj dualArrow'.right).obj.obj (op (Gt.obj z).base))
        (_ : quotientObjectClass (Gt.obj z).base
            (show sliceQuotientObjects (K.over V) ad.left ad.right ad.hom (Gt.obj z).base from (Gt.obj z).fiber) =
          (cokernel.π (forget.map dualArrow.hom)).hom.app (op (Gt.obj z).base)
            ((forget.map (dualArrowMap (T.over V) s).right).hom.app (op (Gt.obj z).base) m))
        (c : ((DerivedCategory.homologyFunctor (Sheaf K AddCommGrpCat.{u + 1}) 1).obj
          (forgetGlobal.mapDerivedCategory.obj (Dchosen.obj (op A)))).obj.obj (op (Tt.obj z).base))
        (t : ((Sheaf.modulePullback R T v).obj (dualR.obj (op (P.X (-1))))).val.obj (op (Tt.obj z).base))
        (_ : ((DerivedCategory.homologyFunctor (Sheaf K AddCommGrpCat.{u + 1}) 1).map
            (forgetGlobal.mapDerivedCategory.map (dualComparisonA.hom ≫ Dglobal.map e.op))).hom.app
              (op (Tt.obj z).base) c =
          (derivedCycleClass ((forgetGlobal.mapHomologicalComplex (ComplexShape.up ℤ)).obj PD)
              (forgetGlobal.map x) (map_cycle_d forgetGlobal PD x hx) ≫
            (DerivedCategory.homologyFunctor (Sheaf K AddCommGrpCat.{u + 1}) 1).map
              (forgetGlobal.mapDerivedCategoryFactors.inv.app PD ≫
                forgetGlobal.mapDerivedCategory.map (pullbackDualRealization R T v P))).hom.app
                  (op (Tt.obj z).base) t)
        {I : Type*} [Fintype I] (ι : I → (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf (R.over U))) ⟶ overEt.obj (P.X (-1))))
        (π : I → (overEt.obj (P.X (-1)) ⟶ 𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf (R.over U)))))
        (_ : ∑ i, π i ≫ ι i = 𝟙 _) {B : Over U}
        (p : (v.geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj B.left))).obj.obj
          (op (Tt.obj z).base))
        (q : (vSlice.geometric.L.obj ((presheafToSheaf (J.over U) (Type (u + 1))).obj (yoneda.obj B))).obj.obj
          (op (Over.mk (ρ ≫ (Gt.obj z).base.hom) : Over V)))
        (_ : ChartPointsMatch U V R T v rEt rFl vSlice square eEt eFl p q)
        (y : I → (SheafOfModules.dual (P.X (-1))).val.obj (op B.left))
        (_ : ∀ i k, evaluateSheafDualSection R (P.X (-1)) B.left
            ((ι k).val.app (op B) (1 : (ringCatSheaf (R.over U)).obj.obj (op B))) (y i) =
          (π i).val.app (op B) ((ι k).val.app (op B) (1 : (ringCatSheaf (R.over U)).obj.obj (op B)))),
        derivedPicardStackClass (forgetGlobal.mapDerivedCategory.obj (Dchosen.obj (op A))) hA (Tt.obj z).base
            ((α'.app ⟨op (Tt.obj z).base⟩).toFunctor.obj (Tt.obj z).fiber) = c ↔
          ∃ S ∈ K (Tt.obj z).base, ∀ ⦃W' : D⦄ (r : W' ⟶ (Tt.obj z).base), S r →
            ∃ a : ((Sheaf.modulePullback R T v).obj (dualR.obj (op (P.X 0)))).val.obj (op W'),
              ((Sheaf.modulePullback R T v).map ((pre (P.d (-1) 0)).app
                (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf R))))).val.app (op W') a =
              ((Sheaf.modulePullback R T v).obj (dualR.obj (op (P.X (-1))))).val.map r.op
                ((show ((Sheaf.modulePullback R T v).obj (dualR.obj (op (P.X (-1))))).val.obj (op (Tt.obj z).base) from
                  ∑ i, (-evaluateSheafDualSection (T.over V) M' (Over.mk (ρ ≫ (Gt.obj z).base.hom) : Over V)
                    (evaluateDirectImageSection (F := (SheafOfModules.toSheaf (ringCatSheaf (T.over V)) ⋙
                        sheafCompose (K.over V) (CategoryTheory.forget AddCommGrpCat.{u + 1})).obj M')
                      vSlice.geometric q ((g.val.app (op B)).hom
                        ((ι i).val.app (op B) (1 : (ringCatSheaf (R.over U)).obj.obj (op B)))))
                    ((forget.obj dualArrow'.right).obj.map (Over.homMk ρ : Over.mk (ρ ≫ (Gt.obj z).base.hom) ⟶ (Gt.obj z).base).op m)) •
                  (show (overFl.obj ((Sheaf.modulePullback R T v).obj (dualR.obj (op (P.X (-1)))))).val.obj (op (Over.mk (ρ ≫ (Gt.obj z).base.hom) : Over V)) from
                    modulePullbackPointValue v (SheafOfModules.dual (P.X (-1))) p (y i))) - t) := by
  refine fun hx restrictedLinear comparison chart hroof => ?_
  refine fun f hf ht g hg sg hsg Pic PicA Dg h maps chain hAssign Dg' h' maps' chain' hAssign' hP hA hRep
    α hα α' hα' Zc _ Tt Gt N z ρ hρ m hm c t hc I _ ι π hι B p q hpq y hy => ?_
  refine (normalChartPicardRoof_picardStackClass_total U V R T v rEt rFl vSlice square restrictionEt restrictionFl P e φ
    Krep dFl s sEt hl hr restrictedLinear comparison chart hroof).elim fun Ξ H => ?_
  refine (H f hf ht _ _ hx inferInstance).elim fun β₁ hβ => ?_
  have h₁ := lift_comp_chartDualComparison U V R T v rEt rFl vSlice square restrictionEt restrictionFl P d' Ξ f β₁
    hβ.1
  have hS := app_eq_sum_dualSections U V R T v rEt rFl vSlice square restrictionEt restrictionFl eEt eFl hEt hFl
    (P.X (-1)) g β₁ (hg ▸ h₁) hdual ι π hι p q hpq y hy ((SheafOfModules.dual M').val.map (Over.homMk ρ : Over.mk (ρ ≫ (Gt.obj z).base.hom) ⟶ (Gt.obj z).base).op m)
  refine homologyClass_eq_iff_locally_pulledDual R T v P hx _ inferInstance (pullbackDualRealization R T v P) hreal
    (Tt.obj z).base ?_ hc
  refine (hβ.2 sg hsg hAssign hAssign' hP hA hRep α hα α' hα' N z ρ hρ m hm).trans ?_
  refine value_of_middle _ _ _ _ _ _ ?_
  exact (ConcreteCategory.congr_hom (congrArg (fun k => k.hom.app (op (Over.mk (ρ ≫ (Gt.obj z).base.hom) : Over V)))
    (hsg ((Sheaf.modulePullback R T v).obj ((MonoidalClosed.internalHom.flip.obj
      (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf R)))).obj (op (P.X (-1))))))) _).trans hS

end HodgeAtoms.Stack
