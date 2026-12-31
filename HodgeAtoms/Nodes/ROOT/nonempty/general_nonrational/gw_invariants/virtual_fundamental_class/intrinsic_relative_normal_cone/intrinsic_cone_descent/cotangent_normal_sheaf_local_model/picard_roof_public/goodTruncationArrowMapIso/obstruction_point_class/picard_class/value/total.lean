module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.goodTruncationArrowMapIso.chart_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.slice.obstruction_class
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.slice_total_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.chart.change_of_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.goodTruncationArrowMapIso.obstruction_point_class.picard_class.value
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps.class_of_total

/-!
# The class of a point of the total category through a normal cone chart
-/

public section

set_option autoImplicit false
set_option synthInstance.maxSize 512

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w u' v'

/-- The value of a map of sheaves on the restriction of a section, when its value on the section is the value of a
map from a sheaf on a slice. -/
private theorem value_of_restriction {D : Type w} [SmallCategory D] {K : GrothendieckTopology D} {V : D}
    {F F' : Sheaf K AddCommGrpCat.{w}} {A : Sheaf (K.over V) AddCommGrpCat.{w}} (h : F ⟶ F')
    (Φ : A ⟶ (K.overPullback AddCommGrpCat.{w} V).obj F') {X : D} {W : Over V} (ρ : X ⟶ W.left)
    (c : F.obj.obj (op X)) (c₀ : F.obj.obj (op W.left)) (m : A.obj.obj (op W)) (hc : c = F.obj.map ρ.op c₀)
    (hv : h.hom.app (op W.left) c₀ = Φ.hom.app (op W) m) :
    h.hom.app (op X) c = Φ.hom.app (op (Over.mk (ρ ≫ W.hom)))
      (A.obj.map (Over.homMk ρ : Over.mk (ρ ≫ W.hom) ⟶ W).op m) := by
  subst hc
  refine (ConcreteCategory.congr_hom (h.hom.naturality ρ.op) c₀).trans ?_
  refine (congrArg (F'.obj.map ρ.op) hv).trans ?_
  exact (ConcreteCategory.congr_hom
    (Φ.hom.naturality (Over.homMk ρ : Over.mk (ρ ≫ W.hom) ⟶ W).op) m).symm

set_option backward.isDefEq.respectTransparency false in
/-- Let `φ : A ⟶ L` and `e : P ⟶ A` be maps, where `P` is a complex, and let `s` be a map from the arrow `dFl` of a
chart to an arrow `d'` such that `e ≫ φ`, after the conormal map of the chart and after `s`, is represented on the
chart by a map `f` of complexes. Let `Tt` be a functor to the total category of the derived Picard stack of the dual
of `L` which is isomorphic to a functor `Gt` to the quotient stack of the chart followed by the comparison of the chart.
Then the class of the value of `Tt` at `z`, after the dual of `φ` and the dual of `e`, is the class of a cycle: the
value at the restriction of `m` of the dual of `f` in degree one, where `m` is any section of the dual of the source of
`d'` whose image under the dual of `s` gives the class of the value of `Gt` at `z`. -/
theorem normalChartPicardRoof_picardStackClass_total
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (U : C) (V : D)
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}] [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{w}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ W : Over V, HasWeakSheafify ((K.over V).over W) (Type w)]
    [∀ W : Over V, ((K.over V).over W).WEqualsLocallyBijective (Type w)]
    (R : Sheaf J CommRingCat.{w}) (T : Sheaf K CommRingCat.{w})
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U)))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V)))]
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
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U)]
    [(SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).Additive]
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V)]
    [(SheafOfModules.overFunctor.{w} (ringCatSheaf T) V).Additive]
    [(Sheaf.modulePullback R T v).Additive]
    [(Sheaf.modulePullback (R.over U) (T.over V) vSlice).Additive]
    [(Sheaf.modulePullback R (R.over U) rEt).Additive]
    [(Sheaf.modulePullback T (T.over V) rFl).Additive]
    [∀ W : D, HasWeakSheafify (K.over W) (Type w)]
    [∀ W : D, (K.over W).WEqualsLocallyBijective (Type w)]
    (P : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ)
    {A L : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))} (e : DerivedCategory.Q.obj P ⟶ A)
    (φ : A ⟶ L)
    (Krep : CochainComplex (SheafOfModules.{w} (ringCatSheaf T)) ℤ)
    {M G : SheafOfModules.{w} (ringCatSheaf (T.over V))} (dFl : M ⟶ G)
    {M' G' : SheafOfModules.{w} (ringCatSheaf (T.over V))} {d' : M' ⟶ G'} (s : Arrow.mk dFl ⟶ Arrow.mk d')
    (sEt : Arrow.mk ((Sheaf.moduleDirectImage vSlice).map dFl) ⟶ Arrow.mk ((Sheaf.moduleDirectImage vSlice).map d'))
    (hl : sEt.left = (Sheaf.moduleDirectImage vSlice).map s.left)
    (hr : sEt.right = (Sheaf.moduleDirectImage vSlice).map s.right)
    [HasSheafify K AddCommGrpCat.{w}] [HasSheafify (K.over V) AddCommGrpCat.{w}]
    [HasDerivedCategory.{w} (Sheaf K AddCommGrpCat.{w})] :
    letI := derived_monoidal_structure T
    letI := derived_monoidal_structure (T.over V)
    letI := (derivedSheafMonoidalClosed T).some
    letI := (derivedSheafMonoidalClosed (T.over V)).some
    let overEt := SheafOfModules.overFunctor.{w} (ringCatSheaf R) U
    let overFl : SheafOfModules.{w} (ringCatSheaf T) ⥤ SheafOfModules.{w} (ringCatSheaf (T.over V)) :=
      SheafOfModules.overFunctor.{w} (ringCatSheaf T) V
    let Dglobal : (DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R)))ᵒᵖ ⥤
        DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T)) :=
      (Sheaf.ringedToposTotalLeftPullback R T v).op ⋙ (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
    let restrictEt := overEt.mapDerivedCategory
      (C₁ := SheafOfModules.{w} (ringCatSheaf R))
      (C₂ := SheafOfModules.{w} (ringCatSheaf (R.over U)))
    let cochainEt := NatIso.mapHomologicalComplex restrictionEt (ComplexShape.up ℤ)
    let cochainFl := NatIso.mapHomologicalComplex restrictionFl (ComplexShape.up ℤ)
    let σ := (Sheaf.modulePullbackCompIso v rFl).symm ≪≫
      (Sheaf.modulePullbackTwoIso.{w} (R := R) (S := T.over V) (f := rEt.comp vSlice)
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
    let Pet := (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf (R.over U))) (-1)).obj
      (Arrow.mk ((Sheaf.moduleDirectImage vSlice).map d'))
    let toPet : DerivedCategory.Q.obj ((cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf (R.over U))) (-1)).obj
        (Arrow.mk ((Sheaf.moduleDirectImage vSlice).map dFl))) ⟶ DerivedCategory.Q.obj Pet :=
      DerivedCategory.Q.map ((cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf (R.over U))) (-1)).map
        sEt)
    let dualArrow : Arrow (SheafOfModules.{w} (ringCatSheaf (T.over V))) :=
      Arrow.mk ((MonoidalClosed.internalHom.flip.obj
        (𝟙_ (SheafOfModules.{w} (ringCatSheaf (T.over V))))).map dFl.op)
    let dualArrow' : Arrow (SheafOfModules.{w} (ringCatSheaf (T.over V))) :=
      Arrow.mk ((MonoidalClosed.internalHom.flip.obj
        (𝟙_ (SheafOfModules.{w} (ringCatSheaf (T.over V))))).map d'.op)
    let forget : SheafOfModules.{w} (ringCatSheaf (T.over V)) ⥤ Sheaf (K.over V) AddCommGrpCat.{w} :=
      SheafOfModules.toSheaf (ringCatSheaf (T.over V))
    let forgetGlobal : SheafOfModules.{w} (ringCatSheaf T) ⥤ Sheaf K AddCommGrpCat.{w} :=
      SheafOfModules.toSheaf (ringCatSheaf T)
    let R₁ := K.overPullback AddCommGrpCat.{w} V
    let PD := Fv.obj ((sheafCochainDual R).obj (op P))
    let additiveComplex := (forgetGlobal.mapHomologicalComplex (ComplexShape.up ℤ)).obj Krep
    let PicRestriction := (Over.forget V).op.toPseudofunctor.comp
      (picardStackOfComplex K additiveComplex)
    let ad := forget.mapArrow.obj dualArrow
    let pulledL := (Sheaf.ringedToposTotalLeftPullback R T v).obj L
    let chosenDual : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T)) :=
      (@ihom _ _ _ pulledL ((derivedSheafMonoidalClosedData T).closed pulledL)).obj (𝟙_ _)
    let Dchosen : (DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R)))ᵒᵖ ⥤
        DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T)) :=
      (Sheaf.ringedToposTotalLeftPullback R T v).op ⋙
        (@MonoidalClosed.internalHom _ _ _ (derivedSheafMonoidalClosedData T)).flip.obj (𝟙_ _)
    let pulledA := (Sheaf.ringedToposTotalLeftPullback R T v).obj A
    let dualComparisonA : Dchosen.obj (op A) ≅ Dglobal.obj (op A) := by
      exact ((@ihom.adjunction _ _ _ pulledA
        ((derivedSheafMonoidalClosedData T).closed pulledA)).rightAdjointUniq
          (@ihom.adjunction _ _ _ pulledA
            ((derivedSheafMonoidalClosed T).some.closed pulledA))).app (𝟙_ _)
    ∀ (restrictedLinear : StructureSheafLinearPicardStack (K.over V) (T.over V) PicRestriction)
      (comparison : abelianQuotientStack (K.over V) ad.left ad.right ad.hom ⟶ PicRestriction)
      (chart : NormalChartTransitivityData ((Sheaf.moduleDirectImage vSlice).map dFl)
        (restrictEt.obj L))
      (_ : normalChartPicardRoof U V R T v rEt rFl vSlice square restrictionEt restrictionFl L Krep
        dFl dualArrow restrictedLinear comparison chart),
      ∃ (Ξ : TwoTermDualData (R.over U) (T.over V) vSlice d'),
        ∀ (f : PU ⟶ Pet)
          (_ : (overEt.mapDerivedCategoryFactors
              (C₂ := SheafOfModules.{w} (ringCatSheaf (R.over U)))).hom.app P ≫
                DerivedCategory.Q.map f = restrictEt.map (e ≫ φ) ≫ chart.conormalMap ≫ toPet)
          (_ : IsIso (ψ ≫ pullbackCochainDualComparison (R.over U) (T.over V) vSlice PU))
          (Z : SheafOfModules.{w} (ringCatSheaf T)) (x : Z ⟶ PD.X 1) (hx : x ≫ PD.d 1 2 = 0)
          (_ : IsIso x),
          ∃ β₁ : dualArrow'.right ⟶ overFl.obj Z,
            β₁ ≫ overFl.map x ≫ (ψ ≫ pullbackCochainDualComparison (R.over U) (T.over V) vSlice PU).f 1 =
              doubleInclusion dualArrow' ≫ Ξ.dualIso.inv.f 1 ≫
                ((sheafCochainDual (T.over V)).map (Fs.map f ≫ Ξ.counitChain).op).f 1 ∧
            ∀ (sg : overFl ⋙ forget ≅ forgetGlobal ⋙ R₁) (_ : ∀ M, sg.hom.app M = 𝟙 _)
              {Pic PicA : Pseudofunctor (LocallyDiscrete Dᵒᵖ) Cat}
        {Dg : @CochainComplex (Sheaf K AddCommGrpCat.{w}) _
          (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf K AddCommGrpCat.{w})).toPreadditive) ℤ _ _ → PicardStackDiagram Dᵒᵖ}
        {h : ∀ N, (Dg N).Transition}
        {maps : PicardStackDiagram.LocalizedMaps Dg h
          (DerivedCategory.Q (C := Sheaf K AddCommGrpCat.{w})).obj}
        {chain : ∀ {N N'}, (N ⟶ N') → (Dg N).Hom (Dg N') (h N) (h N')}
        (_ : IsDerivedPicardAssignment K
          (transportedGoodTruncationArrow (A := Sheaf K AddCommGrpCat.{w})
            (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf K AddCommGrpCat.{w})).toPreadditive))
          DerivedCategory.Q Dg h (@maps) (@chain))
        {Dg' : @CochainComplex (Sheaf K AddCommGrpCat.{w}) _
          (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf K AddCommGrpCat.{w})).toPreadditive) ℤ _ _ → PicardStackDiagram Dᵒᵖ}
        {h' : ∀ N, (Dg' N).Transition}
        {maps' : PicardStackDiagram.LocalizedMaps Dg' h'
          (DerivedCategory.Q (C := Sheaf K AddCommGrpCat.{w})).obj}
        {chain' : ∀ {N N'}, (N ⟶ N') → (Dg' N).Hom (Dg' N') (h' N) (h' N')}
        (_ : IsDerivedPicardAssignment K
          (transportedGoodTruncationArrow (A := Sheaf K AddCommGrpCat.{w})
            (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf K AddCommGrpCat.{w})).toPreadditive))
          DerivedCategory.Q Dg' h' (@maps') (@chain'))
        (_ : Pic = (PicardStackDiagram.ofArrow K
          ((transportedGoodTruncationArrow (A := Sheaf K AddCommGrpCat.{w})
            (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf K AddCommGrpCat.{w})).toPreadditive)).obj
              (DerivedCategory.Q.objPreimage (forgetGlobal.mapDerivedCategory.obj chosenDual)))).diagram)
        (hA : PicA = (PicardStackDiagram.ofArrow K
          ((transportedGoodTruncationArrow (A := Sheaf K AddCommGrpCat.{w})
            (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf K AddCommGrpCat.{w})).toPreadditive)).obj
              (DerivedCategory.Q.objPreimage (forgetGlobal.mapDerivedCategory.obj (Dchosen.obj (op A)))))).diagram)
        (hRep : Krep = (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf T))).objPreimage chosenDual)
        (α : picardStackOfComplex K additiveComplex ⟶ Pic)
        (_ : HEq α (maps ((forgetGlobal.mapDerivedCategoryFactors.symm.app Krep) ≪≫
          forgetGlobal.mapDerivedCategory.mapIso
            (eqToIso (congrArg (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf T))).obj hRep) ≪≫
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
            ((forget.map (dualArrowMap (T.over V) s).right).hom.app (op (Gt.obj z).base) m)),
        ((DerivedCategory.homologyFunctor (Sheaf K AddCommGrpCat.{w}) 1).map
            (forgetGlobal.mapDerivedCategory.map (dualComparisonA.hom ≫ Dglobal.map e.op))).hom.app
              (op (Tt.obj z).base)
          (derivedPicardStackClass (forgetGlobal.mapDerivedCategory.obj (Dchosen.obj (op A))) hA (Tt.obj z).base
            ((α'.app ⟨op (Tt.obj z).base⟩).toFunctor.obj (Tt.obj z).fiber)) =
          (forget.map β₁ ≫ sg.hom.app Z ≫
            R₁.map (derivedCycleClass
                ((forgetGlobal.mapHomologicalComplex (ComplexShape.up ℤ)).obj PD)
                (forgetGlobal.map x) (map_cycle_d forgetGlobal PD x hx) ≫
              (DerivedCategory.homologyFunctor (Sheaf K AddCommGrpCat.{w}) 1).map
                (forgetGlobal.mapDerivedCategoryFactors.inv.app PD ≫
                  forgetGlobal.mapDerivedCategory.map (pullbackDualRealization R T v P)))).hom.app
                    (op (Over.mk (ρ ≫ (Gt.obj z).base.hom)))
                      ((forget.obj dualArrow'.right).obj.map
                        (Over.homMk ρ : Over.mk (ρ ≫ (Gt.obj z).base.hom) ⟶ (Gt.obj z).base).op m) := by
  refine fun restrictedLinear comparison chart hroof => ?_
  refine Exists.imp (fun Ξ H => ?_) (normalChartPicardRoof_picardStackClass_value U V R T v rEt rFl vSlice square
    restrictionEt restrictionFl P e φ Krep dFl s sEt hl hr restrictedLinear comparison chart hroof)
  refine fun f hf ht Z x hx hx' => ?_
  refine (H f hf ht Z x hx hx').imp (fun β₁ hβ => ⟨hβ.1, ?_⟩)
  refine fun sg hsg Pic PicA Dg h maps chain hAssign Dg' h' maps' chain' hAssign' hP hA hRep
    α hα α' hα' Zc _ Tt Gt N z ρ hρ m hm => ?_
  exact value_of_restriction _ _ ρ _ _ m
    (derivedPicardStackClass_of_slice_iso _ hA comparison α α' N z ρ hρ)
    (hβ.2 sg hsg (Gt.obj z).base (Gt.obj z).fiber m hm hAssign hAssign' hP hA hRep α hα α' hα')

end HodgeAtoms.Stack
