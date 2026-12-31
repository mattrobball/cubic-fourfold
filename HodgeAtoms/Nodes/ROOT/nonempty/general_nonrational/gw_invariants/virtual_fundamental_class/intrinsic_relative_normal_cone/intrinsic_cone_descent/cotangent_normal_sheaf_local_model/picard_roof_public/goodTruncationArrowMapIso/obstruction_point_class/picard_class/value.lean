module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.goodTruncationArrowMapIso.chart_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.slice.obstruction_class
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.chart.change_of_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.goodTruncationArrowMapIso.obstruction_point_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.goodTruncationArrowMapIso.obstruction_point_class.picard_class.value.dual_value
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow.chart_class.change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.slice.obstruction.change

/-!
# The class of a point of a normal cone chart as the class of a cycle
-/

public section

set_option autoImplicit false
set_option synthInstance.maxSize 512

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w

/-- A lift of a map of complexes in degree one, followed by a further map. -/
private theorem lift_comp_degree_one {A : Type*} [Category* A] [HasZeroMorphisms A]
    {X Y Z W : CochainComplex A ℤ} (i : X ⟶ Y) (β : Y ⟶ Z) (t : Z ⟶ W) (g : Y ⟶ W) (hβ : β ≫ t = g)
    {M N : A} (j : M ⟶ X.X 1) (β₁ : M ⟶ N) (x : N ⟶ Z.X 1) (h : β₁ ≫ x = j ≫ (i ≫ β).f 1) :
    β₁ ≫ x ≫ t.f 1 = j ≫ i.f 1 ≫ g.f 1 := by
  subst hβ
  rw [← Category.assoc, h, HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc,
    Category.assoc]

/-- Lifts of a map of complexes along an isomorphism of complexes and along an isomorphism in degree one. -/
private theorem exists_lift_degree_one {A : Type*} [Category* A] [HasZeroMorphisms A]
    {X Y Z W : CochainComplex A ℤ} (i : X ⟶ Y) (t : Z ⟶ W) (g : Y ⟶ W) (ht : IsIso t)
    {M N : A} (j : M ⟶ X.X 1) (x : N ⟶ Z.X 1) (hx : IsIso x) :
    ∃ (β : Y ⟶ Z) (β₁ : M ⟶ N), β ≫ t = g ∧ β₁ ≫ x = j ≫ (i ≫ β).f 1 ∧
      β₁ ≫ x ≫ t.f 1 = j ≫ i.f 1 ≫ g.f 1 := by
  have h : (g ≫ inv t) ≫ t = g := by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  refine ⟨g ≫ inv t, (j ≫ (i ≫ g ≫ inv t).f 1) ≫ inv x, h, ?_, ?_⟩
  · rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  · refine lift_comp_degree_one i (g ≫ inv t) t g h j _ x ?_
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- The value of a map which is defined globally, on the value of a map of sheaves on a slice at the image of a
section. -/
private theorem chart_value_of_eq {D : Type w} [SmallCategory D] {K : GrothendieckTopology D} {V : D}
    {F F' : Sheaf K AddCommGrpCat.{w}} {A B Q : Sheaf (K.over V) AddCommGrpCat.{w}}
    (a : A ⟶ B) (q : B ⟶ Q) (Θ : Q ⟶ (K.overPullback AddCommGrpCat.{w} V).obj F) (m : F ⟶ F')
    (g : A ⟶ (K.overPullback AddCommGrpCat.{w} V).obj F')
    (h : a ≫ (q ≫ Θ) ≫ (K.overPullback AddCommGrpCat.{w} V).map m = g) (W : Over V) (c : Q.obj.obj (op W))
    (z : A.obj.obj (op W)) (hc : c = q.hom.app (op W) (a.hom.app (op W) z)) :
    m.hom.app (op W.left) (Θ.hom.app (op W) c) = g.hom.app (op W) z := by
  subst h hc
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Let `φ : A ⟶ L` and `e : P ⟶ A` be maps, where `P` is a complex, and let `s` be a map from the arrow `dFl` of a
chart to an arrow `d'` with direct image `sEt` such that `e ≫ φ`, after the conormal map of the chart and after `s`, is represented on the
chart by a map `f` of complexes. Assume that the comparison of the restricted dual of `P` with the dual of the
restriction of `P` is an isomorphism. Then `f` has a dual map `β₁` in degree one, and the class in the derived Picard
stack of the dual of `A` of an object of the quotient stack of the chart is, after the dual of `e`, the class of the
cycle `β₁ m`, where `m` is any section of the dual of the source of `d'` whose image under the dual of `s` gives the
class of the object. -/
theorem normalChartPicardRoof_picardStackClass_value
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
              (W : Over V) (y : sliceQuotientObjects (K.over V) ad.left ad.right ad.hom W)
              (m : (forget.obj dualArrow'.right).obj.obj (op W))
              (_ : quotientObjectClass W y = (cokernel.π (forget.map dualArrow.hom)).hom.app (op W)
                ((forget.map (dualArrowMap (T.over V) s).right).hom.app (op W) m))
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
            (DerivedCategory.Q.objObjPreimageIso (forgetGlobal.mapDerivedCategory.obj (Dchosen.obj (op A)))).inv)).toStrongTrans),
        ((DerivedCategory.homologyFunctor (Sheaf K AddCommGrpCat.{w}) 1).map
            (forgetGlobal.mapDerivedCategory.map (dualComparisonA.hom ≫ Dglobal.map e.op))).hom.app (op W.left)
          (derivedPicardStackClass (forgetGlobal.mapDerivedCategory.obj (Dchosen.obj (op A))) hA W.left
            ((α'.app ⟨op W.left⟩).toFunctor.obj ((α.app ⟨op W.left⟩).toFunctor.obj
              (show sliceQuotientObjects K ((goodTruncationArrow _).obj additiveComplex).left
                  ((goodTruncationArrow _).obj additiveComplex).right
                  ((goodTruncationArrow _).obj additiveComplex).hom W.left from
                (comparison.app ⟨op W⟩).toFunctor.obj y)))) =
          (forget.map β₁ ≫ sg.hom.app Z ≫
            R₁.map (derivedCycleClass
                ((forgetGlobal.mapHomologicalComplex (ComplexShape.up ℤ)).obj PD)
                (forgetGlobal.map x) (map_cycle_d forgetGlobal PD x hx) ≫
              (DerivedCategory.homologyFunctor (Sheaf K AddCommGrpCat.{w}) 1).map
                (forgetGlobal.mapDerivedCategoryFactors.inv.app PD ≫
                  forgetGlobal.mapDerivedCategory.map (pullbackDualRealization R T v P)))).hom.app
                    (op W) m := by
  refine fun restrictedLinear comparison chart hroof => ?_
  refine (normalChartPicardRoof_exists_dualMap U V R T v rEt rFl vSlice square restrictionEt restrictionFl L
    Krep dFl restrictedLinear comparison chart hroof).elim (fun _ h₁ => ?_)
  refine h₁.elim (fun restriction h₂ => ?_)
  refine h₂.elim (fun θ h₃ => ?_)
  refine Exists.imp (fun Ξ H => ?_) (isSignedTwoTermDualMap_obstruction_change U V R T v rEt rFl vSlice square
    restrictionEt restrictionFl dFl s sEt hl hr P (e ≫ φ) restriction h₃.1 θ h₃.2.1)
  refine fun f hf ht Z x hx hx' => ?_
  refine (exists_lift_degree_one Ξ.dualIso.inv _ ((sheafCochainDual (T.over V)).map
      (((Sheaf.modulePullback (R.over U) (T.over V) vSlice).mapHomologicalComplex
        (ComplexShape.up ℤ)).map f ≫ Ξ.counitChain).op) ht
    (doubleInclusion (Arrow.mk ((MonoidalClosed.internalHom.flip.obj
      (𝟙_ (SheafOfModules.{w} (ringCatSheaf (T.over V))))).map d'.op)))
    ((SheafOfModules.overFunctor.{w} (ringCatSheaf T) V).map x) inferInstance).elim (fun β hβ' => ?_)
  refine hβ'.elim (fun β₁ hβ'' => ?_)
  refine ⟨β₁, hβ''.2.2, ?_⟩
  refine fun sg hsg W y m hm Pic PicA Dg h maps chain hAssign Dg' h' maps' chain' hAssign' hP hA hRep
    α hα α' hα' => ?_
  refine (exists_chart_class_desc_change (A := SheafOfModules.{w} (ringCatSheaf T))
    (B := SheafOfModules.{w} (ringCatSheaf (T.over V))) (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V)
    (SheafOfModules.toSheaf (ringCatSheaf (T.over V))) (SheafOfModules.toSheaf (ringCatSheaf T))
    (K.overPullback AddCommGrpCat.{w} V) sg _ _ (pullbackDualRealization R T v P) (dualArrowMap (T.over V) s) _
    (Ξ.dualIso.inv ≫ β) (H _ f hf β hβ''.1) x hx β₁ hβ''.2.1).elim (fun Θ hΘ => ?_)
  refine (derivedPicardStackClass_of_dual_value R T v e φ Krep hAssign hAssign' hP hA hRep α hα α' hα' W.left _
    (Θ.hom.app (op W) (quotientObjectClass W y)) (fun γ _ hγ => h₃.2.2 sg hsg γ hγ Θ hΘ.1 W y)).trans ?_
  exact chart_value_of_eq _ _ _ _ _ hΘ.2 W _ m hm

end HodgeAtoms.Stack
