module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartSliceRoofWitness

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory
namespace HodgeAtoms.Stack.CotangentLocal

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem ChartSliceRoofWitness.existsMatchingRoof
    {C D : Type 1} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (U : C) (V : D)
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasWeakSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasWeakSheafify K AddCommGrpCat.{1}] [K.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{1}] [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasSheafify (K.over V) AddCommGrpCat.{1}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [∀ W : Over V, HasWeakSheafify ((K.over V).over W) (Type 1)]
    [∀ W : Over V, ((K.over V).over W).WEqualsLocallyBijective (Type 1)]
    [∀ W : D, HasWeakSheafify (K.over W) (Type 1)]
    [∀ W : D, (K.over W).WEqualsLocallyBijective (Type 1)]
    (R : Sheaf J CommRingCat.{1}) (T : Sheaf K CommRingCat.{1})
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf T))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (R.over U)))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (T.over V)))]
    (v : Sheaf.RingedToposMorphism R T)
    (rEt : Sheaf.RingedToposMorphism R (R.over U))
    (rFl : Sheaf.RingedToposMorphism T (T.over V))
    (vSlice : Sheaf.RingedToposMorphism (R.over U) (T.over V))
    (square : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp rEt vSlice) (Sheaf.RingedToposMorphism.comp v rFl))
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{1} (ringCatSheaf R) U)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{1} (ringCatSheaf R) U)]
    [(SheafOfModules.overFunctor.{1} (ringCatSheaf R) U).Additive]
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{1} (ringCatSheaf T) V)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{1} (ringCatSheaf T) V)]
    [(SheafOfModules.overFunctor.{1} (ringCatSheaf T) V).Additive]
    (L : DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R)))
    (Krep : CochainComplex (SheafOfModules.{1} (ringCatSheaf T)) ℤ)
    {M G : SheafOfModules.{1} (ringCatSheaf (T.over V))} (dFl : M ⟶ G)
    (eEt : rEt.geometric.L ≅ J.overPullback (Type 1) U)
    (eFl : rFl.geometric.L ≅ K.overPullback (Type 1) V)
    (chart :
    let EtU := SheafOfModules.{1} (ringCatSheaf (R.over U))
    let res := (SheafOfModules.overFunctor.{1} (ringCatSheaf R) U).mapDerivedCategory (C₁ := SheafOfModules.{1} (ringCatSheaf R)) (C₂ := EtU)
    let LU := res.obj L
    let dEt := (Sheaf.moduleDirectImage vSlice).map dFl
    NormalChartTransitivityData dEt LU)
    (s :
    let FlU := SheafOfModules.{1} (ringCatSheaf (T.over V))
    let dual := Arrow.mk ((MonoidalClosed.internalHom.flip.obj (𝟙_ FlU)).map
      (@Quiver.Hom.op FlU (@ReflQuiver.toQuiver FlU (@catToReflQuiver FlU
        SheafOfModules.instCategory)) M G dFl))
    let W := SheafOfModules.toSheaf (ringCatSheaf T)
    let trunc := (goodTruncationArrow _).obj Krep
    let t := W.mapArrow.obj trunc
    let ad := (SheafOfModules.toSheaf (ringCatSheaf (T.over V))).mapArrow.obj dual
    let Qchart := abelianQuotientStack (K.over V) ad.left ad.right ad.hom
    Qchart ⟶ (Over.forget V).op.toPseudofunctor.comp
        (abelianQuotientStack K t.left t.right t.hom))
    (h : ChartSliceRoofWitness U V R T v rEt rFl vSlice square L Krep dFl eEt eFl chart s) :
    let FlU := SheafOfModules.{1} (ringCatSheaf (T.over V))
    let dual := Arrow.mk ((MonoidalClosed.internalHom.flip.obj (𝟙_ FlU)).map
      (@Quiver.Hom.op FlU (@CategoryStruct.toQuiver FlU (@Category.toCategoryStruct FlU
        SheafOfModules.instCategory)) M G dFl))
    let W := SheafOfModules.toSheaf (ringCatSheaf T)
    let additiveK := (W.mapHomologicalComplex (ComplexShape.up ℤ)).obj Krep
    let Pchart := (Over.forget V).op.toPseudofunctor.comp (picardStackOfComplex K additiveK)
    let trunc := (goodTruncationArrow _).obj Krep
    let t := W.mapArrow.obj trunc
    let ad := (SheafOfModules.toSheaf (ringCatSheaf (T.over V))).mapArrow.obj dual
    let Qchart := abelianQuotientStack (K.over V) ad.left ad.right ad.hom
    ∃ s' : Qchart ⟶ (Over.forget V).op.toPseudofunctor.comp
        (abelianQuotientStack K t.left t.right t.hom), HEq s' s ∧
    ∃ (restrictionEt : Sheaf.modulePullback R (R.over U) rEt ≅
      SheafOfModules.overFunctor (ringCatSheaf R) U)
    (restrictionFl : Sheaf.modulePullback T (T.over V) rFl ≅
      SheafOfModules.overFunctor (ringCatSheaf T) V),
      isNormalizedSliceRestriction R U rEt eEt restrictionEt ∧
      isNormalizedSliceRestriction T V rFl eFl restrictionFl ∧
      ∀ (g : (PicardStackDiagram.ofArrow K t).Hom
        (PicardStackDiagram.ofArrow K ((goodTruncationArrow _).obj additiveK))
        (quotientPicardRestriction K _) (quotientPicardRestriction K _))
      (g' : abelianQuotientStack K t.left t.right t.hom ⟶ picardStackOfComplex K additiveK),
      IsAdditiveQuotientPushforward K (goodTruncationArrowMapIso W Krep).hom g →
      HEq g' g.toStrongTrans →
      ∃ (restrictedLinear : StructureSheafLinearPicardStack (K.over V) (T.over V) Pchart)
        (cmp : Qchart ⟶ Pchart),
      Nonempty (cmp ≅ s' ≫ (Over.forget V).op.toPseudofunctor.whiskerLeft g') ∧
      normalChartPicardRoof U V R T v rEt rFl vSlice square restrictionEt restrictionFl
        L Krep dFl dual restrictedLinear cmp chart ∧
      isNormalChartSliceComparison U V R T v rEt rFl vSlice square restrictionEt restrictionFl
        L Krep dFl dual s' chart := by
  exact ⟨s, HEq.rfl, h.witness⟩

end HodgeAtoms.Stack.CotangentLocal
