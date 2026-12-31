module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.existsMatchingMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.goodTruncationArrowMapIso

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory
namespace HodgeAtoms.Stack.CotangentLocal

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

universe w

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The matching condition for the Picard comparison of a chart, at two equal objects of the
flat site and for data that are equal there. -/
theorem existsMatchingMap_roof_transport {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} (U : C) {V V' : D} (hV : V = V')
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [∀ V : D, (K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ V : D, HasWeakSheafify (K.over V) AddCommGrpCat.{w}]
    [∀ V : D, (K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ (V : D) (W : Over V), HasWeakSheafify ((K.over V).over W) (Type w)]
    [∀ (V : D) (W : Over V), ((K.over V).over W).WEqualsLocallyBijective (Type w)]
    {R : Sheaf J CommRingCat.{w}} {T : Sheaf K CommRingCat.{w}}
    {_ : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))}
    {_ : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))}
    {_ : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U)))}
    {iV : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V)))}
    {iV' : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V')))}
    (hi : HEq iV iV')
    {v : Sheaf.RingedToposMorphism R T} {rEt : Sheaf.RingedToposMorphism R (R.over U)}
    {rFl : Sheaf.RingedToposMorphism T (T.over V)} {rFl' : Sheaf.RingedToposMorphism T (T.over V')}
    (hrFl : HEq rFl rFl')
    {vS : Sheaf.RingedToposMorphism (R.over U) (T.over V)}
    {vS' : Sheaf.RingedToposMorphism (R.over U) (T.over V')} (hvS : HEq vS vS')
    {square : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp rEt vS) (Sheaf.RingedToposMorphism.comp v rFl)}
    {square' : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp rEt vS') (Sheaf.RingedToposMorphism.comp v rFl')}
    (hsquare : HEq square square')
    {restrictionEt : Sheaf.modulePullback R (R.over U) rEt ≅
      SheafOfModules.overFunctor (ringCatSheaf R) U}
    {restrictionFl : Sheaf.modulePullback T (T.over V) rFl ≅
      SheafOfModules.overFunctor (ringCatSheaf T) V}
    {restrictionFl' : Sheaf.modulePullback T (T.over V') rFl' ≅
      SheafOfModules.overFunctor (ringCatSheaf T) V'}
    (hrestrictionFl : HEq restrictionFl restrictionFl')
    {_ : PreservesFiniteLimits (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U)}
    {_ : PreservesFiniteColimits (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U)}
    {_ : (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).Additive}
    {_ : PreservesFiniteLimits (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V)}
    {_ : PreservesFiniteColimits (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V)}
    {_ : (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V).Additive}
    {_ : PreservesFiniteLimits (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V')}
    {_ : PreservesFiniteColimits (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V')}
    {_ : (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V').Additive}
    {L : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))}
    {Krep : CochainComplex (SheafOfModules.{w} (ringCatSheaf T)) ℤ}
    {M G : SheafOfModules.{w} (ringCatSheaf (T.over V))} {δ : M ⟶ G}
    {M' G' : SheafOfModules.{w} (ringCatSheaf (T.over V'))} {δ' : M' ⟶ G'}
    (hM : HEq M M') (hG : HEq G G') (hδ : HEq δ δ')
    {A : Arrow (SheafOfModules.{w} (ringCatSheaf (T.over V)))}
    {A' : Arrow (SheafOfModules.{w} (ringCatSheaf (T.over V')))} (hA : HEq A A') :
    let Pic := picardStackOfComplex K (((SheafOfModules.toSheaf (ringCatSheaf T)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj Krep)
    ∀ {lin : StructureSheafLinearPicardStack (K.over V) (T.over V) ((Over.forget V).op.toPseudofunctor.comp Pic)}
      {lin' : StructureSheafLinearPicardStack (K.over V') (T.over V') ((Over.forget V').op.toPseudofunctor.comp Pic)}
      (_ : HEq lin lin')
      {cmp : (abelianQuotientStack (K.over V)
        ((SheafOfModules.toSheaf (ringCatSheaf (T.over V))).mapArrow.obj A).left
        ((SheafOfModules.toSheaf (ringCatSheaf (T.over V))).mapArrow.obj A).right
        ((SheafOfModules.toSheaf (ringCatSheaf (T.over V))).mapArrow.obj A).hom ⟶
          (Over.forget V).op.toPseudofunctor.comp Pic)}
      {cmp' : (abelianQuotientStack (K.over V')
        ((SheafOfModules.toSheaf (ringCatSheaf (T.over V'))).mapArrow.obj A').left
        ((SheafOfModules.toSheaf (ringCatSheaf (T.over V'))).mapArrow.obj A').right
        ((SheafOfModules.toSheaf (ringCatSheaf (T.over V'))).mapArrow.obj A').hom ⟶
          (Over.forget V').op.toPseudofunctor.comp Pic)}
      (_ : HEq cmp cmp')
      {ChartMap ChartMap' : Type w} (_ : ChartMap = ChartMap')
      {norm : ChartMap → Prop} {norm' : ChartMap' → Prop} (_ : HEq norm norm'),
      NormalChartTransitivityData.existsMatchingMap
        (normalChartPicardRoof U V R T v rEt rFl vS square restrictionEt restrictionFl L Krep
          δ A lin cmp) norm →
      NormalChartTransitivityData.existsMatchingMap
        (normalChartPicardRoof U V' R T v rEt rFl' vS' square' restrictionEt restrictionFl' L Krep
          δ' A' lin' cmp') norm' := by
  subst hV
  cases hi
  cases hrFl
  cases hvS
  cases hsquare
  cases hrestrictionFl
  cases hM
  cases hG
  cases hδ
  cases hA
  refine fun hlin _ _ hcmp _ _ hC _ _ hn => ?_
  cases hlin
  cases hcmp
  cases hC
  cases hn
  exact id

end HodgeAtoms.Stack.CotangentLocal
