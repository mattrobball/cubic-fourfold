module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.conormal_end_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change.api

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack.CotangentLocal
universe u
set_option backward.isDefEq.respectTransparency false

/-- For a ringed square the base change on kernel classes intertwines the two
closed projections transported from arbitrary presentations. -/
theorem exists_ringedClosedProjection
    {C D E E' : Type (u+1)} [SmallCategory C] [SmallCategory D] [SmallCategory E] [SmallCategory E']
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {T : GrothendieckTopology E} {T' : GrothendieckTopology E'}
    {R : Sheaf T CommRingCat.{u+1}} {R' : Sheaf T' CommRingCat.{u+1}}
    {B : Sheaf J CommRingCat.{u+1}} {B' : Sheaf K CommRingCat.{u+1}}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    (i : RingedToposMorphism R B) (i' : RingedToposMorphism R' B')
    (r : RingedToposMorphism R R') (g : RingedToposMorphism B B')
    (sq : RingedToposMorphism.Iso (i.comp g) (r.comp i'))
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B'))]
    {L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf B))}
    {L' : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf B'))}
    (l : DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u+1} i.structureMap) ≅ L)
    (l' : DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u+1} i'.structureMap) ≅ L')
    {M : SheafOfModules.{u + 1} (ringCatSheaf B)} {M' : SheafOfModules.{u + 1} (ringCatSheaf B')}
    {closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj L ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧}
    {closed' : (DerivedCategory.TStructure.t.truncGE (-1)).obj L' ≅
      ((DerivedCategory.singleFunctor _ 0).obj M')⟦(1 : ℤ)⟧}
    {e : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u+1} i.structureMap)) ≅
      ((DerivedCategory.singleFunctor _ 0).obj (cotangentKernelInQuotientRing.{u+1} i.structureMap))⟦(1 : ℤ)⟧}
    {e' : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u+1} i'.structureMap)) ≅
      ((DerivedCategory.singleFunctor _ 0).obj (cotangentKernelInQuotientRing.{u+1} i'.structureMap))⟦(1 : ℤ)⟧}
    (he : isCotangentConormalTruncation.{u+1} i.structureMap e) (he' : isCotangentConormalTruncation.{u+1} i'.structureMap e')
    (m : cotangentKernelInQuotientRing.{u+1} i.structureMap ≅ M) (m' : cotangentKernelInQuotientRing.{u+1} i'.structureMap ≅ M')
    (hclosed : closed.hom = (DerivedCategory.TStructure.t.truncGE (-1)).map l.inv ≫
      e.hom ≫ ((DerivedCategory.singleFunctor _ 0).map m.hom)⟦(1 : ℤ)⟧')
    (hclosed' : closed'.hom = (DerivedCategory.TStructure.t.truncGE (-1)).map l'.inv ≫
      e'.hom ≫ ((DerivedCategory.singleFunctor _ 0).map m'.hom)⟦(1 : ℤ)⟧') :
    let a := (RingedToposMorphism.squareBaseRingMap.{u+1} i i' r g sq).1
    let F := (DerivedCategory.TStructure.t (C := SheafOfModules.{u+1} (ringCatSheaf B))).truncGE (-1)
    let F' := (DerivedCategory.TStructure.t (C := SheafOfModules.{u+1} (ringCatSheaf B'))).truncGE (-1)
    ∃ c : (modulePullback.{u+1} B B' g).obj (cotangentKernelInQuotientRing.{u+1} i.structureMap) ⟶
        cotangentKernelInQuotientRing.{u+1} i'.structureMap,
      (∀ (V : C) (U : D) (p : (g.geometric.L.obj
          ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
        (s : (cotangentKernelInSourceRing.{u+1} i.structureMap).val.obj (op V))
        (s' : (cotangentKernelInSourceRing.{u+1} i'.structureMap).val.obj (op U)),
        cotangentKernelSectionValue i'.structureMap s' =
            cotangentPulledBackRingSections g.geometric a p (cotangentKernelSectionValue i.structureMap s) →
          (c.val.app (op U)).hom (modulePullbackPointValue g _ p (cotangentKernelSectionClass i.structureMap s)) =
            cotangentKernelSectionClass i'.structureMap s') ∧
      ringedToposCotangentBaseChange.{u+1} i i' r g sq ≫ conormalTruncationMap (F'.mapIso l' ≪≫ closed') =
        (ringedToposTotalLeftPullback.{u+1} B B' g).map (conormalTruncationMap (F.mapIso l ≪≫ closed)) ≫
          ringedToposSinglePullbackComparison g (-1) M ≫
          (DerivedCategory.singleFunctor _ (-1)).map
            ((modulePullback.{u+1} B B' g).map m.inv ≫ c ≫ m'.hom) := by
  intro a F F'
  let b := RingedToposMorphism.squareBaseRingMap.{u+1} i i' r g sq
  refine exists_conormalEnd_baseChange i.structureMap i'.structureMap g b.1 b.2
    (Iso.refl _) (Iso.refl _) (ringedToposCotangentBaseChange.{u+1} i i' r g sq) ?_
    (closed := F.mapIso l ≪≫ closed) (closed' := F'.mapIso l' ≪≫ closed') he he' m m' ?_ ?_
  · rw [Iso.refl_hom, Iso.refl_inv, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    exact ringedToposCotangentBaseChange_def i i' r g sq
  · rw [Iso.refl_inv, CategoryTheory.Functor.map_id, Category.id_comp, Iso.trans_hom, hclosed]
    exact Iso.hom_inv_id_assoc (F.mapIso l) _
  · rw [Iso.refl_inv, CategoryTheory.Functor.map_id, Category.id_comp, Iso.trans_hom, hclosed']
    exact Iso.hom_inv_id_assoc (F'.mapIso l') _

end HodgeAtoms.Stack.CotangentLocal
