module
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartOverDerived
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartOverConormal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules_isEquivalence_general
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack.CotangentLocal

attribute [-instance] ReflQuiver.toQuiver
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- On the small étale site the conormal comparison can be tested on the intrinsic
two-term square over the chart schemes. -/
theorem chartOver_conormalDerived {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    {U V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (g : V ⟶ U)
    :
    let u₀ : StackInGroupoids.Hom (ofAlgSpace V.V) (ofAlgSpace U.V) := Pseudofunctor.ofPresheafMap g.φ.hom
    let hU := algebraicSpace_isDeligneMumford U.V
    let hV := algebraicSpace_isDeligneMumford V.V
    let RX := structureSheafCommRing X.toSchPseudofunctor
    let RU := structureSheafCommRing (ofAlgSpace U.V).toSchPseudofunctor
    let RV := structureSheafCommRing (ofAlgSpace V.V).toSchPseudofunctor
    let T : SheafOfModules.{1} ((ringCatSheaf RX).over U) ⥤
        SheafOfModules.{1} (ringCatSheaf RU) := normalChartSliceModules hX U
    let S : SheafOfModules.{1} ((ringCatSheaf RX).over V) ⥤
        SheafOfModules.{1} (ringCatSheaf RV) := normalChartSliceModules hX V
    let D := Sheaf.modulePullback.{1} RU RV (inducedEtaleRingedToposMorphism u₀ hU hV)
    let P := SheafOfModules.overFunctor.{1} (ringCatSheaf RX) U
    let P' := SheafOfModules.overFunctor.{1} (ringCatSheaf RX) V
    let F := SheafOfModules.overMap.{1} (ringCatSheaf RX) g
    let m := etaleModuleTwoIso (f := V.v) (g := u₀.vcomp U.v) g.iso hX hV ≪≫
      etaleModuleCompIso U.v u₀ hX hU hV
    ∀ (α : T ⋙ D ≅ F ⋙ S),
    (∀ (i : Sheaf.modulePullback.{1} RX RU (inducedEtaleRingedToposMorphism U.v hX hU) ≅ P ⋙ T)
      (i' : Sheaf.modulePullback.{1} RX RV (inducedEtaleRingedToposMorphism V.v hX hV) ≅ P' ⋙ S),
      normalChartModulePullbackComparison hX U i →
      normalChartModulePullbackComparison hX V i' →
      ∀ M, m.hom.app M ≫ D.map (i.hom.app M) ≫ α.hom.app (P.obj M) ≫
        S.map ((SheafOfModules.overFunctorMap (ringCatSheaf RX) g).hom.app M) = i'.hom.app M) →
    ∀ [locX : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf RX))]
      [locU : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf RU))]
      [locV : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf RV))]
      [locA : HasDerivedCategory.{1} (SheafOfModules.{1} ((ringCatSheaf RX).over U))]
      [locB : HasDerivedCategory.{1} (SheafOfModules.{1} ((ringCatSheaf RX).over V))]
      [PreservesFiniteLimits P] [PreservesFiniteColimits P] [P.Additive]
      [PreservesFiniteLimits P'] [PreservesFiniteColimits P'] [P'.Additive]
      [PreservesFiniteLimits T] [PreservesFiniteColimits T] [T.Additive]
      [PreservesFiniteLimits S] [PreservesFiniteColimits S] [S.Additive]
      [PreservesFiniteLimits F] [PreservesFiniteColimits F] [F.Additive]
      [PreservesFiniteLimits D] [PreservesFiniteColimits D],
    letI : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (RX.over U))) := locA
    letI : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (RX.over V))) := locB
    let L₀ := dmStackDerivedPullback u₀ hU hV
    let η := inducedEtaleRingedToposMorphism u₀ hU hV
    let addD := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso RU RV η).choose
    let τ : DerivedCategory.Q ⋙ L₀ ⟶ D.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q := Sheaf.ringedToposPullbackCochainComparison RU RV η
    let δ := derivedSliceModuleRestrictionComp (ringCatSheaf RX) g
    ∀ (b : dmStackDerivedPullback U.v hX hU ≅ P.mapDerivedCategory ⋙ T.mapDerivedCategory)
      (b' : dmStackDerivedPullback V.v hX hV ≅ P'.mapDerivedCategory ⋙ S.mapDerivedCategory),
    normalChartDerivedPullbackComparison hX U b →
    normalChartDerivedPullbackComparison hX V b' →
    letI : S.IsEquivalence := normalChartSliceModules_isEquivalence_general hX V
    let γ := dmEtaleDerivedTwoMorphism hX hV g.iso ≪≫ dmDerivedPullbackCompIso U.v u₀ hX hU hV
    ∀ (K : DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf RX)))
      {a : Arrow (SheafOfModules.{1} ((ringCatSheaf RX).over U))} {a' : Arrow (SheafOfModules.{1} ((ringCatSheaf RX).over V))} (β : F.mapArrow.obj a ⟶ a'),
    let n : ℤ := -1
    let X := (cochainDoubleFunctor (SheafOfModules.{1} ((ringCatSheaf RX).over U)) n).obj a
    let X' := (cochainDoubleFunctor (SheafOfModules.{1} ((ringCatSheaf RX).over V)) n).obj a'
    let Y := (cochainDoubleFunctor (SheafOfModules.{1} (ringCatSheaf RU)) n).obj (T.mapArrow.obj a)
    let y := T.mapDerivedCategoryFactors.app X ≪≫
      DerivedCategory.Q.mapIso ((cochainDoubleFunctor_mapComplex T n).choose.app a).symm
    letI : PreservesFiniteLimits S := PreservesLimits.preservesFiniteLimits S
    letI : PreservesFiniteColimits S := PreservesColimits.preservesFiniteColimits S
    let y' := S.mapDerivedCategoryFactors.app X' ≪≫
      DerivedCategory.Q.mapIso ((cochainDoubleFunctor_mapComplex S n).choose.app a').symm
    ∀ {Z : DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf RU))} {Z' : DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf RV))}
      (c : P.mapDerivedCategory.obj K ⟶ DerivedCategory.Q.obj X) (c' : P'.mapDerivedCategory.obj K ⟶ DerivedCategory.Q.obj X')
      (t : (dmStackDerivedPullback U.v hX hU).obj K ≅ Z) (t' : (dmStackDerivedPullback V.v hX hV).obj K ≅ Z') (p : L₀.obj Z ⟶ Z'),
    let e := (b.app K).symm ≪≫ t
    let e' := (b'.app K).symm ≪≫ t'
    γ.hom.app K ≫ L₀.map t.hom ≫ p = t'.hom →
    (∀ (k : D.mapArrow.obj (T.mapArrow.obj a) ⟶ S.mapArrow.obj a'),
      α.hom.app a.left ≫ S.map β.left = k.left →
      α.hom.app a.right ≫ S.map β.right = k.right →
    L₀.map (e.inv ≫ T.mapDerivedCategory.map c ≫ y.hom) ≫
      τ.app Y ≫ DerivedCategory.Q.map
        ((cochainDoubleFunctorMapComplexIso D n).inv.app (T.mapArrow.obj a) ≫
          (cochainDoubleFunctor (SheafOfModules.{1} (ringCatSheaf RV)) n).map k) =
      p ≫ e'.inv ≫ S.mapDerivedCategory.map c' ≫ y'.hom) →
    F.mapDerivedCategory.map c ≫ (derivedTwoTermRestrictionIso F n (a := a) (Iso.refl _)).inv ≫
      (cochainDoubleFunctor (SheafOfModules.{1} ((ringCatSheaf RX).over V)) n ⋙ DerivedCategory.Q).map β = δ.hom.app K ≫ c' := by
  refine fun α ho locX locU locV locA locB i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 i16 b b' hb hb' => ?_
  have hd := @chartOver_derived X hX U V g α ho locX locU locV locA locB i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 i16 b b' hb hb'
  let eqS := normalChartSliceModules_isEquivalence_general hX V
  let u₀ : StackInGroupoids.Hom (ofAlgSpace V.V) (ofAlgSpace U.V) := Pseudofunctor.ofPresheafMap g.φ.hom
  let hU := algebraicSpace_isDeligneMumford U.V
  let hV := algebraicSpace_isDeligneMumford V.V
  let RX := structureSheafCommRing X.toSchPseudofunctor
  let RU := structureSheafCommRing (ofAlgSpace U.V).toSchPseudofunctor
  let RV := structureSheafCommRing (ofAlgSpace V.V).toSchPseudofunctor
  let η := inducedEtaleRingedToposMorphism u₀ hU hV
  let addD := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso RU RV η).choose
  intro γ K a a' β n X₁ X' Y y y' Z Z' c c' t t' p e e' ht hc
  dsimp only [e, e', y, y', X₁, X', Y, n] at hc
  exact @chartOver_conormal (DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf RX)))
      (SheafOfModules.{1} ((ringCatSheaf RX).over U)) (SheafOfModules.{1} ((ringCatSheaf RX).over V))
      (SheafOfModules.{1} (ringCatSheaf RU)) (SheafOfModules.{1} (ringCatSheaf RV))
      _ _ _ _ _ _ _ _ _ locA locB locU locV
      (SheafOfModules.overMap.{1} (ringCatSheaf RX) g) (normalChartSliceModules hX U)
      (Sheaf.modulePullback.{1} RU RV η) (normalChartSliceModules hX V)
      i14 i8 addD i11 i12 i13 i6 i7 eqS α.hom (dmStackDerivedPullback u₀ hU hV)
      (Sheaf.ringedToposPullbackCochainComparison RU RV η)
      (SheafOfModules.overFunctor.{1} (ringCatSheaf RX) U).mapDerivedCategory
      (SheafOfModules.overFunctor.{1} (ringCatSheaf RX) V).mapDerivedCategory
      (derivedSliceModuleRestrictionComp (ringCatSheaf RX) g)
      (dmStackDerivedPullback U.v hX hU) (dmStackDerivedPullback V.v hX hV)
      b b' γ hd K a a' β Z Z' c c' t t' p ht hc
end HodgeAtoms.Stack.CotangentLocal
