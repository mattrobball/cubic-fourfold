module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartOverConormalData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartCotangentAssoc
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartOverConormalChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartOverConormal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules_isEquivalence_general
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack.CotangentLocal

open Bicategory
attribute [-instance] ReflQuiver.toQuiver
attribute [local irreducible] Sheaf.modulePullback inducedEtaleRingedToposMorphism normalChartSliceModules
attribute [local instance 1100] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits
/- The composition cell of represented stacks, written as in the normal-sheaf local model. -/
set_option quotPrecheck false in
local notation "mapComp" =>
  (fun {V W Y : Scheme.{0}} (f : V ⟶ W) (g : W ⟶ Y) =>
    (eqToIso (congrArg (HodgeAtoms.Stack.ofPresheafHom) (yoneda.map_comp f g)) ≪≫
      CategoryTheory.Pseudofunctor.ofPresheafMapComp (yoneda.map f) (yoneda.map g) :
      (show (schemeStack V).toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor
        from HodgeAtoms.schemeStackMap (f ≫ g)) ≅
        HodgeAtoms.schemeStackMap f ≫ HodgeAtoms.schemeStackMap g))

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction of the two-term comparison reduces to the pullback square
written with the represented scheme map and the explicit coefficient arrows. -/
theorem chartOver_conormalSquare {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S) (A : RelativeDmCotangentPresentation p) (u v : RelativeConeEmbeddingChart p)
    (kc : NormalSheafChartChange p mapComp v u)
    (AU : RelativeDmCotangentPresentation (u.toSource.vcomp p))
    (AV : RelativeDmCotangentPresentation (v.toSource.vcomp p)) :
    let U := (normalSheafChartEtaleObject u).object
    let V := (normalSheafChartEtaleObject v).object
    let g : V ⟶ U := ⟨AlgSpace.ofScheme.map kc.ambient.chartMap, kc.sourceCell⟩
    let u₀ : StackInGroupoids.Hom (schemeStack v.U) (schemeStack u.U) := schemeStackMap kc.ambient.chartMap
    let hU := algebraicSpace_isDeligneMumford U.V
    let hV := algebraicSpace_isDeligneMumford V.V
    let RX := structureSheafCommRing X.toSchPseudofunctor
    let RU := structureSheafCommRing (ofAlgSpace U.V).toSchPseudofunctor
    let RV := structureSheafCommRing (ofAlgSpace V.V).toSchPseudofunctor
    let T : SheafOfModules.{1} (ringCatSheaf (RX.over U)) ⥤
        SheafOfModules.{1} (ringCatSheaf RU) := normalChartSliceModules hX U
    let S₁ : SheafOfModules.{1} (ringCatSheaf (RX.over V)) ⥤
        SheafOfModules.{1} (ringCatSheaf RV) := normalChartSliceModules hX V
    let D := Sheaf.modulePullback.{1} RU RV (inducedEtaleRingedToposMorphism u₀ hU hV)
    let P : SheafOfModules.{1} (ringCatSheaf RX) ⥤ SheafOfModules.{1} (ringCatSheaf (RX.over U)) := SheafOfModules.overFunctor.{1} (ringCatSheaf RX) U
    let P' : SheafOfModules.{1} (ringCatSheaf RX) ⥤ SheafOfModules.{1} (ringCatSheaf (RX.over V)) := SheafOfModules.overFunctor.{1} (ringCatSheaf RX) V
    let F : SheafOfModules.{1} (ringCatSheaf (RX.over U)) ⥤ SheafOfModules.{1} (ringCatSheaf (RX.over V)) := SheafOfModules.overMap.{1} (ringCatSheaf RX) g
    let m := etaleModuleTwoIso (f := V.v) (g := u₀.vcomp U.v) g.iso hX hV ≪≫
      etaleModuleCompIso U.v u₀ hX hU hV
    ∀ (α : T ⋙ D ≅ F ⋙ S₁),
    (∀ (i : Sheaf.modulePullback.{1} RX RU (inducedEtaleRingedToposMorphism U.v hX hU) ≅ P ⋙ T)
      (i' : Sheaf.modulePullback.{1} RX RV (inducedEtaleRingedToposMorphism V.v hX hV) ≅ P' ⋙ S₁),
      normalChartModulePullbackComparison hX U i →
      normalChartModulePullbackComparison hX V i' →
      ∀ M, m.hom.app M ≫ D.map (i.hom.app M) ≫ α.hom.app (P.obj M) ≫
        S₁.map ((SheafOfModules.overFunctorMap (ringCatSheaf RX) g).hom.app M) = i'.hom.app M) →
    ∀ [locX : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf RX))]
      [locU : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf RU))]
      [locV : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf RV))]
      [locA : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (RX.over U)))]
      [locB : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (RX.over V)))]
      [PreservesFiniteLimits P] [PreservesFiniteColimits P] [P.Additive]
      [PreservesFiniteLimits P'] [PreservesFiniteColimits P'] [P'.Additive]
      [PreservesFiniteLimits T] [PreservesFiniteColimits T] [T.Additive]
      [PreservesFiniteLimits S₁] [PreservesFiniteColimits S₁] [S₁.Additive]
      [PreservesFiniteLimits F] [PreservesFiniteColimits F] [F.Additive]
      [PreservesFiniteLimits D] [PreservesFiniteColimits D],
    letI : HasDerivedCategory.{1} (SheafOfModules.{1} ((ringCatSheaf RX).over U)) := locA
    letI : HasDerivedCategory.{1} (SheafOfModules.{1} ((ringCatSheaf RX).over V)) := locB
    let L₀ := Sheaf.ringedToposTotalLeftPullback RU RV (inducedEtaleRingedToposMorphism u₀ hU hV)
    let η := inducedEtaleRingedToposMorphism u₀ hU hV
    let _addD := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso RU RV η).choose
    let τ : DerivedCategory.Q ⋙ L₀ ⟶ D.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q := Sheaf.ringedToposPullbackCochainComparison RU RV η
    let δ := derivedSliceModuleRestrictionComp (ringCatSheaf RX) g
    ∀ (b : dmStackDerivedPullback U.v hX hU ≅ P.mapDerivedCategory ⋙ T.mapDerivedCategory)
      (b' : dmStackDerivedPullback V.v hX hV ≅ P'.mapDerivedCategory ⋙ S₁.mapDerivedCategory),
    normalChartDerivedPullbackComparison hX U b →
    normalChartDerivedPullbackComparison hX V b' →
    letI : S₁.IsEquivalence := normalChartSliceModules_isEquivalence_general hX V
    letI : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing (schemeStack u.U).toSchPseudofunctor))) := locU
    letI : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing (schemeStack v.U).toSchPseudofunctor))) := locV
    let f : (schemeStack v.U).toSchPseudofunctor ⟶ (schemeStack u.U).toSchPseudofunctor := schemeStackMap kc.ambient.chartMap
    let e : f ≫ (u.toSource.vcomp p) ≅ (v.toSource.vcomp p) ≫ (𝟙 S.toSchPseudofunctor) :=
      (Bicategory.associator (a := (schemeStack v.U).toSchPseudofunctor) (b := (schemeStack u.U).toSchPseudofunctor) (c := X.toSchPseudofunctor) (d := S.toSchPseudofunctor) f u.toSource p).symm ≪≫ (whiskerRightIso kc.sourceCell.symm p) ≪≫
        (Bicategory.rightUnitor (a := (schemeStack v.U).toSchPseudofunctor) (b := S.toSchPseudofunctor) (v.toSource.vcomp p)).symm
    let δU := (@RelativeDmCotangentDescent (schemeStack u.U) S (schemeStack v.U) S hU hV hS hS (u.toSource.vcomp p)
      (v.toSource.vcomp p) f (𝟙 S.toSchPseudofunctor) e AU AV locU locV).val

    let K := A.cotangentObject hX hS
    let t := @normalChartEtaleCotangentIso _ _ _ hX hS u hU A AU locX locU
    let t' := @normalChartEtaleCotangentIso _ _ _ hX hS v hV A AV locX locV
    ∀       {a : Arrow (SheafOfModules.{1} (ringCatSheaf (RX.over U)))} {a' : Arrow (SheafOfModules.{1} (ringCatSheaf (RX.over V)))} (β : F.mapArrow.obj a ⟶ a'),
    let n : ℤ := -1
    let X := (cochainDoubleFunctor (SheafOfModules.{1} (ringCatSheaf (RX.over U))) n).obj a
    let X' := (cochainDoubleFunctor (SheafOfModules.{1} (ringCatSheaf (RX.over V))) n).obj a'
    let Y := (cochainDoubleFunctor (SheafOfModules.{1} (ringCatSheaf RU)) n).obj (Arrow.mk (T.map a.hom))
    let y := T.mapDerivedCategoryFactors.app X ≪≫
      DerivedCategory.Q.mapIso ((cochainDoubleFunctor_mapComplex T n).choose.app a).symm
    letI : PreservesFiniteLimits S₁ := PreservesLimits.preservesFiniteLimits S₁
    letI : PreservesFiniteColimits S₁ := PreservesColimits.preservesFiniteColimits S₁
    let y' := S₁.mapDerivedCategoryFactors.app X' ≪≫
      DerivedCategory.Q.mapIso ((cochainDoubleFunctor_mapComplex S₁ n).choose.app a').symm
    ∀ (c : P.mapDerivedCategory.obj K ⟶ DerivedCategory.Q.obj X) (c' : P'.mapDerivedCategory.obj K ⟶ DerivedCategory.Q.obj X'),
    let e := b.symm.app K ≪≫ t
    let e' := b'.symm.app K ≪≫ t'
    (∀ (k : Arrow.mk (D.map (T.map a.hom)) ⟶ Arrow.mk (S₁.map a'.hom)),
      α.hom.app a.left ≫ S₁.map β.left = k.left →
      α.hom.app a.right ≫ S₁.map β.right = k.right →
    L₀.map (e.inv ≫ T.mapDerivedCategory.map c ≫ y.hom) ≫
      τ.app Y ≫ DerivedCategory.Q.map
        ((cochainDoubleFunctorMapComplexIso D n).inv.app (Arrow.mk (T.map a.hom)) ≫
          (cochainDoubleFunctor (SheafOfModules.{1} (ringCatSheaf RV)) n).map k) =
      δU ≫ e'.inv ≫ S₁.mapDerivedCategory.map c' ≫ y'.hom) →
    F.mapDerivedCategory.map c ≫ (derivedTwoTermRestrictionIso F n (a := a) (Iso.refl _)).inv ≫
      (cochainDoubleFunctor (SheafOfModules.{1} (ringCatSheaf (RX.over V))) n ⋙ DerivedCategory.Q).map β = δ.hom.app K ≫ c' := by
  refine fun α ho locX locU locV locA locB i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 i16 b b' hb hb' {a a'} β c c' => ?_
  have hr := @chartOver_conormalData X S p hX hS A u v kc AU AV α ho locX locU locV locA locB i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 i16 b b' hb hb'
  refine fun sq => ?_
  refine hr β c c' ?_
  intro k hl hr'
  exact sq k hl hr'
end HodgeAtoms.Stack.CotangentLocal
