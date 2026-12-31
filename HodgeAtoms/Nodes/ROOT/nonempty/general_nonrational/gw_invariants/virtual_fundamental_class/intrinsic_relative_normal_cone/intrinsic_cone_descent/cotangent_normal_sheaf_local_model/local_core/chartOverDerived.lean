module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartTriangleStacks

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartRestrictionTriangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartOverTriangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.slice_square1
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules.derived_pullback.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.exact_comparison.api

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack.CotangentLocal

set_option backward.isDefEq.respectTransparency false in
/-- A normalized change of charts acts on cochain representatives by the
ordinary restriction comparison and on objects from the stack by the
derived pullback triangle. -/
theorem chartOver_derived {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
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
    letI := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso RU RV η).choose
    let τ := Sheaf.ringedToposPullbackCochainComparison RU RV η
    let δ := derivedSliceModuleRestrictionComp (ringCatSheaf RX) g
    ∀ (b : dmStackDerivedPullback U.v hX hU ≅ P.mapDerivedCategory ⋙ T.mapDerivedCategory)
      (b' : dmStackDerivedPullback V.v hX hV ≅ P'.mapDerivedCategory ⋙ S.mapDerivedCategory),
    normalChartDerivedPullbackComparison hX U b →
    normalChartDerivedPullbackComparison hX V b' →
    ∃ σ : T.mapDerivedCategory ⋙ L₀ ≅ F.mapDerivedCategory ⋙ S.mapDerivedCategory,
    (∀ K, L₀.map (T.mapDerivedCategoryFactors.hom.app K) ≫ τ.app _ ≫
      DerivedCategory.Q.map ((mapCochainSquare α.hom).app K) =
      σ.hom.app (DerivedCategory.Q.obj K) ≫
      S.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app K) ≫
      S.mapDerivedCategoryFactors.hom.app _) ∧
    ∀ K, (dmEtaleDerivedTwoMorphism hX hV g.iso ≪≫ dmDerivedPullbackCompIso U.v u₀ hX hU hV).hom.app K ≫ L₀.map (b.hom.app K) ≫
      σ.hom.app (P.mapDerivedCategory.obj K) ≫ S.mapDerivedCategory.map (δ.hom.app K) =
      b'.hom.app K := by
  intro u₀ hU hV RX RU RV T S D P P' F m α ho locX locU locV locA locB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  let : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (RX.over U))) := locA
  let : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (RX.over V))) := locB
  intro L₀ η τ δ b b' hb hb'
  obtain ⟨i, hi, hi'⟩ := (normalChartDerivedPullbackComparison_iff hX U b).mp hb
  obtain ⟨i', hj', hj''⟩ := (normalChartDerivedPullbackComparison_iff hX V b').mp hb'
  exact chartTriangle_of_stacks hX hU hV U.v u₀ V.v g.iso
    (F := F) (T := T) (S := S) (P := P) (P' := P')
    (SheafOfModules.overFunctorMap (ringCatSheaf RX) g) b b' δ
    α i i' (ho i i' hi hj') hi' hj''
    (derivedSliceModuleRestrictionComp_hc (ringCatSheaf RX) g locX locA locB)

end HodgeAtoms.Stack.CotangentLocal
