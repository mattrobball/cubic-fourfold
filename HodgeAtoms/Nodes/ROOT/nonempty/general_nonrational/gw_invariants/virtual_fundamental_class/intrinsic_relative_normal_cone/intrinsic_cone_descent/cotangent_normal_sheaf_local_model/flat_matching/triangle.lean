module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_comparison_public.normalChartConormalComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.NormalChartTransitivityData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.transitivityReflection.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules_isEquivalence_general

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.derived
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isTwoTermConormalTriangleWith.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isConormalTransitivityComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules.api
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.GlobalSectionsAlongIsomorphism

public section

open CategoryTheory.Pretriangulated
open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u


attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option backward.isDefEq.respectTransparency false in
theorem NormalChartTransitivityData.exists_of_chart_triangle {X S : StackInGroupoids.{u}}
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (A : RelativeDmCotangentPresentation p) (chart : RelativeConeEmbeddingChart p)
    (P : RelativeDmCotangentPresentation chart.toTarget)
    (U : RelativeDmCotangentPresentation (chart.toSource.vcomp p))
    [locX : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    [locP : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack chart.P).toSchPseudofunctor)))]
    [locU : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor)))]
    (I : RelativeDmCotangentPresentation (schemeStackMap chart.i)) :
    let R := structureSheafCommRing X.toSchPseudofunctor
    let Z := (normalSheafChartEtaleObject chart).object
    let E := SheafOfModules.{u + 1} (ringCatSheaf (R.over Z))
    ∀ [HasDerivedCategory.{u + 1} E] {M G : E} (d : M ⟶ G),
      let res := SheafOfModules.overFunctor.{u + 1} (ringCatSheaf R) Z
      letI := (sliceModuleRestriction_exact (ringCatSheaf R) Z).1.1
      letI := (sliceModuleRestriction_exact (ringCatSheaf R) Z).1.2
      letI : res.Additive := ⟨by intros; rfl⟩
      let L := A.cotangentObject hX hS
      let model := normalChartSliceModules hX Z
      let resDerived := res.mapDerivedCategory (C₂ := E)
      let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.U)
      let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.P)
      let EU := SheafOfModules.{u + 1} (ringCatSheaf
        (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor))
      let F : E ⥤ EU := model
      let D := dmStackDerivedPullback (schemeStackMap chart.i) hP hU
      let LP := @RelativeDmCotangentPresentation.cotangentObject _ _ _ hP hS P locP
      let LI := @RelativeDmCotangentPresentation.cotangentObject _ _ _ hU hP.isAlgebraicStack I locU
      let S₀ := DerivedCategory.singleFunctor EU 0
      let τ := DerivedCategory.TStructure.t (C := EU)
      ∀ (smooth : D.obj LP ≅ S₀.obj (F.obj G))
        (closed : (τ.truncGE (-1)).obj LI ≅ (S₀.obj (F.obj M))⟦(1 : ℤ)⟧),
        Triangle.mk (normalChartAmbientCotangentMap hS chart hU hP P U)
          (normalChartImmersionCotangentMap hS chart hU hP U I)
          ((τ.truncGEπ (-1)).app LI ≫ closed.hom ≫
            (S₀.map (F.map d))⟦(1 : ℤ)⟧' ≫ smooth.inv⟦(1 : ℤ)⟧') ∈
          distTriang (DerivedCategory.{u + 1} EU) →
        Nonempty (NormalChartTransitivityData d (resDerived.obj L)) := by
  intro R Z E loc M G d res L model resDerived hU hP EU F D LP LI S₀ τ smooth closed ht
  have : F.IsEquivalence := normalChartSliceModules_isEquivalence_general hX Z
  have : F.Additive := F.additive_of_preserves_binary_products
  have : PreservesFiniteLimits F := inferInstance
  have : PreservesFiniteColimits F := inferInstance
  have : PreservesFiniteLimits res := (sliceModuleRestriction_exact (ringCatSheaf R) Z).1.1
  have : PreservesFiniteColimits res := (sliceModuleRestriction_exact (ringCatSheaf R) Z).1.2
  have : res.Additive := ⟨by intros; rfl⟩
  letI : HasDerivedCategory.{u+1} EU := locU
  obtain ⟨compare, _⟩ := @exists_normalChartDerivedPullbackComparison X hX chart.U
    chart.toSource chart.etale locX loc locU
    (sliceModuleRestriction_exact (ringCatSheaf R) Z).1.1
    (sliceModuleRestriction_exact (ringCatSheaf R) Z).1.2
    (inferInstanceAs res.Additive) (inferInstanceAs (PreservesFiniteLimits F))
    (inferInstanceAs (PreservesFiniteColimits F)) (inferInstanceAs F.Additive)
  let cmp : dmStackDerivedPullback chart.toSource hX hU ≅ resDerived ⋙ F.mapDerivedCategory := compare
  let e := cmp.symm.app L ≪≫ normalChartEtaleCotangentIso hX hS chart hU A U
  obtain ⟨ι, π, hι⟩ := exists_isTwoTermConormalTriangleWith (F.map d)
  obtain ⟨ν, hν⟩ := exists_conormalMap_of_distinguished (F.map d) e
    (normalChartAmbientCotangentMap hS chart hU hP P U)
    (normalChartImmersionCotangentMap hS chart hU hP U I) smooth closed ι π hι ht
  have : F.mapDerivedCategory.IsEquivalence :=
    Stacks.DerivedFunctor.isEquivalence_mapDerivedCategory F
  let k := ((cochainDoubleFunctor_mapComplex F (-1)).choose.app (Arrow.mk d)).symm
  let b := F.mapDerivedCategoryFactors.app _ ≪≫ DerivedCategory.Q.mapIso k
  let μ := F.mapDerivedCategory.preimage (ν ≫ b.inv)
  have hc : ν = F.mapDerivedCategory.map μ ≫ b.hom := by
    rw [show F.mapDerivedCategory.map μ = ν ≫ b.inv from F.mapDerivedCategory.map_preimage _,
      Category.assoc, b.inv_hom_id]
    erw [Category.comp_id]
  obtain ⟨a, _⟩ := NormalChartTransitivityData.exists_of_equivalence F d μ k
    ⟨_, _, _, e, _, _, smooth, closed, ν, hν⟩ hc
  exact ⟨a⟩

end HodgeAtoms.Stack
