module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.closedMateValue
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.chart_point_ext
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.zariski_ext
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_conormal_generators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.conormal_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends.api
public section

namespace HodgeAtoms.Stack.CotangentLocal

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

attribute [local instance 1100] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false


local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
local notation "εP" X:arg => etaleZariskiRingedToposMorphism X

attribute [local irreducible] etaleZariskiRingedToposMorphism inducedEtaleRingedToposMorphism
local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
/-- On a marked conormal end it suffices to compare the two mates on sections
of the native conormal module. -/
theorem closedChartMate_ext {U P Y : Scheme.{u}} (i : U ⟶ P) (h : Y ⟶ U)
    [loc : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing U)))]
    (I : RelativeDmCotangentPresentation (schemeStackMap i))
    (M : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))
    (N : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing Y)))
    (r : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj
      ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf U M)
    (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj
      (@RelativeDmCotangentPresentation.cotangentObject (schemeStack U) (schemeStack P) _ (SDM U) (SDM P).isAlgebraicStack I loc) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧)
    (hc : isChartConormalEnd i I M r closed)
    (a b : M ⟶ (moduleDirectImage (inducedEtaleRingedToposMorphism
      (schemeStackMap h) (SDM U) (SDM Y))).obj N)
    (he : ∀ (W : U.Opens) (s : ((Scheme.Modules.pullback i).obj i.ker.sheaf).val.obj (op W)),
      chartMateSection h a W (r.hom.app (op W) (ULift.up s)) =
        chartMateSection h b W (r.hom.app (op W) (ULift.up s))) : a = b := by
  obtain ⟨rP,k,m,c,t,_,_,hm,hpb,_,_⟩ := (isChartConormalEnd_iff i I M r closed).mp hc
  obtain ⟨l, hl⟩ := exists_chartConormalModuleIso i k
  have hm' := isChartConormalModuleMap.unique i k m l.hom hm hl
  subst m
  apply (cancel_epi (l.hom ≫ c.hom)).mp
  let η := inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U)
  let IE := (normalChartEtaleModule P).obj i.ker.sheaf
  let O := fun W : P.Opens => OpenAt P W
  let V := fun W : P.Opens => OpenAt U (i ⁻¹ᵁ W)
  let u := fun (W : P.Opens) (x : i.ker.sheaf.val.obj (op W)) =>
    cast (etaleZariskiDirectImage_obj_eq_top P IE W) (rP.hom.app (op W) (ULift.up x))
  let pt := fun W : P.Opens => (exists_chartPullbackPoint i W).choose
  refine chartZariski_point_ext η IE P.Opens (fun W => i.ker.sheaf.val.obj (op W))
    O u (fun Q => chartZariski_sections_ext P i.ker.sheaf Q rP) V pt
    (fun W => chartPullbackPoint_injective i W) _ _ _ ?_
  intro W x
  have hp := chartPullbackPoint_model_canonical i i.ker.sheaf IE M rP r (l.hom ≫ c.hom) hpb W x
  have hh := chartMateSection_ext_of_model h a b _ _ (he _ (i.pullbackSections i.ker.sheaf W x))
  exact (congrArg (a.val.app (op (V W))).hom hp).trans
    (hh.trans (congrArg (b.val.app (op (V W))).hom hp).symm)

end HodgeAtoms.Stack.CotangentLocal
