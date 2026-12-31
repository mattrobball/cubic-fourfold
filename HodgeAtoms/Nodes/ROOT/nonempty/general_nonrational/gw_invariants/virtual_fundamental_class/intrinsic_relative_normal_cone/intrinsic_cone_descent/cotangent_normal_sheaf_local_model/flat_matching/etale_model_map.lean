module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.normalChartEtaleModule
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_whitney_etale_lift
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_point_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartEtaleModuleComparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.etale_model.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.etale_model_square
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski MonoidalCategory

namespace HodgeAtoms.Stack

universe u

local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

set_option backward.isDefEq.respectTransparency false in
/-- A map intertwining the two realization maps acts on modeled sections
by the corresponding scheme module map. -/
theorem chartEtaleModel_map_section (P : Scheme.{u}) {M N : P.Modules} (d : M ⟶ N)
    {A B : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing P))}
    (a : uliftModulePresheaf.{u+1} P.ringCatSheaf.obj M.val ≅ schemeEtaleZariskiModulePresheaf P A)
    (b : uliftModulePresheaf.{u+1} P.ringCatSheaf.obj N.val ≅ schemeEtaleZariskiModulePresheaf P B)
    (s : (normalChartEtaleModule P).obj M ⟶ A) (t : (normalChartEtaleModule P).obj N ⟶ B)
    (ha : isChartEtaleModuleComparison P M A a s) (hb : isChartEtaleModuleComparison P N B b t)
    (f : A ⟶ B) (h : s ≫ f = (normalChartEtaleModule P).map d ≫ t)
    (V : P.Opens) (x : M.val.obj (op V)) :
    let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
    let O := zariskiRestrictionSiteFunctor (schemeStack P).toSchPseudofunctor P chart.v chart.isEtale
    (f.val.app (op (O.obj V))).hom
      (cast (etaleZariskiDirectImage_obj_eq_top P A V) (a.hom.app (op V) (ULift.up x))) =
    cast (etaleZariskiDirectImage_obj_eq_top P B V)
      (b.hom.app (op V) (ULift.up ((d.val.app (op V)).hom x))) := by
  intro chart O
  let ε := etaleZariskiRingedToposMorphism P
  let L := nativeZariskiPresheafLift P
  have hn := chartEtaleAdjointMap_square P d s t f h
  have hmap := congrArg (fun k => (k.app (op (AsSmall.equiv.functor.obj V))).hom (ULift.up x)) hn
  simp only [PresheafOfModules.comp_app, Functor.comp_map, ModuleCat.hom_comp, LinearMap.comp_apply,
    PresheafOfModules.restrictScalars_map_app] at hmap
  let W := op (AsSmall.equiv.functor.obj V)
  have hv : (((moduleDirectImage ε).map f).val.app W).hom
      ((chartEtaleAdjointMap P M A s).app W (ULift.up x)) =
      (chartEtaleAdjointMap P N B t).app W (((L.map d).app W).hom (ULift.up x)) :=
    by
      exact hmap
  have hx : ((L.map d).app W).hom (ULift.up x) =
      ULift.up ((d.val.app (op V)).hom x) := rfl
  rw [hx] at hv
  have ha' := isChartEtaleModuleComparison_sections P M A a s ha V x
  have hb' := isChartEtaleModuleComparison_sections P N B b t hb V ((d.val.app (op V)).hom x)
  have he : (((moduleDirectImage ε).map f).val.app W).hom (a.hom.app (op V) (ULift.up x)) =
      b.hom.app (op V) (ULift.up ((d.val.app (op V)).hom x)) := by
    rw [← ha', ← hb']
    exact hv
  let y := a.hom.app (op V) (ULift.up x)
  have hc := etaleZariskiDirectImage_map_app_cast_open P f V
    (cast (etaleZariskiDirectImage_obj_eq_top P A V) y)
  have hy : cast (etaleZariskiDirectImage_obj_eq_top P A V).symm
      (cast (etaleZariskiDirectImage_obj_eq_top P A V) y) = y := by simp
  rw [hy] at hc
  have e := congrArg (cast (etaleZariskiDirectImage_obj_eq_top P B V)) (hc.symm.trans he)
  simpa [y, O, chart] using e

end HodgeAtoms.Stack
