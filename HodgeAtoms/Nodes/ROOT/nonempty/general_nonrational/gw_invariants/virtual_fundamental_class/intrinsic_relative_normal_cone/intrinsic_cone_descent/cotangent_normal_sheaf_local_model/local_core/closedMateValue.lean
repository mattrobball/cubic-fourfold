module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.section_models.pullback_naturality.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.section_models.pullback_naturality.mate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
public import HodgeAtoms.Nodes.def.chern_operations_dm_stacks.whitney_formula.segre_whitney_etale_lift
public import HodgeAtoms.Nodes.def.chern_operations_dm_stacks.whitney_formula.segre_whitney_etale_lift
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
/-- Equality of the mate on a Zariski section gives equality on its corresponding
section over the open object in the small étale site. -/
theorem chartMateSection_ext_of_model {X Y : Scheme.{u}} (r : Y ⟶ X)
    {P : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing X))}
    {Q : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing Y))}
    (a b : P ⟶ (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap r)
      (SDM X) (SDM Y))).obj Q) (W : X.Opens)
    (x : (schemeEtaleZariskiModulePresheaf X P).obj (op W))
    (h : chartMateSection r a W x = chartMateSection r b W x) :
    let z := cast (etaleZariskiDirectImage_obj_eq_top X P W) x
    (a.val.app (op (OpenAt X W))).hom z = (b.val.app (op (OpenAt X W))).hom z := by
  intro z
  let V := op ((AsSmall.equiv : X.Opens ≌ AsSmall.{u+1} X.Opens).functor.obj W)
  let B := (moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap r)
      (SDM X) (SDM Y))).obj Q
  let e := etaleZariskiRingedToposMorphism X
  let D := eqToIso (Sheaf.moduleDirectImage_comp_underlying e)
  let F := SheafOfModules.toSheaf (ringCatSheaf (EtaleRing X)) ⋙
    sheafCompose _ (forget AddCommGrpCat.{u + 1})
  let β := (schemeEtaleZariskiRingedSquare r).choose.toGeometricIso.beta.app
    ((SheafOfModules.toSheaf (ringCatSheaf (EtaleRing Y)) ⋙
      sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj Q)
  have eq : (e.geometric.R.map (F.map a)).hom.app V x =
      (e.geometric.R.map (F.map b)).hom.app V x := by
    rw [chartMateSection_def, chartMateSection_def] at h
    exact (asIso (β.inv.hom.app V)).toEquiv.injective h
  have hv (m : P ⟶ B) : ((moduleDirectImage e).map m).val.app V x =
      (e.geometric.R.map (F.map m)).hom.app V x := by
    have ht := congrArg (fun t => t.hom.app V x) (D.hom.naturality m)
    have hh := chartMateSection_underlying X P W x
    have hn := chartMateSection_underlying X B W (((moduleDirectImage e).map m).val.app V x)
    exact hn.symm.trans (ht.trans (congrArg _ hh))
  have ha := etaleZariskiDirectImage_map_app_cast X a V z
  have hb := etaleZariskiDirectImage_map_app_cast X b V z
  have hz : cast (etaleZariskiDirectImage_obj_eq_gen X P V).symm z = x := by simp [z, V]
  rw [hz] at ha hb
  have hc := ha.symm.trans ((hv a).trans (eq.trans ((hv b).symm.trans hb)))
  simpa only [cast_cast, cast_eq] using! congrArg (cast (etaleZariskiDirectImage_obj_eq_gen X B V)) hc

end HodgeAtoms.Stack.CotangentLocal
