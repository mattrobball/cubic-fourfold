module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartModulePullbackMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.pullback_model.moduleDirectImage_square_mate_app
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.pullback_model.direct_image_sections.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.pullback_model.chart_section_spec.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.pullback_model.chart_pullback_transport.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.pullback_model.isChartModulePullbackMap_of_directImage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.pullback.chartCongruences
/-!
# Zariski models of étale pullbacks
-/

public noncomputable section

namespace HodgeAtoms.Stack

open ChartCongruences

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxSize 512

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
local notation "Thickening" =>
  HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

attribute [local irreducible]
  HodgeAtoms.Stack.inducedEtaleRingedToposMorphism
  HodgeAtoms.Stack.inducedEtaleGeometricMorphism
  HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism
  CategoryTheory.Sheaf.moduleDirectImage
  CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction

theorem isChartModulePullbackMap_of_directImage {U P : Scheme.{u}} (i : U ⟶ P) (N : P.Modules)
    (A : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing P)))
    (B : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing U)))
    (rP : uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj N.val ≅
      schemeEtaleZariskiModulePresheaf P A)
    (m : (Sheaf.modulePullback.{u + 1} _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U))).obj A ⟶ B)
    (rU : uliftModulePresheaf.{u + 1} U.ringCatSheaf.obj
          ((Scheme.Modules.pullback i).obj N).val ≅ schemeEtaleZariskiModulePresheaf U B)
    (h : ∀ (W : P.Opens) (s : N.val.obj (op W)),
    let z := zariskiLiftedRingedToposMorphism.{u,u+1} i
    let eU := etaleZariskiRingedToposMorphism U
    let eP := etaleZariskiRingedToposMorphism P
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U)
    let mate := (Sheaf.modulePullbackDirectImageAdjunction _ _ g).homEquiv A B m
    let k := (Sheaf.moduleDirectImage eP).map mate ≫
      ((Sheaf.moduleDirectImageCompIso eP g) ≪≫
        Sheaf.moduleDirectImageTwoIso (schemeEtaleZariskiRingedSquare i).choose ≪≫
        (Sheaf.moduleDirectImageCompIso z eU).symm).hom.app B
    HEq (rU.hom.app (op ((TopologicalSpace.Opens.map i.base).obj W))
          (ULift.up (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app N).val.app
            (op W) s)))
        (k.val.app (op (AsSmall.equiv.functor.obj W)) (rP.hom.app (op W) (ULift.up s)))) :
    isChartModulePullbackMap i N A B rP rU m := by
  apply chartModulePullbackMap_spec_intro i N A B rP m rU
  intro W s
  have ht := chartDirectImage_section_realized i N A B rP m rU h W s
  refine ht.trans ?_
  refine outer_congr (zariskiLiftedRingedToposMorphism.{u,u+1} i).geometric.R _
    (moduleDirectImage_comp_underlying (etaleZariskiRingedToposMorphism U))
    B (op (AsSmall.equiv.functor.obj W)) _ (eq_of_heq ?_)
  refine d_congr B W rfl ?_
  refine mate_congr A B W rfl HEq.rfl ?_
  exact dp_congr A W (rP.hom.app (op W) (ULift.up s))

end HodgeAtoms.Stack
