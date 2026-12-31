module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartEtaleModuleComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.etale_model.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.pullback_model.chartSheafification_homEquiv_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.pullback_model.nativeMate_unit_apply
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.pullback_model.chartNativeMate_comp_app
/-!
# Zariski models of étale pullbacks
-/

public noncomputable section

namespace HodgeAtoms.Stack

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
attribute [local irreducible] Sheaf.modulePullback Scheme.Modules.pullback
  CategoryTheory.Functor.leftAdjoint SheafOfModules.pullback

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

theorem chartPullback_native {U P : Scheme.{u}} (i : U ⟶ P) (N : P.Modules)
    (B : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing U)))
    (rU : uliftModulePresheaf.{u + 1} U.ringCatSheaf.obj
          ((Scheme.Modules.pullback i).obj N).val ≅ schemeEtaleZariskiModulePresheaf U B)
    (b : (normalChartEtaleModule U).obj ((Scheme.Modules.pullback i).obj N) ⟶ B)
    (hr : isChartEtaleModuleComparison U _ B rU b) :
    let z := zariskiLiftedRingedToposMorphism.{u,u+1} i
    let eU := etaleZariskiRingedToposMorphism U
    let α := (Sheaf.modulePullbackDirectImageAdjunction _ _ eU).homEquiv
      ((nativeZariskiModuleLift U).obj ((Scheme.Modules.pullback i).obj N)) B b
    let lhs := (Sheaf.modulePullbackDirectImageAdjunction _ _ z).homEquiv
      ((nativeZariskiModuleLift P).obj N) ((Sheaf.moduleDirectImage eU).obj B)
      ((nativeZariskiLift_pullback i).app N ≫ α)
    ∀ (W : P.Opens) (s : N.val.obj (op W)),
      (((PresheafOfModules.sheafificationAdjunction.{u+1}
        (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} P).1).obj)).homEquiv
        ((nativeZariskiPresheafLift P).obj N)
        ((Sheaf.moduleDirectImage z).obj ((Sheaf.moduleDirectImage eU).obj B))) lhs).app
          (op (AsSmall.equiv.functor.obj W)) (ULift.up s) =
        rU.hom.app (op ((TopologicalSpace.Opens.map i.base).obj W))
          (ULift.up (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app N).val.app
            (op W) s)) := by
  dsimp only
  intro W s
  have h := isChartEtaleModuleComparison_sections U _ B rU b hr
    ((TopologicalSpace.Opens.map i.base).obj W)
    (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app N).val.app (op W) s)
  rw [chartEtaleAdjointMap_def] at h
  have h' := chartNativeMate_comp_app i N
    ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism U)).obj B)
    ((Sheaf.modulePullbackDirectImageAdjunction _ _ (etaleZariskiRingedToposMorphism U)).homEquiv
      ((nativeZariskiModuleLift U).obj ((Scheme.Modules.pullback i).obj N)) B b) W s
  dsimp only at h'
  with_reducible_and_instances exact h'.trans h

end HodgeAtoms.Stack
