module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.pullback_model.chart_direct_image_intro.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.pullback_model.chartSheafification_postcompose_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.etale_model.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartEtaleModuleComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.pullback_model.chartEtaleComparison_postcompose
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
attribute [local irreducible] modulePullback inducedEtaleRingedToposMorphism structureSheafCommRing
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

theorem chartPullback_underlying {U P : Scheme.{u}} (i : U ⟶ P) (N : P.Modules)
    (A : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing P)))
    (B : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing U)))
    (rP : uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj N.val ≅
      schemeEtaleZariskiModulePresheaf P A)
    (θ : (normalChartEtaleModule P).obj N ≅ A)
    (hθ : isChartEtaleModuleComparison P N A rP θ.hom)
    (m : (Sheaf.modulePullback.{u + 1} _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U))).obj A ⟶ B)
    (rU : uliftModulePresheaf.{u + 1} U.ringCatSheaf.obj
          ((Scheme.Modules.pullback i).obj N).val ≅ schemeEtaleZariskiModulePresheaf U B) :
    let z := zariskiLiftedRingedToposMorphism.{u,u+1} i
    let eU := etaleZariskiRingedToposMorphism U
    let eP := etaleZariskiRingedToposMorphism P
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U)
    let β := (Sheaf.modulePullbackDirectImageAdjunction _ _ eP).homEquiv
      ((nativeZariskiModuleLift P).obj N) A θ.hom
    let mate := (Sheaf.modulePullbackDirectImageAdjunction _ _ g).homEquiv A B m
    let rhs := β ≫ (Sheaf.moduleDirectImage eP).map mate ≫
      ((Sheaf.moduleDirectImageCompIso eP g) ≪≫
        Sheaf.moduleDirectImageTwoIso (schemeEtaleZariskiRingedSquare i).choose ≪≫
        (Sheaf.moduleDirectImageCompIso z eU).symm).hom.app B
    (∀ (W : P.Opens) (s : N.val.obj (op W)),
      (((PresheafOfModules.sheafificationAdjunction.{u+1}
        (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} P).1).obj)).homEquiv
        ((nativeZariskiPresheafLift P).obj N)
        ((Sheaf.moduleDirectImage z).obj ((Sheaf.moduleDirectImage eU).obj B))) rhs).app
          (op (AsSmall.equiv.functor.obj W)) (ULift.up s) =
        rU.hom.app (op ((TopologicalSpace.Opens.map i.base).obj W))
          (ULift.up (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app N).val.app
            (op W) s))) →
    isChartModulePullbackMap i N A B rP rU m := by
  dsimp only
  intro h
  apply isChartModulePullbackMap_of_directImage i N A B rP m rU
  have ht := chartEtaleComparison_postcompose i N A B rP θ hθ rU
    ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism P)).map
      ((Sheaf.modulePullbackDirectImageAdjunction _ _
        (inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U))).homEquiv A B m) ≫
      ((Sheaf.moduleDirectImageCompIso (etaleZariskiRingedToposMorphism P)
        (inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U))) ≪≫
        Sheaf.moduleDirectImageTwoIso (schemeEtaleZariskiRingedSquare i).choose ≪≫
        (Sheaf.moduleDirectImageCompIso (zariskiLiftedRingedToposMorphism.{u,u+1} i)
          (etaleZariskiRingedToposMorphism U)).symm).hom.app B) h
  intro W s
  dsimp only
  with_reducible_and_instances exact ht W s

end HodgeAtoms.Stack
