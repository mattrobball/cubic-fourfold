module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.pullback_model.chartSheafification_postcompose_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.etale_model.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartEtaleModuleComparison.api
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

theorem chartEtaleComparison_postcompose {U P : Scheme.{u}} (i : U ⟶ P) (N : P.Modules)
    (A : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing P)))
    (B : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing U)))
    (rP : uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj N.val ≅
      schemeEtaleZariskiModulePresheaf P A)
    (θ : (normalChartEtaleModule P).obj N ≅ A)
    (hθ : isChartEtaleModuleComparison P N A rP θ.hom)
    (rU : uliftModulePresheaf.{u + 1} U.ringCatSheaf.obj
          ((Scheme.Modules.pullback i).obj N).val ≅ schemeEtaleZariskiModulePresheaf U B) :
    let z := zariskiLiftedRingedToposMorphism.{u,u+1} i
    let eU := etaleZariskiRingedToposMorphism U
    let eP := etaleZariskiRingedToposMorphism P
    ∀ k : (Sheaf.moduleDirectImage eP).obj A ⟶
      (Sheaf.moduleDirectImage eU ⋙ Sheaf.moduleDirectImage z).obj B,
    let β := (Sheaf.modulePullbackDirectImageAdjunction _ _ eP).homEquiv
      ((nativeZariskiModuleLift P).obj N) A θ.hom
    let rhs := β ≫ k
    (∀ (W : P.Opens) (s : N.val.obj (op W)),
      (((PresheafOfModules.sheafificationAdjunction.{u+1}
        (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} P).1).obj)).homEquiv
        ((nativeZariskiPresheafLift P).obj N)
        ((Sheaf.moduleDirectImage z).obj ((Sheaf.moduleDirectImage eU).obj B))) rhs).app
          (op (AsSmall.equiv.functor.obj W)) (ULift.up s) =
        rU.hom.app (op ((TopologicalSpace.Opens.map i.base).obj W))
          (ULift.up (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app N).val.app
            (op W) s))) →
    ∀ (W : P.Opens) (s : N.val.obj (op W)),
      HEq (rU.hom.app (op ((TopologicalSpace.Opens.map i.base).obj W))
        (ULift.up (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app N).val.app
          (op W) s)))
        (k.val.app (op (AsSmall.equiv.functor.obj W)) (rP.hom.app (op W) (ULift.up s))) := by
  dsimp only
  intro k h W s
  have hp := isChartEtaleModuleComparison_sections P N A rP θ.hom hθ W s
  rw [chartEtaleAdjointMap_def] at hp
  have ht := chartSheafification_postcompose_app P N
    ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism P)).obj A)
    ((Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} i)).obj
      ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism U)).obj B)) k
    ((Sheaf.modulePullbackDirectImageAdjunction _ _ (etaleZariskiRingedToposMorphism P)).homEquiv
      ((nativeZariskiModuleLift P).obj N) A θ.hom)
    (op (AsSmall.equiv.functor.obj W)) (ULift.up s)
  have hc := congrArg (fun v => k.val.app (op (AsSmall.equiv.functor.obj W)) v) hp
  exact heq_of_eq (((h W s).symm.trans ht).trans hc)

end HodgeAtoms.Stack
