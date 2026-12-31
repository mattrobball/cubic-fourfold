module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.pullback_model.sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.etale_model.api
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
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
set_option backward.isDefEq.respectTransparency false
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

/-- The étale pullback of the realization of a quasi-coherent module is the realization of the
scheme pullback, compatibly with the Zariski models. -/
theorem exists_chartPullbackModel {U P : Scheme.{u}} (i : U ⟶ P) (N : P.Modules)
    (hN : N.IsQuasicoherent)
    (A : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing P)))
    (B : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing U)))
    (rP : uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj N.val ≅
      schemeEtaleZariskiModulePresheaf P A)
    (θ : (normalChartEtaleModule P).obj N ≅ A)
    (hθ : isChartEtaleModuleComparison P N A rP θ.hom)
    (m : (Sheaf.modulePullback.{u + 1} _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U))).obj A ⟶ B) (hm : IsIso m) :
    ∃ (rU : uliftModulePresheaf.{u + 1} U.ringCatSheaf.obj
          ((Scheme.Modules.pullback i).obj N).val ≅ schemeEtaleZariskiModulePresheaf U B)
      (θU : (normalChartEtaleModule U).obj ((Scheme.Modules.pullback i).obj N) ≅ B),
      isChartEtaleModuleComparison U _ B rU θU.hom ∧
      isChartModulePullbackMap i N A B rP rU m := by
  let F := Sheaf.modulePullback.{u + 1} _ _
    (inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U))
  let θU : (normalChartEtaleModule U).obj ((Scheme.Modules.pullback i).obj N) ≅ B :=
    (normalChartEtaleModulePullbackComparison i).app N ≪≫ F.mapIso θ ≪≫ asIso m
  have hq := Scheme.Modules.isQuasicoherent_pullback i N
  obtain ⟨rU, hr⟩ := exists_chartEtaleModel U _ hq B θU
  exact ⟨rU, θU, hr, chartPullbackComparison_sections i N A B rP θ hθ m rU hr⟩

end HodgeAtoms.Stack
