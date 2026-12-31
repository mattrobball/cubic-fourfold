module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartModulePullbackMap
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartModulePullbackMap

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

open HodgeAtoms.SchemeEtaleZariski MonoidalCategory

local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

alias isChartModulePullbackMap_eq := isChartModulePullbackMap.eq_def

/-- Evaluate the defining equation at the given module morphism. -/
theorem isChartModulePullbackMap_iff {U P : Scheme.{u}} (i : U ⟶ P) (N : P.Modules)
    (A : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing P)))
    (B : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))
    (rP : uliftModulePresheaf.{u+1} P.ringCatSheaf.obj N.val ≅
      schemeEtaleZariskiModulePresheaf P A)
    (rU : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj
        ((Scheme.Modules.pullback i).obj N).val ≅ schemeEtaleZariskiModulePresheaf U B)
    (m : (Sheaf.modulePullback.{u+1} _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap i)
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)))).obj A ⟶ B) :
    type_of% (iff_of_eq (congrFun (isChartModulePullbackMap_eq i N A B rP rU) m)) :=
  iff_of_eq (congrFun (isChartModulePullbackMap_eq i N A B rP rU) m)

end HodgeAtoms.Stack
