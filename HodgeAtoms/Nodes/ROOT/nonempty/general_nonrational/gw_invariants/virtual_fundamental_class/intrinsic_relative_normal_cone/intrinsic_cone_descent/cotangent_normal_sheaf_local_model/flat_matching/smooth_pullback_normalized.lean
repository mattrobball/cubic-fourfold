module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartEtaleModuleComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartModulePullbackMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.pullback_model.sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.etale_model.api
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

set_option backward.isDefEq.respectTransparency false in
/-- The normalized pullback model: the identity on the étale realization of
the pulled-back module is its Zariski model comparison, and the inverse of
the canonical comparison composed with the pulled-back comparison is the
chart pullback map. -/
theorem exists_chartPullbackModel_normalized {U P : Scheme.{u}} (i : U ⟶ P)
    (Ω : P.Modules) (hΩ : Ω.IsQuasicoherent)
    (E : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing P)))
    (rP : uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj Ω.val ≅
      schemeEtaleZariskiModulePresheaf P E)
    (θ : (normalChartEtaleModule P).obj Ω ≅ E)
    (hθ : isChartEtaleModuleComparison P Ω E rP θ.hom) :
    ∃ (rU : uliftModulePresheaf.{u + 1} U.ringCatSheaf.obj
          ((Scheme.Modules.pullback i).obj Ω).val ≅
        schemeEtaleZariskiModulePresheaf U
          ((normalChartEtaleModule U).obj ((Scheme.Modules.pullback i).obj Ω)))
      (μ : (Sheaf.modulePullback.{u + 1} _ _
          (inducedEtaleRingedToposMorphism (schemeStackMap i)
            (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
            (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)))).obj E ≅
        (normalChartEtaleModule U).obj ((Scheme.Modules.pullback i).obj Ω)),
      isChartEtaleModuleComparison U _ _ rU (𝟙 _) ∧
      isChartModulePullbackMap i Ω E _ rP rU μ.hom := by
  haveI : Ω.IsQuasicoherent := hΩ
  let t := (normalChartEtaleModulePullbackComparison i).app Ω ≪≫
    (Sheaf.modulePullback.{u + 1} _ _ _).mapIso θ
  let μ : (Sheaf.modulePullback.{u + 1} _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap i)
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)))).obj E ≅
      (normalChartEtaleModule U).obj ((Scheme.Modules.pullback i).obj Ω) := t.symm
  obtain ⟨rU, hr⟩ := exists_chartEtaleModel U ((Scheme.Modules.pullback i).obj Ω)
    (Scheme.Modules.isQuasicoherent_pullback i Ω)
    ((normalChartEtaleModule U).obj ((Scheme.Modules.pullback i).obj Ω)) (Iso.refl _)
  have hcomp : (normalChartEtaleModulePullbackComparison i).hom.app Ω ≫
        (Sheaf.modulePullback.{u + 1} _ _
          (inducedEtaleRingedToposMorphism (schemeStackMap i)
            (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
            (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)))).map θ.hom ≫
        μ.hom = 𝟙 _ :=
    t.hom_inv_id
  have hr' : isChartEtaleModuleComparison U _ _ rU
      ((normalChartEtaleModulePullbackComparison i).hom.app Ω ≫
        (Sheaf.modulePullback.{u + 1} _ _
          (inducedEtaleRingedToposMorphism (schemeStackMap i)
            (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
            (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)))).map θ.hom ≫
        μ.hom) := by
    rw [hcomp]
    exact hr
  exact ⟨rU, μ, hr,
    chartPullbackComparison_sections i Ω E _ rP θ hθ μ.hom rU hr'⟩

end HodgeAtoms.Stack
