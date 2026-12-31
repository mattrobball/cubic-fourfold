module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.etale_model.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.pullback_model.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.kernel_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.conormal_map.api
/-!
# The Zariski model of the étale conormal module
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

/-- The étale conormal module of a square-zero thickening is the realization of the pullback of the
ideal sheaf, through the kernel and conormal comparisons. -/
theorem exists_conormalModel {T T' : Scheme.{u}} (i : T ⟶ T') (hi : Thickening i) :
    ∃ (modelJ : uliftModulePresheaf.{u + 1} T.ringCatSheaf.obj
          ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅
        schemeEtaleZariskiModulePresheaf T (comparisonIdeal i))
      (θJ : (normalChartEtaleModule T).obj ((Scheme.Modules.pullback i).obj i.ker.sheaf) ≅
        comparisonIdeal i)
      (rT' : uliftModulePresheaf.{u + 1} T'.ringCatSheaf.obj i.ker.sheaf.val ≅
        schemeEtaleZariskiModulePresheaf T' ((normalChartEtaleModule T').obj i.ker.sheaf))
      (k : _) (m : _),
      isChartEtaleModuleComparison T _ _ modelJ θJ.hom ∧
      isChartEtaleModuleComparison T' i.ker.sheaf _ rT' (𝟙 _) ∧
      isChartCotangentKernelComparison i k ∧
      isChartConormalModuleMap i k m ∧
      isChartModulePullbackMap i i.ker.sheaf _ (comparisonIdeal i) rT' modelJ m := by
  obtain ⟨rT', hrT'⟩ := exists_chartEtaleModel T' i.ker.sheaf inferInstance _ (Iso.refl _)
  obtain ⟨k, hk⟩ := exists_chartCotangentKernelComparison i hi
  obtain ⟨m, hm⟩ := exists_chartConormalModuleIso i k
  obtain ⟨modelJ, θJ, hθJ, hJ⟩ := exists_chartPullbackModel i i.ker.sheaf inferInstance _ _ rT'
    (Iso.refl _) hrT' m.hom inferInstance
  exact ⟨modelJ, θJ, rT', k, m.hom, hθJ, hrT', hk, hm, hJ⟩

end HodgeAtoms.Stack
