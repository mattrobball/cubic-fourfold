module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.conormal_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.realization.api
/-!
# The étale conormal module on scheme charts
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

/-- The étale conormal module of a square-zero thickening pulls back, on scheme charts, to the
quasi-coherent pullback of the scheme conormal module. -/
theorem exists_conormalRealization {T T' : Scheme.{u}} (i : T ⟶ T') (hi : Thickening i)
    {P : StackInGroupoids.{u}} (hP : IsDeligneMumford P)
    (πP : StackInGroupoids.Hom P (schemeStack T))
    (X : AlgSpace.{u}) (π : X ⟶ AlgSpace.ofScheme.obj T)
    (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (eπ : Cell(ofAlgSpace X, schemeStack T; r.vcomp πP, algebraicSpaceStackMap π)) :
    ∃ eJ : (restrictModuleToSchemeCharts X).obj
          (dmModulePullbackObj hP (algebraicSpace_isDeligneMumford X) r
            (dmModulePullbackObj (SDM T) hP πP (comparisonIdeal i))) ≅
        quasiCoherentPullback X T π ((Scheme.Modules.pullback i).obj i.ker.sheaf)
          (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf),
    ∃ (modelJ : uliftModulePresheaf.{u + 1} T.ringCatSheaf.obj
          ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅
        schemeEtaleZariskiModulePresheaf T (comparisonIdeal i))
      (rT' : uliftModulePresheaf.{u + 1} T'.ringCatSheaf.obj i.ker.sheaf.val ≅
        schemeEtaleZariskiModulePresheaf T' ((normalChartEtaleModule T').obj i.ker.sheaf))
      (k : _) (m : _),
      isChartEtaleModuleComparison T' i.ker.sheaf _ rT' (𝟙 _) ∧
      isChartCotangentKernelComparison i k ∧
      isChartConormalModuleMap i k m ∧
      isChartModulePullbackMap i i.ker.sheaf _ (comparisonIdeal i) rT' modelJ m ∧
      isChartPullbackRealizationIso hP πP X r π eπ _
        (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf) _ modelJ eJ := by
  obtain ⟨modelJ, θJ, rT', k, m, hθJ, hrT', hk, hm, hJ⟩ := exists_conormalModel i hi
  obtain ⟨eJ, heJ⟩ := exists_chartPullbackRealizationIso hP πP X r π eπ _
    (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf) _ modelJ θJ hθJ
  exact ⟨eJ, modelJ, rT', k, m, hrT', hk, hm, hJ, heJ⟩

end HodgeAtoms.Stack
