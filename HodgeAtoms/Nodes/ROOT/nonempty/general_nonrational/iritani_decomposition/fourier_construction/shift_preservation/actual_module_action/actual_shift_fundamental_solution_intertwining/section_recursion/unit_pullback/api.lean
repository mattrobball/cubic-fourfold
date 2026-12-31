module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.realization_unit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.resolution.chart_frames
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.singlePullbackIsIsoOfFiniteLocallyFree
public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
open MonoidalCategory
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)

unseal dmModulePullback in
theorem seidelUnitPullback {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (f : StackInGroupoids.Hom X (schemeStack S)) :
    IsIso (dmDegreeZeroPullback f (schemeStack_isDeligneMumford S) hX
      ((normalChartEtaleModule S).obj (𝟙_ (S).Modules))) := by
  let K : FiniteLocallyFreeSheaf S := ⟨𝟙_ (S).Modules, by constructor <;> infer_instance⟩
  obtain ⟨q,hq,hfin⟩ := normalChartEtaleModule_frames_of_rank S K (K.rank default)
    (fun p => congrArg K.rank (Subsingleton.elim p _))
  haveI : q.IsFiniteType := ⟨fun i => ⟨Finite.of_equiv _ (Classical.choice (hfin i)).symm⟩⟩
  haveI := hq
  unfold dmDegreeZeroPullback
  exact singlePullbackIsIsoOfFiniteLocallyFree _ _ _ _ ⟨q.isLocallyFree, q.isFinitePresentation⟩
end HodgeAtoms
