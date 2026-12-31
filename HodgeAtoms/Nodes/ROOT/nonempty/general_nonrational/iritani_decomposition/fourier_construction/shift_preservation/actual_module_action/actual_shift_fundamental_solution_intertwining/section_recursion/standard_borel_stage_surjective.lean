module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.standard_borel_stage
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.borel_stage_surjective
import HodgeAtoms.Nodes.«def».iritani.borel_lefschetz_exists
import HodgeAtoms.Nodes.«def».iritani.borel_lefschetz_class
import HodgeAtoms.Nodes.«def».iritani.ordinary_vanish_above_dimension
import HodgeAtoms.Nodes.«def».iritani.master_borel_blowup_coordinates.ordinary_finite
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.ordinary_pullback_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.ordinary_pullback_id

public noncomputable section


open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Every ordinary class of the finite model is the restriction of an equivariant class. -/
@[blueprint "HodgeAtoms.StandardBorelStage.restrict_surjective"]
theorem StandardBorelStage.restrict_surjective {s : ℕ} (hs : 2 ≤ s) {b : StandardBorelBase s}
    (W : SmoothProjectiveComplexVariety)
    [ModObj (T₁).X W.over] [MulAction ℂˣ (ComplexPoint W.over)]
    [ContinuousSMul ℂˣ (ComplexPoint W.over)]
    (action : IsRankOneTorusAction W) (V : StandardBorelStage b W)
    (y : OrdinaryCohomologyRing (ComplexPoint V.variety.over) ℂ) :
    ∃ x : BorelCohomologyRing (ComplexPoint W.over) ℂ,
      ordinaryCohomologyPullback ℂ V.points.toContinuousMap
        (borelStageRestriction (ComplexPoint W.over) s x) = y := by
  classical
  have hint : IsIntegral W.over.left := inferInstance
  let n := TopologicalSpace.dim W.over.left
  have hdim : SmoothOfRelativeDimension n W.over.hom :=
    SmoothOfRelativeDimension.of_isIntegral W.over.hom
  obtain ⟨a, ha⟩ := exists_borel_lefschetz_class W action n
  have key := borelStageRestriction_surjective_of_lambda_injective (ComplexPoint W.over) s (by omega)
    (borelLambda_injective_of_lefschetz_class (ComplexPoint W.over) a n
      (ordinaryCohomologyRing_vanish_above_dimension W n) ha)
    (fun d => by
      have := moduleFinite_singularCohomology_complexPoint W.over d
      exact (Module.finite_dual_iff ℂ).mp (Module.Finite.equiv
        ((TopCat.of (ComplexPoint W.over)).singularCohomologyDualEquiv (k := ℂ) d)))
  obtain ⟨x, hx⟩ := key (ordinaryCohomologyPullback ℂ V.points.symm.toContinuousMap y)
  refine ⟨x, ?_⟩
  rw [hx, ← ordinaryCohomologyPullback_comp]
  have hid : V.points.symm.toContinuousMap.comp V.points.toContinuousMap =
      ContinuousMap.id (ComplexPoint V.variety.over) :=
    ContinuousMap.ext fun z => V.points.symm_apply_apply z
  rw [hid]
  exact ordinaryCohomologyPullback_id _ _

end HodgeAtoms
