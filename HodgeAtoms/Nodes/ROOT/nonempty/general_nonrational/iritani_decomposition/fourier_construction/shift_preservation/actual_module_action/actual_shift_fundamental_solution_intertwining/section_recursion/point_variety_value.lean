module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.point_variety
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.ordinary_loop_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.three_point_top
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.point_variety.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.point_variety.over.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.borelGlobalRes_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.point_normalization.mixed_pairing_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.point_normalization.analytic_fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.linear_inversion.basic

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

/-- The unit has value one on the fundamental class of the point. -/
theorem unit_rationalFundamentalClass_of_eq (X : Over S) (h : X = Over.mk (𝟙 S))
    [AlgebraicGeometry.IsIntegral X.left] [SmoothOfRelativeDimension 0 X.hom] [IsProjective X.hom] :
    mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X)) (2 * 0)
      (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint X)))
      (rationalFundamentalClass 0 X) = 1 := by
  subst h
  refine (congrArg (mixedKroneckerPairing ℂ _ 0 _)
    ((rationalFundamentalClass_eq_analytic_orientation 0 _).trans
      complexSpec_rationalFundamentalClass)).trans ?_
  exact mixedKroneckerPairing_unit_vertex ℂ _ _

/-- The ordinary pairing of the unit of the point with itself is one. -/
theorem pointVariety_pairing_one : ordinaryPoincarePairing pointVariety 1 1 = 1 := by
  have hs : SmoothOfRelativeDimension 0 pointVariety.over.hom := by
    have h : SmoothOfRelativeDimension (TopologicalSpace.dim pointVariety.over.left)
      pointVariety.over.hom := inferInstance
    rwa [pointVariety_dim] at h
  refine (congrArg (fun z => ordinaryPoincarePairing pointVariety z 1)
    (one_ordinaryCohomologyRing (ComplexPoint pointVariety.over))).trans ?_
  refine (ordinaryPoincarePairing_top_unit pointVariety 0 pointVariety_dim _).trans ?_
  exact unit_rationalFundamentalClass_of_eq _ pointVariety_over

/-- The equivariant integral of a class of the point is the class itself. -/
@[blueprint "HodgeAtoms.pointVariety_value"]
theorem pointVariety_value (q : Polynomial ℂ) :
    letI := pointVarietyModObj
    letI := pointVarietyAction
    letI : ContinuousSMul ℂˣ (ComplexPoint pointVariety.over) := ⟨continuous_snd⟩
    IsGeometricBorelDescendantValue pointVariety 3 0
      ![Polynomial.aeval (borelLambda (ComplexPoint pointVariety.over) ℂ) q, 1, 1]
      (fun _ => 0) q := by
  letI := pointVarietyModObj
  letI := pointVarietyAction
  letI : ContinuousSMul ℂˣ (ComplexPoint pointVariety.over) := ⟨continuous_snd⟩
  have hsub := pointVariety_complexPoint_subsingleton
  have h := IsGeometricBorelDescendantValue.of_top pointVariety
    (fun _ _ => Subsingleton.elim _ _) 1 (fun k hk => by
      rw [pointVariety_dim]
      by_contra hk0
      refine hk ?_
      rw [DirectSum.one_def, DirectSum.of_eq_of_ne _ _ _ (fun h => hk0 (h.trans (mul_zero 2).symm))]) 1
    (by rw [borelGlobalRes_unit]; exact pointVariety_pairing_one)
    ![Polynomial.aeval (borelLambda (ComplexPoint pointVariety.over) ℂ) q, 1, 1] q
    (by simp [List.ofFn_succ])
  rwa [Polynomial.C_1, mul_one] at h

end HodgeAtoms
