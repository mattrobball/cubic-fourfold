module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.etale_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.ordinary_smooth_fibre_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.represented_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap

public noncomputable section


open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

local notation "ch[" Y "]" => DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint (SmoothProjectiveComplexVariety.over Y))))
local notation "HQ(" Y "," K ")" => OrdinaryCohomologyRing (ComplexPoint (SmoothProjectiveComplexVariety.over Y)) K
/-- The product in the cohomology of a smooth projective variety. -/
local notation "mul(" Y "," K "," a "," b ")" =>
  (@HMul.hMul (HQ(Y, K)) (HQ(Y, K)) (HQ(Y, K)) instHMul a b)

/-- Rational form of the comparison of invariants with the preimage of a smooth divisor. -/
@[blueprint "HodgeAtoms.descendantCorrelators_smooth_fibre"]
theorem descendantCorrelators_smooth_fibre (V V' Q D : SmoothProjectiveComplexVariety)
    (f : V.over ⟶ Q.over) [Smooth f.left] (j : V'.over ⟶ V.over) [IsClosedImmersion j.left]
    (g : V'.over ⟶ D.over) (i : D.over ⟶ Q.over) [IsClosedImmersion i.left]
    (cart : IsPullback j g f i)
    (dim : TopologicalSpace.dim Q.over.left = TopologicalSpace.dim D.over.left + 1)
    (hloc : IsEtaleLocallyProduct f.left Q.structureMap)
    (u : (TopCat.of (ComplexPoint Q.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2)
    (hu : ∀ y : OrdinaryCohomologyRing (ComplexPoint Q.over) ℂ,
      complexDescendantCorrelator Q 3 (fun _ => 0) 0 ![ch[Q] (DirectSum.of _ 2 u), y, 1] =
        complexDescendantCorrelator D 3 (fun _ => 0) 0
          ![ordinaryCohomologyPullback ℂ (complexAnalytification.map i).hom y, 1, 1])
    [IsProper g.left] (n : ℕ) (δ : effectiveNumericalCurveClasses V'.structureMap)
    (hδ : properNumericalCurvePushforward g.left (Over.w g) δ.val = 0)
    (huniq : ∀ δ', numericalInclusionPushforward j.left (Over.w j) δ' =
      numericalInclusionPushforward j.left (Over.w j) δ → δ' = δ)
    (w : Fin (n + 1) → OrdinaryCohomologyRing (ComplexPoint V.over) ℚ) :
    (descendantCorrelators V (n + 1) (fun _ => 0)).2
        (numericalInclusionPushforward j.left (Over.w j) δ)
        (Function.update w 0
          mul(V, ℚ, ordinaryCohomologyPullback ℚ (complexAnalytification.map f).hom
            (DirectSum.of _ 2 u), w 0)) =
      (descendantCorrelators V' (n + 1) (fun _ => 0)).2 δ
        (fun k => ordinaryCohomologyPullback ℚ (complexAnalytification.map j).hom (w k)) := by
  classical
  refine Eq.trans (by apply descendantCorrelators_snd_apply) (Eq.trans ?_
    (Eq.symm (by apply descendantCorrelators_snd_apply)))
  refine Eq.trans ?_ (Finset.sum_fiberwise_of_maps_to
    (g := IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j))
    (t := (representedStableMapHomologyClasses_finite V
      (numericalInclusionPushforward j.left (Over.w j) δ)).toFinset)
    (fun β' hβ' => (Set.Finite.mem_toFinset _).mpr (representedStableMapHomologyClasses_inclusion
      V V' j δ β' ((Set.Finite.mem_toFinset _).mp hβ')))
    (fun β' => (descendantCorrelators V' (n + 1) (fun _ => 0)).1 β'
      (fun k => ordinaryCohomologyPullback ℚ (complexAnalytification.map j).hom (w k))))
  refine Finset.sum_congr rfl fun β hβ => ?_
  exact descendantCorrelators_smooth_fibre_class V V' Q D f j g i cart dim hloc u hu n δ hδ huniq β
    ((Set.Finite.mem_toFinset _).mp hβ) w

end HodgeAtoms
