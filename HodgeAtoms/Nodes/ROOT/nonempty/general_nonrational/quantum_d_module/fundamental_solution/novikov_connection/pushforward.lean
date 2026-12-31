module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
public import HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
import HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward.api.properNumericalCurvePushforward_mk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.api.cycles_of_dimension
import HodgeAtoms.Nodes.def.chow.proper_pushforward_public.map.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.def.proper_numerical_curve_pushforward
open TauCeti.AlgebraicGeometry.Chow (cyclesOfDimension cycleClass cyclesMap)

/-- Numerical pairing against a proper pushforward is pairing against
the pullback of the degree-two cohomology class. -/
theorem numericalPairing_pushforward
    (X Z : Over (Spec (.of ℂ))) [AlgebraicGeometry.IsIntegral X.left] [AlgebraicGeometry.IsIntegral Z.left]
    [IsLocallyNoetherian X.left] [IsLocallyNoetherian Z.left]
    [IsProjective X.hom] [IsProjective Z.hom]
    [LocallyOfFiniteType (X.left ↘ Spec (.of ℂ))]
    [LocallyOfFiniteType (Z.left ↘ Spec (.of ℂ))]
    (m n : ℕ) [SmoothOfRelativeDimension m X.hom] [SmoothOfRelativeDimension n Z.hom]
    [T2Space (ComplexPoint X)] [SecondCountableTopology (ComplexPoint X)]
    [T2Space (ComplexPoint Z)] [SecondCountableTopology (ComplexPoint Z)]
    (p : X ⟶ Z) [IsProper p.left]
    (η : (TopCat.of (ComplexPoint Z)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)
    (d : oneCycleGroup X.left ⧸ ⨅ L, (oneCyclePairing X.hom L).ker) :
    (numericalPairing Z n).2.choose η (properNumericalCurvePushforward p.left (Over.w p) d) =
      (numericalPairing X m).2.choose
        ((TopCat.singularCohomologyMap (complexAnalytification.map p) 2).hom η) d := by
  refine QuotientAddGroup.induction_on d fun z => ?_
  rw [properNumericalCurvePushforward_mk]
  let a : cyclesOfDimension X.left 1 :=
    ⟨z.1, by rw [← oneCycleGroup_eq_cyclesOfDimension]; exact z.2⟩
  let f := complexAnalytification.map p
  refine ((numericalPairing Z n).2.choose_spec.1 η _).trans ?_
  refine Eq.trans ?_ ((numericalPairing X m).2.choose_spec.1
    ((TopCat.singularCohomologyMap f 2).hom η) z).symm
  let b : cyclesOfDimension Z.left 1 :=
    ⟨AlgebraicCycle.map p.left (fun x => Order.height x) (fun y => Order.height y) z.1,
      by rw [← oneCycleGroup_eq_cyclesOfDimension]; exact properCycleMap_support p.left (Over.w p) z⟩
  have hb : b = cyclesMap ℂ p.left a :=
    Subtype.ext (TauCeti.AlgebraicGeometry.Chow.coe_cyclesMap p.left a).symm
  change mixedKroneckerPairing ℂ _ 2 η
      (projectiveCycleClass Z 1 ((1 : ℚ) ⊗ₜ[ℤ] cycleClass b)) =
    mixedKroneckerPairing ℂ _ 2 ((TopCat.singularCohomologyMap f 2).hom η)
      (projectiveCycleClass X 1 ((1 : ℚ) ⊗ₜ[ℤ] cycleClass a))
  rw [hb, ← Chow.ChowGroup.map_cycleClass]
  refine Eq.trans ?_ (mixedKroneckerPairing_naturality ℂ f 2 η _).symm
  exact congrArg (mixedKroneckerPairing ℂ _ 2 η)
    (projectiveCycleClass_proper_pushforward X Z p 1 ((1 : ℚ) ⊗ₜ[ℤ] cycleClass a))

end HodgeAtoms
