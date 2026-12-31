module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.borel_marking_symmetry.value_perm.api
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value
import all HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex
import all HodgeAtoms.Nodes.def.iritani.borel_marking_symmetry.value_perm.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.mixed_swap
import HodgeAtoms.Nodes.def.iritani.borel_marking_symmetry.stage_swap.api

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
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

variable (Y : SmoothProjectiveComplexVariety) [ModObj (T₁).X Y.over]
  [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]

/-- Every geometric Borel stage admits an automorphism covering an adjacent
marking transposition, from the mixed marking swap. -/
theorem stage_perm_adjacent (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap)
    (i j : Fin n) (hij : j.val = i.val + 1) :
    ∀ (stages : ∀ s, FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d) n s (2 * s)
        (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s))
      (_mark : ∀ s (x : representedStableMapNumericalFiber Y d),
        IsGeometricStableMapBorelStage Y n x.val.2 s ((stages s).reindex (fun _ : PUnit.{1} => x)))
      (s : ℕ) (x : representedStableMapNumericalFiber Y d),
      ∃ c : (stages s).P ⟶ (stages s).P,
        complexAnalytification.map c ≫ (stages s).p = (stages s).p ∧
        (∀ t : Fin n, complexAnalytification.map c ≫ (stages s).pr t =
          (stages s).pr (Equiv.swap i j t)) ∧
        ∀ (b : Fin n → ℕ) (t : ℕ)
          (hAdeg : (stageCappedCycle (stages s) x b).1 = (t : ℤ))
          (hSdeg : (stageCappedCycle (stages s) x (b ∘ Equiv.swap i j)).1 = (t : ℤ)),
          homologyMap ℚ (2 * t) (complexAnalytification.map c)
            (stageEvaluationCycle (stages s) x b t hAdeg) =
          stageEvaluationCycle (stages s) x (b ∘ Equiv.swap i j) t hSdeg := by
  intro stages mark s x
  let D := (stages s).reindex (fun _ : PUnit.{1} => x)
  obtain ⟨p, q, r, hr, hp, hpr, hq, he, hv, hψ, hc⟩ :=
    exists_mixed_stage_marking_swap Y n s x.val.2 D (mark s x) i j hij
  refine ⟨p, hp, hpr, fun k t h1 h2 => ?_⟩
  exact stageEvaluationCycle_pushforward D PUnit.unit p q hq r hr he k
    (k ∘ Equiv.swap i j) t h1 h2
    (stageCappedCycle_swap_pushforward D PUnit.unit i j r hr hv hψ hc k (t : ℤ) h1 h2)

end HodgeAtoms
