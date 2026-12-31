module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.value
public import HodgeAtoms.Nodes.change.represented_stable_map_numerical_fiber
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.torus_word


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
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)
local notation "P" => MvPolynomial Bool ℂ

/-- If a numerical class is the only possible section class of a given equivariant curve class, the
section invariant is the invariant of that numerical class. -/
@[blueprint "HodgeAtoms.SeidelVariety.sectionCorrelator_eq_single"]
theorem SeidelVariety.sectionCorrelator_eq_single {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (E : SeidelVariety k Y) (sec : EquivariantNumericalCurveGroup Y.over)
    (ε : effectiveNumericalCurveClasses E.variety.structureMap)
    (h₁ : ∀ ε', E.IsSectionClass ε' sec → ε' = ε)
    (h₂ : Nonempty (representedStableMapNumericalFiber E.variety ε) → E.IsSectionClass ε sec)
    (v : List (torusBorelCohomology Bool (SeidelSpace k (ComplexPoint Y.over)))) :
    letI := E.action
    letI := E.pointsAction
    letI := E.pointsAction_continuousSMul
    E.sectionCorrelator sec v = torusGromovWitten E.variety E.isLoopTorusAction
      (v.map E.classes).length ε (v.map E.classes).get := by
  classical
  letI := E.action
  letI := E.pointsAction
  letI := E.pointsAction_continuousSMul
  have norm : ∀ (m : ℕ) (u : List (torusBorelCohomology Bool (ComplexPoint E.variety.over)))
      (hm : u.length = m), torusGromovWitten E.variety E.isLoopTorusAction u.length ε u.get =
        torusGromovWitten E.variety E.isLoopTorusAction m ε
          (fun i => u[i.val]'(by rw [hm]; exact i.isLt)) := by
    intro m u hm
    subst m
    rfl
  have hval : torusGromovWitten E.variety E.isLoopTorusAction v.length ε
      (fun i => E.classes (v.get i)) = torusGromovWitten E.variety E.isLoopTorusAction
        (v.map E.classes).length ε (v.map E.classes).get := by
    rw [norm v.length (v.map E.classes) (List.length_map _)]
    congr 1
    funext i
    exact (List.getElem_map _).symm
  rw [← hval]
  unfold SeidelVariety.sectionCorrelator
  refine (finsum_eq_single _ ε fun ε' hε' => ?_).trans ?_
  · exact if_neg fun h => hε' (h₁ ε' h)
  · by_cases h : E.IsSectionClass ε sec
    · exact if_pos h
    · refine (if_neg h).trans (Eq.symm ?_)
      exact torusGromovWitten_eq_zero_of_isEmpty E.variety E.isLoopTorusAction _ ε
        (not_nonempty_iff.mp fun hn => h (h₂ hn)) _

/-- If no numerical class is a section class of a given equivariant curve class, the section
invariant is zero. -/
@[blueprint "HodgeAtoms.SeidelVariety.sectionCorrelator_eq_zero"]
theorem SeidelVariety.sectionCorrelator_eq_zero {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (E : SeidelVariety k Y) (sec : EquivariantNumericalCurveGroup Y.over)
    (h : ∀ ε, ¬ E.IsSectionClass ε sec)
    (v : List (torusBorelCohomology Bool (SeidelSpace k (ComplexPoint Y.over)))) :
    E.sectionCorrelator sec v = 0 := by
  classical
  unfold SeidelVariety.sectionCorrelator
  exact (finsum_congr fun ε => if_neg (h ε)).trans finsum_zero

end HodgeAtoms
