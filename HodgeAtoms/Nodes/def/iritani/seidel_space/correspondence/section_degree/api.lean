module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.grading
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.novikovCurveDegree
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.degree
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.value.api

public noncomputable section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- A nonzero coefficient in the sum over section classes is witnessed by
a section class whose Novikov degree satisfies the dimension equation. -/
theorem SeidelVariety.sectionCorrelator_exists_section_coeff_degree {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (E : SeidelVariety k Y) (sec : EquivariantNumericalCurveGroup Y.over)
    (v : List (torusBorelCohomology Bool (SeidelSpace k (ComplexPoint Y.over))))
    (e : Fin v.length → ℕ)
    (hv : ∀ i, v.get i ∈ torusBorelDegree Bool (SeidelSpace k (ComplexPoint Y.over)) (e i))
    (m : Bool →₀ ℕ) (hm : (E.sectionCorrelator sec v).coeff m ≠ 0) :
    ∃ ε : effectiveNumericalCurveClasses E.variety.structureMap, E.IsSectionClass ε sec ∧
      2 * ((m true + m false : ℕ) : ℤ) =
        (∑ i, (e i : ℤ)) - 2 * (TopologicalSpace.dim E.variety.over.left : ℤ) -
          novikovCurveDegree E.variety ε - 2 * (v.length : ℤ) + 6 := by
  classical
  let := E.action
  let := E.pointsAction
  let := E.pointsAction_continuousSMul
  let w := fun i : Fin v.length => E.classes (v.get i)
  have hw : ∀ i, w i ∈ torusBorelDegree Bool (ComplexPoint E.variety.over) (e i) :=
    fun i => E.classes_mem_degree (hv i)
  have h : MvPolynomial.lcoeff ℂ m (E.sectionCorrelator sec v) ≠ 0 := hm
  unfold SeidelVariety.sectionCorrelator at h
  rw [finsum_def] at h
  split at h
  · rw [map_sum] at h
    obtain ⟨ε, _, hε⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    by_cases hs : E.IsSectionClass ε sec
    · rw [ite_eq_left hs] at hε
      exact ⟨ε, hs, isTorusGromovWittenValue_coeff_degree E.variety v.length ε w e hw _
        (isTorusGromovWittenValue_torusGromovWitten E.variety E.isLoopTorusAction
          v.length ε w) m hε⟩
    · rw [ite_eq_right hs, map_zero] at hε
      exact (hε rfl).elim
  · exact (h (map_zero _)).elim

end HodgeAtoms
