module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.bulk_correlator_coefficient
public import Other.AlgebraicTopology.Singular.CohomologyZero
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.bulk_restriction.structure_constant_specialization.leaf1.insertion_and_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted.fixed_class_polynomiality

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- Unit vanishing for the signed bulk correlator coefficient: at a profile with positive
unit exponent every ordered insertion list contains a unit beyond the three fixed
insertions, each numerical correlator has at least four markings, and
`primaryCorrelator_eq_zero_of_unit` (permutation to the first slot followed by unit
forgetting) kills every homology summand. -/
@[blueprint "bulk_correlator_coefficient_unit_vanishing"]
theorem bulkCorrelatorCoefficient_unit_vanishing
    (Y : SmoothProjectiveComplexVariety) (L : ℕ)
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ)
    (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
    (hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over))))
    (i j k : Fin (L + 1)) (d : effectiveNumericalCurveClasses Y.over.hom)
    (I : Fin (L + 1) → ℕ) (hI : 0 < I 0) :
    bulkCorrelatorCoefficient Y φ deg hφ i j k d I = 0 := by
  obtain ⟨h1, -, h3⟩ :=
    structureConstantSpecializationLeaf1_insertion_and_unit Y L φ deg hφ hunit
  have hγ0 : bulkCorrelatorInsertion Y φ 0 = DirectSum.of _ 0
      (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Y.over))) :=
    (h1 0).trans h3
  have hm : 0 < ∑ t, I t := by
    have hle := Finset.single_le_sum (f := I) (fun t _ => Nat.zero_le (I t))
      (Finset.mem_univ (0 : Fin (L + 1)))
    omega
  simp only [bulkCorrelatorCoefficient, bulkCoefficient]
  refine Finset.sum_eq_zero fun ℓ hℓ => ?_
  have hprof : bulkProfile ℓ = I := (Finset.mem_filter.mp hℓ).2
  have hprof0 : bulkProfile ℓ 0 = I 0 := congrFun hprof 0
  have hpos : 0 < bulkProfile ℓ 0 := by rw [hprof0]; exact hI
  obtain ⟨a0, ha0mem⟩ := Finset.card_pos.mp hpos
  have ha0 : ℓ a0 = 0 := (Finset.mem_filter.mp ha0mem).2
  have hslot : (Fin.append
        ![bulkCorrelatorInsertion Y φ i, bulkCorrelatorInsertion Y φ j,
          bulkCorrelatorInsertion Y φ k]
        (fun a => bulkCorrelatorInsertion Y φ (ℓ a))) (Fin.natAdd 3 a0) =
      DirectSum.of _ 0
        (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Y.over))) := by
    rw [Fin.append_right, ha0]
    exact hγ0
  have hnum : numericalPrimaryCorrelator Y (3 + ∑ t, I t) d
      (Fin.append ![bulkCorrelatorInsertion Y φ i, bulkCorrelatorInsertion Y φ j,
        bulkCorrelatorInsertion Y φ k]
        (fun a => bulkCorrelatorInsertion Y φ (ℓ a))) = 0 := by
    unfold numericalPrimaryCorrelator
    rw [_root_.sum_apply]
    refine Finset.sum_eq_zero fun β _ => ?_
    exact primaryCorrelator_eq_zero_of_unit Y (3 + ∑ t, I t) (by omega) β _
      (Fin.natAdd 3 a0) hslot
  simp [hnum]

end HodgeAtoms
