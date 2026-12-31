module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.numerical_bulk_series_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_pullback.child3.right_unit_base_nonconstant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.bulk_restriction.structure_constant_specialization.leaf1.insertion_and_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.bulk_correlator_series_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_at_zero.degree_zero_primary_correlators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.nef_degree_raising.unit_scalar_cancellation_zero_integration
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.hodge_adapted_rational_basis_exists.unit_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkCoefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.cohomology_cup_algebra
import HodgeAtoms.Blueprint.Attr

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes in
/-- Coefficients of the bulk correlator series with the unit in the second fixed
slot: the Poincaré pairing at the constant term, zero elsewhere. -/
@[blueprint "right_unit_base_constant_coeff"]
theorem bulkCorrelatorSeries_rightUnit_coeff
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (L : ℕ)
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ)
    (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
    (hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over))))
    (i k : Fin (L + 1)) (w : ℤ)
    (K : {I : Fin (L + 1) →₀ ℕ // ∀ j, (deg j : ZMod 2) = 1 → I j ≤ 1})
    (curve : effectiveNumericalCurveClasses Y.over.hom) :
    numericalBulkSeriesCoefficient Y A hA L φ deg hφ hunit
        (bulkCorrelatorSeries Y A hA L φ deg hφ hunit i 0 k) w K curve =
      if w = (deg i : ℤ) + deg 0 + deg k -
            2 * (TopologicalSpace.dim Y.over.left : ℤ) ∧ K.1 = 0 ∧ curve = 0 then
        (quantumPoincareBasis Y φ).2.2 ((quantumPoincareBasis Y φ).1 i)
          ((quantumPoincareBasis Y φ).1 k)
      else 0 := by
  by_cases hconst : w = (deg i : ℤ) + deg 0 + deg k -
        2 * (TopologicalSpace.dim Y.over.left : ℤ) ∧ K.1 = 0 ∧ curve = 0
  · rw [if_pos hconst]
    obtain ⟨hw, hK, hcurve⟩ := hconst
    subst hw
    subst hcurve
    rw [bulkCorrelatorSeries_coefficient Y A hA L φ deg hφ hunit i 0 k _ K 0]
    rw [if_pos rfl]
    have hI : (K.1 : Fin (L + 1) → ℕ) = 0 := by
      funext j
      simp [hK]
    rw [hI]
    have hbulk0 : bulkCoefficient (fun t => (deg t : ℤ))
        (fun m ℓ => numericalPrimaryCorrelator Y (3 + m) 0
          (fun t => bulkCorrelatorInsertion Y (fun s => φ s) (Fin.append ![i, 0, k] ℓ t)))
        (fun (m : ℕ) (ℓ : Fin m → Fin (L + 1)) => ((-1 : ℤˣ) ^ (∑ t : Fin m, deg (ℓ t) *
          (deg i + deg 0 + deg k + ∑ u ∈ Finset.univ.filter (· < t), deg (ℓ u)))))
        (0 : Fin (L + 1) → ℕ) =
        numericalPrimaryCorrelator Y 3 0
          (fun t => bulkCorrelatorInsertion Y (fun s => φ s)
            (Fin.append ![i, 0, k] (fun t => Fin.elim0 t) t)) := by
      have hz := bulkCoefficient_zero_profile (fun t => (deg t : ℤ))
        (fun m ℓ => numericalPrimaryCorrelator Y (3 + m) 0
          (fun t => bulkCorrelatorInsertion Y (fun s => φ s) (Fin.append ![i, 0, k] ℓ t)))
        (fun (m : ℕ) (ℓ : Fin m → Fin (L + 1)) => ((-1 : ℤˣ) ^ (∑ t : Fin m, deg (ℓ t) *
          (deg i + deg 0 + deg k + ∑ u ∈ Finset.univ.filter (· < t), deg (ℓ u)))))
        (fun t => Fin.elim0 t)
      rw [hz, bulkKoszulSign_empty]
      simp
    rw [hbulk0]
    have htup : (fun t => bulkCorrelatorInsertion Y (fun s => φ s)
          (Fin.append ![i, 0, k] (fun t => Fin.elim0 t) t)) =
        ![bulkCorrelatorInsertion Y (fun s => φ s) i,
          bulkCorrelatorInsertion Y (fun s => φ s) 0,
          bulkCorrelatorInsertion Y (fun s => φ s) k] := by
      funext t
      induction t using Fin.addCases with
      | left s =>
        fin_cases s <;> simp [Fin.append_left, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons]
      | right a => exact Fin.elim0 a
    rw [htup]
    letI : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.structureMap :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
    rw [(degree_zero_primary_correlators Y (TopologicalSpace.dim Y.over.left)).1]
    obtain ⟨h1, -, h3⟩ :=
      structureConstantSpecializationLeaf1_insertion_and_unit Y L φ deg hφ hunit
    have hTau : ∀ t, bulkCorrelatorInsertion Y (fun s => φ s) t =
        complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over))
          ((quantumPoincareBasis Y φ).1 t) :=
      fun t => h1 t
    have hins : bulkCorrelatorInsertion Y (fun s => φ s) 0 =
        DirectSum.of _ 0
          (TopCat.singularCohomologyZeroOne (k := ℂ)
            (TopCat.of (ComplexPoint Y.over))) := (h1 0).trans h3
    have hone : bulkCorrelatorInsertion Y (fun s => φ s) 0 = 1 := by
      rw [hins]
      exact ((singularCohomologyCupAlgebra (TopCat.of (ComplexPoint Y.over)) ℂ).2.1.trans
        (congrArg (DirectSum.of _ 0) (TopCat.singularCohomologyZeroOne_def _).symm)).symm
    have hTauUnit : complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over))
        (DirectSum.of (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) 0
          (Singular.cohomologyUnitZero ℂ (TopCat.of (ComplexPoint Y.over)))) = 1 := by
      have hto : complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over))
          (DirectSum.of (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) 0
            (Singular.cohomologyUnitZero ℂ (TopCat.of (ComplexPoint Y.over)))) =
          DirectSum.of (fun r => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 0
            ((complexBettiCompare (TopCat.of (ComplexPoint Y.over)) 0).symm
              (Singular.cohomologyUnitZero ℂ (TopCat.of (ComplexPoint Y.over)))) := by
        change DirectSum.lmap (fun r => ((complexBettiCompare
              (TopCat.of (ComplexPoint Y.over)) r).symm).toLinearMap)
            (DirectSum.lof ℂ ℕ (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) 0
              (Singular.cohomologyUnitZero ℂ (TopCat.of (ComplexPoint Y.over)))) = _
        rw [DirectSum.lmap_lof]
        rfl
      rw [hto]
      have hcomp : complexBettiCompare (TopCat.of (ComplexPoint Y.over)) 0 =
          (cochainModelComparison ℂ (TopCat.of (ComplexPoint Y.over)) 0).symm.toLinearEquiv := by
        have hc : Classical.choose (betti_hc_cochain_comparison ℂ)
            (TopCat.of (ComplexPoint Y.over)) =
            bettiHcCochainIso ℂ (TopCat.of (ComplexPoint Y.over)) := by
          apply Iso.ext
          ext j φ'
          exact (Classical.choose_spec (betti_hc_cochain_comparison ℂ)).1 _ j φ'
        rw [complexBettiCompare_eq_choose, hc]
        rfl
      have hsymm : (complexBettiCompare (TopCat.of (ComplexPoint Y.over)) 0).symm
          (Singular.cohomologyUnitZero ℂ (TopCat.of (ComplexPoint Y.over))) =
          TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Y.over)) := by
        rw [LinearEquiv.symm_apply_eq, hcomp]
        exact (cochainModelComparison_symm_singularCohomologyZeroOne ℂ _).symm
      rw [hsymm]
      exact ((singularCohomologyCupAlgebra (TopCat.of (ComplexPoint Y.over)) ℂ).2.1.trans
        (congrArg (DirectSum.of _ 0) (TopCat.singularCohomologyZeroOne_def _).symm)).symm
    have hprod : bulkCorrelatorInsertion Y (fun s => φ s) i *
          bulkCorrelatorInsertion Y (fun s => φ s) 0 *
          bulkCorrelatorInsertion Y (fun s => φ s) k =
        complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over))
            (DirectSum.of (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) 0
              (Singular.cohomologyUnitZero ℂ (TopCat.of (ComplexPoint Y.over)))) *
          complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over))
            ((quantumPoincareBasis Y φ).1 i) *
          complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over))
            ((quantumPoincareBasis Y φ).1 k) := by
      rw [hTau i, hTau k, hone, hTauUnit]
      simp
    rw [hprod]
    exact unitScalarCancellation_zero_integration Y ((quantumPoincareBasis Y φ).1 i)
      ((quantumPoincareBasis Y φ).1 k)
  · rw [if_neg hconst]
    by_cases hKc : K.1 = 0 ∧ curve = 0
    · rw [bulkCorrelatorSeries_coefficient Y A hA L φ deg hφ hunit i 0 k w K curve]
      rw [if_neg (fun hw => hconst ⟨hw, hKc.1, hKc.2⟩)]
    · exact bulkCorrelatorSeries_rightUnit_nonconstant_coeff Y A hA L φ deg hφ hunit i k w K curve
        (not_and_or.mp hKc)

end HodgeAtoms
