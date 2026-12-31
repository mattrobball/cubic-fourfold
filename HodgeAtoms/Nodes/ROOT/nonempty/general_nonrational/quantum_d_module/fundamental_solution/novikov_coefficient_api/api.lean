module

public meta import HodgeAtoms.Blueprint.Attr
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.novikov_bulk_substitution.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.completion_split_comparison.z_bulk_signed_novikov_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.z_bulk_series_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.z_bulk_series_coefficient.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.novikov_bulk_substitution.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.z_coefficient.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_pullback.bulk_series_ring
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped Classical DirectSum

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- The actual signed Novikov coefficient of a series vanishes at a total degree outside
the finite weight support of the series. -/
theorem actualZBulkSignedNovikovCoefficient_eq_zero_of_notMem_weights
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A)
    (L : ℕ) (φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)))
    (deg : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (deg i) a)
    (hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Y.over))))
    (w : ℤ)
    (m : (ℕ × effectiveNumericalCurveClasses Y.structureMap) ×
      (({i : Fin (L + 1) // Even (deg i)} →₀ ℕ) × Finset {i : Fin (L + 1) // Odd (deg i)}))
    (x : actualZBulkSeriesRing Y A hA L φ deg hφ hunit)
    (hw : w ∉ actualZBulkSeriesRingWeights Y A hA L φ deg hφ hunit x) :
    actualZBulkSignedNovikovCoefficient Y A hA L φ deg hφ hunit w m x = 0 := by
  classical
  let n := TopologicalSpace.dim Y.over.left
  let R := novikovRing ℂ Y.over n A hA
  let g := novikov_ring.actualNovikovGrading Y.over n
  let energy := energyOnEffectiveNumericalClasses Y.over.hom A
  let pieces : ℤ → Submodule ℂ R := fun w =>
    (TauCeti.NovikovSeries.gradeBy ℂ energy g w).comap R.val.toLinearMap
  let τDegree : Fin (L + 1) → ℤ := fun i => 2 - (deg i : ℤ)
  let τParity : Fin (L + 1) → ZMod 2 := fun i => (deg i : ZMod 2)
  have series : ∃ _ : GradedAlgebra pieces,
      (∀ w : ℤ, Odd w → pieces w = ⊥) ∧
      (∀ i, (τDegree i : ZMod 2) = τParity i) := by
    obtain ⟨grading, even, parity, _⟩ := finiteSuperPowerSeries Y A hA L φ deg hφ hunit
    exact ⟨grading, even, parity⟩
  letI : GradedAlgebra pieces := series.choose
  have hRing : actualZBulkSeriesRing Y A hA L φ deg hφ hunit =
      (zBulkSeriesRing (R := R) pieces τDegree τParity
        series.choose_spec.1 series.choose_spec.2).1.1 := by
    dsimp only [actualZBulkSeriesRing]
  change zBulkSignedNovikovCoefficient R pieces deg series.choose_spec.1
    series.choose_spec.2 w m (zBulkSignedExponent_admissible deg m) (hRing ▸ x) = 0
  rw [zBulkSignedNovikovCoefficient_apply]
  let zDegree : WithBot (Fin (L + 1)) → ℤ := fun j => Option.elim j 2 τDegree
  let zParity : WithBot (Fin (L + 1)) → ZMod 2 := fun j => Option.elim j 0 τParity
  have hZParity : ∀ j, (zDegree j : ZMod 2) = zParity j := by
    intro j
    cases j with
    | bot => change ((2 : ℤ) : ZMod 2) = 0; decide
    | coe j => exact series.choose_spec.2 j
  let F := @HodgeAtoms.signedCoefficientFamily ℂ R inferInstance inferInstance inferInstance
    pieces inferInstance (WithBot (Fin (L + 1))) inferInstance inferInstance
    zDegree zParity series.choose_spec.1 hZParity
  let family := F.2.2.2.1
  letI : ∀ v : ℤ, AddCommGroup (family v) := by
    intro v
    change AddCommGroup (∀ K : F.2.2.1,
      ↥(pieces (v - Finsupp.weight zDegree K.1)))
    exact @Pi.addCommGroup F.2.2.1
      (fun K => ↥(pieces (v - Finsupp.weight zDegree K.1)))
      (fun K => @Submodule.addCommGroup ℂ R inferInstance inferInstance inferInstance
        (pieces (v - Finsupp.weight zDegree K.1)))
  let y : (zBulkSeriesRing (R := R) pieces τDegree τParity
      series.choose_spec.1 series.choose_spec.2).1.1 := hRing ▸ x
  change (DirectSum ℤ family) at y
  have hxw : y w = 0 := by
    dsimp only [actualZBulkSeriesRingWeights] at hw
    exact (@DFinsupp.notMem_support_iff ℤ family _ _
      (fun i x => Classical.propDecidable (x ≠ 0)) y w).mp hw
  have hz : zBulkSeriesCoefficient (R := R) pieces τDegree τParity
      series.choose_spec.1 series.choose_spec.2 w (zBulkSignedExponent deg m)
      (zBulkSignedExponent_admissible deg m) (hRing ▸ x) = 0 := by
    change ((y w ⟨zBulkSignedExponent deg m,
      zBulkSignedExponent_admissible deg m⟩ : R)) = 0
    rw [hxw]
    rfl
  rw [hz]
  simp

end HodgeAtoms
