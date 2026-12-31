module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.signed_series_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.numerical_bulk_series_coefficient

open AlgebraicGeometry CategoryTheory AlgebraicTopology
open scoped Classical

@[expose] public section

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- The bulk series ring is the signed series ring of its graded Novikov coefficient ring, and
under this identification the numerical bulk coefficient is the Novikov coefficient of the
signed series coefficient. -/
@[blueprint "bulk_series_coefficient_cast"]
theorem bulkSeries_coefficient_cast
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (L : ℕ)
    (φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)))
    (deg : Fin (L + 1) → ℕ)
    (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (deg i) a)
    (hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Y.over)))) :
    let N := TopologicalSpace.dim Y.over.left
    letI : SmoothOfRelativeDimension N Y.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
    let R := novikovRing ℂ Y.over N A hA
    let pieces : ℤ → Submodule ℂ R := fun w =>
      (TauCeti.NovikovSeries.gradeBy ℂ (energyOnEffectiveNumericalClasses Y.over.hom A)
        (novikov_ring.actualNovikovGrading Y.over N) w).comap R.val.toLinearMap
    let shift : Fin (L + 1) → ℤ := fun t => 2 - (deg t : ℤ)
    let parity : Fin (L + 1) → ZMod 2 := fun t => (deg t : ZMod 2)
    ∀ (hFamily : ∃ _ : GradedAlgebra pieces, (∀ w : ℤ, Odd w → pieces w = ⊥) ∧
        (∀ t, (shift t : ZMod 2) = parity t)),
      letI : GradedAlgebra pieces := hFamily.choose
      let D := signedSeriesRingData (𝕜 := ℂ) (R := R) pieces shift parity
        hFamily.choose_spec.1 hFamily.choose_spec.2
      ∃ hcar : ((bulkSeriesRing Y A hA L φ deg hφ hunit).1 : Type) = (D.1 : Type),
        ∀ (x : (bulkSeriesRing Y A hA L φ deg hφ hunit).1) (w : ℤ)
          (T : {T : Fin (L + 1) →₀ ℕ // ∀ t, parity t = 1 → T t ≤ 1})
          (d : ↥(effectiveNumericalCurveClasses Y.over.hom)),
          numericalBulkSeriesCoefficient Y A hA L φ deg hφ hunit x w T d =
            (R.val (signedSeriesCoefficient (𝕜 := ℂ) (R := R) pieces shift parity
              hFamily.choose_spec.1 hFamily.choose_spec.2 (cast hcar x) w T)).coeff d := by
  intro N R pieces shift parity hFamily
  letI : GradedAlgebra pieces := hFamily.choose
  intro D
  have hD : bulkSeriesRing Y A hA L φ deg hφ hunit = D := rfl
  refine ⟨congrArg (fun E => (E.1 : Type)) hD, ?_⟩
  intro x w T d
  rw [Subalgebra.coe_val]
  rfl

end HodgeAtoms
