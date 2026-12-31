module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.novikov_bulk_substitution

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- The Novikov monomial `Q^d`, as an element of the signed bulk series ring with `z`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_curve_monomial"]
noncomputable def actualZBulkCurveMonomial
    (Y : SmoothProjectiveComplexVariety)
    (E : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hE : IsAmple Y.scheme E)
    (L : ℕ) (φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)))
    (e : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (e i) a)
    (hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Y.over))))
    (d : effectiveNumericalCurveClasses Y.over.hom) :
    actualZBulkSeriesRing Y E hE L φ e hφ hunit := by
  let n := TopologicalSpace.dim Y.over.left
  let R := novikovRing ℂ Y.over n E hE
  let g := novikov_ring.actualNovikovGrading Y.over n
  let energy := energyOnEffectiveNumericalClasses Y.over.hom E
  let pieces : ℤ → Submodule ℂ R := fun w =>
    (TauCeti.NovikovSeries.gradeBy ℂ energy g w).comap R.val.toLinearMap
  let τDegree : Fin (L + 1) → ℤ := fun i => 2 - (e i : ℤ)
  let τParity : Fin (L + 1) → ZMod 2 := fun i => (e i : ZMod 2)
  have series : ∃ _ : GradedAlgebra pieces, (∀ w : ℤ, Odd w → pieces w = ⊥) ∧
      (∀ i, (τDegree i : ZMod 2) = τParity i) := by
    obtain ⟨grading, even, parity, _⟩ := finiteSuperPowerSeries Y E hE L φ e hφ hunit
    exact ⟨grading, even, parity⟩
  letI : GradedAlgebra pieces := series.choose
  have hmem : (TauCeti.NovikovSeries.single d (1 : ℂ) :
      TauCeti.NovikovSeries ℂ (effectiveNumericalCurveClasses Y.over.hom) energy) ∈ R := by
    classical
    change (g '' (TauCeti.NovikovSeries.single d (1 : ℂ) :
      TauCeti.NovikovSeries ℂ (effectiveNumericalCurveClasses Y.over.hom) energy).support).Finite
    refine (Set.finite_singleton (g d)).subset ?_
    rintro w ⟨f, hf, rfl⟩
    have hfd : f = d := by
      by_contra hne
      exact (TauCeti.NovikovSeries.mem_support.mp hf)
        (TauCeti.NovikovSeries.coeff_single_of_ne hne (1 : ℂ))
    simp [hfd]
  exact (zBulkSeriesRing (R := R) pieces τDegree τParity
    series.choose_spec.1 series.choose_spec.2).1.2.1.1 ⟨_, hmem⟩

end HodgeAtoms
