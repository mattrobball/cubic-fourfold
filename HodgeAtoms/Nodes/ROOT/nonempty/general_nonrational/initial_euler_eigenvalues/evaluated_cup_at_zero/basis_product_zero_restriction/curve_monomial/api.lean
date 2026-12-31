module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.novikov_bulk_substitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_curve_monomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.z_bulk_series_coefficient
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_curve_monomial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.evaluated_cup_at_zero.basis_product_zero_restriction.series_coefficient

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

variable (Y : SmoothProjectiveComplexVariety)
    (E : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hE : IsAmple Y.scheme E)
    (L : ℕ) (φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)))
    (e : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (e i) a)
    (hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Y.over))))

set_option cleanup.letToHave false in
/-- A signed bulk coefficient of the Novikov monomial `Q^d` has no term at another curve class. -/
theorem actualZBulkCurveMonomial_coefficient
    (d : effectiveNumericalCurveClasses Y.over.hom) :
    let n := TopologicalSpace.dim Y.over.left
    let R := novikovRing ℂ Y.over n E hE
    let g := novikov_ring.actualNovikovGrading Y.over n
    let energy := energyOnEffectiveNumericalClasses Y.over.hom E
    let pieces : ℤ → Submodule ℂ R := fun w =>
      (TauCeti.NovikovSeries.gradeBy ℂ energy g w).comap R.val.toLinearMap
    let τDegree : Fin (L + 1) → ℤ := fun i => 2 - (e i : ℤ)
    let τParity : Fin (L + 1) → ZMod 2 := fun i => (e i : ZMod 2)
    ∀ (series : ∃ _ : GradedAlgebra pieces, (∀ w : ℤ, Odd w → pieces w = ⊥) ∧
        (∀ i, (τDegree i : ZMod 2) = τParity i)),
      letI : GradedAlgebra pieces := series.choose
      let even := series.choose_spec.1
      let parity := series.choose_spec.2
      let source := actualZBulkSeriesRing Y E hE L φ e hφ hunit
      let signedCoeff := zBulkSeriesCoefficient (R := R) pieces τDegree τParity even parity
      ∀ (w : ℤ) (I : WithBot (Fin (L + 1)) →₀ ℕ)
        (hI : ∀ j : WithBot (Fin (L + 1)), Option.elim j 0 τParity = 1 → I j ≤ 1)
        (x : source),
        x = actualZBulkCurveMonomial Y E hE L φ e hφ hunit d →
        ∀ c, c ≠ d → (signedCoeff w I hI x).1.coeff c = 0 := by
  intro n R g energy pieces τDegree τParity hs even parity source signedCoeff w I hI x hx c hc
  letI : GradedAlgebra pieces := hs.choose
  have hmem : (TauCeti.NovikovSeries.single d (1 : ℂ) :
      TauCeti.NovikovSeries ℂ (effectiveNumericalCurveClasses Y.over.hom) energy) ∈ R := by
    classical
    change (g '' (TauCeti.NovikovSeries.single d (1 : ℂ) :
      TauCeti.NovikovSeries ℂ (effectiveNumericalCurveClasses Y.over.hom) energy).support).Finite
    refine (Set.finite_singleton (g d)).subset ?_
    rintro v ⟨f, hf, rfl⟩
    have hfd : f = d := by
      by_contra hne
      exact (TauCeti.NovikovSeries.mem_support.mp hf)
        (TauCeti.NovikovSeries.coeff_single_of_ne hne (1 : ℂ))
    simp [hfd]
  have hRing : actualZBulkSeriesRing Y E hE L φ e hφ hunit =
      (zBulkSeriesRing (R := R) pieces τDegree τParity
        hs.choose_spec.1 hs.choose_spec.2).1.1 := by
    dsimp only [actualZBulkSeriesRing]
  have hx' : x = (zBulkSeriesRing (R := R) pieces τDegree τParity
      hs.choose_spec.1 hs.choose_spec.2).1.2.1.1 ⟨_, hmem⟩ := by
    rw [hx]
    unfold actualZBulkCurveMonomial
    dsimp only
  have hr : (⟨_, hmem⟩ : R) ∈ pieces (g d) :=
    TauCeti.NovikovSeries.single_mem_gradeBy _ _ (1 : ℂ)
  have key := zBulkSeriesCoefficient_of_mem pieces τDegree τParity hs.choose_spec.1
    hs.choose_spec.2 (⟨_, hmem⟩ : R) (g d) hr w I hI
  rw [hx']
  exact key.elim (fun h => (congrArg (fun z : R => z.1.coeff c) h).trans rfl)
    (fun h => (congrArg (fun z : R => z.1.coeff c) h).trans
      (TauCeti.NovikovSeries.coeff_single_of_ne hc (1 : ℂ)))

end HodgeAtoms
