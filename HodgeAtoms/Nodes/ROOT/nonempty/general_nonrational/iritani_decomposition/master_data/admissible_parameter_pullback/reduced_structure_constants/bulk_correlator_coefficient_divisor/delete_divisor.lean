module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.reduced_structure_constants.bulk_correlator_coefficient_divisor.even_to_snoc
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.reduced_structure_constants.bulk_correlator_coefficient_divisor.divisor_equation_numerical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.reduced_structure_constants.bulk_correlator_coefficient_divisor.numerical_pairing_represented
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.reduced_structure_constants.bulk_correlator_coefficient_divisor.coefficient_change_compat

public section

open AlgebraicGeometry CategoryTheory
open scoped Classical DirectSum

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

set_option backward.isDefEq.respectTransparency false

/-- Deleting one divisor insertion at any position in a homogeneous list multiplies the
numerical primary correlator by the numerical pairing of that divisor class. -/
theorem numericalPrimaryCorrelator_delete_divisor
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (N : ℕ)
    [SmoothOfRelativeDimension N Y.over.hom]
    [IsLocallyNoetherian Y.over.left]
    [LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ))]
    [T2Space (ComplexPoint Y.over)]
    [SecondCountableTopology (ComplexPoint Y.over)]
    {n : ℕ} (hn : 3 ≤ n)
    (d : effectiveNumericalCurveClasses Y.over.hom)
    (degT : Fin (n + 1) → ℕ)
    (c : ∀ i, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (degT i)))
    (p : Fin (n + 1)) (hdeg : degT p = 2) :
    let H : ℕ → Type := fun r =>
      ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)
    let pair := (numericalPairing Y.over N).2.choose
    numericalPrimaryCorrelator Y (n + 1) d
        (fun i => DirectSum.of H (degT i) (c i)) =
      pair (hdeg ▸ c p) d.1 *
        numericalPrimaryCorrelator Y n d
          (fun i => DirectSum.of H (degT (p.succAbove i)) (c (p.succAbove i))) := by
  intro H pair
  classical
  have hEv : Even (degT p) := by
    rw [hdeg]
    exact ⟨1, rfl⟩
  have hsnoc := numericalPrimaryCorrelator_even_to_snoc Y d degT c p hEv
  rw [hsnoc]
  have hlast : DirectSum.of H (degT p) (c p) =
      DirectSum.of H (2 : ℕ) (hdeg ▸ c p) := by
    exact Eq.rec (motive := fun b hb =>
      DirectSum.of H (degT p) (c p) = DirectSum.of H b (hb ▸ c p)) rfl hdeg
  rw [hlast]
  have hdiv := numericalPrimaryCorrelator_divisor Y A hA N n hn d
    (hdeg ▸ c p) (fun i : Fin n => degT (p.succAbove i))
    (fun i => c (p.succAbove i))
  simpa only [DirectSum.lof_eq_of, H, pair] using hdiv

end HodgeAtoms
