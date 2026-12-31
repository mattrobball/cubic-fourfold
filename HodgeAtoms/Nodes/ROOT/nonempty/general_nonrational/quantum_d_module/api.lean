module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.novikov_bulk_substitution.api
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_pullback.bulk_series_ring

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (energyOnEffectiveNumericalClasses)

set_option cleanup.letToHave false

/-- The degree-two class `ξ` as a constant element of the quantum D-module of
`Y`: its coordinates in the complex Poincaré basis, read through the canonical
cochain model comparison, as complex scalars in the coefficient ring. -/
noncomputable def quantumDModuleDegreeTwoLift
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (L : ℕ)
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ)
    (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
    (hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over))))
    (ξ : (TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) :
    Fin (L + 1) → (quantumDModule Y A hA L φ deg hφ hunit).1 :=
  fun j => (actualZBulkSeriesRing_eq_quantumDModule_fst Y A hA L φ deg hφ hunit) ▸
    actualZBulkSeriesRingScalar Y A hA L φ deg hφ hunit
      ((quantumPoincareBasis Y φ).1.repr
        (DirectSum.of _ 2
          ((cochainModelComparison ℂ (TopCat.of (ComplexPoint Y.over)) 2).symm.toLinearEquiv ξ)) j)

end HodgeAtoms
