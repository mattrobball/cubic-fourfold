module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.novikov_bulk_substitution_public.novikovBulkSubstitution_exists

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped AlgebraicGeometry DirectSum
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring

namespace HodgeAtoms

/-- Identification of the underlying coefficient ring of `quantumDModule` with
`actualZBulkSeriesRing`. -/
theorem actualZBulkSeriesRing_eq_quantumDModule_fst
    (Y : SmoothProjectiveComplexVariety)
    (A₀ : InvertibleSheaf Y.scheme) (hA₀ : IsAmple Y.scheme A₀) (L : ℕ)
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (e : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (e i) a)
    (hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over)))) :
    actualZBulkSeriesRing Y A₀ hA₀ L φ e hφ hunit =
      (quantumDModule Y A₀ hA₀ L φ e hφ hunit).1 := by
  dsimp only [quantumDModule, actualZBulkSeriesRing]

end HodgeAtoms
