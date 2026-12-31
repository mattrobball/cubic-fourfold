module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped Classical DirectSum

namespace HodgeAtoms

/-- Permuting homogeneous primary insertions multiplies the value by their Koszul sign. -/
theorem primaryCorrelator_perm_homogeneous
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (σ : Equiv.Perm (Fin n)) (r : Fin n → ℕ)
    (γ : ∀ i, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (r i))) :
    primaryCorrelator Y n β (fun i => DirectSum.of _ (r (σ i)) (γ (σ i))) =
      (bulkKoszulSign (fun i => (r i : ℤ)) σ : ℂ) *
        primaryCorrelator Y n β (fun i => DirectSum.of _ (r i) (γ i)) :=
  (marking_symmetry Y n β σ).2.1 r γ

/-- The marked-point permutation formula is summed over the degree supports of mixed insertions. -/
theorem primaryCorrelator_perm
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (σ : Equiv.Perm (Fin n))
    (γ : Fin n → ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) :
    primaryCorrelator Y n β (γ ∘ σ) =
      ∑ r ∈ Fintype.piFinset (fun i => (γ i).support),
        (bulkKoszulSign (fun i => (r i : ℤ)) σ : ℂ) *
          primaryCorrelator Y n β (fun i => DirectSum.of _ (r i) (γ i (r i))) :=
  (marking_symmetry Y n β σ).2.2 γ

end HodgeAtoms
