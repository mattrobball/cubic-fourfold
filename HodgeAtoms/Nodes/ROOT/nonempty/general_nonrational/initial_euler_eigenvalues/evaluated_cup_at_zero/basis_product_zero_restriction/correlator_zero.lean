module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.bulk_correlator_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_at_zero.degree_zero_primary_correlators

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum Classical

namespace HodgeAtoms

/-- At curve class zero the bulk correlator coefficient of a nonzero bulk profile vanishes. -/
theorem bulkCorrelatorCoefficient_zero_class
    (Y : SmoothProjectiveComplexVariety) {J : Type} [Fintype J] [LinearOrder J]
    (φ : J → ⨁ r : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) r)
    (deg : J → ℕ) (hφ : ∀ t, ∃ a, φ t = DirectSum.of _ (deg t) a) (i j k : J)
    (I : J → ℕ) (hI : I ≠ 0) :
    bulkCorrelatorCoefficient Y φ deg hφ i j k 0 I = 0 := by
  let N := TopologicalSpace.dim Y.over.left
  let : SmoothOfRelativeDimension N Y.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  have hm : 0 < ∑ t, I t := by
    obtain ⟨t, ht⟩ := Function.ne_iff.mp hI
    exact lt_of_lt_of_le (Nat.pos_of_ne_zero ht)
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t))
  unfold bulkCorrelatorCoefficient bulkCoefficient
  dsimp only
  refine Finset.sum_eq_zero fun ℓ _ => ?_
  rw [(degree_zero_primary_correlators Y N).2 (3 + ∑ t, I t) (by omega), mul_zero, zero_div]

end HodgeAtoms
