module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.numerical_primary_correlator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.bulk_correlator_insertion
public import Mathlib.Data.Fin.Tuple.Basic
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkCoefficient
public import Mathlib.Algebra.Order.SuccPred.TypeTags
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Topology.Algebra.Group.Units

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- The signed sum for homogeneous insertions. For profiles with no repeated odd index,
it gives the coefficient of the ordered bulk monomial in the numerical three-point series. -/
@[blueprint "bulk_correlator_coefficient"]
noncomputable def bulkCorrelatorCoefficient
    (Y : SmoothProjectiveComplexVariety) {J : Type} [Fintype J] [LinearOrder J]
    (φ : J → ⨁ r : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) r)
    (deg : J → ℕ) (_hφ : ∀ t, ∃ a, φ t = DirectSum.of _ (deg t) a) (i j k : J)
    (d : effectiveNumericalCurveClasses Y.structureMap) (I : J → ℕ) : ℂ := by
  let γ := bulkCorrelatorInsertion Y φ
  let w : J → ℤ := fun t => deg t
  -- Move each bulk coordinate past the three fixed classes and the earlier bulk classes.
  let ε (m : ℕ) (ℓ : Fin m → J) : ℤˣ :=
    (-1) ^ (∑ a : Fin m,
      deg (ℓ a) * (deg i + deg j + deg k + ∑ b ∈ Finset.univ.filter (· < a), deg (ℓ b)))
  exact bulkCoefficient w
    (fun m ℓ => numericalPrimaryCorrelator Y (3 + m) d
      (Fin.append ![γ i, γ j, γ k] (fun a => γ (ℓ a)))) ε I

end HodgeAtoms
