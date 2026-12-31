module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
public import Mathlib.RingTheory.MvPolynomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_parity_completion_map_public.coneBulkParityCompletionMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension_public.coneBulkZInvolution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
import HodgeConjecture.Mathlib.AlgebraicTopology.StdSimplex

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open scoped TensorProduct DirectSum

namespace HodgeAtoms

open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.CurveEnergyAndConeFiltrations
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

set_option quotPrecheck false




/-- On the completed coefficient ring `R[z][[M, b]]` constructed by
`coneBulkGradedCompletion`, constructs the pair `(ι, σ)` of `R`-linear endomorphisms:
- `ι` is coefficientwise `z ↦ -z`;
- `σ` is odd-coordinate parity on the completed bulk coefficient algebra. -/
noncomputable def coneBulkZAndParityInvolutions
    (R : Type) [CommRing R]
    (d : {a : ℕ // 0 < a} → ℕ)
    (GPoly : ℤ → Submodule R (Polynomial R))
    (hGPoly : ∀ (w : ℤ) (p : Polynomial R),
      p ∈ GPoly w → Polynomial.aeval (-Polynomial.X : Polynomial R) p ∈ GPoly w)
    (M : Type) [AddCommMonoid M] (degM : M →+ ℤ) (wt : M →+ ℝ)
    (data : ConeBulkCompletionData R (Polynomial R) GPoly M degM wt d) :
    (data.algebra →ₗ[R] data.algebra) ×
    (data.algebra →ₗ[R] data.algebra) :=
  (coneBulkZInvolution R d GPoly hGPoly M degM wt data,
    coneBulkParityCompletionMap R d GPoly M degM wt data)


end HodgeAtoms
