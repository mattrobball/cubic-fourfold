module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.MvPolynomial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness
public import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.RingTheory.Extension.Generators
import Mathlib.Topology.Sheaves.Presheaf

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct

namespace HodgeAtoms.BlowupCoefficientRings

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.CurveEnergyAndConeFiltrations

set_option quotPrecheck false







/-- The span in `(S ⊗ R[M]) ⊗ R[b]` of the pure tensors `(s ⊗ m) ⊗ b` with `s ∈ S₀`, `b ∈ B₀`. -/
noncomputable def coneBulkPureTensorSpan
    (R : Type) [CommRing R] (S : Type) [CommRing S] [Algebra R S]
    (M : Type) [AddCommMonoid M] (d : {a : ℕ // 0 < a} → ℕ)
    (S₀ : Submodule R S)
    (B₀ : Submodule R (BulkSuperPolynomialAlgebra R (fun a => (d a : ℤ)))) :
    Submodule R ((S ⊗[R] AddMonoidAlgebra R M) ⊗[R]
      BulkSuperPolynomialAlgebra R (fun a => (d a : ℤ))) :=
  Submodule.span R {x | ∃ s ∈ S₀, ∃ m : AddMonoidAlgebra R M, ∃ b ∈ B₀,
    x = (s ⊗ₜ[R] m) ⊗ₜ[R] b}








end HodgeAtoms.BlowupCoefficientRings
