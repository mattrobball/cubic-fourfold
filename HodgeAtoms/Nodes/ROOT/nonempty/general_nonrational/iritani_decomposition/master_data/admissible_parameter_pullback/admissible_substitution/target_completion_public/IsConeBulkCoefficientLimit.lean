module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.MvPolynomial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.bulkSuperParityEquiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkPureTensorSpan
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.degreewiseLimitIn
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.GroupTheory.Finiteness
public import TauCeti.RingTheory.GradedAlgebra.FiniteType

public section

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











/-- Under an algebra isomorphism `e` from `A` to a cone-bulk completion with coefficient algebra
`S`, the element `x` lies in the degreewise coefficient-limit submodule with coefficients in `S₀`:
the quotient classes of `e x` are represented by sums of pure tensors `(s ⊗ m) ⊗ b` with `s ∈ S₀`. -/
def IsConeBulkCoefficientLimit
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d)
    {A : Type} [Ring A] [Algebra R A]
    (e : A ≃ₐ[R] coneBulkCompletedAlgebra data)
    (S₀ : Submodule R S) (x : A) : Prop :=
  degreewiseLimitIn data.quotData
    ((coneBulkPureTensorSpan R S M d S₀ ⊤).comap
      (TensorProduct.congr (LinearEquiv.refl R (S ⊗[R] AddMonoidAlgebra R M))
        (bulkSuperParityEquiv R d)).toLinearMap) (e x)




end HodgeAtoms.BlowupCoefficientRings
