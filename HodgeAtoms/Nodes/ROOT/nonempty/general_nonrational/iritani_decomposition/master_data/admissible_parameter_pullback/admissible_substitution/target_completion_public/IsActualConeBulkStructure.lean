module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.MvPolynomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.bulkSuperParityEquiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkPureTensorSpan
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.degreewiseLimitIn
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










/-- Under an algebra isomorphism `e` from `A` to a cone-bulk completion, the supplied bigrading,
parity grading and filtration on `A` are the actual ones: bidegree `(w, p)` is the degree-`w`
summand with parity-`p` quotient classes, parity `p` has parity-`p` quotient classes in every
degree, and `F n` is the kernel of the level-`n` projection to all degree components. -/
def IsActualConeBulkStructure
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d)
    {A : Type} [Ring A] [Algebra R A]
    (e : A ≃ₐ[R] coneBulkCompletedAlgebra data)
    (grading : ℤ × ZMod 2 → Submodule R A) (𝒜 : ZMod 2 → Submodule R A)
    (F : ℕ → Ideal A) : Prop :=
  let q := data.quotData
  let parity (p : ZMod 2) := (coneBulkPureTensorSpan R S M d ⊤
    ((⨆ w : ℤ, CountableSuperPolynomialAlgebra.homogeneousComponent R d (w, p)).map
      (bulkSuperParityEquiv R d).toLinearMap)).comap
    (TensorProduct.congr (LinearEquiv.refl R (S ⊗[R] AddMonoidAlgebra R M))
      (bulkSuperParityEquiv R d)).toLinearMap
  (∀ (w : ℤ) (p : ZMod 2) (x : A), x ∈ grading (w, p) ↔
    (∀ u, u ≠ w → degreewiseCompletionComponent q (e x) u = 0) ∧
      degreewiseLimitIn q (parity p) (e x)) ∧
  (∀ (p : ZMod 2) (x : A), x ∈ 𝒜 p ↔ degreewiseLimitIn q (parity p) (e x)) ∧
  (∀ (n : ℕ) (x : A), x ∈ F n ↔
    ∀ w, (q.quotientTower w).limπ n (degreewiseCompletionComponent q (e x) w) = 0)





end HodgeAtoms.BlowupCoefficientRings
