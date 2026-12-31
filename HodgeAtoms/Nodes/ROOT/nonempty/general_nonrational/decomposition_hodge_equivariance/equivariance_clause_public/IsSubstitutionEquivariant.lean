module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_deRham_complexification_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration_public.bulkCoordinateIdealFiltration_descending
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite.closed_immersion_pushforward_preserves_coherence.pushforward_finite_type.pushforward_finite_type_for_coherent_module.local_finite_type_from_open_cover_public.instHasWeakSheafifyAddCommGrpCat_hodgeAtoms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
import Mathlib.AlgebraicTopology.DoldKan.Compatibility
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.FinEnum
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.LinearAlgebra.Matrix.Action
public import Mathlib.LinearAlgebra.TensorProduct.Graded.External
public import Mathlib.ModelTheory.Basic
public import TauCeti.Algebra.TensorProduct.BaseChange

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry
open HodgeAtoms.TwistInvariance

namespace HodgeAtoms

open BlowupCoefficientRings CurveEnergyAndConeFiltrations
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

set_option quotPrecheck false





/-- Equivariance of decomposition data under one substitution `σ` of an algebra `T` over a
commutative ring `R`. The coordinates `τ^i` (basis indices `JX`) and `ς_j^l` (`j < m`, indices `JZ`) and an `R`-linear
isomorphism `Ψ : V ⊗[R] T ≃ₗ[R] (V_X ⊗[R] T) × (V_Z ⊗[R] T)^m`, with matrices `M`, `M_X`, `M_Z` acting on
`V`, `V_X`, `V_Z` in the bases `c`, `c_X`, `c_Z`, satisfy `σ(τ^i) = ∑_k M_X i k τ^k`,
`σ(ς_j^l) = ∑_k M_Z l k ς_j^k` and `(id ⊗ σ)(Ψ((M ⊗ id) y)) = (M_X ⊗ id, M_Z ⊗ id)(Ψ((id ⊗ σ) y))`.
In the complex application, for `σ` the substitution `τ̃ ↦ gτ̃` this is `τ(gτ̃) = gτ(τ̃)`, `ς_j(gτ̃) = gς_j(τ̃)` and
`Ψ|_(gτ̃)(gv) = gΨ|_τ̃(v)`. -/
def IsSubstitutionEquivariant {R T : Type*} [CommRing R] [Ring T] [Algebra R T]
    {V VX VZ : Type*} [AddCommGroup V] [Module R V] [AddCommGroup VX] [Module R VX]
    [AddCommGroup VZ] [Module R VZ]
    {J JX JZ : Type*} [Fintype J] [DecidableEq J] [Fintype JX] [DecidableEq JX]
    [Fintype JZ] [DecidableEq JZ] {m : ℕ}
    (c : Module.Basis J R V) (cX : Module.Basis JX R VX) (cZ : Module.Basis JZ R VZ)
    (σ : T →ₐ[R] T) (M : Matrix J J R) (MX : Matrix JX JX R) (MZ : Matrix JZ JZ R)
    (τc : JX → T) (ςc : Fin m → JZ → T)
    (Ψ : V ⊗[R] T ≃ₗ[R] (VX ⊗[R] T) × (Fin m → VZ ⊗[R] T)) : Prop :=
  (∀ i, σ (τc i) = ∑ k, MX i k • τc k) ∧
  (∀ j l, σ (ςc j l) = ∑ k, MZ l k • ςc j k) ∧
  ∀ y : V ⊗[R] T,
    let y₁ := Ψ (LinearMap.rTensor T (Matrix.toLin c c M) y)
    let y₂ := Ψ (LinearMap.lTensor V σ.toLinearMap y)
    LinearMap.lTensor VX σ.toLinearMap y₁.1 = LinearMap.rTensor T (Matrix.toLin cX cX MX) y₂.1 ∧
      ∀ j, LinearMap.lTensor VZ σ.toLinearMap (y₁.2 j) =
        LinearMap.rTensor T (Matrix.toLin cZ cZ MZ) (y₂.2 j)


section







end

end HodgeAtoms
