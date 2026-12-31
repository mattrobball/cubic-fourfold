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
public import Mathlib.LinearAlgebra.Matrix.Action
public import Mathlib.LinearAlgebra.TensorProduct.Graded.External
public import Mathlib.ModelTheory.Basic
public import Mathlib.RingTheory.TensorProduct.Free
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




/-- For finite free modules `V`, `V₁`, `V₂` over a commutative ring `R` with bases and a
commutative `R`-algebra `A`: on the scalar extensions to `A`, the sum of the base-changed
components `d₁` and `d₂ j` intertwines the block action of `M₁` and `m` copies of `M₂` with the
action of `M` in the extended bases. -/
def IsDecompositionIntertwining {R : Type*} [CommRing R] {A : Type*} [CommRing A] [Algebra R A]
    {V : Type u} {V₁ : Type v} {V₂ : Type w}
    [AddCommGroup V] [Module R V] [AddCommGroup V₁] [Module R V₁]
    [AddCommGroup V₂] [Module R V₂] {m : ℕ}
    {J : Type*} {J₁ : Type*} {J₂ : Type*}
    [Fintype J] [Fintype J₁] [Fintype J₂]
    (φ : Module.Basis J R V) (φ₁ : Module.Basis J₁ R V₁) (φ₂ : Module.Basis J₂ R V₂)
    (d₁ : V₁ →ₗ[R] V) (d₂ : Fin m → V₂ →ₗ[R] V)
    (M : Matrix J J A) (M₁ : Matrix J₁ J₁ A) (M₂ : Matrix J₂ J₂ A) : Prop :=
  letI : DecidableEq J := Classical.decEq J
  letI : DecidableEq J₁ := Classical.decEq J₁
  letI : DecidableEq J₂ := Classical.decEq J₂
  let b := Algebra.TensorProduct.basis A φ
  let b₁ := Algebra.TensorProduct.basis A φ₁
  let b₂ := Algebra.TensorProduct.basis A φ₂
  ∀ (x : A ⊗[R] V₁) (y : Fin m → A ⊗[R] V₂),
    Matrix.toLin b b M (d₁.baseChange A x + ∑ j, (d₂ j).baseChange A (y j)) =
      d₁.baseChange A (Matrix.toLin b₁ b₁ M₁ x) +
        ∑ j, (d₂ j).baseChange A (Matrix.toLin b₂ b₂ M₂ (y j))



section







end

end HodgeAtoms
