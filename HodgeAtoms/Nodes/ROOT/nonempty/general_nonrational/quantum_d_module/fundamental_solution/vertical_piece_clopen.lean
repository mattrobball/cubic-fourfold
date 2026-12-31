module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantBulkClass
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantBulkOdd
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.unitarity_zero_coeff
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.effective_curve_antidiagonal_zero
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Data.Multiset.Sort
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Order.Antidiag.Prod

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_vanishing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_embedding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_summands
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_standard_base
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_restriction_geometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_top_coefficient
public import HodgeAtoms.Nodes.def.iritani.master_fourier_dressed_series_bulk_derivative.geometricBorelStage_forgetTarget.unpack_target
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.standard_pair_charts
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.associated_bundle_properties
public import HodgeAtoms.Nodes.def.chow.good_pair_quotient_smooth
public import HodgeAtoms.Nodes.def.iritani.ordinary_fourier_solution_bulk_derivative.star_weight
public import HodgeAtoms.Nodes.def.iritani.divisor_shifted_fourier_solution_value.uniqueness
public import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring_carriers.stage_unit
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_algebra
public import HodgeAtoms.Nodes.change.geometric_borel_cor_zero_unit_pairing
public import HodgeAtoms.Nodes.change.geometricBorelDescendantCorrelator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.stage_transfer_pairing

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.child1.projective_base_change
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.families_cover.geometrically_integral_fiber_locus_dvr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional

public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.string.api
public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.string.last.api
public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.degree.api
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs.cor_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator.two_unstable
public import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage.three_point_component.api
public import HodgeAtoms.Nodes.Concepts.borel_stage_complex_orientation.api

public import HodgeAtoms.Nodes.change.virtual_borel_pushforward.trace_injective
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward.top_cap
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward.cap_augmentation

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_sum_fixed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist.api

public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_homology_sum
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_fiber_assembly
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_fibre_dimension
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_projection

public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_stable_comparison
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_mixed_partition
public import HodgeAtoms.Nodes.Concepts.piecewise_bf_gluing

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_string.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_flat_pullback.reindex
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_flat_pullback
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_proper_pushforward
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.degree_transport
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
public section
open Opposite
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)
open HodgeAtoms.Stack AlgebraicTopology.Singular


open AlgebraicGeometry TauCeti.AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped BigOperators Classical

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers


open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local instance] stableMapObjectProperty_isClosed degreeStableMapProperty_isClosed
attribute [local irreducible] actionQuotientUnderlyingTestMarking stackActionQuotientSlicePresentation stackActionQuotientForget stableMapEquivariantChowStack
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false


/-- The projector given by restriction to a clopen substack followed by proper pushforward commutes with the marked psi step. -/
theorem verticalPieceClopen (V : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint V.over)) :
    let M := stableMapDMRealization V n β
    ∀ (hM : IsSeparatedDMFiniteType M) (L : ClosedSubstack M.X)
      (hp : IsSeparatedDMFiniteType (L.toStackOver M))
      (hi : IsProperMorphismDMStacks hp hM (L.inclusionOver M))
      (ho : representableOpenImmersion M.X.toSchPseudofunctor
        (L.toStackOver M).X.toSchPseudofunctor (L.inclusionOver M).left),
      let P := fun j (z : rationalChowGroup M.X j) =>
        chowProperPushforward ℂ j hp hM (L.inclusionOver M) hi
          (openChowRestriction hp hM (L.inclusionOver M) ho j z)
      ∀ (i : Fin n) (γ : ∀ j, rationalChowGroup M.X j) (m : ℤ),
        stableMapPsiPowerStep V n β i (fun j => P j (γ j)) m =
          P m (stableMapPsiPowerStep V n β i γ m) := by
  dsimp only
  intro hM L hp hi ho i γ m
  have hMdm : IsDeligneMumford (stableMapDMRealization V n β).X := hM.1
  have hpsi : ∀ (t : ℤ) (z : rationalChowGroup (stableMapDMRealization V n β).X t),
      stableMapPsiPower V n β i 1 t z =
        firstChernChowOperation (stableMapDMRealization V n β) hM (stableMapPsiPowerCotangentModule V n β hMdm (chosenStableMapMarkedCotangentPresentation V n β hMdm) i) t z :=
    fun t z => (firstChernChowOperation_stableMapPsiPowerCotangentModule V n β hMdm
      (chosenStableMapMarkedCotangentPresentation V n β hMdm) i t z).symm
  have hcore : ∀ (t : ℤ) (z : rationalChowGroup (stableMapDMRealization V n β).X t),
      stableMapPsiPower V n β i 1 t
          (chowProperPushforward ℂ t hp hM (L.inclusionOver (stableMapDMRealization V n β)) hi
            (openChowRestriction hp hM (L.inclusionOver (stableMapDMRealization V n β)) ho t z)) =
        chowProperPushforward ℂ (t - ((1 : ℕ) : ℤ)) hp hM (L.inclusionOver (stableMapDMRealization V n β)) hi
          (openChowRestriction hp hM (L.inclusionOver (stableMapDMRealization V n β)) ho (t - ((1 : ℕ) : ℤ))
            (stableMapPsiPower V n β i 1 t z)) := by
    intro t z
    rw [hpsi t (chowProperPushforward ℂ t hp hM (L.inclusionOver (stableMapDMRealization V n β)) hi
        (openChowRestriction hp hM (L.inclusionOver (stableMapDMRealization V n β)) ho t z)),
      openChowRestriction_apply hp hM (L.inclusionOver (stableMapDMRealization V n β)) ho t z,
      chowProperPushforward_reindex,
      firstChernChowOperation_reindex (stableMapDMRealization V n β) hM (stableMapPsiPowerCotangentModule V n β hMdm (chosenStableMapMarkedCotangentPresentation V n β hMdm) i)
        (Int.add_zero t) (show t + ((0 : ℕ) : ℤ) - 1 = t - 1 by omega)]
    erw [firstChow_properPushforward hp hM (L.inclusionOver (stableMapDMRealization V n β)) hi (stableMapPsiPowerCotangentModule V n β hMdm (chosenStableMapMarkedCotangentPresentation V n β hMdm) i) (t + ((0 : ℕ) : ℤ))]
    erw [firstChow_flatPullback hp hM (L.inclusionOver (stableMapDMRealization V n β)) (representableOpenImmersion_flat_pure_zero _ ho).1 0
        (representableOpenImmersion_flat_pure_zero _ ho).2 (stableMapPsiPowerCotangentModule V n β hMdm (chosenStableMapMarkedCotangentPresentation V n β hMdm) i) t z]
    erw [cast_eq_rationalChowReindex (show (t - 1) + ((0 : ℕ) : ℤ) = t + ((0 : ℕ) : ℤ) - 1 by omega)]
    rw [chowProperPushforward_reindex]
    erw [rationalChowReindex_trans (show (t - 1) + ((0 : ℕ) : ℤ) = t + ((0 : ℕ) : ℤ) - 1 by omega)
      (show t + ((0 : ℕ) : ℤ) - 1 = t - 1 by omega)]
    rw [← chowProperPushforward_reindex,
      ← hpsi t z]
    exact congrArg (fun w => chowProperPushforward ℂ (t - 1) hp hM (L.inclusionOver (stableMapDMRealization V n β)) hi w)
      (openChowRestriction_apply hp hM (L.inclusionOver (stableMapDMRealization V n β)) ho (t - 1)
        (stableMapPsiPower V n β i 1 t z)).symm
  have hcastP : ∀ {a b : ℤ} (e : a = b)
      (w : rationalChowGroup (stableMapDMRealization V n β).X a),
      chowProperPushforward ℂ b hp hM (L.inclusionOver (stableMapDMRealization V n β)) hi
          (openChowRestriction hp hM (L.inclusionOver (stableMapDMRealization V n β)) ho b
            (cast (congrArg (fun l : ℤ => rationalChowGroup (stableMapDMRealization V n β).X l) e) w)) =
        cast (congrArg (fun l : ℤ => rationalChowGroup (stableMapDMRealization V n β).X l) e)
          (chowProperPushforward ℂ a hp hM (L.inclusionOver (stableMapDMRealization V n β)) hi
            (openChowRestriction hp hM (L.inclusionOver (stableMapDMRealization V n β)) ho a w)) := by
    intro a b e w
    cases e
    rfl
  rw [stableMapPsiPowerStep_apply, stableMapPsiPowerStep_apply, hcastP]
  exact congrArg _ (hcore (m + 1) (γ (m + 1)))
  omega

end HodgeAtoms
