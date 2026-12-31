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
import all HodgeAtoms.Nodes.def.iritani.borel_marking_symmetry.value_perm.api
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

/-- Iterate compatible single psi operations, allowing the source and target to use a graded cycle and a family of cycles respectively. -/
theorem verticalPieceFold
    {n s : ℕ} {C : Type} {Y B : TopCat} (A : FiniteBorelDescendantStage C n s (2*s) Y B)
    (x : C) (V : SmoothProjectiveComplexVariety)
    (β : IntegralSingularHomology 2 (ComplexPoint V.over)) :
    let M := stableMapDMRealization V n β
    ∀ (push : ∀ j, rationalChowGroup (A.M x).X j → rationalChowGroup M.X j)
      (P : ∀ j, rationalChowGroup M.X j → rationalChowGroup M.X j),
      letI := A.hausdorff
      letI := A.charts
      letI := A.compact
      letI := A.integral
      letI := A.noetherian
      letI := A.projective
      letI := A.finiteType
      let j := A.v x + s
      push j ((Equiv.ofBijective _ (A.homotopy x)).symm (A.cone x)) =
        P j (virtualFundamentalClass V n β j) →
      (∀ (i : Fin n) (m : ℤ) (z : rationalChowGroup (A.M x).X m)
        (γ : ∀ j, rationalChowGroup M.X j), push m z = γ m →
        push (m - 1) (A.psi x i m z) = stableMapPsiPowerStep V n β i γ (m - 1)) →
      (∀ (i : Fin n) (γ : ∀ j, rationalChowGroup M.X j) (m : ℤ),
        stableMapPsiPowerStep V n β i (fun j => P j (γ j)) m =
          P m (stableMapPsiPowerStep V n β i γ m)) →
      ∀ (k : Fin n → ℕ) (t : ℤ) (h : (stageCappedCycle A x k).1 = t),
        push t (h ▸ (stageCappedCycle A x k).2) =
          P t (descendantPsiCapClass V n β k t) := by
  intro M push P
  refine fun h0 hs hp k t h => ?_
  subst t
  rw [descendantPsiCapClass_eq_fold]
  let step := fun (c : Σ j, rationalChowGroup (A.M x).X j) (i : Fin n) =>
    (⟨c.1 - 1, A.psi x i c.1 c.2⟩ : Σ j, rationalChowGroup (A.M x).X j)
  have aux (l : List (Fin n)) (c : Σ j, rationalChowGroup (A.M x).X j)
      (γ : ∀ j, rationalChowGroup M.X j) (hc : push c.1 c.2 = P c.1 (γ c.1)) :
      push (l.foldl step c).1 (l.foldl step c).2 = P (l.foldl step c).1
        ((l.foldl (fun a i => stableMapPsiPowerStep V n β i a) γ) (l.foldl step c).1) := by
    induction l generalizing c γ with
    | nil => exact hc
    | cons i l ih =>
      exact ih (step c i) (stableMapPsiPowerStep V n β i γ)
        ((hs i c.1 c.2 (fun j => P j (γ j)) hc).trans (hp i γ _))
  unfold stageCappedCycle
  have hl : (List.ofFn fun i : Fin n => List.replicate (k i) i).flatten =
      (List.finRange n).flatMap (fun i => List.replicate (k i) i) := by
    rw [List.flatMap_def, List.finRange, List.map_ofFn]
    rfl
  rw [← hl]
  exact aux _ ⟨A.v x + s, (Equiv.ofBijective _ (A.homotopy x)).symm (A.cone x)⟩
    (fun m => virtualFundamentalClass V n β m) h0

end HodgeAtoms
