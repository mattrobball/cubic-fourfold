module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reducedImageFactorization
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_push_coefficient
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.Data.Int.Interval

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_pullback_c_etale_two_fibre_iso_mk_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_zpart_tower_algebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_zpart_hchart_jf_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_zpart_jf_finrank_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree.api.finitePointFiberDegree_eq_choice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_zpart_inverse_image_chart_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_zpart_open_chart_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_zpart_source_factors
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_weighted_generic_lift
import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.v1.api.realization_bundle
import TauCeti.AlgebraicGeometry.IdealSheaf.Rank
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.EffectiveSupportClosed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.closed_substack_inverse_image_scheme_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_chart_rank_mul_stabilizer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_chart_integral_open_nbhd
import TauCeti.AlgebraicGeometry.Morphisms.NoetherianAlteration
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.FibreRankSemicontinuity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.is_two_cartesian_equiv_two_fibre_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.RestrictOpen
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.points_agreement_coarse_open_point_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.coarse_open_point_map_scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_point_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.points_map_injective_open_immersion_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.coarse_map_points_homeomorph
import HodgeAtoms.Nodes.«def».chow.stack_points_quasi_sober
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_t0
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_injective
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_zpart_hchart_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_zpart_closed_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_branch_reduced_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_push_coefficient_eq_coarse_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.flat_proper_generic_coarse_degree_exists
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree_unique
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.generic_stabilizer_order_pos
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.coarse_open_dimension_over_field
import TauCeti.AlgebraicGeometry.Birational.TopologicalDegree.Finiteness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_fibre_finite_of_etale_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.finite_function_field_of_finite_generic_lift
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_stack_map_open_immersion_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_chart_coarse_restrict_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_coarse_restrict_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.modification_symm_of_presheaf_codomain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_zpart_pasted_is_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.two_cartesian_etale_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component.api
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.MorphismProperty.Limits
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_reduced_of_integral_substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_coarse_restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.strong_trans_iso_app_obj
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_point_eq_of_iso
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.horizontal_orders.chart_horizontal_orders.field_iso_chart_order.canonical_field_iso.isGenericPoint_map_of_denseRange
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.points_map_mk
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.points_map_of_scheme
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_zpart_jf_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_zpart_jf_length_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_zpart_jf_finrank_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.closed_substack_inverse_image_scheme_rep
import StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.VeryWeakBivariantCriterion
import StacksFrontier.AlgebraicGeometry.Spaces.ReducedClosedSubspace
import StacksFrontier.AlgebraicGeometry.Picard.HilbertFunctorDisjointUnion
import StacksFrontier.AlgebraicGeometry.Limits.NoetherianValuativeCriterion.Separatedness
import StacksFrontier.AlgebraicGeometry.BaseChange.TorIndependence.ClosedImmersionBaseChangeStalkDiagram
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.AlgebraicClosureBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_pullback_finrank_base_change
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeMorphism
import Hironaka.Scheme.Smooth.ExceptionalBaseChange

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- A scheme whose local rings all have length one is reduced. -/
theorem isReduced_of_length_one (X : Scheme.{u})
    (h : ∀ x : X, (Module.length (X.presheaf.stalk x) (X.presheaf.stalk x)).toNat = 1) :
    AlgebraicGeometry.IsReduced X := by
  haveI : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := by
    intro x
    have h1 : Module.length (X.presheaf.stalk x) (X.presheaf.stalk x) = 1 :=
      (ENat.toNat_eq_iff one_ne_zero).mp (h x)
    have hsimple : IsSimpleModule (X.presheaf.stalk x) (X.presheaf.stalk x) :=
      Module.length_eq_one_iff.mp h1
    have hnil : nilradical (X.presheaf.stalk x) = ⊥ := by
      rcases eq_bot_or_eq_top (nilradical (X.presheaf.stalk x)) with h0 | h0
      · exact h0
      · exfalso
        have h10 : (1 : X.presheaf.stalk x) ∈ nilradical (X.presheaf.stalk x) := by
          rw [h0]
          exact Submodule.mem_top
        rw [mem_nilradical] at h10
        obtain ⟨n, hn⟩ := h10
        have hz : (1 : X.presheaf.stalk x) = 0 := by
          have h1n := hn
          rw [one_pow] at h1n
          exact h1n
        exact one_ne_zero hz
    exact nilradical_eq_bot_iff.mp hnil
  exact AlgebraicGeometry.isReduced_of_isReduced_stalk X

/-- A point of an immersion with a residue-field isomorphism lifts to a map
from the residue-field spectrum of its image. -/
theorem exists_residueField_map_of_immersion {At A : Scheme.{u}}
    (ι : At ⟶ A) [AlgebraicGeometry.IsImmersion ι]
    (x : At) (a : A) (hx : ι.base x = a) :
    ∃ (φ : Spec (A.residueField a) ⟶ At)
      (e : A.residueField a ≅ At.residueField x),
      φ = Spec.map e.inv ≫ At.fromSpecResidueField x ∧
      φ ≫ ι = A.fromSpecResidueField a ∧
      φ (IsLocalRing.closedPoint _) = x := by
  haveI : IsIso (ι.residueFieldMap x) :=
    Stacks.AlgebraicGeometry.isIso_residueFieldMap_of_isImmersion ι x
  let rIso : A.residueField a ≅ At.residueField x :=
    (Scheme.residueFieldCongr hx).symm ≪≫ asIso (ι.residueFieldMap x)
  let j : Spec (A.residueField a) ⟶ Spec (At.residueField x) := Spec.map rIso.inv
  refine ⟨j ≫ At.fromSpecResidueField x, rIso, rfl, ?_, ?_⟩
  · dsimp [j]
    rw [Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
    rw [← Category.assoc, ← Spec.map_comp]
    have hcomp : (ι.residueFieldMap x) ≫ rIso.inv =
        (Scheme.residueFieldCongr hx).hom := by
      dsimp [rIso]
      simp
    rw [hcomp, Scheme.residueFieldCongr_fromSpecResidueField]
  · exact Scheme.fromSpecResidueField_apply x _

/-- The generic fibre of `fCz0` over `At0` is the open piece of the fibre of
`f` over `a` cut out by `Cz0`, when the generic point of `At0` maps to `a` and
the two comparison squares commute. -/
theorem genericFibre_fCz0_iso_open {A C At Cz At0 Cz0 S : Scheme.{u}}
    (f : C ⟶ A) (ιCz : Cz ⟶ C) (fCz : Cz ⟶ At) (ιAt : At ⟶ A)
    (hfCz_eq : fCz ≫ ιAt = ιCz ≫ f)
    (ιAt0 : At0 ⟶ At) [IsOpenImmersion ιAt0]
    (ιCz0 : Cz0 ⟶ Cz) [AlgebraicGeometry.IsClosedImmersion ιAt]
    (fCz0 : Cz0 ⟶ At0) (hfCz0_eq : fCz0 ≫ ιAt0 = ιCz0 ≫ fCz)
    (sA : S ⟶ A) (φ : S ⟶ At0)
    (hφ : φ ≫ (ιAt0 ≫ ιAt) = sA) :
    ∃ e : pullback fCz0 φ ≅
        pullback (ιCz0 ≫ ιCz) (pullback.fst f sA),
      (e.hom ≫ pullback.fst (ιCz0 ≫ ιCz) (pullback.fst f sA) =
        pullback.fst fCz0 φ) ∧
      (e.hom ≫ pullback.snd (ιCz0 ≫ ιCz) (pullback.fst f sA) ≫
        pullback.snd f sA = pullback.snd fCz0 φ) := by
  let P := pullback fCz0 φ
  let Q := pullback (ιCz0 ≫ ιCz) (pullback.fst f sA)
  have hstep : ∀ {D E : Scheme.{u}} (x : D ⟶ Cz0) (g : At ⟶ E),
      x ≫ fCz0 ≫ ιAt0 ≫ g = x ≫ ιCz0 ≫ fCz ≫ g := by
    intro D E x g
    calc
      x ≫ fCz0 ≫ ιAt0 ≫ g = (x ≫ (fCz0 ≫ ιAt0)) ≫ g := by
        simp only [Category.assoc]
      _ = (x ≫ (ιCz0 ≫ fCz)) ≫ g := by rw [hfCz0_eq]
      _ = x ≫ ιCz0 ≫ fCz ≫ g := by simp only [Category.assoc]
  have hcomp : ∀ {D E : Scheme.{u}} (x : D ⟶ Cz) (g : A ⟶ E),
      x ≫ fCz ≫ ιAt ≫ g = x ≫ ιCz ≫ f ≫ g := by
    intro D E x g
    calc
      x ≫ fCz ≫ ιAt ≫ g = (x ≫ (fCz ≫ ιAt)) ≫ g := by
        simp only [Category.assoc]
      _ = (x ≫ (ιCz ≫ f)) ≫ g := by rw [hfCz_eq]
      _ = x ≫ ιCz ≫ f ≫ g := by simp only [Category.assoc]
  have hcomp0 : ∀ {D : Scheme.{u}} (x : D ⟶ Cz),
      x ≫ fCz ≫ ιAt = x ≫ ιCz ≫ f := by
    intro D x
    rw [hfCz_eq]
  let toC : P ⟶ C := pullback.fst fCz0 φ ≫ (ιCz0 ≫ ιCz)
  let toS : P ⟶ S := pullback.snd fCz0 φ
  have htoC : toC ≫ f = toS ≫ sA := by
    dsimp [toC, toS]
    calc
      (pullback.fst fCz0 φ ≫ (ιCz0 ≫ ιCz)) ≫ f
          = pullback.fst fCz0 φ ≫ ιCz0 ≫ fCz ≫ ιAt := by
            rw [Category.assoc, Category.assoc, hfCz_eq]
      _ = pullback.fst fCz0 φ ≫ fCz0 ≫ ιAt0 ≫ ιAt := by
            rw [hstep]
      _ = pullback.snd fCz0 φ ≫ φ ≫ (ιAt0 ≫ ιAt) := by
            rw [← Category.assoc (pullback.fst fCz0 φ) fCz0 (ιAt0 ≫ ιAt),
              pullback.condition, Category.assoc]
      _ = pullback.snd fCz0 φ ≫ sA := by rw [hφ]
  let toFibre : P ⟶ pullback f sA := pullback.lift toC toS htoC
  let toFun : P ⟶ Q := pullback.lift (pullback.fst fCz0 φ) toFibre (by
    dsimp [toFibre]
    rw [pullback.lift_fst])
  let fromC : Q ⟶ C := pullback.fst (ιCz0 ≫ ιCz) (pullback.fst f sA) ≫ (ιCz0 ≫ ιCz)
  let fromS : Q ⟶ S := pullback.snd (ιCz0 ≫ ιCz) (pullback.fst f sA) ≫ pullback.snd f sA
  have hfromC : fromC ≫ f = fromS ≫ sA := by
    dsimp [fromC, fromS]
    calc
      (pullback.fst (ιCz0 ≫ ιCz) (pullback.fst f sA) ≫ (ιCz0 ≫ ιCz)) ≫ f
          = (pullback.snd (ιCz0 ≫ ιCz) (pullback.fst f sA) ≫ pullback.fst f sA) ≫ f := by
            rw [← pullback.condition]
      _ = pullback.snd (ιCz0 ≫ ιCz) (pullback.fst f sA) ≫ pullback.snd f sA ≫ sA := by
            rw [Category.assoc, pullback.condition]
  have htoAt : pullback.fst (ιCz0 ≫ ιCz) (pullback.fst f sA) ≫ fCz0 =
      (pullback.snd (ιCz0 ≫ ιCz) (pullback.fst f sA) ≫ pullback.snd f sA) ≫ φ := by
    apply (cancel_mono (ιAt0 ≫ ιAt)).mp
    calc
      (pullback.fst (ιCz0 ≫ ιCz) (pullback.fst f sA) ≫ fCz0) ≫ (ιAt0 ≫ ιAt)
          = pullback.fst (ιCz0 ≫ ιCz) (pullback.fst f sA) ≫ ιCz0 ≫ fCz ≫ ιAt := by
            simp only [Category.assoc]
            rw [hstep]
      _ = (pullback.fst (ιCz0 ≫ ιCz) (pullback.fst f sA) ≫ ιCz0) ≫ fCz ≫ ιAt := by
            simp only [Category.assoc]
      _ = (pullback.fst (ιCz0 ≫ ιCz) (pullback.fst f sA) ≫ ιCz0) ≫ ιCz ≫ f := by
            rw [hcomp0]
      _ = pullback.fst (ιCz0 ≫ ιCz) (pullback.fst f sA) ≫ (ιCz0 ≫ ιCz) ≫ f := by
            simp only [Category.assoc]
      _ = (pullback.snd (ιCz0 ≫ ιCz) (pullback.fst f sA) ≫ pullback.fst f sA) ≫ f := by
            rw [← Category.assoc, pullback.condition]
      _ = pullback.snd (ιCz0 ≫ ιCz) (pullback.fst f sA) ≫ pullback.snd f sA ≫ sA := by
            rw [Category.assoc, pullback.condition]
      _ = ((pullback.snd (ιCz0 ≫ ιCz) (pullback.fst f sA) ≫ pullback.snd f sA) ≫ φ) ≫ (ιAt0 ≫ ιAt) := by
            simp only [Category.assoc, hφ]
  let invFun : Q ⟶ P := pullback.lift (pullback.fst (ιCz0 ≫ ιCz) (pullback.fst f sA))
    (pullback.snd (ιCz0 ≫ ιCz) (pullback.fst f sA) ≫ pullback.snd f sA) htoAt
  have hleft : toFun ≫ invFun = 𝟙 P := by
    apply pullback.hom_ext
    · simp [toFun, invFun]
    · simp [toFun, invFun, toFibre, toS, pullback.condition]
  have hright : invFun ≫ toFun = 𝟙 Q := by
    apply pullback.hom_ext
    · simp [toFun, invFun, pullback.condition]
    · apply pullback.hom_ext
      · simp [toFun, invFun, toFibre, toC, pullback.condition]
      · simp [toFun, invFun, toFibre, toS, pullback.condition]
  let e : P ≅ Q := ⟨toFun, invFun, hleft, hright⟩
  have heFst : e.hom ≫ pullback.fst (ιCz0 ≫ ιCz) (pullback.fst f sA) =
      pullback.fst fCz0 φ := by
    dsimp [e, toFun]
    rw [pullback.lift_fst]
  have heSnd : e.hom ≫ pullback.snd (ιCz0 ≫ ιCz) (pullback.fst f sA) ≫
      pullback.snd f sA = pullback.snd fCz0 φ := by
    dsimp [e, toFun]
    rw [← Category.assoc, pullback.lift_snd, pullback.lift_snd]
  exact ⟨e, heFst, heSnd⟩

open Classical in
/-- The generic fibre finrank of `fCz0 : Cz0 ⟶ At0` over the function field
of `At0` is the sum of the residue degrees of the fibre points of `f` over
`a` assigned to `Z`. Step of `atlasZPartHChartPullbackMul`. -/
theorem atlasZPartGenericFibreFinrankSum {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hY' : IsDeligneMumford Y'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (g : StackOver.Hom Y' Y) (hg : IsFlatMorphismDMStacks g.left)
    (g' : StackOver.Hom (StackOver.twoFibreProduct p g) X)
    (hg'proj : g'.left = TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left)
    (hg' : IsFlatMorphismDMStacks g'.left)
    (hX' : IsDeligneMumford (StackOver.twoFibreProduct p g).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.twoFibreProduct p g) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.twoFibreProduct p g))
    (hp' : IsProperMorphismDMStacks hX' hY' (StackOver.twoFibreProductSnd p g))
    (k l : ℤ)
    (W : {W : IntegralClosedSubstack X //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
    (T : {T : IntegralClosedSubstack Y' //
      T.dimension = WithBot.some (Int.toNat l : ℕ∞) ∧ 0 ≤ l})
    (V : IntegralClosedSubstack Y)
    (hV : V.dimension = WithBot.some (Int.toNat k : ℕ∞))
    (hT : IsInverseImageComponent g V T.1)
    (q : StackOver.Hom (W.1.W.toStackOver X) (V.W.toStackOver Y))
    (hqfac : Nonempty (((show W.1.W.toStack.toSchPseudofunctor ⟶
        V.W.toStack.toSchPseudofunctor from q.left) ≫
        (show V.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
          (V.W.inclusionOver Y).left)) ≅
      ((show W.1.W.toStack.toSchPseudofunctor ⟶
        X.X.toSchPseudofunctor from
          (W.1.W.inclusionOver X).left) ≫
        (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from p.left))))
    (U_W U_V : Scheme.{u}) (h : U_W ⟶ U_V) (hf : IsFinite h) (hfl : Flat h)
    (e : ℕ)
    (aW : StackInGroupoids.Hom (schemeStack U_W) W.1.W.toStack)
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (hred : IsReduced U_W) (hint : IsIntegral U_V)
    (hgenV : ∀ η : U_V, η ∈ genericPoints U_V →
      IsSubstackGenericPointImage Y.X V.W
        (dmFiniteTypeProperStacks.pointOfScheme Y.X U_V
          (aV.vcomp (V.W.inclusionOver Y).left) η))
    (hgenW : ∀ η : U_W, η ∈ genericPoints U_W → h η ∈ genericPoints U_V →
      IsSubstackGenericPointImage X.X W.1.W
        (dmFiniteTypeProperStacks.pointOfScheme X.X U_W
          (aW.vcomp (W.1.W.inclusionOver X).left) η))
    (haV : IsRepresentableWith (HoldsViaSome @Etale) aV)
    (haW : IsRepresentableWith (HoldsViaSome @Etale) aW)
    (hcommUW : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack U_W).toSchPseudofunctor)
        (G := V.W.toStack.toSchPseudofunctor))
      (aW.vcomp q.left)
      ((HodgeAtoms.schemeStackMap h).vcomp aV)))
    (hdegW : ∀ (F' : Type u) [Field F']
      (t : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F'))) W.1.W.toStack),
      closure {StackPoints.ofScheme t (IsLocalRing.closedPoint F')} = Set.univ →
      finitePointFiberDegree aW t = e)
    (h0e : 0 < e)
    (H : Scheme.{u}) (aH : StackInGroupoids.Hom (schemeStack H) W.1.W.toStack)
    (ρ : U_W ⟶ H) (m : ℕ) (hm : 0 < m)
    (haH : IsRepresentableWith (HoldsViaSome @Etale) aH)
    (hdegH : ∀ (F' : Type u) [Field F']
      (uH : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F'))) W.1.W.toStack),
      closure {StackPoints.ofScheme uH (IsLocalRing.closedPoint F')} = Set.univ →
      finitePointFiberDegree aH uH = m)
    (hρ : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack U_W).toSchPseudofunctor)
      (G := W.1.W.toStack.toSchPseudofunctor))
      aW ((HodgeAtoms.schemeStackMap ρ).vcomp aH)))
    (hfull : IsTwoCartesian (HodgeAtoms.schemeStackMap ρ) (HodgeAtoms.schemeStackMap h)
      (aH.vcomp q.left) aV)
    (eV : ℕ) (h0eV : 0 < eV) (he : e = m * eV)
    (hdegV : ∀ (F' : Type u) [Field F']
      (t : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F'))) V.W.toStack),
      closure {StackPoints.ofScheme t (IsLocalRing.closedPoint F')} = Set.univ →
      finitePointFiberDegree aV t = eV)
    (A C : Scheme.{u}) (a : A) (f : C ⟶ A) (hfA : IsFinite f) (hflA : Flat f)
    (branch : f.fiber a →
      {Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g) //
        IsInverseImageComponent g' W.1 Z})
    (hF : Finite (f.fiber a))
    (rA : StackInGroupoids.Hom (schemeStack A) Y'.X)
    (rC : StackInGroupoids.Hom (schemeStack C) (StackOver.twoFibreProduct p g).X)
    (b : U_V) (φ : A ⟶ U_V) (ψ : C ⟶ U_W)
    (t : ℕ)
    (pA : (schemeStack A).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left (V.W.inclusionOver Y).left))
    (pC : (schemeStack C).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} g'.left (W.1.W.inclusionOver X).left))
    (ht : 0 < t)
    (hpA : IsRepresentableWith (HoldsViaSome @Etale) pA)
    (hpC : IsRepresentableWith (HoldsViaSome @Etale) pC)
    (hrA : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack A).toSchPseudofunctor)
        (G := Y'.X.toSchPseudofunctor))
      rA (pA.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left
        (V.W.inclusionOver Y).left))))
    (hrC : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack C).toSchPseudofunctor)
        (G := (StackOver.twoFibreProduct p g).X.toSchPseudofunctor))
      rC (pC.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g'.left
        (W.1.W.inclusionOver X).left))))
    (hagen : a ∈ genericPoints A)
    (haonly : ∀ a' : A, IsSubstackGenericPointImage Y'.X T.1.W
        (dmFiniteTypeProperStacks.pointOfScheme Y'.X A rA a') → a' = a)
    (hUgen : b ∈ genericPoints U_V)
    (hφ : Flat φ)
    (hfullA : IsTwoCartesian (HodgeAtoms.schemeStackMap (ψ ≫ ρ)) (HodgeAtoms.schemeStackMap f)
      (aH.vcomp q.left) ((HodgeAtoms.schemeStackMap φ).vcomp aV))
    (hφa : φ a = b)
    (hpull : CategoryTheory.IsPullback ψ f h φ)
    (hbgen : IsSubstackGenericPointImage Y.X V.W
      (dmFiniteTypeProperStacks.pointOfScheme Y.X U_V
        (aV.vcomp (V.W.inclusionOver Y).left) b))
    (hψgen : ∀ x : f.fiber a, ψ (f.fiberι a x) ∈ genericPoints U_W)
    (hψW : ∀ x : f.fiber a, IsSubstackGenericPointImage X.X W.1.W
      (dmFiniteTypeProperStacks.pointOfScheme X.X U_W
        (aW.vcomp (W.1.W.inclusionOver X).left) (ψ (f.fiberι a x))))
    (hrCiso : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack C).toSchPseudofunctor)
      (G := X.X.toSchPseudofunctor))
      (rC.vcomp g'.left)
      ((HodgeAtoms.schemeStackMap ψ).vcomp
        (aW.vcomp (W.1.W.inclusionOver X).left))))
    (hrAiso : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack A).toSchPseudofunctor)
      (G := Y.X.toSchPseudofunctor))
      (rA.vcomp g.left)
      ((HodgeAtoms.schemeStackMap φ).vcomp
        (aV.vcomp (V.W.inclusionOver Y).left))))
    (ha : IsSubstackGenericPointImage Y'.X T.1.W
      (dmFiniteTypeProperStacks.pointOfScheme Y'.X A rA a))
    (hbranch : ∀ x : f.fiber a, IsSubstackGenericPointImage
      (StackOver.twoFibreProduct p g).X (branch x).1.W
        (dmFiniteTypeProperStacks.pointOfScheme (StackOver.twoFibreProduct p g).X C rC
          (f.fiberι a x)))
    (hcomm : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack C).toSchPseudofunctor)
      (G := Y'.X.toSchPseudofunctor))
      (rC.vcomp (StackOver.twoFibreProductSnd p g).left)
      ((HodgeAtoms.schemeStackMap f).vcomp rA)))
    (hrCcoh : ∃ (hqiso : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := W.1.W.toStack.toSchPseudofunctor)
          (G := Y.X.toSchPseudofunctor))
        (q.left.vcomp (V.W.inclusionOver Y).left)
        ((W.1.W.inclusionOver X).left.vcomp p.left))
      (hρiso : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack U_W).toSchPseudofunctor)
          (G := W.1.W.toStack.toSchPseudofunctor))
        aW ((HodgeAtoms.schemeStackMap ρ).vcomp aH))
      (hriso : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack A).toSchPseudofunctor)
          (G := Y.X.toSchPseudofunctor))
        (rA.vcomp g.left)
        ((HodgeAtoms.schemeStackMap φ).vcomp
          (aV.vcomp (V.W.inclusionOver Y).left)))
      (sq : TwoCartesianSquareAt (aH.vcomp q.left)
        ((HodgeAtoms.schemeStackMap φ).vcomp aV)
        ((HodgeAtoms.schemeStackMap ψ).vcomp (HodgeAtoms.schemeStackMap ρ))
        (HodgeAtoms.schemeStackMap f)),
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack C).toSchPseudofunctor)
          (G := (StackOver.twoFibreProduct p g).X.toSchPseudofunctor))
        rC (TauCeti.Stack.twoFiberProduct.lift p.left g.left
          ((HodgeAtoms.schemeStackMap ψ).vcomp
            (aW.vcomp (W.1.W.inclusionOver X).left))
          ((HodgeAtoms.schemeStackMap f).vcomp rA)
          ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
              (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ) aW
                (W.1.W.inclusionOver X).left).symm p.left) ≪≫
            (Pseudofunctor.StrongTrans.associator
              ((HodgeAtoms.schemeStackMap ψ).vcomp aW)
              (W.1.W.inclusionOver X).left p.left) ≪≫
            (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
              ((HodgeAtoms.schemeStackMap ψ).vcomp aW) hqiso.symm) ≪≫
            (Pseudofunctor.StrongTrans.associator
              ((HodgeAtoms.schemeStackMap ψ).vcomp aW) q.left
              (V.W.inclusionOver Y).left).symm ≪≫
            (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
              ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
                  (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                    (HodgeAtoms.schemeStackMap ψ) hρiso) q.left) ≪≫
                (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ)
                    ((HodgeAtoms.schemeStackMap ρ).vcomp aH) q.left ≪≫
                  (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
                    (HodgeAtoms.schemeStackMap ψ)
                    (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ρ)
                      aH q.left)) ≪≫
                  (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ψ)
                    (HodgeAtoms.schemeStackMap ρ) (aH.vcomp q.left)).symm))
              (V.W.inclusionOver Y).left) ≪≫
            (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) sq.comm
              (V.W.inclusionOver Y).left) ≪≫
            (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap f)
              ((HodgeAtoms.schemeStackMap φ).vcomp aV) (V.W.inclusionOver Y).left) ≪≫
            (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
              (HodgeAtoms.schemeStackMap f)
              (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap φ) aV
                (V.W.inclusionOver Y).left)) ≪≫
            (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
              (HodgeAtoms.schemeStackMap f) hriso.symm) ≪≫
            (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap f) rA
              g.left).symm))))
    (hdegree : ∀ x : f.fiber a,
      finitePointFiberDegree rC
        ((HodgeAtoms.schemeStackMap (C.fromSpecResidueField (f.fiberι a x))).vcomp rC) = m * t)
    (hAdeg : finitePointFiberDegree rA
      ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA) =
        t)
    [Fintype (f.fiber a)]
    (Z : {Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g) //
      IsInverseImageComponent g' W.1 Z})
    (fZ : StackInGroupoids.Hom Z.1.W.toStack W.1.W.toStack)
    (hfZ : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := Z.1.W.toStack.toSchPseudofunctor)
        (G := X.X.toSchPseudofunctor))
      (fZ.vcomp (W.1.W.inclusionOver X).left)
      ((Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left.vcomp g'.left)))
    (x0 : f.fiber a) (hx0 : branch x0 = Z)
    (qT : StackOver.Hom (Z.1.W.toStackOver (StackOver.twoFibreProduct p g))
        (T.1.W.toStackOver Y'))
    (hqTproper : IsProperMorphismDMStacks
        (closedSubstack_inherits_stack_properties (StackOver.twoFibreProduct p g) Z.1)
        (closedSubstack_inherits_stack_properties Y' T.1) qT)
    (hqTdense : @Dense (dmFiniteTypeProperStacks.points T.1.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology T.1.W.toStack)
        {y | ∃ a' : StackFieldPoint Z.1.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points T.1.W.toStack from
            Quot.mk _ ⟨a'.S, a'.isSpecOfField, (qT.left.app ⟨op a'.S⟩).toFunctor.obj a'.x⟩)})
    (hqTcomm : Nonempty (((show Z.1.W.toStack.toSchPseudofunctor ⟶
              T.1.W.toStack.toSchPseudofunctor from qT.left) ≫
            (show T.1.W.toStack.toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor from
              (T.1.W.inclusionOver Y').left)) ≅
          ((show Z.1.W.toStack.toSchPseudofunctor ⟶
                (StackOver.twoFibreProduct p g).X.toSchPseudofunctor from
              (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left) ≫
            (show (StackOver.twoFibreProduct p g).X.toSchPseudofunctor ⟶
                Y'.X.toSchPseudofunctor from
              (StackOver.twoFibreProductSnd p g).left))))
    (d : ℕ) (hd : HasCoarseDegree Z.1 T.1 qT d)
    (rT : StackInGroupoids.Hom
        (schemeStack (Spec (CommRingCat.of (A.residueField a)))) T.1.W.toStack)
    (hrTiso : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack (Spec (CommRingCat.of (A.residueField a)))).toSchPseudofunctor)
        (G := Y'.X.toSchPseudofunctor))
        (rT.vcomp (T.1.W.inclusionOver Y').left)
        ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA)))
    (hrTgen : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology T.1.W.toStack)
        (dmFiniteTypeProperStacks.pointOfScheme T.1.W.toStack
          (Spec (CommRingCat.of (A.residueField a))) rT (IsLocalRing.closedPoint _))
        Set.univ)
    (Cz : Scheme.{u}) (ιCz : Cz ⟶ C)
    (rCz : StackInGroupoids.Hom (schemeStack Cz) Z.1.W.toStack)
    (hsqCz : IsTwoCartesian rCz (HodgeAtoms.schemeStackMap ιCz)
      (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left rC)
    (hιCzclosed : AlgebraicGeometry.IsClosedImmersion ιCz)
    (At : Scheme.{u}) (ιAt : At ⟶ A) (hιAtclosed : AlgebraicGeometry.IsClosedImmersion ιAt)
    (fCz : Cz ⟶ At) (hfCz_eq : fCz ≫ ιAt = ιCz ≫ f)
    (At0 : Scheme.{u}) (ιAt0 : At0 ⟶ At) (hιAt0 : IsOpenImmersion ιAt0)
    (xAt0 : At0) (hxAt0 : ιAt.base (ιAt0.base xAt0) = a)
    (hAt0int : IsIntegral At0) (hxAt0eq : xAt0 = genericPoint At0)
    (Cz0 : Scheme.{u}) (ιCz0 : Cz0 ⟶ Cz) (hιCz0 : IsOpenImmersion ιCz0)
    (fCz0 : Cz0 ⟶ At0) (hfCz0_eq : fCz0 ≫ ιAt0 = ιCz0 ≫ fCz)
    (hCz0cover : ∀ z : Cz, IsSubstackGenericPointImage (StackOver.twoFibreProduct p g).X Z.1.W
      (dmFiniteTypeProperStacks.pointOfScheme (StackOver.twoFibreProduct p g).X Cz
        (rCz.vcomp ((Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left)) z) →
      z ∈ Set.range ιCz0.base) :
       (letI : Algebra At0.functionField ((Limits.pullback fCz0 (At0.fromSpecStalk (genericPoint At0))).presheaf.obj (op ⊤)) :=
          ((Scheme.ΓSpecIso At0.functionField).inv ≫
            (Limits.pullback.snd fCz0 (At0.fromSpecStalk (genericPoint At0))).appTop).hom.toAlgebra;
        Module.finrank At0.functionField ((Limits.pullback fCz0 (At0.fromSpecStalk (genericPoint At0))).presheaf.obj (op ⊤))) =
      ∑ x : f.fiber a, if branch x = Z then
        (f.fiberToSpecResidueField a).residueDegree x else 0 := by
  classical
  let S := Spec (CommRingCat.of (A.residueField a))
  let η0 : At0 := genericPoint At0
  let fAt : At0 ⟶ A := ιAt0 ≫ ιAt
  have hfAt : fAt.base η0 = a := by
    simpa only [fAt, η0, Scheme.Hom.comp_apply, ← hxAt0eq] using hxAt0
  haveI : AlgebraicGeometry.IsImmersion fAt := by
    dsimp [fAt]
    infer_instance
  obtain ⟨φg, eResidue, hφg_eq, hφg, hφgpt⟩ :=
    exists_residueField_map_of_immersion fAt η0 a hfAt
  let G := pullback fCz0 (At0.fromSpecStalk (genericPoint At0))
  let G' := pullback fCz0 φg
  let JC := pullback ιCz (f.fiberι a)
  let flatTarget := pullback (ιCz0 ≫ ιCz) (f.fiberι a)
  haveI : IsOpenImmersion ιCz0 := hιCz0
  haveI : AlgebraicGeometry.IsClosedImmersion ιAt := hιAtclosed
  obtain ⟨eG, heGfst, heGsnd⟩ : ∃ e : G' ≅ flatTarget,
      (e.hom ≫ pullback.fst (ιCz0 ≫ ιCz) (f.fiberι a) =
        pullback.fst fCz0 φg) ∧
      (e.hom ≫ pullback.snd (ιCz0 ≫ ιCz) (f.fiberι a) ≫
        f.fiberToSpecResidueField a = pullback.snd fCz0 φg) := by
    dsimp [G', flatTarget]
    exact genericFibre_fCz0_iso_open f ιCz fCz ιAt hfCz_eq ιAt0 ιCz0 fCz0
      hfCz0_eq (A.fromSpecResidueField a) φg hφg
  let u0 : flatTarget ⟶ JC :=
    pullback.map _ _ _ _ ιCz0 (𝟙 _) (𝟙 _) (by simp) (by simp)
  haveI : IsOpenImmersion u0 := by
    dsimp [u0]
    infer_instance
  let u : G' ⟶ JC := eG.hom ≫ u0
  haveI : IsOpenImmersion u := by
    dsimp [u]
    infer_instance
  let πJC : JC ⟶ f.fiber a := pullback.snd ιCz (f.fiberι a)
  let iG : G' ⟶ f.fiber a := u ≫ πJC
  let rJC : StackInGroupoids.Hom (schemeStack JC) Z.1.W.toStack :=
    (HodgeAtoms.schemeStackMap (pullback.fst ιCz (f.fiberι a))).vcomp rCz
  have hsqJC : IsTwoCartesian rJC (HodgeAtoms.schemeStackMap πJC)
      (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left
      ((HodgeAtoms.schemeStackMap (f.fiberι a)).vcomp rC) := by
    dsimp [rJC, πJC]
    exact isTwoCartesian_paste_left hsqCz
      (schemePullbackIsTwoCartesian (IsPullback.of_hasPullback ιCz (f.fiberι a))) rfl rfl
  have hπJC : AlgebraicGeometry.IsClosedImmersion πJC := by
    dsimp [πJC]
    haveI : AlgebraicGeometry.IsClosedImmersion ιCz := hιCzclosed
    exact Stacks.Cohomology.ClosedImmersionBaseChange.isClosedImmersion_of_isPullback
      (CategoryTheory.IsPullback.of_hasPullback ιCz (f.fiberι a)).flip
  have hlenJC : ∀ q : JC,
      (Module.length (JC.presheaf.stalk q) (JC.presheaf.stalk q)).toNat = 1 := by
    intro q
    exact atlasZPartJfLengthOne p g g' W.1 V A C a f hfA hflA branch rA rC U_W ψ aW
      pA pC hpA hpC hrC hagen hψgen hψW hrCiso hbranch Z fZ hfZ JC πJC hπJC rJC hsqJC q
  have hredJC : AlgebraicGeometry.IsReduced JC := isReduced_of_length_one JC hlenJC
  obtain ⟨Jf, ιJf, rJf, hjf, hsqJf⟩ :=
    closedSubstackInverseImageSchemeRep Z.1.W (f.fiber a)
      ((HodgeAtoms.schemeStackMap (f.fiberι a)).vcomp rC)
  have hlenJf : ∀ z : Jf,
      (Module.length (Jf.presheaf.stalk z) (Jf.presheaf.stalk z)).toNat = 1 := by
    intro z
    exact atlasZPartJfLengthOne p g g' W.1 V A C a f hfA hflA branch rA rC U_W ψ aW
      pA pC hpA hpC hrC hagen hψgen hψW hrCiso hbranch Z fZ hfZ Jf ιJf hjf rJf hsqJf z
  have hredJf : AlgebraicGeometry.IsReduced Jf := isReduced_of_length_one Jf hlenJf
  haveI : IsFinite πJC := by
    haveI := hπJC
    infer_instance
  haveI : IsFinite πJC :=
    (AlgebraicGeometry.IsClosedImmersion.iff_isFinite_and_mono (f := πJC)).mp hπJC |>.1
  haveI : IsFinite (πJC ≫ f.fiberToSpecResidueField a) := inferInstance
  haveI : DiscreteTopology JC :=
    Stacks.AlgebraicGeometry.discreteTopology_of_isFinite_over_field (A.residueField a)
      (πJC ≫ f.fiberToSpecResidueField a)
  have huClosed : IsClosed (Set.range u.base) := isClosed_discrete _
  haveI : AlgebraicGeometry.IsClosedImmersion u :=
    Stacks.Hilbert.isClosedImmersion_of_isOpenImmersion u huClosed
  haveI : AlgebraicGeometry.IsClosedImmersion iG := by
    dsimp [iG]
    infer_instance
  have hredG' : AlgebraicGeometry.IsReduced G' :=
    AlgebraicGeometry.isReduced_of_isOpenImmersion u
  have hsupp_iG : (iG.ker).support = Set.range iG.base := by
    rw [Scheme.Hom.support_ker,
      (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding iG).isClosed_range.closure_eq]
  have hsupp_Jf : (ιJf.ker).support = Set.range ιJf.base := by
    rw [Scheme.Hom.support_ker,
      (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding ιJf).isClosed_range.closure_eq]
  have hJCpts : ∀ x : f.fiber a, (∃ q : JC, πJC.base q = x) ↔ branch x = Z := by
    intro x
    exact atlasZPartJfPoints p g g' W.1 A C a f branch rC hbranch Z JC πJC rJC hsqJC x
  have hJfpts : ∀ x : f.fiber a, (∃ z : Jf, ιJf.base z = x) ↔ branch x = Z := by
    intro x
    exact atlasZPartJfPoints p g g' W.1 A C a f branch rC hbranch Z Jf ιJf rJf hsqJf x
  have hRange : Set.range iG.base = Set.range ιJf.base := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      have hb : branch (iG y) = Z := (hJCpts (iG y)).mp ⟨u y, rfl⟩
      exact (hJfpts (iG y)).mpr hb
    · rintro ⟨z, rfl⟩
      have hb : branch (ιJf z) = Z := (hJfpts (ιJf z)).mp ⟨z, rfl⟩
      obtain ⟨q, hq⟩ := (hJCpts (ιJf z)).mpr hb
      let zC : Cz := pullback.fst ιCz (f.fiberι a) q
      have hzC : ιCz.base zC = f.fiberι a (ιJf z) := by
        have hc := congrArg (fun φ : JC ⟶ C => φ.base q)
          (pullback.condition (f := ιCz) (g := f.fiberι a))
        have hq' : (pullback.snd ιCz (f.fiberι a)) q = ιJf z := hq
        rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hc
        rw [← hq']
        exact hc
      have hzmem : zC ∈ Set.range ιCz0.base := by
        apply hCz0cover
        obtain ⟨cell⟩ := hsqCz.twoCell
        have hpt : StackPoints.ofScheme (rCz.vcomp
              (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left) zC =
            StackPoints.ofScheme rC (ιCz.base zC) := by
          have h1 := StackPoints.ofScheme_eq_of_modification cell.hom.as zC
          rw [h1]
          exact StackPoints.ofScheme_precomp rC ιCz zC
        have hb' := hbranch (ιJf z)
        rw [hb, ← hzC] at hb'
        rw [dmFiniteTypeProperStacks_pointOfScheme] at hb'
        change IsSubstackGenericPointImage (StackOver.twoFibreProduct p g).X Z.1.W
          (StackPoints.ofScheme (rCz.vcomp
            (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left) zC)
        exact (Iff.of_eq (congrArg (IsSubstackGenericPointImage (StackOver.twoFibreProduct p g).X Z.1.W) hpt)).mpr hb'
      obtain ⟨z0, hz0⟩ := hzmem
      have hcond : (ιCz0 ≫ ιCz) z0 = f.fiberι a (πJC q) := by
        calc
          (ιCz0 ≫ ιCz) z0 = ιCz zC := by
            rw [Scheme.Hom.comp_apply, hz0]
          _ = f.fiberι a (ιJf z) := hzC
          _ = f.fiberι a (πJC q) := by rw [hq]
      obtain ⟨yF, hyFfst, hyFsnd⟩ :=
        Scheme.Pullback.exists_preimage_pullback (f := ιCz0 ≫ ιCz)
          (g := f.fiberι a) z0 (πJC q) hcond
      have hu0' : u0 ≫ pullback.snd ιCz (f.fiberι a) =
          pullback.snd (ιCz0 ≫ ιCz) (f.fiberι a) := by
        dsimp [u0]
        simpa using (pullback.map_snd (ιCz0 ≫ ιCz) (f.fiberι a) ιCz (f.fiberι a)
          ιCz0 (𝟙 _) (𝟙 _) (by simp) (by simp))
      have hu0y : u0 yF = q := by
        haveI : AlgebraicGeometry.IsClosedImmersion πJC := hπJC
        apply (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding πJC).injective
        change (u0 ≫ pullback.snd ιCz (f.fiberι a)) yF = _
        rw [hu0', hyFsnd]
      have hu_inv : u (eG.inv yF) = q := by
        have hcomp' : eG.inv ≫ eG.hom = 𝟙 flatTarget := eG.inv_hom_id
        change (eG.hom ≫ u0) (eG.inv yF) = q
        have hy : eG.hom.base (eG.inv.base yF) = yF := by
          rw [← Scheme.Hom.comp_apply, hcomp']
          rfl
        rw [Scheme.Hom.comp_apply, hy]
        exact hu0y
      refine ⟨eG.inv yF, ?_⟩
      change (u ≫ πJC) (eG.inv yF) = ιJf z
      rw [Scheme.Hom.comp_apply, hu_inv, hq]
  have hker : iG.ker = ιJf.ker := by
    apply Stacks.AlgebraicGeometry.Scheme.IdealSheafData.eq_of_isReduced_subscheme_of_support_eq
    · let e := Stacks.Chow.isoSubschemeOfKer iG iG.ker rfl
      haveI : AlgebraicGeometry.IsReduced G' := hredG'
      exact AlgebraicGeometry.isReduced_of_isOpenImmersion e.inv
    · let e := Stacks.Chow.isoSubschemeOfKer ιJf ιJf.ker rfl
      haveI : AlgebraicGeometry.IsReduced Jf := hredJf
      exact AlgebraicGeometry.isReduced_of_isOpenImmersion e.inv
    · apply TopologicalSpace.Closeds.ext
      exact hsupp_iG.trans (hRange.trans hsupp_Jf.symm)
  let e1 := Stacks.Chow.isoSubschemeOfKer iG ιJf.ker hker
  let e2 := Stacks.Chow.isoSubschemeOfKer ιJf ιJf.ker rfl
  have he2 : e2.inv ≫ ιJf = ιJf.ker.subschemeι := by
    rw [Iso.inv_comp_eq]
    exact (Stacks.Chow.isoSubschemeOfKer_hom_subschemeι ιJf ιJf.ker rfl).symm
  let eJ : G' ≅ Jf := e1 ≪≫ e2.symm
  have heJ : eJ.hom ≫ ιJf = iG := by
    dsimp [eJ]
    rw [Category.assoc, he2]
    exact Stacks.Chow.isoSubschemeOfKer_hom_subschemeι iG ιJf.ker hker
  have heJcomp : eJ.hom ≫ (ιJf ≫ f.fiberToSpecResidueField a) =
      iG ≫ f.fiberToSpecResidueField a := by
    rw [← Category.assoc, heJ]
  haveI : IsFinite (f.fiberToSpecResidueField a) :=
    Stacks.AlgebraicGeometry.isFinite_fiberToSpecResidueField f a
  haveI : AlgebraicGeometry.IsClosedImmersion ιJf := hjf
  haveI : IsFinite ιJf :=
    (AlgebraicGeometry.IsClosedImmersion.iff_isFinite_and_mono (f := ιJf)).mp hjf |>.1
  let Xover : Over S := Over.mk (iG ≫ f.fiberToSpecResidueField a)
  let Yover : Over S := Over.mk (ιJf ≫ f.fiberToSpecResidueField a)
  haveI : Flat Yover.hom := by
    dsimp [Yover]
    exact AlgebraicGeometry.flat_of_field _
  haveI : IsFinite Yover.hom := by
    dsimp [Yover]
    exact IsFinite.comp_iff.mpr (inferInstance : IsFinite ιJf)
  have hfinOver : Xover.hom.finrank = Yover.hom.finrank := by
    apply TauCeti.finrank_eq_of_nonempty_iso_over (S := S)
      (X := Xover) (Y := Yover)
    · exact ⟨Over.isoMk eJ heJcomp⟩
  have hfinJf : (iG ≫ f.fiberToSpecResidueField a).finrank
      (IsLocalRing.closedPoint (A.residueField a)) =
      (ιJf ≫ f.fiberToSpecResidueField a).finrank
        (IsLocalRing.closedPoint (A.residueField a)) := by
    exact congrFun hfinOver (IsLocalRing.closedPoint (A.residueField a))
  obtain ⟨RZ, j, πZ, hj, hπZeq, hπZfin, hpts, hsurj, hresdeg, hlen1⟩ :=
    atlasChartZPartClosedRep a f hfA branch Z
  have hfinJf' : (ιJf ≫ f.fiberToSpecResidueField a).finrank
      (IsLocalRing.closedPoint (A.residueField a)) =
      πZ.finrank (IsLocalRing.closedPoint (A.residueField a)) := by
    exact atlasZPartJfFinrankEq hX hY hY' p hp g hg g' hg'proj hg' hX' hp' k l W T V hV hT
      q hqfac U_W U_V h hf hfl e aW aV hred hint hgenV hgenW haV haW hcommUW hdegW h0e H aH
      ρ m hm haH hdegH hρ hfull eV h0eV he hdegV A C a f hfA hflA branch hF rA rC b φ ψ t
      pA pC ht hpA hpC hrA hrC hagen haonly hUgen hφ hfullA hφa hpull hbgen hψgen hψW
      hrCiso hrAiso ha hbranch hcomm Z fZ hfZ x0 hx0 qT hqTproper
      hqTdense hqTcomm rT hrTiso hrTgen RZ j πZ hj hπZeq hπZfin hpts hsurj hresdeg hlen1
      Jf ιJf hjf rJf hsqJf
  have hfinRZ : πZ.finrank (IsLocalRing.closedPoint (A.residueField a)) =
      ∑ x : f.fiber a, if branch x = Z then
        (f.fiberToSpecResidueField a).residueDegree x else 0 := by
    haveI : IsFinite (f.fiberToSpecResidueField a) :=
      Stacks.AlgebraicGeometry.isFinite_fiberToSpecResidueField f a
    haveI : AlgebraicGeometry.IsClosedImmersion j := hj
    have e2 := @Scheme.Hom.finrank_eq_finsum_of_isClosedImmersion _ _ RZ (f.fiber a) _
      πZ hπZfin j hj (f.fiberToSpecResidueField a) hresdeg
      (IsLocalRing.closedPoint (A.residueField a))
    rw [e2, finsum_eq_sum_of_fintype]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : branch x = Z
    · obtain ⟨y, hy⟩ := hsurj x hx
      rw [ite_eq_left hx]
      have h2 : (Module.length ((f.fiber a).presheaf.stalk x)
          ((f.fiber a).presheaf.stalk x ⧸ j.ker.stalkIdeal x)).toNat = 1 := by
        rw [← hy, ← j.length_stalk_of_isClosedImmersion y]
        have h := hlen1 y
        exact_mod_cast h
      rw [h2, mul_one]
    · rw [ite_eq_right hx]
      have hnotR : x ∉ Set.range j.base := by
        rintro ⟨y, hy⟩
        exact hx (hy ▸ hpts y)
      have h2 : (Module.length ((f.fiber a).presheaf.stalk x)
          ((f.fiber a).presheaf.stalk x ⧸ j.ker.stalkIdeal x)).toNat = 0 := by
        simp [j.stalkIdeal_ker_eq_top_of_notMem_range hnotR]
      rw [h2, mul_zero]
  have hu0 : u0 ≫ pullback.snd ιCz (f.fiberι a) =
      pullback.snd (ιCz0 ≫ ιCz) (f.fiberι a) := by
    dsimp [u0]
    simpa using (pullback.map_snd (ιCz0 ≫ ιCz) (f.fiberι a) ιCz (f.fiberι a)
      ιCz0 (𝟙 _) (𝟙 _) (by simp) (by simp))
  have hcomp : pullback.snd fCz0 φg = iG ≫ f.fiberToSpecResidueField a := by
    calc
      pullback.snd fCz0 φg = eG.hom ≫ pullback.snd (ιCz0 ≫ ιCz) (f.fiberι a) ≫
          f.fiberToSpecResidueField a := heGsnd.symm
      _ = eG.hom ≫ (u0 ≫ pullback.snd ιCz (f.fiberι a)) ≫
          f.fiberToSpecResidueField a := by rw [hu0]
      _ = (eG.hom ≫ u0) ≫ πJC ≫ f.fiberToSpecResidueField a := by
        dsimp [πJC]
        simp only [Category.assoc]
      _ = iG ≫ f.fiberToSpecResidueField a := by rfl
  letI : Algebra (A.residueField a) (G'.presheaf.obj (op ⊤)) :=
    ((Scheme.ΓSpecIso (CommRingCat.of (A.residueField a))).inv ≫
      (pullback.snd fCz0 φg).appTop).hom.toAlgebra
  letI : Algebra At0.functionField (G.presheaf.obj (op ⊤)) :=
    ((Scheme.ΓSpecIso At0.functionField).inv ≫
      (pullback.snd fCz0 (At0.fromSpecStalk (genericPoint At0))).appTop).hom.toAlgebra
  haveI : IsFinite iG :=
    (AlgebraicGeometry.IsClosedImmersion.iff_isFinite_and_mono (f := iG)).mp
      (inferInstance : AlgebraicGeometry.IsClosedImmersion iG) |>.1
  haveI : IsFinite (pullback.snd fCz0 φg) := by
    rw [hcomp]
    exact IsFinite.comp_iff.mpr (inferInstance : IsFinite iG)
  have hfinG' : Module.finrank (A.residueField a) (G'.presheaf.obj (op ⊤)) =
      ∑ x : f.fiber a, if branch x = Z then
        (f.fiberToSpecResidueField a).residueDegree x else 0 := by
    letI : Algebra (IsLocalRing.ResidueField (A.presheaf.stalk a)) (G'.presheaf.obj (op ⊤)) :=
      ((Scheme.ΓSpecIso (CommRingCat.of (A.residueField a))).inv ≫
        (pullback.snd fCz0 φg).appTop).hom.toAlgebra
    letI : IsFinite (pullback.snd fCz0 φg) := by
      rw [hcomp]
      exact IsFinite.comp_iff.mpr (inferInstance : IsFinite iG)
    have hfield : (pullback.snd fCz0 φg).finrank
        (IsLocalRing.closedPoint (A.residueField a)) =
        Module.finrank (A.residueField a) (G'.presheaf.obj (op ⊤)) := by
      exact @Scheme.Hom.finrank_eq_finrank_of_field
        (A.residueField a) _ G' (pullback.snd fCz0 φg)
        (by infer_instance) (by infer_instance) (RingHom.algebraMap_toAlgebra _) _
    have hfield' : (iG ≫ f.fiberToSpecResidueField a).finrank
        (IsLocalRing.closedPoint (A.residueField a)) =
        Module.finrank (A.residueField a) (G'.presheaf.obj (op ⊤)) := by
      rw [← hcomp]
      exact hfield
    exact hfield'.symm.trans (hfinJf.trans (hfinJf'.trans hfinRZ))
  have hfinG : Module.finrank At0.functionField (G.presheaf.obj (op ⊤)) =
      Module.finrank (A.residueField a) (G'.presheaf.obj (op ⊤)) := by
    haveI : IsIntegral At0 := hAt0int
    haveI : IsIso (At0.residue η0) :=
      (ConcreteCategory.isIso_iff_bijective (At0.residue η0)).mpr
        ⟨(At0.residue η0).hom.injective, IsLocalRing.residue_surjective⟩
    let α : At0.functionField ≅ A.residueField a :=
      asIso (At0.residue η0) ≪≫ eResidue.symm
    let ψα : Spec (CommRingCat.of (A.residueField a)) ⟶ Spec At0.functionField :=
      Spec.map α.hom
    have hψα : ψα ≫ At0.fromSpecStalk (genericPoint At0) = φg := by
      dsimp [ψα, α, η0]
      rw [hφg_eq, Scheme.fromSpecResidueField, Spec.map_comp, Category.assoc]
    let eGG'_hom : G' ⟶ G :=
      pullback.lift (pullback.fst fCz0 φg) (pullback.snd fCz0 φg ≫ ψα) (by
        rw [Category.assoc, hψα]
        exact pullback.condition)
    let eGG'_inv : G ⟶ G' :=
      pullback.lift (pullback.fst fCz0 (At0.fromSpecStalk (genericPoint At0)))
        (pullback.snd fCz0 (At0.fromSpecStalk (genericPoint At0)) ≫ inv ψα) (by
          rw [Category.assoc, ← hψα, IsIso.inv_hom_id_assoc]
          exact pullback.condition)
    let eGG' : G' ≅ G :=
      { hom := eGG'_hom
        inv := eGG'_inv
        hom_inv_id := by
          apply pullback.hom_ext
          · simp [eGG'_hom, eGG'_inv]
          · simp [eGG'_hom, eGG'_inv]
        inv_hom_id := by
          apply pullback.hom_ext
          · simp [eGG'_hom, eGG'_inv]
          · simp [eGG'_hom, eGG'_inv] }
    have hredG : IsReduced G := by
      haveI : AlgebraicGeometry.IsReduced G' := hredG'
      haveI : IsIso eGG'.inv := Iso.isIso_inv eGG'
      haveI : IsOpenImmersion eGG'.inv :=
        IsOpenImmersion.of_isIso eGG'.inv
      exact AlgebraicGeometry.isReduced_of_isOpenImmersion eGG'.inv
    haveI : IsFinite iG :=
      (AlgebraicGeometry.IsClosedImmersion.iff_isFinite_and_mono (f := iG)).mp
        (inferInstance : AlgebraicGeometry.IsClosedImmersion iG) |>.1
    haveI : IsFinite (pullback.snd fCz0 φg) := by
      rw [hcomp]
      exact IsFinite.comp_iff.mpr (inferInstance : IsFinite iG)
    have hlqfG : LocallyQuasiFinite (pullback.snd fCz0
        (At0.fromSpecStalk (genericPoint At0))) := by
      have hsndG : pullback.snd fCz0 (At0.fromSpecStalk (genericPoint At0)) =
          eGG'.inv ≫ pullback.snd fCz0 φg ≫ ψα := by
        dsimp [eGG', eGG'_inv]
        rw [← Category.assoc, pullback.lift_snd, Category.assoc, IsIso.inv_hom_id,
          Category.comp_id]
      haveI : IsFinite ψα := by
        haveI : IsIso ψα := inferInstance
        infer_instance
      haveI : IsFinite eGG'.inv := by
        haveI : IsIso eGG'.inv := Iso.isIso_inv eGG'
        infer_instance
      haveI : IsFinite (pullback.snd fCz0 (At0.fromSpecStalk (genericPoint At0))) := by
        rw [hsndG]
        haveI : IsFinite (pullback.snd fCz0 φg ≫ ψα) :=
          MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
        exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
      exact AlgebraicGeometry.instLocallyQuasiFiniteOfIsFinite _
    have hbase := genericPullback_finrank_baseChange fCz0 hAt0int
      (A.residueField a) φg hφgpt hredG hlqfG
    exact hbase.symm
  rw [hfinG, hfinG']

end HodgeAtoms.Stack
