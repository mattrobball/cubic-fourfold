module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension
public import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
import HodgeAtoms.Nodes.«def».chow.refined_gysin_proper
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.closed_push
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.closed_substack_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.closed_substack_inclusion_proper
import HodgeAtoms.Nodes.Concepts.stack_flat_pullback_fundamental_class_from_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.refinement_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.chow_proper_pushforward_iso_congr
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.equivalence_over
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.chart_lift
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_refined_gysin_public.equivariantChowRefinedGysin.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.«def».chow.refined_gysin.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.flat_specialization
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.flat_dimension
import HodgeAtoms.Nodes.«def».chow.transverse_gysin.fundamental
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.gysin_flat
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_closed_substack.flat_atlas
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.equiv_pushforward_pullback_cancel
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.row_transport
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.cone_dimension_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.etale_chart
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import Mathlib.CategoryTheory.ObjectProperty.Equivalence
import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point.api

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Isomorphic maps have the same inverse images of closed substacks. -/
theorem ClosedSubstack.inverseImage_eq_of_nonempty_iso {X Y : StackInGroupoids.{0}}
    (W : ClosedSubstack Y) {f f' : StackInGroupoids.Hom X Y}
    (e : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := X.toSchPseudofunctor) (G := Y.toSchPseudofunctor)) f f')) :
    W.inverseImage f = W.inverseImage f' := by
  obtain ⟨e⟩ := e
  have := W.isClosedUnderIsomorphisms
  apply ClosedSubstack.ext
  apply congrArg Pseudofunctor.ObjectProperty.mk
  funext T x
  apply propext
  change (W.inverseImage f).objects.prop T x ↔ (W.inverseImage f').objects.prop T x
  rw [ClosedSubstack.mem_inverseImage_iff, ClosedSubstack.mem_inverseImage_iff]
  exact (W.objects.prop T).prop_iff_of_iso ((Cat.Hom.toNatIso
    (@Pseudofunctor.StrongTrans.isoApp _ _ _ _ _ _ _ _ e T)).app x)

/-- The inverse image under a composite is the inverse image of the inverse image. -/
theorem ClosedSubstack.inverseImage_vcomp {X Y Z : StackInGroupoids.{0}}
    (W : ClosedSubstack Z) (f : StackInGroupoids.Hom X Y) (g : StackInGroupoids.Hom Y Z) :
    (W.inverseImage g).inverseImage f = W.inverseImage (f.vcomp g) := by
  apply ClosedSubstack.ext
  apply congrArg Pseudofunctor.ObjectProperty.mk
  funext T x
  apply propext
  change ((W.inverseImage g).inverseImage f).objects.prop T x ↔
    (W.inverseImage (f.vcomp g)).objects.prop T x
  rw [ClosedSubstack.mem_inverseImage_iff, ClosedSubstack.mem_inverseImage_iff,
    ClosedSubstack.mem_inverseImage_iff]
  exact Iff.rfl

variable {K : Type} [Field K]

/-- Let `i : Y' → Y` be a regular closed immersion of codimension `c`, let `g : Z → Y` be a map and `V` a
closed substack of `Z` of pure dimension `n` such that `V ×_Y Y' → V` is again regular of codimension `c`.
The refined Gysin map of `i` sends the class of `V` to the class of the inverse image of `V`. -/
theorem refinedGysin_closedSubstack_of_regular {Y' Y Z : StackOver (Spec (CommRingCat.of K))}
    (hY' : IsSeparatedDMFiniteType Y') (hY : IsSeparatedDMFiniteType Y)
    (hZ : IsSeparatedDMFiniteType Z)
    (i : StackOver.Hom Y' Y) (g : StackOver.Hom Z Y) (c : ℕ)
    (hi : IsStackRegularClosedImmersionOfCodimension c i.left) (V : ClosedSubstack Z.X)
    (hi' : IsStackRegularClosedImmersionOfCodimension c (StackOver.twoFibreProductFst
      (show (V.toStackOver Z).toOver ⟶ Y.toOver from (V.inclusionOver Z) ≫ g) i).left)
    (n : ℤ) (hn : 0 ≤ n)
    (hdim : ∀ x : GeometricPoint (V.toStackOver Z).X, HasDimensionAt (V.toStackOver Z) x n) :
    refinedGysin hY' hY hZ i g c hi n (closedSubstackFundamentalChowClass Z hZ V n) =
      closedSubstackFundamentalChowClass (StackOver.twoFibreProduct g i)
        (twoFibreProduct_dmFiniteType hY' hY hZ i g)
        (V.inverseImage (StackOver.twoFibreProductFst g i).left) (n - (c : ℤ)) := by
  classical
  let f : StackOver.Hom (V.toStackOver Z) Y :=
    (show (V.toStackOver Z).toOver ⟶ Y.toOver from (V.inclusionOver Z) ≫ g)
  have hVs : IsSeparatedDMFiniteType (V.toStackOver Z) :=
    isSeparatedDMFiniteType_closedSubstack Z hZ V
  have hj : IsProperMorphismDMStacks hVs hZ (V.inclusionOver Z) :=
    closedSubstack_inclusionOver_isProper hZ V hVs
  obtain ⟨q, hq, hcart, hproper_eq⟩ := refinedGysin_proper hY' hY hZ hVs i g c hi
    (V.inclusionOver Z) hj n
  have hstep3 := refinedGysin_fundamentalClass_of_regular hY' hY hVs i f c hi hi' n hn hdim
  have hproper_apply := LinearMap.congr_fun hproper_eq
    (closedSubstackFundamentalChowClass (V.toStackOver Z) hVs (ClosedSubstack.top _)
      n)
  simp only [LinearMap.comp_apply] at hproper_apply
  have hstep1 : chowProperPushforward K n hVs hZ (V.inclusionOver Z) hj
        (closedSubstackFundamentalChowClass (V.toStackOver Z) hVs (ClosedSubstack.top _)
          n) =
      closedSubstackFundamentalChowClass Z hZ V n :=
    HodgeAtoms.bigJFixed_closed_push hZ V hVs hj _
  rw [hstep1] at hproper_apply
  refine hproper_apply.trans ?_
  refine (congrArg (chowProperPushforward K (n - (c : ℤ)) _ _ q hq) hstep3).trans ?_
  exact chowProperPushforward_top_eq_inverseImage_fundamentalClass hY' hY hZ i g V _ q hq hcart _

end HodgeAtoms.Stack
