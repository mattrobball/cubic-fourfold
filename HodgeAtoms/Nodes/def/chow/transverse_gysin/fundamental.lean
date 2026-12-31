module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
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
import HodgeAtoms.Nodes.«def».chow.transverse_gysin.embed_equiv.api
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

/-- The inclusion of the whole closed substack is an equivalence. -/
theorem closedSubstack_top_ι_isEquivalence (Z : StackInGroupoids.{0})
    (b : LocallyDiscrete Scheme.{0}ᵒᵖ) :
    have := (ClosedSubstack.top Z).isClosedUnderMapObj
    (((ClosedSubstack.top Z).objects.ι).app b).toFunctor.IsEquivalence := by
  show (((ClosedSubstack.top Z).objects.prop b).ι).IsEquivalence
  exact CategoryTheory.ObjectProperty.isEquivalence_ι (congrFun (ClosedSubstack.top_objects_prop Z) b)

/-- A stack of pure dimension `n` has pure dimension `n` as a closed substack of itself. -/
theorem hasDimensionAt_closedSubstack_top {S : Scheme.{0}} {Y : StackOver S} {n : ℤ}
    (hdim : ∀ x : GeometricPoint Y.X, HasDimensionAt Y x n) :
    ∀ x : GeometricPoint ((ClosedSubstack.top Y.X).toStackOver Y).X,
      HasDimensionAt ((ClosedSubstack.top Y.X).toStackOver Y) x n := by
  have : (ClosedSubstack.top Y.X).objects.IsClosedUnderMapObj :=
    (ClosedSubstack.top Y.X).isClosedUnderMapObj
  have : ∀ b, (((ClosedSubstack.top Y.X).objects.ι).app b).toFunctor.IsEquivalence :=
    closedSubstack_top_ι_isEquivalence Y.X
  refine closedSubstack_hasDimensionAt_of_cone_equivalence
    ((𝟙 Y.toOver : StackOver.Hom Y Y).left)
    ((𝟙 Y.toOver : StackOver.Hom Y Y).left) (ClosedSubstack.top Y.X)
    (Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence
      (ClosedSubstack.top Y.X).objects.ι).symm ?_ ?_
  · refine ⟨?_⟩
    show ((Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence
        (ClosedSubstack.top Y.X).objects.ι).inv ≫
        (ClosedSubstack.top Y.X).objects.ι) ≫ ((𝟙 Y.toOver : StackOver.Hom Y Y).left) ≅
        ((𝟙 Y.toOver : StackOver.Hom Y Y).left)
    exact (Bicategory.whiskerRightIso
      (Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence
        (ClosedSubstack.top Y.X).objects.ι).counit _) ≪≫ (λ_ _)
  · intro x
    rw [hasDimensionAt_def]
    have hx := (hasDimensionAt_def Y x n).mp (hdim x)
    obtain ⟨A, hA, u, φ, R, ξ, hξ, a, b, h1, h2, h3⟩ := hx
    exact ⟨A, hA, u, φ, R, ξ, hξ, a, b, h1, h2, h3⟩

/-- A flat map from a stack to a scheme is flat on the whole closed substack. -/
theorem isFlatMorphismDMStacks_closedSubstack_top {S L : Scheme.{0}} {X : StackOver S}
    (hX : IsDeligneMumford ((ClosedSubstack.top X.X).toStackOver X).X)
    (f : StackInGroupoids.Hom X.X (schemeStack L)) (hf : IsFlatMorphismDMStacks f) :
    IsFlatMorphismDMStacks (((ClosedSubstack.top X.X).inclusionOver X).left.vcomp f) := by
  have : (ClosedSubstack.top X.X).objects.IsClosedUnderMapObj :=
    (ClosedSubstack.top X.X).isClosedUnderMapObj
  have : ∀ b, (((ClosedSubstack.top X.X).objects.ι).app b).toFunctor.IsEquivalence :=
    closedSubstack_top_ι_isEquivalence X.X
  let e := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence (ClosedSubstack.top X.X).objects.ι
  obtain ⟨A, π, hE, hS⟩ := hX.exists_etale_atlas
  have hE' : IsRepresentableWith (HoldsViaSome @Etale)
      (π.vcomp ((ClosedSubstack.top X.X).inclusionOver X).left) :=
    (isRepresentableWith_vcomp_equivalence_hom_iff _ e π).1 hE
  have hS' : IsRepresentableWith (HoldsViaSome @Surjective)
      (π.vcomp ((ClosedSubstack.top X.X).inclusionOver X).left) :=
    (isRepresentableWith_vcomp_equivalence_hom_iff _ e π).1 hS
  exact isFlatMorphismDMStacks_of_atlas _ π hE hS (flat_of_isFlatMorphismDMStacks f hf _ hE' hS' _
    (delta_flat_strongTrans_eq_schemeStackMap _))

variable {K : Type} [Field K]

set_option backward.isDefEq.respectTransparency false in
/-- Let `i : Y' → Y` be a regular closed immersion of codimension `c` and `g : Z → Y` a map from a stack of
pure dimension `n` such that `Z ×_Y Y' → Z` is again regular of codimension `c`. The refined Gysin map of
`i` sends the fundamental class of `Z` to the fundamental class of `Z ×_Y Y'`. -/
theorem refinedGysin_fundamentalClass_of_regular {Y' Y Z : StackOver (Spec (CommRingCat.of K))}
    (hY' : IsSeparatedDMFiniteType Y') (hY : IsSeparatedDMFiniteType Y) (hZ : IsSeparatedDMFiniteType Z)
    (i : StackOver.Hom Y' Y) (g : StackOver.Hom Z Y) (c : ℕ)
    (hi : IsStackRegularClosedImmersionOfCodimension c i.left)
    (hi' : IsStackRegularClosedImmersionOfCodimension c (StackOver.twoFibreProductFst g i).left)
    (n : ℤ) (hn : 0 ≤ n) (hdim : ∀ x : GeometricPoint Z.X, HasDimensionAt Z x n) :
    refinedGysin hY' hY hZ i g c hi n
        (closedSubstackFundamentalChowClass Z hZ (ClosedSubstack.top _) n) =
      closedSubstackFundamentalChowClass (StackOver.twoFibreProduct g i)
        (twoFibreProduct_dmFiniteType hY' hY hZ i g) (ClosedSubstack.top _) (n - (c : ℤ)) := by
  obtain ⟨G, hG⟩ := refinedGysin_eq_gysin hY' hY hZ i g c hi
  have hpure := hasDimensionAt_closedSubstack_top hdim
  have hflatF := isFlatMorphismDMStacks_closedSubstack_top
    (isSeparatedDMFiniteType_closedSubstack _ G.deformationFinite _).1 G.deformation.parameter
    G.parameterFlat
  have hopen : (ClosedSubstack.top G.deformation.total.X).inverseImage
        (G.deformation.zero.openComplement G.deformation.total).2.left =
      (ClosedSubstack.top Z.X).inverseImage G.deformation.openProjection.left := by
    rw [closedSubstack_top_inverseImage_eq, closedSubstack_top_inverseImage_eq]
  have hgg : refinedGysin hY' hY hZ i g c hi n = G.gysin hZ n := hG n
  rw [hgg]
  refine (G.gysin_eq_fundamental_iff_of_flat hZ n hn (ClosedSubstack.top Z.X)
    (ClosedSubstack.top (StackOver.twoFibreProduct g i).X)
    (ClosedSubstack.top G.deformation.total.X) hopen ?_ hflatF).mpr ?_
  · intro A hA hmax
    exact regularSpecialization_flatDimension G hZ (ClosedSubstack.top Z.X) n hn hpure
      (ClosedSubstack.top G.deformation.total.X) hopen hflatF A hA hmax
  · show chowProperPushforward K n G.coneFinite G.normalFinite G.embed G.embedProper
        (closedSubstackFundamentalChowClass
          (G.deformation.zero.toStackOver G.deformation.total) G.coneFinite
          ((ClosedSubstack.top G.deformation.total.X).inverseImage
            (G.deformation.zero.inclusionOver G.deformation.total).left) n)
      = closedSubstackFundamentalChowClass
          (bundleTotalSpace (twoFibreProduct_dmFiniteType hY' hY hZ i g).1 G.bundle)
          G.normalFinite
          ((ClosedSubstack.top _).inverseImage
            (bundleProj (twoFibreProduct_dmFiniteType hY' hY hZ i g).1 G.bundle).left) n
    rw [closedSubstack_top_inverseImage_eq, closedSubstack_top_inverseImage_eq]
    have heq := G.embed_isFiberwiseEquiv_of_regular hi hi'
    obtain ⟨hproper, hflat_e, hpure_e⟩ := equiv_isProper_flat_pureDimensionZero
      G.coneFinite G.normalFinite G.embed heq
    have hbij := rationalChowFlatPullback_bijective_of_isFiberwiseEquiv G.coneFinite
      G.normalFinite G.embed heq hflat_e hpure_e n
    apply hbij.1
    have hpush_eq : chowProperPushforward K n G.coneFinite G.normalFinite G.embed G.embedProper
          (closedSubstackFundamentalChowClass
            (G.deformation.zero.toStackOver G.deformation.total) G.coneFinite
            (ClosedSubstack.top _) n)
        = chowProperPushforward K n G.coneFinite G.normalFinite G.embed hproper
          (closedSubstackFundamentalChowClass
            (G.deformation.zero.toStackOver G.deformation.total) G.coneFinite
            (ClosedSubstack.top _) n) := rfl
    rw [hpush_eq]
    have hcomp := rationalChowFlatPullback_comp_pushforward_of_isEquivalence
      G.coneFinite G.normalFinite G.embed
      ((StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp heq) hproper hflat_e hpure_e n
      (closedSubstackFundamentalChowClass
        (G.deformation.zero.toStackOver G.deformation.total) G.coneFinite
        (ClosedSubstack.top _) n)
    have hrhs : rationalChowFlatPullback G.coneFinite G.normalFinite G.embed hflat_e 0 hpure_e n
          (closedSubstackFundamentalChowClass _ G.normalFinite (ClosedSubstack.top _) n)
        = closedSubstackFundamentalChowClass _ G.coneFinite (ClosedSubstack.top _)
          (n + (((0 : ℕ) : ℤ))) := by
      rw [rationalChowFlatPullback_closedSubstackFundamentalChowClass G.coneFinite
        G.normalFinite G.embed hflat_e hpure_e (ClosedSubstack.top _), closedSubstack_top_inverseImage_eq]
    apply rationalChowReindex_injective (Int.add_zero n)
    rw [hcomp, hrhs]
    exact (closedSubstackFundamentalChowClass_reindex G.coneFinite _
      (Int.add_zero n)).symm

end HodgeAtoms.Stack
