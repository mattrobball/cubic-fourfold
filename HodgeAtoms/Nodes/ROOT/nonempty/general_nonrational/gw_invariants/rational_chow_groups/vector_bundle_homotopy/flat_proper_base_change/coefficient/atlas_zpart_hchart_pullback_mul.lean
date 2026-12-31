module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
public import Mathlib.AlgebraicGeometry.Fiber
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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_zpart_hchart_pullback_mul_aux

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Postcomposing the identity section with the residue-field map of `a`
is that residue-field map. -/
theorem atlasZPartFromSpecDownAs {A : Scheme.{u}} (a : A) :
    (((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).app
        (LocallyDiscrete.mk (Opposite.op (Spec (CommRingCat.of (A.residueField a)))))).toFunctor.obj
      ⟨⟨𝟙 (Spec (CommRingCat.of (A.residueField a)))⟩⟩).down.as
      = A.fromSpecResidueField a := by
  rw [HodgeAtoms.schemeStackMap_def]
  rfl

/-- The closed point of the residue field of `a : A` lifts along the closed
immersion `ιAt : At ⟶ A` cut out by the inverse image of `T`. -/
theorem atlasZPartChartResiduePoint {K : Type u} [Field K]
    {Y' : StackOver (Spec (CommRingCat.of K))}
    (T : IntegralClosedSubstack Y')
    (A : Scheme.{u}) (a : A)
    (rA : StackInGroupoids.Hom (schemeStack A) Y'.X)
    (rT : StackInGroupoids.Hom
      (schemeStack (Spec (CommRingCat.of (A.residueField a)))) T.W.toStack)
    (hrTiso : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack (Spec (CommRingCat.of (A.residueField a)))).toSchPseudofunctor)
      (G := Y'.X.toSchPseudofunctor))
      (rT.vcomp (T.W.inclusionOver Y').left)
      ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA)))
    (At : Scheme.{u}) (ιAt : At ⟶ A)
    (rAt : StackInGroupoids.Hom (schemeStack At) T.W.toStack)
    (hsqAt : IsTwoCartesian rAt (HodgeAtoms.schemeStackMap ιAt)
      (T.W.inclusionOver Y').left rA) :
    ∃ x : At, ιAt.base x = a := by
  classical
  let S := Spec (CommRingCat.of (A.residueField a))
  let bS : LocallyDiscrete Scheme.{u}ᵒᵖ := LocallyDiscrete.mk (Opposite.op S)
  let idS : (schemeStack S).toSchPseudofunctor.obj bS := ⟨⟨𝟙 S⟩⟩
  obtain ⟨hrTiso'⟩ := hrTiso
  obtain ⟨Q, hapex, hfst, hsnd⟩ := hsqAt
  let E : (schemeStack At).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} (T.W.inclusionOver Y').left rA :=
    twoFibreProductLift _ _ _ _
      (TwoCartesianSquareAt.mk Q hapex hfst hsnd).comm
  haveI : ∀ b, ((E.app b).toFunctor).IsEquivalence := fun b =>
    twoCartesianSquareAt_lift_app_isEquivalence Q rAt
      (HodgeAtoms.schemeStackMap ιAt) hapex hfst hsnd b
  let eAt := E.equivalenceOfIsEquivalence
  let tObj := ((rT.app bS).toFunctor.obj idS)
  let aObj :=
    (((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).app bS).toFunctor.obj idS)
  let eIso :
      ((T.W.inclusionOver Y').left.app bS).toFunctor.obj tObj ≅
        (rA.app bS).toFunctor.obj aObj :=
    { hom := (hrTiso'.hom.as.app bS).toNatTrans.app idS
      inv := (hrTiso'.inv.as.app bS).toNatTrans.app idS
      hom_inv_id := congrArg (fun m => (m.as.app bS).toNatTrans.app idS) hrTiso'.hom_inv_id
      inv_hom_id := congrArg (fun m => (m.as.app bS).toNatTrans.app idS) hrTiso'.inv_hom_id }
  let y : (TauCeti.Stack.twoFiberProduct.{u + 1, u}
      (T.W.inclusionOver Y').left rA).obj bS :=
    ⟨tObj, aObj, eIso⟩
  have hinvSnd : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := TauCeti.Stack.twoFiberProduct.{u + 1, u}
        (T.W.inclusionOver Y').left rA)
      (G := (schemeStack A).toSchPseudofunctor))
      (eAt.inv.vcomp (HodgeAtoms.schemeStackMap ιAt))
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (T.W.inclusionOver Y').left rA) :=
    Bicategory.whiskerLeftIso eAt.inv
      (twoFibreProductLift_sndIso.{u, u + 1, u, u + 1} _ _ _ _
        (TwoCartesianSquareAt.mk Q hapex hfst hsnd).comm).symm ≪≫
      (Pseudofunctor.StrongTrans.associator _ _ _).symm ≪≫
      Bicategory.whiskerRightIso eAt.counit _ ≪≫
      CategoryTheory.Bicategory.leftUnitor _
  let φ : S ⟶ At := ((eAt.inv.app bS).toFunctor.obj y).down.as
  have hraw := CategoryTheory.Discrete.eq_of_hom
    ((hinvSnd.hom.as.app bS).toNatTrans.app y)
  have hleft (M : (schemeStack At).toSchPseudofunctor.obj bS) :
      (((HodgeAtoms.schemeStackMap ιAt).app bS).toFunctor.obj M).down.as =
        M.down.as ≫ ιAt := by
    rw [HodgeAtoms.schemeStackMap_def]
    rfl
  have hsndEq := TauCeti.Stack.twoFiberProduct.snd_app_toFunctor.{u + 1, u}
    (T.W.inclusionOver Y').left rA bS
  have hsndObj := congrArg (fun F => F.obj y) hsndEq
  have hsndSnd := hsndObj.trans
    (CategoryTheory.Limits.CategoricalPullback.π₂_obj _ _ y)
  have hsndAs := congrArg (fun z => z.down.as) hsndSnd
  have hySnd : (⟨tObj, aObj, eIso⟩ :
      (TauCeti.Stack.twoFiberProduct.{u + 1, u}
        (T.W.inclusionOver Y').left rA).obj bS).snd = aObj := rfl
  have hsndA : y.snd.down.as = aObj.down.as :=
    congrArg (fun z => z.down.as) hySnd
  have haObj : aObj.down.as = A.fromSpecResidueField a :=
    atlasZPartFromSpecDownAs a
  have hφ : φ ≫ ιAt = A.fromSpecResidueField a := by
    have hv : eAt.inv.vcomp (HodgeAtoms.schemeStackMap ιAt) =
        eAt.inv ≫ HodgeAtoms.schemeStackMap ιAt := rfl
    rw [hv, CategoryTheory.Pseudofunctor.StrongTrans.comp_app,
      CategoryTheory.Cat.Hom.comp_toFunctor, CategoryTheory.Functor.comp_obj] at hraw
    rw [hleft, hsndAs, hsndA, haObj] at hraw
    exact hraw
  let pt : S := IsLocalRing.closedPoint (A.residueField a)
  refine ⟨φ pt, ?_⟩
  rw [← Scheme.Hom.comp_apply, hφ]
  exact Scheme.fromSpecResidueField_apply a pt

set_option backward.isDefEq.respectTransparency false in
/-- Reassociate a chart modification along `ιSU ≫ ιUX` to the modification along
the two factors. -/
theorem atlasZPartRestrictChartMod
    {S U X : Scheme.{u}} {TT CC : StackInGroupoids.{u}}
    (ιSU : S ⟶ U) (ιUX : U ⟶ X)
    (r : StackInGroupoids.Hom (schemeStack X) TT)
    (π : StackInGroupoids.Hom TT CC)
    {target : (schemeStack S).toSchPseudofunctor ⟶ CC.toSchPseudofunctor}
    (Γ : Pseudofunctor.StrongTrans.Modification
      (((HodgeAtoms.schemeStackMap ιSU).vcomp
        ((HodgeAtoms.schemeStackMap ιUX).vcomp r)).vcomp π) target) :
    Nonempty (Pseudofunctor.StrongTrans.Modification
      (((HodgeAtoms.schemeStackMap (ιSU ≫ ιUX)).vcomp r).vcomp π) target) :=
  let eSrc0 := @eqToIso _
    (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack S).toSchPseudofunctor)
      (G := TT.toSchPseudofunctor))
    ((HodgeAtoms.schemeStackMap (ιSU ≫ ιUX)).vcomp r)
    (((HodgeAtoms.schemeStackMap ιSU).vcomp (HodgeAtoms.schemeStackMap ιUX)).vcomp r)
    (congrArg (fun φ => φ.vcomp r) (schemeStackMap_comp_eq ιSU ιUX))
  let eAssoc := Pseudofunctor.StrongTrans.associator
    (HodgeAtoms.schemeStackMap ιSU) (HodgeAtoms.schemeStackMap ιUX) r
  let eCoarse := Bicategory.whiskerRightIso (eSrc0 ≪≫ eAssoc) π
  ⟨eCoarse.hom.as.vcomp Γ⟩

set_option backward.isDefEq.respectTransparency false in
theorem atlasZPartStrongCompEq
    {S T U : StackInGroupoids.{u}}
    (η : S.toSchPseudofunctor ⟶ T.toSchPseudofunctor)
    (θ : T.toSchPseudofunctor ⟶ U.toSchPseudofunctor) :
    η ≫ θ = Pseudofunctor.StrongTrans.vcomp η θ := rfl

set_option backward.isDefEq.respectTransparency false in
/-- First third of `atlasZPartPullbackLegIso`, through the pullback square. -/
theorem atlasZPartPullbackLegIsoLeft
    {P At0 At Cz : Scheme.{u}}
    (fstP : P ⟶ At0) (sndP : P ⟶ Cz)
    (ιAt0 : At0 ⟶ At) (fCz : Cz ⟶ At)
    (hcond : fstP ≫ ιAt0 = sndP ≫ fCz)
    {TT : StackInGroupoids.{u}}
    (rAt : StackInGroupoids.Hom (schemeStack At) TT) :
    Nonempty (@Iso _
      (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack P).toSchPseudofunctor)
        (G := TT.toSchPseudofunctor))
      ((HodgeAtoms.schemeStackMap fstP).vcomp
        ((HodgeAtoms.schemeStackMap ιAt0).vcomp rAt))
      ((HodgeAtoms.schemeStackMap fstP) ≫
        ((HodgeAtoms.schemeStackMap ιAt0) ≫ rAt))) := by
  let mF := HodgeAtoms.schemeStackMap fstP
  let mI := HodgeAtoms.schemeStackMap ιAt0
  let catPT := Pseudofunctor.StrongTrans.homCategory
    (F := (schemeStack P).toSchPseudofunctor)
    (G := TT.toSchPseudofunctor)
  let catAt0T := Pseudofunctor.StrongTrans.homCategory
    (F := (schemeStack At0).toSchPseudofunctor)
    (G := TT.toSchPseudofunctor)
  let rAtH : (schemeStack At).toSchPseudofunctor ⟶ TT.toSchPseudofunctor := rAt
  let mFH : (schemeStack P).toSchPseudofunctor ⟶
      (schemeStack At0).toSchPseudofunctor := mF
  let e1 : @Iso _ catPT (mF.vcomp (mI.vcomp rAtH)) (mF ≫ (mI.vcomp rAtH)) :=
    @eqToIso _ catPT _ _ (atlasZPartStrongCompEq mF (mI.vcomp rAtH)).symm
  let e2u : @Iso _ catAt0T (mI.vcomp rAtH) (mI ≫ rAtH) :=
    @eqToIso _ catAt0T _ _ (atlasZPartStrongCompEq mI rAtH).symm
  let e2 : @Iso _ catPT (mFH ≫ (mI.vcomp rAtH)) (mFH ≫ (mI ≫ rAtH)) :=
    Bicategory.whiskerLeftIso mFH e2u
  exact ⟨e1 ≪≫ e2⟩

/-- Second third of the pullback-leg reassociation, through the square. -/
theorem atlasZPartPullbackLegIsoLeftB
    {P At0 At Cz : Scheme.{u}}
    (fstP : P ⟶ At0) (sndP : P ⟶ Cz)
    (ιAt0 : At0 ⟶ At) (fCz : Cz ⟶ At)
    (hcond : fstP ≫ ιAt0 = sndP ≫ fCz)
    {TT : StackInGroupoids.{u}}
    (rAt : StackInGroupoids.Hom (schemeStack At) TT) :
    Nonempty (@Iso _
      (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack P).toSchPseudofunctor)
        (G := TT.toSchPseudofunctor))
      (((HodgeAtoms.schemeStackMap fstP) ≫ (HodgeAtoms.schemeStackMap ιAt0)) ≫ rAt)
      (HodgeAtoms.schemeStackMap (sndP ≫ fCz) ≫ rAt)) :=
  let mF := HodgeAtoms.schemeStackMap fstP
  let mI := HodgeAtoms.schemeStackMap ιAt0
  let catPT := Pseudofunctor.StrongTrans.homCategory
    (F := (schemeStack P).toSchPseudofunctor)
    (G := TT.toSchPseudofunctor)
  let catPAt := Pseudofunctor.StrongTrans.homCategory
    (F := (schemeStack P).toSchPseudofunctor)
    (G := (schemeStack At).toSchPseudofunctor)
  let rAtH : (schemeStack At).toSchPseudofunctor ⟶ TT.toSchPseudofunctor := rAt
  let e2u : @Iso _ catPAt (mF ≫ mI) (mF.vcomp mI) :=
    @eqToIso _ catPAt _ _ (atlasZPartStrongCompEq mF mI)
  let e2 : @Iso _ catPT ((mF ≫ mI) ≫ rAtH) ((mF.vcomp mI) ≫ rAtH) :=
    Bicategory.whiskerRightIso e2u rAtH
  let e3u : @Iso _ catPAt (HodgeAtoms.schemeStackMap (fstP ≫ ιAt0)) (mF.vcomp mI) :=
    @eqToIso _ catPAt _ _ (schemeStackMap_comp_eq fstP ιAt0)
  let e3fwd : @Iso _ catPT (HodgeAtoms.schemeStackMap (fstP ≫ ιAt0) ≫ rAtH)
      ((mF.vcomp mI) ≫ rAtH) :=
    Bicategory.whiskerRightIso e3u rAtH
  let e4u : @Iso _ catPAt (HodgeAtoms.schemeStackMap (fstP ≫ ιAt0))
      (HodgeAtoms.schemeStackMap (sndP ≫ fCz)) :=
    @eqToIso _ catPAt _ _ (congrArg HodgeAtoms.schemeStackMap hcond)
  let e4 : @Iso _ catPT (HodgeAtoms.schemeStackMap (fstP ≫ ιAt0) ≫ rAtH)
      (HodgeAtoms.schemeStackMap (sndP ≫ fCz) ≫ rAtH) :=
    Bicategory.whiskerRightIso e4u rAtH
  ⟨e2 ≪≫ (e3fwd.symm ≪≫ e4)⟩

/-- Middle third of `atlasZPartPullbackLegIso`. -/
theorem atlasZPartPullbackLegIsoMid
    {P At Cz : Scheme.{u}}
    (sndP : P ⟶ Cz) (fCz : Cz ⟶ At)
    {TT : StackInGroupoids.{u}}
    (rAt : StackInGroupoids.Hom (schemeStack At) TT) :
    Nonempty (@Iso _
      (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack P).toSchPseudofunctor)
        (G := TT.toSchPseudofunctor))
      (HodgeAtoms.schemeStackMap (sndP ≫ fCz) ≫ rAt)
      ((HodgeAtoms.schemeStackMap sndP) ≫
        ((HodgeAtoms.schemeStackMap fCz) ≫ rAt))) :=
  let mS := HodgeAtoms.schemeStackMap sndP
  let mC := HodgeAtoms.schemeStackMap fCz
  let catPT := Pseudofunctor.StrongTrans.homCategory
    (F := (schemeStack P).toSchPseudofunctor)
    (G := TT.toSchPseudofunctor)
  let catPAt := Pseudofunctor.StrongTrans.homCategory
    (F := (schemeStack P).toSchPseudofunctor)
    (G := (schemeStack At).toSchPseudofunctor)
  let rAtH : (schemeStack At).toSchPseudofunctor ⟶ TT.toSchPseudofunctor := rAt
  let e5u : @Iso _ catPAt (HodgeAtoms.schemeStackMap (sndP ≫ fCz)) (mS.vcomp mC) :=
    @eqToIso _ catPAt _ _ (schemeStackMap_comp_eq sndP fCz)
  let e5 : @Iso _ catPT (HodgeAtoms.schemeStackMap (sndP ≫ fCz) ≫ rAtH)
      ((mS.vcomp mC) ≫ rAtH) :=
    Bicategory.whiskerRightIso e5u rAtH
  let e6u : @Iso _ catPAt (mS ≫ mC) (mS.vcomp mC) :=
    @eqToIso _ catPAt _ _ (atlasZPartStrongCompEq mS mC)
  let e6fwd : @Iso _ catPT ((mS ≫ mC) ≫ rAtH) ((mS.vcomp mC) ≫ rAtH) :=
    Bicategory.whiskerRightIso e6u rAtH
  let e6 := e6fwd.symm
  let e7 : @Iso _ catPT ((mS ≫ mC) ≫ rAtH) (mS ≫ (mC ≫ rAtH)) :=
    Pseudofunctor.StrongTrans.associator mS mC rAtH
  ⟨(e5 ≪≫ e6) ≪≫ e7⟩

set_option backward.isDefEq.respectTransparency false in
/-- On the pullback `At0 ×_At Cz`, the chart of `fst` followed by the chart of
`At0` matches the chart of `snd` followed by `qT`, using the pullback square
and the given chart isomorphism over `fCz`. -/
theorem atlasZPartPullbackLegIso
    {P At0 At Cz : Scheme.{u}}
    (fstP : P ⟶ At0) (sndP : P ⟶ Cz)
    (ιAt0 : At0 ⟶ At) (fCz : Cz ⟶ At)
    (hcond : fstP ≫ ιAt0 = sndP ≫ fCz)
    {ZT TT : StackInGroupoids.{u}}
    (rAt : StackInGroupoids.Hom (schemeStack At) TT)
    (rCz : StackInGroupoids.Hom (schemeStack Cz) ZT)
    (qTl : StackInGroupoids.Hom ZT TT)
    (eFC : @Iso _
      (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack Cz).toSchPseudofunctor)
        (G := TT.toSchPseudofunctor))
      ((HodgeAtoms.schemeStackMap fCz).vcomp rAt)
      (rCz.vcomp qTl)) :
    Nonempty (@Iso _
      (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack P).toSchPseudofunctor)
        (G := TT.toSchPseudofunctor))
      ((HodgeAtoms.schemeStackMap fstP).vcomp
        ((HodgeAtoms.schemeStackMap ιAt0).vcomp rAt))
      ((HodgeAtoms.schemeStackMap sndP).vcomp (rCz.vcomp qTl))) := by
  obtain ⟨eL⟩ := atlasZPartPullbackLegIsoLeft fstP sndP ιAt0 fCz hcond rAt
  obtain ⟨eB⟩ := atlasZPartPullbackLegIsoLeftB fstP sndP ιAt0 fCz hcond rAt
  obtain ⟨eM⟩ := atlasZPartPullbackLegIsoMid sndP fCz rAt
  let mS := HodgeAtoms.schemeStackMap sndP
  let mC := HodgeAtoms.schemeStackMap fCz
  let catPT := Pseudofunctor.StrongTrans.homCategory
    (F := (schemeStack P).toSchPseudofunctor)
    (G := TT.toSchPseudofunctor)
  let catCT := Pseudofunctor.StrongTrans.homCategory
    (F := (schemeStack Cz).toSchPseudofunctor)
    (G := TT.toSchPseudofunctor)
  let rAtH : (schemeStack At).toSchPseudofunctor ⟶ TT.toSchPseudofunctor := rAt
  let mSH : (schemeStack P).toSchPseudofunctor ⟶ (schemeStack Cz).toSchPseudofunctor := mS
  let e8u : @Iso _ catCT (mC ≫ rAtH) (mC.vcomp rAtH) :=
    @eqToIso _ catCT _ _ (atlasZPartStrongCompEq mC rAtH)
  let e8 : @Iso _ catPT (mS ≫ (mC ≫ rAtH)) (mSH ≫ (mC.vcomp rAtH)) :=
    Bicategory.whiskerLeftIso mSH e8u
  let e9 : @Iso _ catPT (mSH ≫ (mC.vcomp rAtH)) (mSH ≫ (rCz.vcomp qTl)) :=
    Bicategory.whiskerLeftIso mSH eFC
  let e10 : @Iso _ catPT (mSH ≫ (rCz.vcomp qTl)) (mS.vcomp (rCz.vcomp qTl)) :=
    @eqToIso _ catPT _ _ (atlasZPartStrongCompEq mS (rCz.vcomp qTl)).symm
  let mF := HodgeAtoms.schemeStackMap fstP
  let mI := HodgeAtoms.schemeStackMap ιAt0
  let eA : @Iso _ catPT (mF ≫ (mI ≫ rAtH)) ((mF ≫ mI) ≫ rAtH) :=
    (Pseudofunctor.StrongTrans.associator mF mI rAtH).symm
  let eLB : @Iso _ catPT ((HodgeAtoms.schemeStackMap fstP).vcomp
        ((HodgeAtoms.schemeStackMap ιAt0).vcomp rAt))
      (HodgeAtoms.schemeStackMap (sndP ≫ fCz) ≫ rAtH) :=
    (eL ≪≫ eA) ≪≫ eB
  let eLBM : @Iso _ catPT ((HodgeAtoms.schemeStackMap fstP).vcomp
        ((HodgeAtoms.schemeStackMap ιAt0).vcomp rAt))
      (mS ≫ (mC ≫ rAtH)) :=
    eLB ≪≫ eM
  let e89 : @Iso _ catPT (mS ≫ (mC ≫ rAtH)) (mSH ≫ (rCz.vcomp qTl)) :=
    e8 ≪≫ e9
  let e890 : @Iso _ catPT (mS ≫ (mC ≫ rAtH)) (mS.vcomp (rCz.vcomp qTl)) :=
    e89 ≪≫ e10
  exact ⟨eLBM ≪≫ e890⟩

/-- The open of the pullback inherits the chart comparison of
`atlasZPartPullbackLegIso`. -/
theorem atlasZPartOpenPullbackChartIso
    {S P At0 At Cz : Scheme.{u}}
    (ιS : S ⟶ P) (fstP : P ⟶ At0) (sndP : P ⟶ Cz)
    (ιAt0 : At0 ⟶ At) (fCz : Cz ⟶ At)
    (hcond : fstP ≫ ιAt0 = sndP ≫ fCz)
    {ZT TT : StackInGroupoids.{u}}
    (rAt : StackInGroupoids.Hom (schemeStack At) TT)
    (rCz : StackInGroupoids.Hom (schemeStack Cz) ZT)
    (qTl : StackInGroupoids.Hom ZT TT)
    (eFC : @Iso _
      (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack Cz).toSchPseudofunctor)
        (G := TT.toSchPseudofunctor))
      ((HodgeAtoms.schemeStackMap fCz).vcomp rAt)
      (rCz.vcomp qTl)) :
    Nonempty (@Iso _
      (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack S).toSchPseudofunctor)
        (G := TT.toSchPseudofunctor))
      ((HodgeAtoms.schemeStackMap (ιS ≫ fstP)).vcomp
        ((HodgeAtoms.schemeStackMap ιAt0).vcomp rAt))
      (((HodgeAtoms.schemeStackMap (ιS ≫ sndP)).vcomp rCz).vcomp qTl)) :=
  let eLeg := Classical.choice
    (atlasZPartPullbackLegIso fstP sndP ιAt0 fCz hcond rAt rCz qTl eFC)
  let mι := HodgeAtoms.schemeStackMap ιS
  let mF := HodgeAtoms.schemeStackMap fstP
  let mS := HodgeAtoms.schemeStackMap sndP
  let mI := HodgeAtoms.schemeStackMap ιAt0
  let mCompF := HodgeAtoms.schemeStackMap (ιS ≫ fstP)
  let mCompS := HodgeAtoms.schemeStackMap (ιS ≫ sndP)
  let cAt := mI.vcomp rAt
  let qR := rCz.vcomp qTl
  let catST := Pseudofunctor.StrongTrans.homCategory
    (F := (schemeStack S).toSchPseudofunctor)
    (G := TT.toSchPseudofunctor)
  let catSAt0 := Pseudofunctor.StrongTrans.homCategory
    (F := (schemeStack S).toSchPseudofunctor)
    (G := (schemeStack At0).toSchPseudofunctor)
  let catPTT := Pseudofunctor.StrongTrans.homCategory
    (F := (schemeStack P).toSchPseudofunctor)
    (G := TT.toSchPseudofunctor)
  let catSCz := Pseudofunctor.StrongTrans.homCategory
    (F := (schemeStack S).toSchPseudofunctor)
    (G := (schemeStack Cz).toSchPseudofunctor)
  let catSZ := Pseudofunctor.StrongTrans.homCategory
    (F := (schemeStack S).toSchPseudofunctor)
    (G := ZT.toSchPseudofunctor)
  let mιH : (schemeStack S).toSchPseudofunctor ⟶ (schemeStack P).toSchPseudofunctor := mι
  let e0 : @Iso _ catST (mCompF.vcomp cAt) (mCompF ≫ cAt) :=
    @eqToIso _ catST _ _ (atlasZPartStrongCompEq mCompF cAt).symm
  let e1u : @Iso _ catSAt0 mCompF (mι.vcomp mF) :=
    @eqToIso _ catSAt0 _ _ (schemeStackMap_comp_eq ιS fstP)
  let e1 : @Iso _ catST (mCompF ≫ cAt) ((mι.vcomp mF) ≫ cAt) :=
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) e1u cAt
  let e2u : @Iso _ catSAt0 (mι.vcomp mF) (mι ≫ mF) :=
    @eqToIso _ catSAt0 _ _ (atlasZPartStrongCompEq mι mF).symm
  let e2 : @Iso _ catST ((mι.vcomp mF) ≫ cAt) ((mι ≫ mF) ≫ cAt) :=
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) e2u cAt
  let e3 : @Iso _ catST ((mι ≫ mF) ≫ cAt) (mι ≫ (mF ≫ cAt)) :=
    Pseudofunctor.StrongTrans.associator mι mF cAt
  let e4u : @Iso _ catPTT (mF ≫ cAt) (mF.vcomp cAt) :=
    @eqToIso _ catPTT _ _ (atlasZPartStrongCompEq mF cAt)
  let e4 : @Iso _ catST (mιH ≫ (mF ≫ cAt)) (mιH ≫ (mF.vcomp cAt)) :=
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) mιH e4u
  let e5 : @Iso _ catST (mιH ≫ (mF.vcomp cAt)) (mιH ≫ (mS.vcomp qR)) :=
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) mιH eLeg
  let e6u : @Iso _ catPTT (mS.vcomp qR) (mS ≫ qR) :=
    @eqToIso _ catPTT _ _ (atlasZPartStrongCompEq mS qR).symm
  let e6 : @Iso _ catST (mιH ≫ (mS.vcomp qR)) (mιH ≫ (mS ≫ qR)) :=
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) mιH e6u
  let e7 : @Iso _ catST (mιH ≫ (mS ≫ qR)) ((mιH ≫ mS) ≫ qR) :=
    (Pseudofunctor.StrongTrans.associator mιH mS qR).symm
  let e8u : @Iso _ catSCz (mιH ≫ mS) (mιH.vcomp mS) :=
    @eqToIso _ catSCz _ _ (atlasZPartStrongCompEq mιH mS)
  let e8 : @Iso _ catST ((mιH ≫ mS) ≫ qR) ((mιH.vcomp mS) ≫ qR) :=
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) e8u qR
  let e9u : @Iso _ catSCz mCompS (mιH.vcomp mS) :=
    @eqToIso _ catSCz _ _ (schemeStackMap_comp_eq ιS sndP)
  let e9fwd : @Iso _ catST (mCompS ≫ qR) ((mιH.vcomp mS) ≫ qR) :=
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) e9u qR
  let e9 := e9fwd.symm
  let catCTT := Pseudofunctor.StrongTrans.homCategory
    (F := (schemeStack Cz).toSchPseudofunctor)
    (G := TT.toSchPseudofunctor)
  let e10u : @Iso _ catCTT (rCz.vcomp qTl) (rCz ≫ qTl) :=
    @eqToIso _ catCTT _ _ (atlasZPartStrongCompEq rCz qTl).symm
  let mCompSH : (schemeStack S).toSchPseudofunctor ⟶
      (schemeStack Cz).toSchPseudofunctor := mCompS
  let e10 : @Iso _ catST (mCompSH ≫ (rCz.vcomp qTl)) (mCompSH ≫ (rCz ≫ qTl)) :=
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) mCompSH e10u
  let e11 : @Iso _ catST (mCompS ≫ (rCz ≫ qTl)) ((mCompS ≫ rCz) ≫ qTl) :=
    (Pseudofunctor.StrongTrans.associator mCompS rCz qTl).symm
  let e12u : @Iso _ catSZ (mCompS ≫ rCz) (mCompS.vcomp rCz) :=
    @eqToIso _ catSZ _ _ (atlasZPartStrongCompEq mCompS rCz)
  let e12 : @Iso _ catST ((mCompS ≫ rCz) ≫ qTl) ((mCompS.vcomp rCz) ≫ qTl) :=
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) e12u qTl
  let e13 : @Iso _ catST ((mCompS.vcomp rCz) ≫ qTl) ((mCompS.vcomp rCz).vcomp qTl) :=
    @eqToIso _ catST _ _ (atlasZPartStrongCompEq (mCompS.vcomp rCz) qTl).symm
  ⟨((((((((((((e0 ≪≫ e1) ≪≫ e2) ≪≫ e3) ≪≫ e4) ≪≫ e5) ≪≫ e6) ≪≫ e7) ≪≫ e8) ≪≫
    e9) ≪≫ e10) ≪≫ e11) ≪≫ e12) ≪≫ e13⟩

/-- The coarse charts of the two opens commute: `sW` followed by the coarse
map of `Z` equals `fCz0` followed by the coarse chart of `T`. -/
theorem atlasZPartCoarseChartSquare
    {Cz0 At0 Az Bt Cz At : Scheme.{u}}
    (sW : Cz0 ⟶ Az) (gcoarse : Az ⟶ Bt) (fCz0 : Cz0 ⟶ At0) (sV : At0 ⟶ Bt)
    {ZW TW : StackInGroupoids.{u}}
    {PW PV : Scheme.{u}ᵒᵖ ⥤ Type u}
    (πZ : ZW.toSchPseudofunctor ⟶ Pseudofunctor.ofPresheaf.{u + 1} PW)
    (πT : TW.toSchPseudofunctor ⟶ Pseudofunctor.ofPresheaf.{u + 1} PV)
    (qZ : ZW.toSchPseudofunctor ⟶ TW.toSchPseudofunctor)
    (fcog : PW ⟶ PV)
    (jA : yoneda.obj Az ⟶ PW) (jB : yoneda.obj Bt ⟶ PV)
    (hgcomm : yoneda.map gcoarse ≫ jB = jA ≫ fcog)
    (hjB : (@IsOpenImmersion).presheaf jB)
    (ιCz0 : Cz0 ⟶ Cz) (ιAt0 : At0 ⟶ At)
    (rCz : StackInGroupoids.Hom (schemeStack Cz) ZW)
    (rAt : StackInGroupoids.Hom (schemeStack At) TW)
    (hπf : Nonempty (Pseudofunctor.StrongTrans.Modification
      (πZ.vcomp (HodgeAtoms.Stack.ofPresheafHom fcog))
      (qZ.vcomp πT)))
    (hsWmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (((HodgeAtoms.schemeStackMap ιCz0).vcomp rCz).vcomp πZ)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sW ≫ jA))))
    (hsVmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (((HodgeAtoms.schemeStackMap ιAt0).vcomp rAt).vcomp πT)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sV ≫ jB))))
    (hfiso : Nonempty (@Iso _
      (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack Cz0).toSchPseudofunctor)
        (G := TW.toSchPseudofunctor))
      ((HodgeAtoms.schemeStackMap fCz0).vcomp
        ((HodgeAtoms.schemeStackMap ιAt0).vcomp rAt))
      (((HodgeAtoms.schemeStackMap ιCz0).vcomp rCz).vcomp qZ))) :
    sW ≫ gcoarse = fCz0 ≫ sV := by
  classical
  obtain ⟨mπ⟩ := hπf
  obtain ⟨mW⟩ := hsWmod
  obtain ⟨mV⟩ := hsVmod
  obtain ⟨miso⟩ := hfiso
  obtain ⟨mWsymm⟩ :=
    strongTransModification_symm_ofPresheaf
      (B := Pseudofunctor.ofPresheaf.{u + 1} PW) mW
  have hpresh : yoneda.map (sW ≫ gcoarse) ≫ jB =
      (yoneda.map sW ≫ jA) ≫ fcog := by
    simp only [Functor.map_comp, Category.assoc, hgcomm]
  let cZ := (HodgeAtoms.schemeStackMap ιCz0).vcomp rCz
  let cA := (HodgeAtoms.schemeStackMap ιAt0).vcomp rAt
  let fS := HodgeAtoms.schemeStackMap fCz0
  let fc := HodgeAtoms.Stack.ofPresheafHom fcog
  have hβcomm : yoneda.map (sW ≫ gcoarse) ≫ jB =
      yoneda.map (fCz0 ≫ sV) ≫ jB := by
    have hstart : Pseudofunctor.StrongTrans.Modification
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (sW ≫ gcoarse) ≫ jB))
        ((cZ.vcomp πZ).vcomp fc) :=
      hpresh.symm ▸ ((Pseudofunctor.ofPresheafMapComp
        (yoneda.map sW ≫ jA) fcog).hom.as.vcomp
        (Pseudofunctor.StrongTrans.whiskerRight ⟨mWsymm⟩ fc).as)
    have h₁ : Pseudofunctor.StrongTrans.Modification
        ((cZ.vcomp πZ).vcomp fc) (cZ.vcomp (qZ.vcomp πT)) :=
      (Pseudofunctor.StrongTrans.associator cZ πZ fc).hom.as.vcomp
        ((Pseudofunctor.StrongTrans.whiskerLeft cZ ⟨mπ⟩).as)
    have h₂ : Pseudofunctor.StrongTrans.Modification
        (cZ.vcomp (qZ.vcomp πT)) ((fS.vcomp cA).vcomp πT) :=
      (Pseudofunctor.StrongTrans.associator cZ qZ πT).inv.as.vcomp
        (Pseudofunctor.StrongTrans.whiskerRight miso.symm.hom πT).as
    have h₄ : Pseudofunctor.StrongTrans.Modification
        ((fS.vcomp cA).vcomp πT)
        (fS.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sV ≫ jB))) :=
      (Pseudofunctor.StrongTrans.associator fS cA πT).hom.as.vcomp
        ((Pseudofunctor.StrongTrans.whiskerLeft fS ⟨mV⟩).as)
    have h₅ : Pseudofunctor.StrongTrans.Modification
        (fS.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sV ≫ jB)))
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (fCz0 ≫ sV) ≫ jB)) := by
      rw [show yoneda.map (fCz0 ≫ sV) ≫ jB =
          yoneda.map fCz0 ≫ (yoneda.map sV ≫ jB) by simp [Functor.map_comp]]
      exact (Pseudofunctor.ofPresheafMapComp (yoneda.map fCz0)
        (yoneda.map sV ≫ jB)).inv.as
    exact Pseudofunctor.eq_of_ofPresheafMap_modification
      (hstart.vcomp (h₁.vcomp (h₂.vcomp (h₄.vcomp h₅))))
  have hjBmono : Mono jB :=
    MorphismProperty.presheaf_monomorphisms_le_monomorphisms _
      (MorphismProperty.relative_monotone (fun _ _ k hk => by
        haveI : IsOpenImmersion k := hk
        exact inferInstance) _ hjB)
  letI := hjBmono
  apply yoneda.map_injective
  exact (cancel_mono jB).mp hβcomm

/-- The reduced coarse open `Cz0` of the inverse-image chart `Cz`, over the
open `At0`, with its coarse chart `sW` to `Az`; every scheme point of `Cz`
over the generic point of `Z` lies in `Cz0`. Step of
`atlasZPartHChartPullbackMul`. -/
theorem atlasZPartCz0Open {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (p : StackOver.Hom X Y) (g : StackOver.Hom Y' Y)
    (g' : StackOver.Hom (StackOver.twoFibreProduct p g) X)
    (W1 : IntegralClosedSubstack X)
    (Z1 : IntegralClosedSubstack (StackOver.twoFibreProduct p g))
    (hZ : IsInverseImageComponent g' W1 Z1)
    (T1 : IntegralClosedSubstack Y')
    (A C : Scheme.{u}) (a : A) (f : C ⟶ A)
    (rA : StackInGroupoids.Hom (schemeStack A) Y'.X)
    (rC : StackInGroupoids.Hom (schemeStack C) (StackOver.twoFibreProduct p g).X)
    (x0 : f.fiber a)
    (hy0br : IsSubstackGenericPointImage (StackOver.twoFibreProduct p g).X Z1.W
      (dmFiniteTypeProperStacks.pointOfScheme (StackOver.twoFibreProduct p g).X C rC
        (f.fiberι a x0)))
    (haonly : ∀ a' : A, IsSubstackGenericPointImage Y'.X T1.W
        (dmFiniteTypeProperStacks.pointOfScheme Y'.X A rA a') → a' = a)
    (hcomm : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack C).toSchPseudofunctor)
      (G := Y'.X.toSchPseudofunctor))
      (rC.vcomp (StackOver.twoFibreProductSnd p g).left)
      ((HodgeAtoms.schemeStackMap f).vcomp rA)))
    (pC : (schemeStack C).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} g'.left (W1.W.inclusionOver X).left))
    (hpC : IsRepresentableWith (HoldsViaSome @Etale) pC)
    (hrC : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack C).toSchPseudofunctor)
        (G := (StackOver.twoFibreProduct p g).X.toSchPseudofunctor))
      rC (pC.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g'.left
        (W1.W.inclusionOver X).left))))
    (qT : StackOver.Hom (Z1.W.toStackOver (StackOver.twoFibreProduct p g))
        (T1.W.toStackOver Y'))
    (hqTcomm : Nonempty (((show Z1.W.toStack.toSchPseudofunctor ⟶
              T1.W.toStack.toSchPseudofunctor from qT.left) ≫
            (show T1.W.toStack.toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor from
              (T1.W.inclusionOver Y').left)) ≅
          ((show Z1.W.toStack.toSchPseudofunctor ⟶
                (StackOver.twoFibreProduct p g).X.toSchPseudofunctor from
              (Z1.W.inclusionOver (StackOver.twoFibreProduct p g)).left) ≫
            (show (StackOver.twoFibreProduct p g).X.toSchPseudofunctor ⟶
                Y'.X.toSchPseudofunctor from
              (StackOver.twoFibreProductSnd p g).left))))
    (hqTdense : @Dense (dmFiniteTypeProperStacks.points T1.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology T1.W.toStack)
        {y | ∃ a' : StackFieldPoint Z1.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points T1.W.toStack from
            Quot.mk _ ⟨a'.S, a'.isSpecOfField, (qT.left.app ⟨op a'.S⟩).toFunctor.obj a'.x⟩)})
    (Cz : Scheme.{u}) (ιCz : Cz ⟶ C)
    (rCz : StackInGroupoids.Hom (schemeStack Cz) Z1.W.toStack)
    (hsqCz : IsTwoCartesian rCz (HodgeAtoms.schemeStackMap ιCz)
      (Z1.W.inclusionOver (StackOver.twoFibreProduct p g)).left rC)
    (At : Scheme.{u}) (ιAt : At ⟶ A)
    (hιAtclosed : AlgebraicGeometry.IsClosedImmersion ιAt)
    (rAt : StackInGroupoids.Hom (schemeStack At) T1.W.toStack)
    (hsqAt : IsTwoCartesian rAt (HodgeAtoms.schemeStackMap ιAt)
      (T1.W.inclusionOver Y').left rA)
    (fCz : Cz ⟶ At) (hfCz_eq : fCz ≫ ιAt = ιCz ≫ f)
    (hfCz_iso : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack Cz).toSchPseudofunctor)
        (G := T1.W.toStack.toSchPseudofunctor))
        ((HodgeAtoms.schemeStackMap fCz).vcomp rAt)
        (rCz.vcomp qT.left)))
    (At0 : Scheme.{u}) (ιAt0 : At0 ⟶ At) (hιAt0 : IsOpenImmersion ιAt0)
    (xAt0 : At0) (hxAt0 : ιAt.base (ιAt0.base xAt0) = a)
    (Az : Scheme.{u}) (hAz : IsIntegral Az)
    (jA : yoneda.obj Az ⟶
      (selectedCoarseDenseAffineOpen (StackOver.twoFibreProduct p g) Z1).1.left.obj)
    (hjA : (@IsOpenImmersion).presheaf jA)
    (hjAdense : DenseRange (Points.map jA)) :
      ∃ (Cz0 : Scheme.{u}) (ιCz0 : Cz0 ⟶ Cz) (sW : Cz0 ⟶ Az) (fCz0 : Cz0 ⟶ At0)
        (xCz0 : Cz0),
        IsOpenImmersion ιCz0 ∧ IsDominant sW ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (((HodgeAtoms.schemeStackMap ιCz0).vcomp rCz).vcomp
            (selectedCoarseDenseAffineOpen (StackOver.twoFibreProduct p g) Z1).2.1.left)
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sW ≫ jA))) ∧
        fCz0 ≫ ιAt0 = ιCz0 ≫ fCz ∧
        Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack Cz0).toSchPseudofunctor)
          (G := T1.W.toStack.toSchPseudofunctor))
          ((HodgeAtoms.schemeStackMap fCz0).vcomp
            ((HodgeAtoms.schemeStackMap ιAt0).vcomp rAt))
          (((HodgeAtoms.schemeStackMap ιCz0).vcomp rCz).vcomp qT.left)) ∧
        ιCz.base (ιCz0.base xCz0) = f.fiberι a x0 ∧ IsReduced Cz0 ∧
        IsRepresentableWith (HoldsViaSome @Etale)
          ((HodgeAtoms.schemeStackMap ιCz0).vcomp rCz) ∧
        (∀ z : Cz, IsSubstackGenericPointImage (StackOver.twoFibreProduct p g).X Z1.W
          (dmFiniteTypeProperStacks.pointOfScheme (StackOver.twoFibreProduct p g).X Cz
            (rCz.vcomp ((Z1.W.inclusionOver (StackOver.twoFibreProduct p g)).left)) z) →
          z ∈ Set.range ιCz0.base) := by
  haveI : AlgebraicGeometry.IsClosedImmersion ιAt := hιAtclosed
  have hrCzEtale : IsRepresentableWith (HoldsViaSome @Etale) rCz := by
    have hcont := IsInverseImageComponent.isContainedInInverseImage g' W1 Z1 hZ
    have hprop : ∀ (Tloc : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (w : Z1.W.toStack.toSchPseudofunctor.obj Tloc),
        W1.W.objects.prop Tloc
          ((((Z1.W.inclusionOver (StackOver.twoFibreProduct p g)).left.vcomp
            g'.left).app Tloc).toFunctor.obj w) :=
      fun Tloc w => isContainedInInverseImage_apply hcont Tloc w.1 w.2
    let fac : StackInGroupoids.Hom Z1.W.toStack W1.W.toStack :=
      W1.W.lift
        ((Z1.W.inclusionOver (StackOver.twoFibreProduct p g)).left.vcomp g'.left) hprop
    have hEq : fac.vcomp (W1.W.inclusionOver X).left =
        (Z1.W.inclusionOver (StackOver.twoFibreProduct p g)).left.vcomp g'.left :=
      ClosedSubstack.lift_comp_inclusion W1.W _ hprop
    let _ : Category (Pseudofunctor.StrongTrans Z1.W.toStack.toSchPseudofunctor
        X.X.toSchPseudofunctor) := Pseudofunctor.StrongTrans.homCategory
    let hfac : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := Z1.W.toStack.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
        ((Z1.W.inclusionOver (StackOver.twoFibreProduct p g)).left.vcomp g'.left)
        (fac.vcomp (W1.W.inclusionOver X).left) :=
      Eq.ndrec (motive := fun z => @Iso _ Pseudofunctor.StrongTrans.homCategory
        ((Z1.W.inclusionOver (StackOver.twoFibreProduct p g)).left.vcomp g'.left) z)
        (Iso.refl _) hEq.symm
    have hinclW : ∀ b : Scheme.{u}ᵒᵖ,
        (((W1.W.inclusionOver X).left.app ⟨b⟩).toFunctor).FullyFaithful := by
      intro b
      have hpair := isClosedImmersion_fibrewise_fullyFaithful
        (W1.W.inclusionOver X).left W1.W.isClosedImmersion b.unop
      simp only [Opposite.op_unop] at hpair
      have : ((W1.W.inclusionOver X).left.app ⟨b⟩).toFunctor.Faithful := hpair.1
      have : ((W1.W.inclusionOver X).left.app ⟨b⟩).toFunctor.Full := hpair.2
      exact Functor.FullyFaithful.ofFullyFaithful _
    obtain ⟨hrCiso0⟩ := hrC
    obtain ⟨liftZ, -, hcartCz⟩ :=
      atlasZPartPastedIsTwoCartesian
        ((Z1.W.inclusionOver (StackOver.twoFibreProduct p g)).left) g'.left
        ((W1.W.inclusionOver X).left) fac hfac
        ιCz rCz rC pC hrCiso0 hsqCz hinclW
    exact isRepresentableWith_etale_of_twoCartesian ιCz liftZ rCz pC hpC hcartCz
  obtain ⟨rZ, hrZiso, -⟩ :=
    atlasWeightedGenericLift Z1 C (f.fiberι a x0) rC hy0br
  obtain ⟨xCz, hxCz⟩ :=
    atlasZPartChartResiduePoint Z1 C (f.fiberι a x0) rC rZ hrZiso Cz ιCz rCz hsqCz
  have hfpt : fCz.base xCz = ιAt0.base xAt0 := by
    apply (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding ιAt).injective
    have hL : ιAt.base (fCz.base xCz) = f.base (ιCz.base xCz) := by
      have h := congrArg (fun φ : Cz ⟶ A => φ.base xCz) hfCz_eq
      simpa [Scheme.Hom.comp_apply] using h
    rw [hL, hxCz, hxAt0]
    exact Stacks.Chow.fiberι_apply_base f a x0
  obtain ⟨xP, hxPfst, hxPsnd⟩ :=
    Scheme.Pullback.exists_preimage_pullback (f := ιAt0) (g := fCz) xAt0 xCz hfpt.symm
  let P := Limits.pullback ιAt0 fCz
  let sndP := Limits.pullback.snd ιAt0 fCz
  let fstP := Limits.pullback.fst ιAt0 fCz
  haveI : IsOpenImmersion sndP :=
    CategoryTheory.MorphismProperty.pullback_snd (P := @IsOpenImmersion) ιAt0 fCz hιAt0
  let inclZ : StackInGroupoids.Hom Z1.W.toStack (StackOver.twoFibreProduct p g).X :=
    (Z1.W.inclusionOver (StackOver.twoFibreProduct p g)).left
  have hgenP : IsSubstackGenericPointImage (StackOver.twoFibreProduct p g).X Z1.W
      (dmFiniteTypeProperStacks.pointOfScheme (StackOver.twoFibreProduct p g).X P
        (((HodgeAtoms.schemeStackMap sndP).vcomp rCz).vcomp inclZ) xP) := by
    have hpre : StackPoints.ofScheme
        (((HodgeAtoms.schemeStackMap sndP).vcomp rCz).vcomp inclZ) xP =
        StackPoints.ofScheme (rCz.vcomp inclZ) xCz := by
      rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofScheme_eq_ofObj]
      obtain ⟨eobj⟩ := strongTrans_iso_app_obj
        (Pseudofunctor.StrongTrans.associator
          (HodgeAtoms.schemeStackMap sndP) rCz inclZ) ⟨⟨𝟙 P⟩⟩
      have hassoc := coarseGenericPoint_eq_of_iso _ _ eobj xP
      have hcomp : StackPoints.ofScheme
          ((HodgeAtoms.schemeStackMap sndP).vcomp (rCz.vcomp inclZ)) xP =
          StackPoints.ofScheme (rCz.vcomp inclZ) xCz := by
        rw [HodgeAtoms.schemeStackMap_def]
        have hpre0 := StackPoints.ofScheme_precomp (rCz.vcomp inclZ) sndP xP
        rw [hxPsnd] at hpre0
        exact hpre0
      exact hassoc.trans hcomp
    have hsqPt : StackPoints.ofScheme (rCz.vcomp inclZ) xCz =
        StackPoints.ofScheme rC (ιCz.base xCz) := by
      have hcommPt : StackPoints.ofScheme (rCz.vcomp inclZ) xCz =
          StackPoints.ofScheme ((HodgeAtoms.schemeStackMap ιCz).vcomp rC) xCz := by
        obtain ⟨⟨_, _, _, Q, k, l, hcommSq, _⟩, hQ, hk, hl⟩ := hsqCz
        change Q = (schemeStack Cz).toSchPseudofunctor at hQ
        subst Q
        change HEq k rCz at hk
        change HEq l (HodgeAtoms.schemeStackMap ιCz) at hl
        cases eq_of_heq hk
        cases eq_of_heq hl
        rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofScheme_eq_ofObj]
        obtain ⟨eobj⟩ := strongTrans_iso_app_obj hcommSq
          (show ULift.{u + 1} (Discrete (Cz ⟶ Cz)) from ⟨⟨𝟙 Cz⟩⟩)
        exact coarseGenericPoint_eq_of_iso _ _ eobj xCz
      have hpreC : StackPoints.ofScheme
          ((HodgeAtoms.schemeStackMap ιCz).vcomp rC) xCz =
          StackPoints.ofScheme rC (ιCz.base xCz) := by
        rw [HodgeAtoms.schemeStackMap_def]
        exact StackPoints.ofScheme_precomp rC ιCz xCz
      exact hcommPt.trans hpreC
    rw [dmFiniteTypeProperStacks_pointOfScheme, hpre, hsqPt, hxCz,
      ← dmFiniteTypeProperStacks_pointOfScheme]
    exact hy0br
  obtain ⟨O, sO, hηO, hsOgen, -, hcover, hmod⟩ :=
    atlasCoarseRestrict_reduced Z1 Az hAz jA hjA hjAdense P
      ((HodgeAtoms.schemeStackMap sndP).vcomp rCz) xP hgenP
  haveI : IsOpenImmersion (O.ι ≫ sndP) := inferInstance
  refine ⟨O.toScheme, O.ι ≫ sndP, sO, O.ι ≫ fstP, ⟨xP, hηO⟩,
    inferInstance, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_⟩
    intro y
    have hmem : genericPoint Az ∈ Set.range (⇑sO.base) := ⟨⟨xP, hηO⟩, hsOgen⟩
    have hclos : closure {genericPoint Az} = Set.univ := by
      have h := genericPoint_spec (α := Az)
      simpa using h.closure_eq
    have hy : y ∈ closure {genericPoint Az} := by
      rw [hclos]
      exact Set.mem_univ y
    exact closure_mono (Set.singleton_subset_iff.mpr hmem) hy
  · obtain ⟨Γ⟩ := hmod
    exact atlasZPartRestrictChartMod O.ι sndP rCz
      (selectedCoarseDenseAffineOpen (StackOver.twoFibreProduct p g) Z1).2.1.left Γ
  · rw [Category.assoc, Category.assoc, Limits.pullback.condition, ← Category.assoc]
  · obtain ⟨eFC⟩ := hfCz_iso
    exact atlasZPartOpenPullbackChartIso O.ι fstP sndP ιAt0 fCz
      Limits.pullback.condition rAt rCz qT.left eFC
  · have hcomp : (O.ι ≫ sndP) ⟨xP, hηO⟩ = xCz := by
      rw [Scheme.Hom.comp_apply O.ι sndP ⟨xP, hηO⟩]
      rw [show O.ι ⟨xP, hηO⟩ = xP from rfl, hxPsnd]
    rw [hcomp]
    exact hxCz
  · exact etaleChartReducedOfIntegralSubstack Z1 O.toScheme
      ((HodgeAtoms.schemeStackMap (O.ι ≫ sndP)).vcomp rCz)
      (compositionRepresentableEtale (HodgeAtoms.schemeStackMap (O.ι ≫ sndP)) rCz
        (schemeStackMap_openImmersion_representableEtale (O.ι ≫ sndP)) hrCzEtale)
  · exact compositionRepresentableEtale
      (HodgeAtoms.schemeStackMap (O.ι ≫ sndP)) rCz
      (schemeStackMap_openImmersion_representableEtale (O.ι ≫ sndP)) hrCzEtale
  · intro z hz
    have hzA : f.base (ιCz.base z) = a := by
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points Z1.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology Z1.W.toStack
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points T1.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology T1.W.toStack
      let inclT : StackInGroupoids.Hom T1.W.toStack Y'.X :=
        (T1.W.inclusionOver Y').left
      let sndL : StackInGroupoids.Hom (StackOver.twoFibreProduct p g).X Y'.X :=
        (StackOver.twoFibreProductSnd p g).left
      obtain ⟨Ts, ts, xs, hgenZ, heqZ⟩ := hz
      have hptZ : dmFiniteTypeProperStacks.pointOfScheme Z1.W.toStack Cz rCz z =
          dmFiniteTypeProperStacks.pointOfScheme Z1.W.toStack Ts ts xs := by
        apply ClosedSubstack.pointsMap_injective Z1.W
        rw [dmFiniteTypeProperStacks_pointOfScheme, dmFiniteTypeProperStacks_pointOfScheme,
          ClosedSubstack.pointsMap_ofScheme, ClosedSubstack.pointsMap_ofScheme,
          ← dmFiniteTypeProperStacks_pointOfScheme, ← dmFiniteTypeProperStacks_pointOfScheme]
        exact heqZ.symm
      have hgenZz : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Z1.W.toStack)
          (dmFiniteTypeProperStacks.pointOfScheme Z1.W.toStack Cz rCz z) Set.univ := by
        rw [hptZ]
        exact hgenZ
      obtain ⟨fq, hfqcont, hfqmk⟩ := exists_continuous_points_map_mk qT.left
      have hfqeq : fq = stackPointsMap qT.left := by
        funext q
        induction q using Quot.ind with
        | mk a' =>
          obtain ⟨S, hS, x⟩ := a'
          simpa [stackPointsMap_mk] using hfqmk ⟨S, hS, x⟩
      have hfqdense : @DenseRange _ (dmFiniteTypeProperStacks.pointsTopology T1.W.toStack) _
          fq := by
        rw [hfqeq]
        intro y
        apply closure_mono _ (hqTdense y)
        rintro _ ⟨a', rfl⟩
        exact ⟨(Quot.mk _ ⟨a'.S, a'.isSpecOfField, a'.x⟩ :
          dmFiniteTypeProperStacks.points Z1.W.toStack), stackPointsMap_mk qT.left _ _ _⟩
      have hptT : dmFiniteTypeProperStacks.pointOfScheme T1.W.toStack Cz (rCz.vcomp qT.left) z =
          fq (dmFiniteTypeProperStacks.pointOfScheme Z1.W.toStack Cz rCz z) := by
        rw [hfqeq, dmFiniteTypeProperStacks_pointOfScheme,
          dmFiniteTypeProperStacks_pointOfScheme]
        exact (stackPointsMap_ofScheme_comp rCz qT.left z).symm
      have hgenT : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology T1.W.toStack)
          (dmFiniteTypeProperStacks.pointOfScheme T1.W.toStack Cz (rCz.vcomp qT.left) z)
          Set.univ := by
        rw [hptT]
        exact @isGenericPoint_map_of_denseRange _ _
          (dmFiniteTypeProperStacks.pointsTopology Z1.W.toStack)
          (dmFiniteTypeProperStacks.pointsTopology T1.W.toStack) fq hfqcont hfqdense _
          hgenZz
      refine haonly (f.base (ιCz.base z)) ⟨Cz, rCz.vcomp qT.left, z, hgenT, ?_⟩
      rw [dmFiniteTypeProperStacks_pointOfScheme, dmFiniteTypeProperStacks_pointOfScheme]
      obtain ⟨i1⟩ := hqTcomm
      obtain ⟨hcomm'⟩ := hcomm
      have e1 : StackPoints.ofScheme ((rCz.vcomp qT.left).vcomp inclT) z =
          StackPoints.ofScheme ((HodgeAtoms.schemeStackMap ιCz).vcomp (rC.vcomp sndL)) z := by
        rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofScheme_eq_ofObj]
        obtain ⟨⟨_, _, _, Q, k, l, hcommSq, _⟩, hQ, hk, hl⟩ := hsqCz
        change Q = (schemeStack Cz).toSchPseudofunctor at hQ
        subst Q
        change HEq k rCz at hk
        change HEq l (HodgeAtoms.schemeStackMap ιCz) at hl
        cases eq_of_heq hk
        cases eq_of_heq hl
        let catCzY := Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack Cz).toSchPseudofunctor) (G := Y'.X.toSchPseudofunctor)
        let catZY := Pseudofunctor.StrongTrans.homCategory
          (F := Z1.W.toStack.toSchPseudofunctor) (G := Y'.X.toSchPseudofunctor)
        let i1v : @Iso _ catZY (qT.left ≫ inclT) (inclZ ≫ sndL) := i1
        let s1a : @Iso _ catCzY ((rCz.vcomp qT.left).vcomp inclT)
            ((rCz.vcomp qT.left) ≫ inclT) :=
          @eqToIso _ catCzY _ _ (atlasZPartStrongCompEq (rCz.vcomp qT.left) inclT).symm
        let catCzT := Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack Cz).toSchPseudofunctor)
          (G := T1.W.toStack.toSchPseudofunctor)
        let s1bu : @Iso _ catCzT (rCz.vcomp qT.left) (rCz ≫ qT.left) :=
          @eqToIso _ catCzT _ _ (atlasZPartStrongCompEq rCz qT.left).symm
        let s1b : @Iso _ catCzY ((rCz.vcomp qT.left) ≫ inclT) ((rCz ≫ qT.left) ≫ inclT) :=
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) s1bu inclT
        let s2 : @Iso _ catCzY ((rCz ≫ qT.left) ≫ inclT) (rCz ≫ (inclZ ≫ sndL)) :=
          Pseudofunctor.StrongTrans.associator rCz qT.left inclT ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) rCz i1v
        let s3 : @Iso _ catCzY (rCz ≫ (inclZ ≫ sndL)) ((rCz ≫ inclZ) ≫ sndL) :=
          (Pseudofunctor.StrongTrans.associator rCz inclZ sndL).symm
        let catCzX := Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack Cz).toSchPseudofunctor)
          (G := (StackOver.twoFibreProduct p g).X.toSchPseudofunctor)
        let s4u : @Iso _ catCzX (rCz ≫ inclZ) (rCz.vcomp inclZ) :=
          @eqToIso _ catCzX _ _ (atlasZPartStrongCompEq rCz inclZ)
        let s4 : @Iso _ catCzY ((rCz ≫ inclZ) ≫ sndL) ((rCz.vcomp inclZ) ≫ sndL) :=
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) s4u sndL
        let s5 : @Iso _ catCzY ((rCz.vcomp inclZ) ≫ sndL)
            (((HodgeAtoms.schemeStackMap ιCz).vcomp rC) ≫ sndL) :=
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) hcommSq sndL
        let catCY := Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack C).toSchPseudofunctor) (G := Y'.X.toSchPseudofunctor)
        let s5bu : @Iso _ catCzX ((HodgeAtoms.schemeStackMap ιCz).vcomp rC)
            ((HodgeAtoms.schemeStackMap ιCz) ≫ rC) :=
          @eqToIso _ catCzX _ _
            (atlasZPartStrongCompEq (HodgeAtoms.schemeStackMap ιCz) rC).symm
        let s5b : @Iso _ catCzY (((HodgeAtoms.schemeStackMap ιCz).vcomp rC) ≫ sndL)
            (((HodgeAtoms.schemeStackMap ιCz) ≫ rC) ≫ sndL) :=
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) s5bu sndL
        let s6 : @Iso _ catCzY (((HodgeAtoms.schemeStackMap ιCz) ≫ rC) ≫ sndL)
            ((HodgeAtoms.schemeStackMap ιCz) ≫ (rC ≫ sndL)) :=
          Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ιCz) rC sndL
        let s7u : @Iso _ catCY (rC ≫ sndL) (rC.vcomp sndL) :=
          @eqToIso _ catCY _ _ (atlasZPartStrongCompEq rC sndL)
        let mιCzH : (schemeStack Cz).toSchPseudofunctor ⟶
            (schemeStack C).toSchPseudofunctor := HodgeAtoms.schemeStackMap ιCz
        let s7 : @Iso _ catCzY ((HodgeAtoms.schemeStackMap ιCz) ≫ (rC ≫ sndL))
            (mιCzH ≫ (rC.vcomp sndL)) :=
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) mιCzH s7u
        let s8 : @Iso _ catCzY (mιCzH ≫ (rC.vcomp sndL))
            ((HodgeAtoms.schemeStackMap ιCz).vcomp (rC.vcomp sndL)) :=
          @eqToIso _ catCzY _ _
            (atlasZPartStrongCompEq (HodgeAtoms.schemeStackMap ιCz) (rC.vcomp sndL)).symm
        let eISO : @Iso _ catCzY ((rCz.vcomp qT.left).vcomp inclT)
            ((HodgeAtoms.schemeStackMap ιCz).vcomp (rC.vcomp sndL)) :=
          (((((((s1a ≪≫ s1b) ≪≫ s2) ≪≫ s3) ≪≫ s4) ≪≫ s5) ≪≫ s5b) ≪≫ s6) ≪≫ (s7 ≪≫ s8)
        obtain ⟨eobj⟩ := strongTrans_iso_app_obj eISO ⟨⟨𝟙 Cz⟩⟩
        exact coarseGenericPoint_eq_of_iso _ _ eobj z
      have e2 : StackPoints.ofScheme ((HodgeAtoms.schemeStackMap ιCz).vcomp (rC.vcomp sndL)) z =
          StackPoints.ofScheme (rC.vcomp sndL) (ιCz.base z) := by
        rw [HodgeAtoms.schemeStackMap_def]
        exact StackPoints.ofScheme_precomp (rC.vcomp sndL) ιCz z
      have e3 : StackPoints.ofScheme (rC.vcomp sndL) (ιCz.base z) =
          StackPoints.ofScheme ((HodgeAtoms.schemeStackMap f).vcomp rA) (ιCz.base z) := by
        rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofScheme_eq_ofObj]
        obtain ⟨eobj⟩ := strongTrans_iso_app_obj hcomm' ⟨⟨𝟙 C⟩⟩
        exact coarseGenericPoint_eq_of_iso _ _ eobj (ιCz.base z)
      have e4 : StackPoints.ofScheme ((HodgeAtoms.schemeStackMap f).vcomp rA) (ιCz.base z) =
          StackPoints.ofScheme rA (f.base (ιCz.base z)) := by
        rw [HodgeAtoms.schemeStackMap_def]
        exact StackPoints.ofScheme_precomp rA f (ιCz.base z)
      exact e1.trans (e2.trans (e3.trans e4))
    have hzAt : fCz.base z = ιAt0.base xAt0 := by
      apply (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding ιAt).injective
      have hL : ιAt.base (fCz.base z) = f.base (ιCz.base z) := by
        have h := congrArg (fun φ : Cz ⟶ A => φ.base z) hfCz_eq
        simpa [Scheme.Hom.comp_apply] using h
      rw [hL, hzA, hxAt0]
    obtain ⟨pz, -, hps⟩ :=
      Scheme.Pullback.exists_preimage_pullback (f := ιAt0) (g := fCz) xAt0 z hzAt.symm
    have hpgen : IsSubstackGenericPointImage (StackOver.twoFibreProduct p g).X Z1.W
        (dmFiniteTypeProperStacks.pointOfScheme (StackOver.twoFibreProduct p g).X P
          (((HodgeAtoms.schemeStackMap sndP).vcomp rCz).vcomp inclZ) pz) := by
      have hpre : StackPoints.ofScheme
          (((HodgeAtoms.schemeStackMap sndP).vcomp rCz).vcomp inclZ) pz =
          StackPoints.ofScheme (rCz.vcomp inclZ) z := by
        rw [HodgeAtoms.schemeStackMap_def]
        have hpre0 := StackPoints.ofScheme_precomp (rCz.vcomp inclZ) sndP pz
        rw [hps] at hpre0
        exact hpre0
      rw [dmFiniteTypeProperStacks_pointOfScheme, hpre,
        ← dmFiniteTypeProperStacks_pointOfScheme]
      exact hz
    have hpmem : pz ∈ (O : Set P) := hcover pz hpgen
    refine ⟨⟨pz, hpmem⟩, ?_⟩
    rw [Scheme.Hom.comp_apply O.ι sndP ⟨pz, hpmem⟩]
    rw [show O.ι ⟨pz, hpmem⟩ = pz from rfl]
    exact hps

/-- The integral open `At0` of the inverse-image chart `At` around the point
over `a`, with its coarse chart `sV` to `Bt`. Step of
`atlasZPartHChartPullbackMul`. -/
theorem atlasZPartAt0Open {K : Type u} [Field K]
    {Y' : StackOver (Spec (CommRingCat.of K))}
    (T1 : IntegralClosedSubstack Y')
    (A : Scheme.{u}) (a : A) (hagen : a ∈ genericPoints A)
    (rA : StackInGroupoids.Hom (schemeStack A) Y'.X)
    (ha : IsSubstackGenericPointImage Y'.X T1.W
      (dmFiniteTypeProperStacks.pointOfScheme Y'.X A rA a))
    (At : Scheme.{u}) (ιAt : At ⟶ A)
    (hιAtclosed : AlgebraicGeometry.IsClosedImmersion ιAt)
    (rAt : StackInGroupoids.Hom (schemeStack At) T1.W.toStack)
    (hsqAt : IsTwoCartesian rAt (HodgeAtoms.schemeStackMap ιAt)
      (T1.W.inclusionOver Y').left rA)
    (hrAtEtale : IsRepresentableWith (HoldsViaSome @Etale) rAt)
    (hxAtOverA : ∃ x : At, ιAt.base x = a)
    (Bt : Scheme.{u}) (hBt : IsIntegral Bt)
    (jB : yoneda.obj Bt ⟶ (selectedCoarseDenseAffineOpen Y' T1).1.left.obj)
    (hjB : (@IsOpenImmersion).presheaf jB)
    (hjBdense : DenseRange (Points.map jB)) :
      ∃ (At0 : Scheme.{u}) (ιAt0 : At0 ⟶ At) (sV : At0 ⟶ Bt) (xAt0 : At0),
        IsOpenImmersion ιAt0 ∧ IsDominant sV ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (((HodgeAtoms.schemeStackMap ιAt0).vcomp rAt).vcomp
            (selectedCoarseDenseAffineOpen Y' T1).2.1.left)
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sV ≫ jB))) ∧
        ιAt.base (ιAt0.base xAt0) = a ∧ IsIntegral At0 ∧ IsReduced At0 ∧
        IsRepresentableWith (HoldsViaSome @Etale)
          ((HodgeAtoms.schemeStackMap ιAt0).vcomp rAt) := by
  haveI : AlgebraicGeometry.IsClosedImmersion ιAt := hιAtclosed
  obtain ⟨xAt, hxAt⟩ := hxAtOverA
  have hredAt : IsReduced At :=
    etaleChartReducedOfIntegralSubstack T1 At rAt hrAtEtale
  haveI := hredAt
  obtain ⟨Ω, η, hη, hΩint, hηgen, hspec⟩ :=
    genericChartIntegralOpenNbhd_exists T1 At rAt hrAtEtale hredAt xAt
  have hxη : ιAt.base η = a := by
    have hsp : ιAt.base η ⤳ a := by
      rw [← hxAt]
      exact hspec.map (Scheme.Hom.continuous ιAt)
    exact (TauCeti.mem_genericPoints_iff.mp hagen) _ hsp
  haveI : IsIntegral Ω.toScheme := hΩint
  let inclT : StackInGroupoids.Hom T1.W.toStack Y'.X :=
    (T1.W.inclusionOver Y').left
  have hpt : StackPoints.ofScheme (rAt.vcomp inclT) η =
      StackPoints.ofScheme rA a := by
    have hcommPt : StackPoints.ofScheme (rAt.vcomp inclT) η =
        StackPoints.ofScheme ((HodgeAtoms.schemeStackMap ιAt).vcomp rA) η := by
      obtain ⟨⟨_, _, _, P, k, l, hcomm, _⟩, hP, hk, hl⟩ := hsqAt
      change P = (schemeStack At).toSchPseudofunctor at hP
      subst P
      change HEq k rAt at hk
      change HEq l (HodgeAtoms.schemeStackMap ιAt) at hl
      cases eq_of_heq hk
      cases eq_of_heq hl
      rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofScheme_eq_ofObj]
      obtain ⟨eobj⟩ := strongTrans_iso_app_obj hcomm
        (show ULift.{u + 1} (Discrete (At ⟶ At)) from ⟨⟨𝟙 At⟩⟩)
      exact coarseGenericPoint_eq_of_iso _ _ eobj η
    have hpre : StackPoints.ofScheme
        ((HodgeAtoms.schemeStackMap ιAt).vcomp rA) η =
        StackPoints.ofScheme rA (ιAt.base η) := by
      rw [HodgeAtoms.schemeStackMap_def]
      exact StackPoints.ofScheme_precomp rA ιAt η
    rw [hcommPt, hpre, hxη]
  let pΩ : Ω.toScheme := ⟨η, hη⟩
  have hgenΩ : IsSubstackGenericPointImage Y'.X T1.W
      (dmFiniteTypeProperStacks.pointOfScheme Y'.X Ω.toScheme
        (((HodgeAtoms.schemeStackMap Ω.ι).vcomp rAt).vcomp inclT) pΩ) := by
    have hassoc : StackPoints.ofScheme
        (((HodgeAtoms.schemeStackMap Ω.ι).vcomp rAt).vcomp inclT) pΩ =
        StackPoints.ofScheme
          ((HodgeAtoms.schemeStackMap Ω.ι).vcomp (rAt.vcomp inclT)) pΩ := by
      rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofScheme_eq_ofObj]
      obtain ⟨eobj⟩ := strongTrans_iso_app_obj
        (Pseudofunctor.StrongTrans.associator
          (HodgeAtoms.schemeStackMap Ω.ι) rAt inclT) ⟨⟨𝟙 Ω.toScheme⟩⟩
      exact coarseGenericPoint_eq_of_iso _ _ eobj pΩ
    have hpre : StackPoints.ofScheme
        ((HodgeAtoms.schemeStackMap Ω.ι).vcomp (rAt.vcomp inclT)) pΩ =
        StackPoints.ofScheme (rAt.vcomp inclT) η := by
      rw [HodgeAtoms.schemeStackMap_def]
      exact StackPoints.ofScheme_precomp (rAt.vcomp inclT) Ω.ι pΩ
    rw [dmFiniteTypeProperStacks_pointOfScheme, hassoc, hpre, hpt,
      ← dmFiniteTypeProperStacks_pointOfScheme]
    exact ha
  obtain ⟨O, sO, hηO, hOint, hsOgen, -, hmod⟩ :=
    atlasCoarseRestrict_exists T1 Bt hBt jB hjB hjBdense Ω.toScheme hΩint
      ((HodgeAtoms.schemeStackMap Ω.ι).vcomp rAt) pΩ hgenΩ
  haveI : IsIntegral O.toScheme := hOint
  haveI : IsOpenImmersion (O.ι ≫ Ω.ι) := inferInstance
  refine ⟨O.toScheme, O.ι ≫ Ω.ι, sO, ⟨pΩ, hηO⟩,
    inferInstance, ?_, ?_, ?_, hOint, inferInstance, ?_⟩
  · have hΩpt : pΩ = genericPoint Ω.toScheme :=
      hηgen.eq (genericPoint_spec Ω.toScheme)
    have hOι : O.ι.base (genericPoint O.toScheme) = genericPoint Ω.toScheme :=
      genericPoint_eq_of_isOpenImmersion O.ι
    have hOI : IsOpenImmersion O.ι := inferInstance
    have hOgen : (⟨pΩ, hηO⟩ : O.toScheme) = genericPoint O.toScheme := by
      apply hOI.base_open.injective
      calc O.ι.base ⟨pΩ, hηO⟩ = pΩ := rfl
        _ = genericPoint Ω.toScheme := hΩpt
        _ = O.ι.base (genericPoint O.toScheme) := hOι.symm
    have hsOgen' : sO.base (genericPoint O.toScheme) = genericPoint Bt := by
      rw [← hOgen]
      exact hsOgen
    refine ⟨?_⟩
    intro y
    have hmem : genericPoint Bt ∈ Set.range (⇑sO.base) :=
      ⟨genericPoint O.toScheme, hsOgen'⟩
    have hclos : closure {genericPoint Bt} = Set.univ := by
      have h := genericPoint_spec (α := Bt)
      simpa using h.closure_eq
    have hy : y ∈ closure {genericPoint Bt} := by
      rw [hclos]
      exact Set.mem_univ y
    exact closure_mono (Set.singleton_subset_iff.mpr hmem) hy
  · obtain ⟨Γ⟩ := hmod
    exact atlasZPartRestrictChartMod O.ι Ω.ι rAt
      (selectedCoarseDenseAffineOpen Y' T1).2.1.left Γ
  · have hptEq : (O.ι ≫ Ω.ι) ⟨pΩ, hηO⟩ = η := by
      rw [Scheme.Hom.comp_apply O.ι Ω.ι ⟨pΩ, hηO⟩]
      rfl
    rw [hptEq]
    exact hxη
  · exact compositionRepresentableEtale
      (HodgeAtoms.schemeStackMap (O.ι ≫ Ω.ι)) rAt
      (schemeStackMap_openImmersion_representableEtale (O.ι ≫ Ω.ι)) hrAtEtale

open Classical in

/-- The finite point fibre degree at `rT` of the `H`-chart pullback of
`qT : Z ⟶ T`, times the generic stabilizer order of `Z`, equals `m`
times a coarse degree `d` of `qT` times the generic stabilizer order of
`T`. Step of `stack_flat_proper_atlas_zpart_hchart_degree_eq`. -/
@[blueprint "stack_flat_proper_atlas_zpart_hchart_pullback_mul"]
theorem atlasZPartHChartPullbackMul {K : Type u} [Field K]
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
    (hcomm : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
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
        Set.univ) :
    (finitePointFiberDegree
        (show StackInGroupoids.Hom (twoFibreProductStack fZ aH) T.1.W.toStack from
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fZ aH).vcomp qT.left) rT) *
        genericStabilizerOrder (StackOver.twoFibreProduct p g) Z.1 =
      m * d * genericStabilizerOrder Y' T.1 := by
  classical
  obtain ⟨himg, hdimZ⟩ :=
    flatProperAtlasBranchReducedImage hX hY hY' p hp g hg g' hg'proj hg' hX' hp'
      k l W T V hV hT A C a f branch rA rC ha hbranch (by assumption) Z x0 hx0
  have hstabZ : (genericStabilizerOrder (StackOver.twoFibreProduct p g) Z.1 : ℚ) ≠ 0 := by
    exact_mod_cast (genericStabilizerOrder_pos (StackOver.twoFibreProduct p g) Z.1).ne'
  obtain ⟨d', hcoarse'⟩ := flatProperGenericCoarseDegreeExists Z.1 T.1 qT hqTproper hqTdense
  have hd'eq : d' = d :=
    HasCoarseDegree.unique ⟨Iso.refl _⟩ hcoarse' hd
  obtain ⟨Az, Bt, gcoarse, hAz, hBt, hgcoarse, fcog, jA, jB, _hfdense, hπf, _hAaff,
    _hAne, _hBaff, _hBne, hjA, _hjAdense, hjB, _hjBdense, hgcomm, hdeq⟩ := hcoarse'
  obtain ⟨i1⟩ := hqTcomm
  obtain ⟨Cz, ιCz, rCz, _hιCzclosed, hsqCz⟩ :=
    closedSubstackInverseImageSchemeRep Z.1.W C rC
  obtain ⟨At, ιAt, rAt, _hιAtclosed, hsqAt⟩ :=
    closedSubstackInverseImageSchemeRep T.1.W A rA
  obtain ⟨fCz, hfCz_eq, hfCz_iso⟩ : ∃ fCz : Cz ⟶ At,
      fCz ≫ ιAt = ιCz ≫ f ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack Cz).toSchPseudofunctor)
        (G := T.1.W.toStack.toSchPseudofunctor))
        ((HodgeAtoms.schemeStackMap fCz).vcomp rAt)
        (rCz.vcomp qT.left)) := by
    obtain ⟨hcomm'⟩ := hcomm
    let hqTimm := i1
    obtain ⟨Qz, hapexz, hfstz, hsndz⟩ := hsqCz
    let θz := (TwoCartesianSquareAt.mk Qz hapexz hfstz hsndz).comm
    letI : Category (Pseudofunctor.StrongTrans (schemeStack Cz).toSchPseudofunctor
        Y'.X.toSchPseudofunctor) :=
      Pseudofunctor.StrongTrans.homCategory
    let isoCz : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack Cz).toSchPseudofunctor) (G := Y'.X.toSchPseudofunctor))
        ((rCz.vcomp qT.left).vcomp (T.1.W.inclusionOver Y').left)
        (((HodgeAtoms.schemeStackMap ιCz).vcomp (HodgeAtoms.schemeStackMap f)).vcomp rA) :=
      Pseudofunctor.StrongTrans.associator _ _ _ ≪≫
        Bicategory.whiskerLeftIso _ hqTimm ≪≫
        (Pseudofunctor.StrongTrans.associator _ _ _).symm ≪≫
        Bicategory.whiskerRightIso θz _ ≪≫
        Pseudofunctor.StrongTrans.associator _ _ _ ≪≫
        Bicategory.whiskerLeftIso _ hcomm' ≪≫
        (Pseudofunctor.StrongTrans.associator _ _ _).symm
    obtain ⟨Q, hapex, hfst, hsnd⟩ := hsqAt
    let E : (schemeStack At).toSchPseudofunctor ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} (T.1.W.inclusionOver Y').left rA :=
      twoFibreProductLift _ _ _ _
        (TwoCartesianSquareAt.mk Q hapex hfst hsnd).comm
    haveI : ∀ b, ((E.app b).toFunctor).IsEquivalence := fun b =>
      twoCartesianSquareAt_lift_app_isEquivalence Q rAt
        (HodgeAtoms.schemeStackMap ιAt) hapex hfst hsnd b
    let eAt := E.equivalenceOfIsEquivalence
    let liftCz : (schemeStack Cz).toSchPseudofunctor ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} (T.1.W.inclusionOver Y').left rA :=
      twoFibreProductLift _ _ _ _ isoCz
    obtain ⟨fCz, hfCzmap, _huniq⟩ :=
      schemeStackHom_representation (liftCz ≫ eAt.inv)
    refine ⟨fCz, ?_, ?_⟩
    · have hinvSnd : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := TauCeti.Stack.twoFiberProduct.{u + 1, u}
            (T.1.W.inclusionOver Y').left rA)
          (G := (schemeStack A).toSchPseudofunctor))
          (eAt.inv.vcomp (HodgeAtoms.schemeStackMap ιAt))
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            (T.1.W.inclusionOver Y').left rA) :=
        Bicategory.whiskerLeftIso eAt.inv
          (twoFibreProductLift_sndIso.{u, u + 1, u, u + 1} _ _ _ _
            (TwoCartesianSquareAt.mk Q hapex hfst hsnd).comm).symm ≪≫
          (Pseudofunctor.StrongTrans.associator _ _ _).symm ≪≫
          Bicategory.whiskerRightIso eAt.counit _ ≪≫
          CategoryTheory.Bicategory.leftUnitor _
      have hiso : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack Cz).toSchPseudofunctor) (G := (schemeStack A).toSchPseudofunctor))
          ((liftCz ≫ eAt.inv).vcomp (HodgeAtoms.schemeStackMap ιAt))
          ((HodgeAtoms.schemeStackMap ιCz).vcomp (HodgeAtoms.schemeStackMap f)) :=
        Pseudofunctor.StrongTrans.associator _ _ _ ≪≫
          Bicategory.whiskerLeftIso _ hinvSnd ≪≫
          twoFibreProductLift_sndIso.{u, u + 1, u, u + 1} _ _ _ _ isoCz
      have hiso2 : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack Cz).toSchPseudofunctor) (G := (schemeStack A).toSchPseudofunctor))
          (HodgeAtoms.schemeStackMap (fCz ≫ ιAt))
          (HodgeAtoms.schemeStackMap (ιCz ≫ f)) := by
        rw [schemeStackMap_comp_eq, schemeStackMap_comp_eq, ← hfCzmap]
        exact hiso
      have hcomp := (hiso2.hom.as.app (LocallyDiscrete.mk (Opposite.op Cz))).toNatTrans.app
        (show (schemeStack Cz).toSchPseudofunctor.obj
          (LocallyDiscrete.mk (Opposite.op Cz)) from ⟨⟨𝟙 Cz⟩⟩)
      have hobj := CategoryTheory.Discrete.eq_of_hom hcomp
      simpa [HodgeAtoms.schemeStackMap_def, CategoryTheory.Pseudofunctor.ofPresheafMap]
        using hobj
    · have hinvFst : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := TauCeti.Stack.twoFiberProduct.{u + 1, u}
            (T.1.W.inclusionOver Y').left rA)
          (G := T.1.W.toStack.toSchPseudofunctor))
          (eAt.inv.vcomp rAt)
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            (T.1.W.inclusionOver Y').left rA) :=
        Bicategory.whiskerLeftIso eAt.inv
          (twoFibreProductLift_fstIso.{u, u + 1, u, u + 1} _ _ _ _
            (TwoCartesianSquareAt.mk Q hapex hfst hsnd).comm).symm ≪≫
          (Pseudofunctor.StrongTrans.associator _ _ _).symm ≪≫
          Bicategory.whiskerRightIso eAt.counit _ ≪≫
          CategoryTheory.Bicategory.leftUnitor _
      have hiso : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack Cz).toSchPseudofunctor) (G := T.1.W.toStack.toSchPseudofunctor))
          ((liftCz ≫ eAt.inv).vcomp rAt)
          (rCz.vcomp qT.left) :=
        Pseudofunctor.StrongTrans.associator _ _ _ ≪≫
          Bicategory.whiskerLeftIso _ hinvFst ≪≫
          twoFibreProductLift_fstIso.{u, u + 1, u, u + 1} _ _ _ _ isoCz
      exact ⟨Eq.ndrec (motive := fun z => @Iso _
        (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack Cz).toSchPseudofunctor) (G := T.1.W.toStack.toSchPseudofunctor))
        (z.vcomp rAt) (rCz.vcomp qT.left)) hiso hfCzmap⟩
  have hrAtEtale : IsRepresentableWith (HoldsViaSome @Etale) rAt := by
    have hcont := IsInverseImageComponent.isContainedInInverseImage g V T.1 hT
    have hprop : ∀ (Tloc : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (w : T.1.W.toStack.toSchPseudofunctor.obj Tloc),
        V.W.objects.prop Tloc
          ((((T.1.W.inclusionOver Y').left.vcomp g.left).app Tloc).toFunctor.obj w) :=
      fun Tloc w => isContainedInInverseImage_apply hcont Tloc w.1 w.2
    let fac : StackInGroupoids.Hom T.1.W.toStack V.W.toStack :=
      V.W.lift ((T.1.W.inclusionOver Y').left.vcomp g.left) hprop
    have hEq : fac.vcomp (V.W.inclusionOver Y).left =
        (T.1.W.inclusionOver Y').left.vcomp g.left :=
      ClosedSubstack.lift_comp_inclusion V.W _ hprop
    let _ : Category (Pseudofunctor.StrongTrans T.1.W.toStack.toSchPseudofunctor
        Y.X.toSchPseudofunctor) := Pseudofunctor.StrongTrans.homCategory
    let hfac : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := T.1.W.toStack.toSchPseudofunctor) (G := Y.X.toSchPseudofunctor))
        ((T.1.W.inclusionOver Y').left.vcomp g.left)
        (fac.vcomp (V.W.inclusionOver Y).left) :=
      Eq.ndrec (motive := fun z => @Iso _ Pseudofunctor.StrongTrans.homCategory
        ((T.1.W.inclusionOver Y').left.vcomp g.left) z)
        (Iso.refl _) hEq.symm
    have hinclV : ∀ b : Scheme.{u}ᵒᵖ,
        (((V.W.inclusionOver Y).left.app ⟨b⟩).toFunctor).FullyFaithful := by
      intro b
      have hpair := isClosedImmersion_fibrewise_fullyFaithful
        (V.W.inclusionOver Y).left V.W.isClosedImmersion b.unop
      simp only [Opposite.op_unop] at hpair
      have : ((V.W.inclusionOver Y).left.app ⟨b⟩).toFunctor.Faithful := hpair.1
      have : ((V.W.inclusionOver Y).left.app ⟨b⟩).toFunctor.Full := hpair.2
      exact Functor.FullyFaithful.ofFullyFaithful _
    obtain ⟨hrAiso0⟩ := hrA
    obtain ⟨liftT, -, hcartAt⟩ :=
      atlasZPartPastedIsTwoCartesian
        ((T.1.W.inclusionOver Y').left) g.left
        ((V.W.inclusionOver Y).left) fac hfac
        ιAt rAt rA pA hrAiso0 hsqAt hinclV
    exact isRepresentableWith_etale_of_twoCartesian ιAt liftT rAt pA hpA hcartAt
  have hxAtOverA : ∃ x : At, ιAt.base x = a :=
    atlasZPartChartResiduePoint T.1 A a rA rT hrTiso At ιAt rAt hsqAt
  obtain ⟨At0, ιAt0, sV, xAt0, hιAt0, hsVdom, hsVmod, hxAt0, hAt0int, hAt0red, haAt0etale⟩ :=
    atlasZPartAt0Open T.1 A a hagen rA ha At ιAt _hιAtclosed rAt hsqAt hrAtEtale
      hxAtOverA Bt hBt jB hjB _hjBdense
  haveI : IsIntegral At0 := hAt0int
  have hxAt0gen : xAt0 ∈ genericPoints At0 := by
    have hxAt : ιAt0.base xAt0 ∈ genericPoints At := by
      rw [TauCeti.mem_genericPoints_iff]
      intro y hy
      have h1 : ιAt.base y ⤳ a := by
        rw [← hxAt0]
        exact hy.map (Scheme.Hom.continuous ιAt)
      have h2 : ιAt.base y = a := (TauCeti.mem_genericPoints_iff.mp hagen) _ h1
      exact (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding ιAt).injective
        (h2.trans hxAt0.symm)
    rw [TauCeti.mem_genericPoints_iff] at hxAt ⊢
    intro y hy
    have h1 : ιAt0.base y = ιAt0.base xAt0 :=
      hxAt _ (hy.map (Scheme.Hom.continuous ιAt0))
    exact hιAt0.base_open.injective h1
  have hxAt0eq : xAt0 = genericPoint At0 := by
    rw [genericPoints_eq_singleton] at hxAt0gen
    exact Set.mem_singleton_iff.mp hxAt0gen
  have hy0br : IsSubstackGenericPointImage (StackOver.twoFibreProduct p g).X Z.1.W
      (dmFiniteTypeProperStacks.pointOfScheme (StackOver.twoFibreProduct p g).X C rC
        (f.fiberι a x0)) := by
    simpa [hx0] using hbranch x0
  obtain ⟨Cz0, ιCz0, sW, fCz0, xCz0, hιCz0, hsWdom, hsWmod, hfCz0_eq, hfCz0_iso,
      hxCz0, hCz0red, haCz0etale, hCz0cover⟩ :=
    atlasZPartCz0Open p g g' W.1 Z.1 Z.2 T.1 A C a f rA rC x0 hy0br haonly hcomm
      pC hpC hrC qT ⟨i1⟩ hqTdense Cz ιCz rCz hsqCz At ιAt _hιAtclosed rAt hsqAt fCz hfCz_eq
      hfCz_iso At0 ιAt0 hιAt0 xAt0 hxAt0 Az hAz jA hjA _hjAdense
  have hfCz0pt : fCz0.base xCz0 = xAt0 := by
    have e1 : ιAt0.base (fCz0.base xCz0) = fCz.base (ιCz0.base xCz0) := by
      have h := congrArg (fun φ : Cz0 ⟶ At => φ.base xCz0) hfCz0_eq
      simpa [Scheme.Hom.comp_apply] using h
    have e2 : ιAt.base (fCz.base (ιCz0.base xCz0)) =
        f.base (ιCz.base (ιCz0.base xCz0)) := by
      have h := congrArg (fun φ : Cz ⟶ A => φ.base (ιCz0.base xCz0)) hfCz_eq
      simpa [Scheme.Hom.comp_apply] using h
    have e3 : ιAt.base (ιAt0.base (fCz0.base xCz0)) =
        f.base (ιCz.base (ιCz0.base xCz0)) :=
      (congrArg ιAt.base e1).trans e2
    have h3 : ιCz.base (ιCz0.base xCz0) = f.fiberι a x0 := by
      simpa [Scheme.Hom.comp_apply] using hxCz0
    apply hιAt0.base_open.injective
    apply (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding ιAt).injective
    show ιAt.base (ιAt0.base (fCz0.base xCz0)) = ιAt.base (ιAt0.base xAt0)
    rw [hxAt0, e3, h3]
    exact Stacks.Chow.fiberι_apply_base f a x0
  have hfCz0dom : IsDominant fCz0 := by
    refine ⟨?_⟩
    intro y
    have hmem : genericPoint At0 ∈ Set.range (⇑fCz0) :=
      ⟨xCz0, hfCz0pt.trans hxAt0eq⟩
    have hclos : closure {genericPoint At0} = Set.univ := by
      have h := genericPoint_spec (α := At0)
      simpa using h.closure_eq
    have hy : y ∈ closure {genericPoint At0} := by
      rw [hclos]
      exact Set.mem_univ y
    exact closure_mono (Set.singleton_subset_iff.mpr hmem) hy
  have hsVgen : sV.base xAt0 = genericPoint Bt := by
    classical
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points
        (ofAlgSpace (selectedCoarseDenseAffineOpen Y' T.1).1.left)) :=
      dmFiniteTypeProperStacks.pointsTopology _
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points T.1.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology _
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points (T.1.W.toStackOver Y').X) :=
      dmFiniteTypeProperStacks.pointsTopology _
    set chartAt0 := ((HodgeAtoms.schemeStackMap ιAt0).vcomp rAt) with hchartAt0def
    have hTprops : IsDeligneMumford (T.1.W.toStackOver Y').X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack (T.1.W.toStackOver Y') ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (T.1.W.toStackOver Y') :=
      ⟨(selectedCoarseDenseAffineOpen Y' T.1).2.2.2.2.1,
        (selectedCoarseDenseAffineOpen Y' T.1).2.2.2.2.2.1,
        (selectedCoarseDenseAffineOpen Y' T.1).2.2.2.2.2.2.1⟩
    haveI : QuasiSober (StackPoints T.1.W.toStack) :=
      stackPoints_quasiSober (T.1.W.toStackOver Y') hTprops
    set π : StackInGroupoids.Hom T.1.W.toStack
        (ofAlgSpace (selectedCoarseDenseAffineOpen Y' T.1).1.left) :=
      (selectedCoarseDenseAffineOpen Y' T.1).2.1.left with hπdef
    set φ : StackInGroupoids.Hom (schemeStack Bt)
        (ofAlgSpace (selectedCoarseDenseAffineOpen Y' T.1).1.left) :=
      ofPresheafHom jB with hφdef
    obtain ⟨e, he⟩ := pointsAgreement_coarseOpenPointMap
      (selectedCoarseDenseAffineOpen Y' T.1).1.left
    obtain ⟨ec, hec⟩ := coarseMap_pointsHomeomorph_overBase (T.1.W.toStackOver Y')
      hTprops.1 hTprops.2.1 hTprops.2.2
      (selectedCoarseDenseAffineOpen Y' T.1).1.left π
      (selectedCoarseDenseAffineOpen Y' T.1).2.2.2.2.2.2.2.1
    have hstk : ∀ a : StackPoints T.1.W.toStack, stackPointsMap π a = ec a := by
      intro a
      refine StackPoints.ind (fun r => ?_) a
      change stackPointsMap π (Quot.mk _ ⟨r.S, r.isSpecOfField, r.x⟩) =
        ec (Quot.mk _ ⟨r.S, r.isSpecOfField, r.x⟩)
      rw [stackPointsMap_mk, hec r]
    have hsp_surj : Function.Surjective (schemePoint Bt) := by
      intro q
      obtain ⟨a, rfl⟩ := Points.exists_rep q
      obtain ⟨K, hK, ⟨e⟩⟩ := (IsSpecOfField.iff a.S).mp a.isSpecOfField
      letI : Field K := hK.toField
      let φ' : Spec K ⟶ Bt := e.inv ≫ a.x
      let x : Bt := φ' (IsLocalRing.closedPoint K)
      have hdesc := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K Bt φ'
      let j : a.S ⟶ Spec (Bt.residueField x) :=
        e.hom ≫ Spec.map (Bt.descResidueField (Scheme.stalkClosedPointTo φ'))
      have hj : j ≫ Bt.fromSpecResidueField x = a.x := by
        calc j ≫ Bt.fromSpecResidueField x = e.hom ≫ φ' := by
              simp only [j, x, Category.assoc, hdesc]
          _ = a.x := by simp [φ']
      refine ⟨x, ?_⟩
      rw [schemePoint_eq]
      apply Points.sound
      exact ⟨a.S, a.isSpecOfField, j, 𝟙 a.S, by simpa using hj⟩
    have hsp_cont : Continuous (schemePoint Bt) := by
      have h : Continuous (fun y => Points.map (𝟙 (yoneda.obj Bt)) (schemePoint Bt y)) :=
        continuous_iSup_rng (i := Bt)
          (continuous_iSup_rng (i := 𝟙 (yoneda.obj Bt)) continuous_coinduced_rng)
      simpa [pointsMap_id] using h
    have hgenBt : closure ({genericPoint Bt} : Set Bt) = Set.univ := by
      have h := genericPoint_spec (α := Bt)
      simpa using h.closure_eq
    have hspgen : closure {schemePoint Bt (genericPoint Bt)} = Set.univ := by
      have h1 : schemePoint Bt '' closure ({genericPoint Bt} : Set Bt)
          ⊆ closure {schemePoint Bt (genericPoint Bt)} := by
        have h := image_closure_subset_closure_image hsp_cont
          (s := ({genericPoint Bt} : Set Bt))
        simpa using h
      rw [hgenBt] at h1
      apply Set.eq_univ_of_forall
      intro q
      obtain ⟨x, hx⟩ := hsp_surj q
      exact h1 ⟨x, Set.mem_univ x, hx⟩
    set q0 : Points (selectedCoarseDenseAffineOpen Y' T.1).1.left.obj :=
      Points.map jB (schemePoint Bt (genericPoint Bt)) with hq0def
    have hclq : closure {q0} = Set.univ := by
      have h2 : Points.map jB '' closure {schemePoint Bt (genericPoint Bt)}
          ⊆ closure {q0} := by
        have h := image_closure_subset_closure_image (pointsMap_continuous jB)
          (s := ({schemePoint Bt (genericPoint Bt)} : Set _))
        simpa [hq0def] using h
      rw [hspgen] at h2
      apply Set.Subset.antisymm (Set.subset_univ _)
      rw [← _hjBdense.closure_range]
      exact closure_minimal (by simpa using h2) isClosed_closure
    set ξ₀ : StackPoints T.1.W.toStack := ec.symm (e q0) with hξdef
    have hcoarseξ : coarseOpenPointMap π ξ₀ = q0 := by
      apply EquivLike.injective e
      rw [he π ξ₀, hstk ξ₀]
      simp [hξdef]
    have hξ : closure ({ξ₀} : Set (StackPoints T.1.W.toStack)) = Set.univ := by
      have h1 : closure ({e q0} : Set (dmFiniteTypeProperStacks.points
          (ofAlgSpace (selectedCoarseDenseAffineOpen Y' T.1).1.left))) = Set.univ := by
        have h := e.image_closure {q0}
        rw [hclq] at h
        simpa [Set.image_univ, (EquivLike.surjective e).range_eq] using h.symm
      have h2 : ec '' closure ({ξ₀} : Set (StackPoints T.1.W.toStack)) = Set.univ := by
        have h2' : ⇑ec '' closure ({ξ₀} : Set
            (dmFiniteTypeProperStacks.points (T.1.W.toStackOver Y').X)) = Set.univ := by
          rw [ec.image_closure]
          have h4 : ⇑ec '' ({ξ₀} : Set
              (dmFiniteTypeProperStacks.points (T.1.W.toStackOver Y').X))
            = {ec ξ₀} := Set.image_singleton
          have h3 : ec ξ₀ = e q0 := by simp [hξdef]
          rw [h4, h3]
          exact h1
        exact h2'
      apply Set.eq_univ_of_forall
      intro a
      have ha : ec a ∈ ec '' closure ({ξ₀} : Set (StackPoints T.1.W.toStack)) := by
        rw [h2]; exact Set.mem_univ _
      obtain ⟨b, hb, hba⟩ := ha
      exact (EquivLike.injective ec hba ▸ hb)
    have hchartgen : closure ({StackPoints.ofScheme chartAt0 xAt0} :
        Set (StackPoints T.1.W.toStack)) = Set.univ := by
      obtain ⟨T₀, t₀, x₀, hxgen, hxeq⟩ := ha
      have hpt : StackPoints.ofScheme
            chartAt0 xAt0 =
          StackPoints.ofScheme t₀ x₀ := by
        apply ClosedSubstack.pointsMap_injective T.1.W
        have h1 : T.1.W.pointsMap (StackPoints.ofScheme
              chartAt0 xAt0) =
            StackPoints.ofScheme
              (chartAt0.vcomp
                (T.1.W.inclusionOver Y').left) xAt0 := by
          rw [← ClosedSubstack.stackPointsMap_inclusionOver Y' T.1.W]
          exact stackPointsMap_ofScheme_comp _ _ _
        have h2 : T.1.W.pointsMap (StackPoints.ofScheme t₀ x₀) =
            StackPoints.ofScheme (t₀.vcomp (T.1.W.inclusionOver Y').left) x₀ := by
          rw [← ClosedSubstack.stackPointsMap_inclusionOver Y' T.1.W]
          exact stackPointsMap_ofScheme_comp t₀ _ x₀
        rw [h1, h2]
        obtain ⟨QAt, hapexAt, hfstAt, hsndAt⟩ := hsqAt
        let θAt := (TwoCartesianSquareAt.mk QAt hapexAt hfstAt hsndAt).comm
        letI : Category (Pseudofunctor.StrongTrans (schemeStack At0).toSchPseudofunctor
            Y'.X.toSchPseudofunctor) :=
          Pseudofunctor.StrongTrans.homCategory
        have hmod : @Iso _ (Pseudofunctor.StrongTrans.homCategory
            (F := (schemeStack At0).toSchPseudofunctor) (G := Y'.X.toSchPseudofunctor))
            (chartAt0.vcomp (T.1.W.inclusionOver Y').left)
            ((HodgeAtoms.schemeStackMap (ιAt0 ≫ ιAt)).vcomp rA) := by
          rw [schemeStackMap_comp_eq]
          exact Pseudofunctor.StrongTrans.associator _ _ _ ≪≫
            Bicategory.whiskerLeftIso _ θAt ≪≫
            (Pseudofunctor.StrongTrans.associator _ _ _).symm
        exact (StackPoints.ofScheme_eq_of_modification hmod.hom.as xAt0).trans
          ((by
            rw [HodgeAtoms.schemeStackMap_def]
            exact StackPoints.ofScheme_precomp rA (ιAt0 ≫ ιAt) xAt0 :
            StackPoints.ofScheme
              ((HodgeAtoms.schemeStackMap (ιAt0 ≫ ιAt)).vcomp rA) xAt0 =
              StackPoints.ofScheme rA ((ιAt0 ≫ ιAt).base xAt0)).trans
          ((by rw [show (ιAt0 ≫ ιAt).base xAt0 = a from hxAt0] :
            StackPoints.ofScheme rA ((ιAt0 ≫ ιAt).base xAt0) =
              StackPoints.ofScheme rA a).trans
          (by
            rw [← dmFiniteTypeProperStacks_pointOfScheme,
              ← dmFiniteTypeProperStacks_pointOfScheme]
            exact hxeq.symm :
            StackPoints.ofScheme rA a =
              StackPoints.ofScheme (t₀.vcomp (T.1.W.inclusionOver Y').left) x₀)))
      rw [hpt]
      exact hxgen
    have hchartξ : StackPoints.ofScheme
          chartAt0 xAt0 = ξ₀ :=
      rationalCycleBasisT0 (T.1.W.toStackOver Y') hTprops ξ₀
        (StackPoints.ofScheme chartAt0 xAt0)
        (hchartgen.trans hξ.symm)
    have hcoarse : coarseOpenPointMap π (StackPoints.ofScheme
          chartAt0 xAt0) =
        Points.map jB (schemePoint Bt (genericPoint Bt)) := by
      rw [hchartξ]
      exact hcoarseξ
    apply schemePoint_injective Bt
    apply pointsMap_injective_of_presheaf_isOpenImmersion hjB
    rw [← coarseOpenPointMap_schemeStackMap_ofPresheafHom jB sV xAt0, ← hcoarse]
    refine e.toEquiv.injective ?_
    show e (coarseOpenPointMap φ (StackPoints.ofScheme (schemeStackMap sV) xAt0)) =
      e (coarseOpenPointMap π (StackPoints.ofScheme
        chartAt0 xAt0))
    rw [he φ, he π (StackPoints.ofScheme
      chartAt0 xAt0)]
    obtain ⟨hm⟩ := hsVmod
    have h1raw := StackPoints.ofScheme_eq_of_modification hm xAt0
    rw [stackPointsMap_ofScheme_comp, stackPointsMap_ofScheme_comp]
    have h2iso : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack At0).toSchPseudofunctor)
        (G := (ofAlgSpace (selectedCoarseDenseAffineOpen Y' T.1).1.left).toSchPseudofunctor))
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sV ≫ jB))
        ((HodgeAtoms.schemeStackMap sV).vcomp φ) :=
      CategoryTheory.Pseudofunctor.ofPresheafMapComp (yoneda.map sV) jB
    have h2raw := (StackPoints.ofScheme_eq_of_modification
      (Y := ofAlgSpace (selectedCoarseDenseAffineOpen Y' T.1).1.left)
      h2iso.hom.as xAt0).symm
    exact h2raw.trans h1raw.symm
  have hsVdom : IsDominant sV := by
    refine ⟨?_⟩
    intro y
    have hmem : genericPoint Bt ∈ Set.range (⇑sV) := ⟨xAt0, hsVgen⟩
    have hclos : closure {genericPoint Bt} = Set.univ := by
      have h := genericPoint_spec (α := Bt)
      simpa using h.closure_eq
    have hy : y ∈ closure {genericPoint Bt} := by
      rw [hclos]
      exact Set.mem_univ y
    exact closure_mono (Set.singleton_subset_iff.mpr hmem) hy
  have hfinAz : (letI : Algebra Bt.functionField Az.functionField :=
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap gcoarse).hom.toAlgebra;
      Module.Finite Bt.functionField Az.functionField) := by
    have hdim : Z.1.dimension = T.1.dimension := hdimZ.trans T.2.1.symm
    obtain ⟨sAz, sBt, hsAz, hsBt, hgs, hdimAB⟩ :=
      coarseOpenDimensionOverField Z.1 T.1 hdim Az Bt gcoarse hAz hBt hgcoarse
        fcog jA jB hjA hjB hgcomm
    haveI : IsIntegral Az := hAz
    haveI : IsIntegral Bt := hBt
    haveI : IsDominant gcoarse := hgcoarse
    letI : Az.Over (Spec (CommRingCat.of K)) := ⟨sAz⟩
    letI : Bt.Over (Spec (CommRingCat.of K)) := ⟨sBt⟩
    haveI : LocallyOfFiniteType (Az ↘ Spec (CommRingCat.of K)) := hsAz
    haveI : LocallyOfFiniteType (Bt ↘ Spec (CommRingCat.of K)) := hsBt
    haveI : gcoarse.IsOver (Spec (CommRingCat.of K)) := ⟨hgs⟩
    have hfin := AlgebraicGeometry.Scheme.Hom.finite_functionFieldMap_of_topologicalKrullDim_eq
      K gcoarse hdimAB
    letI : Algebra Bt.functionField Az.functionField :=
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap gcoarse).hom.toAlgebra
    exact RingHom.finite_algebraMap.mp hfin
  have hfinΩ : (letI : Algebra Bt.functionField At0.functionField :=
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap sV).hom.toAlgebra;
      Module.Finite Bt.functionField At0.functionField) := by
    haveI : IsIntegral At0 := hAt0int
    haveI : IsIntegral Bt := hBt
    have hfinGen : IsFinite (Limits.pullback.snd sV
        (Bt.fromSpecStalk (genericPoint Bt))) :=
      genericFibreFiniteOfEtaleChart T.1 Bt hBt jB hjB At0 hAt0int
        ((HodgeAtoms.schemeStackMap ιAt0).vcomp rAt) sV haAt0etale hsVmod
    haveI : IsFinite (Limits.pullback.snd sV
        (Bt.fromSpecStalk (genericPoint Bt))) := hfinGen
    haveI : IsDominant sV := hsVdom
    obtain ⟨w, hwAt0, hwBt⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := sV) (g := Bt.fromSpecStalk (genericPoint Bt)) xAt0
      (IsLocalRing.closedPoint Bt.functionField) (by
        show sV.base xAt0 =
          (Bt.fromSpecStalk (genericPoint Bt)).base
            (IsLocalRing.closedPoint Bt.functionField)
        rw [hsVgen, Scheme.fromSpecStalk_closedPoint])
    have hw : Limits.pullback.fst sV (Bt.fromSpecStalk (genericPoint Bt)) w =
        genericPoint At0 := hwAt0.trans hxAt0eq
    exact finiteDimensional_functionField_of_finite_generic_lift sV
      (Limits.pullback.snd sV (Bt.fromSpecStalk (genericPoint Bt)))
      (Limits.pullback.fst sV (Bt.fromSpecStalk (genericPoint Bt))) w hw
        Limits.pullback.condition
  have hsWgen : sW.base xCz0 = genericPoint Az := by
    classical
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points
        (ofAlgSpace (selectedCoarseDenseAffineOpen (StackOver.twoFibreProduct p g) Z.1).1.left)) :=
      dmFiniteTypeProperStacks.pointsTopology _
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points Z.1.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology _
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points (Z.1.W.toStackOver (StackOver.twoFibreProduct p g)).X) :=
      dmFiniteTypeProperStacks.pointsTopology _
    set chartCz0 := ((HodgeAtoms.schemeStackMap ιCz0).vcomp rCz) with hchartCz0def
    have hTprops : IsDeligneMumford (Z.1.W.toStackOver (StackOver.twoFibreProduct p g)).X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack (Z.1.W.toStackOver (StackOver.twoFibreProduct p g)) ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (Z.1.W.toStackOver (StackOver.twoFibreProduct p g)) :=
      ⟨(selectedCoarseDenseAffineOpen (StackOver.twoFibreProduct p g) Z.1).2.2.2.2.1,
        (selectedCoarseDenseAffineOpen (StackOver.twoFibreProduct p g) Z.1).2.2.2.2.2.1,
        (selectedCoarseDenseAffineOpen (StackOver.twoFibreProduct p g) Z.1).2.2.2.2.2.2.1⟩
    haveI : QuasiSober (StackPoints Z.1.W.toStack) :=
      stackPoints_quasiSober (Z.1.W.toStackOver (StackOver.twoFibreProduct p g)) hTprops
    set π : StackInGroupoids.Hom Z.1.W.toStack
        (ofAlgSpace (selectedCoarseDenseAffineOpen (StackOver.twoFibreProduct p g) Z.1).1.left) :=
      (selectedCoarseDenseAffineOpen (StackOver.twoFibreProduct p g) Z.1).2.1.left with hπdef
    set φ : StackInGroupoids.Hom (schemeStack Az)
        (ofAlgSpace (selectedCoarseDenseAffineOpen (StackOver.twoFibreProduct p g) Z.1).1.left) :=
      ofPresheafHom jA with hφdef
    obtain ⟨e, he⟩ := pointsAgreement_coarseOpenPointMap
      (selectedCoarseDenseAffineOpen (StackOver.twoFibreProduct p g) Z.1).1.left
    obtain ⟨ec, hec⟩ := coarseMap_pointsHomeomorph_overBase (Z.1.W.toStackOver (StackOver.twoFibreProduct p g))
      hTprops.1 hTprops.2.1 hTprops.2.2
      (selectedCoarseDenseAffineOpen (StackOver.twoFibreProduct p g) Z.1).1.left π
      (selectedCoarseDenseAffineOpen (StackOver.twoFibreProduct p g) Z.1).2.2.2.2.2.2.2.1
    have hstk : ∀ a : StackPoints Z.1.W.toStack, stackPointsMap π a = ec a := by
      intro a
      refine StackPoints.ind (fun r => ?_) a
      change stackPointsMap π (Quot.mk _ ⟨r.S, r.isSpecOfField, r.x⟩) =
        ec (Quot.mk _ ⟨r.S, r.isSpecOfField, r.x⟩)
      rw [stackPointsMap_mk, hec r]
    have hsp_surj : Function.Surjective (schemePoint Az) := by
      intro q
      obtain ⟨a, rfl⟩ := Points.exists_rep q
      obtain ⟨K, hK, ⟨e⟩⟩ := (IsSpecOfField.iff a.S).mp a.isSpecOfField
      letI : Field K := hK.toField
      let φ' : Spec K ⟶ Az := e.inv ≫ a.x
      let x : Az := φ' (IsLocalRing.closedPoint K)
      have hdesc := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K Az φ'
      let j : a.S ⟶ Spec (Az.residueField x) :=
        e.hom ≫ Spec.map (Az.descResidueField (Scheme.stalkClosedPointTo φ'))
      have hj : j ≫ Az.fromSpecResidueField x = a.x := by
        calc j ≫ Az.fromSpecResidueField x = e.hom ≫ φ' := by
              simp only [j, x, Category.assoc, hdesc]
          _ = a.x := by simp [φ']
      refine ⟨x, ?_⟩
      rw [schemePoint_eq]
      apply Points.sound
      exact ⟨a.S, a.isSpecOfField, j, 𝟙 a.S, by simpa using hj⟩
    have hsp_cont : Continuous (schemePoint Az) := by
      have h : Continuous (fun y => Points.map (𝟙 (yoneda.obj Az)) (schemePoint Az y)) :=
        continuous_iSup_rng (i := Az)
          (continuous_iSup_rng (i := 𝟙 (yoneda.obj Az)) continuous_coinduced_rng)
      simpa [pointsMap_id] using h
    have hgenAz : closure ({genericPoint Az} : Set Az) = Set.univ := by
      have h := genericPoint_spec (α := Az)
      simpa using h.closure_eq
    have hspgen : closure {schemePoint Az (genericPoint Az)} = Set.univ := by
      have h1 : schemePoint Az '' closure ({genericPoint Az} : Set Az)
          ⊆ closure {schemePoint Az (genericPoint Az)} := by
        have h := image_closure_subset_closure_image hsp_cont
          (s := ({genericPoint Az} : Set Az))
        simpa using h
      rw [hgenAz] at h1
      apply Set.eq_univ_of_forall
      intro q
      obtain ⟨x, hx⟩ := hsp_surj q
      exact h1 ⟨x, Set.mem_univ x, hx⟩
    set q0 : Points (selectedCoarseDenseAffineOpen (StackOver.twoFibreProduct p g) Z.1).1.left.obj :=
      Points.map jA (schemePoint Az (genericPoint Az)) with hq0def
    have hclq : closure {q0} = Set.univ := by
      have h2 : Points.map jA '' closure {schemePoint Az (genericPoint Az)}
          ⊆ closure {q0} := by
        have h := image_closure_subset_closure_image (pointsMap_continuous jA)
          (s := ({schemePoint Az (genericPoint Az)} : Set _))
        simpa [hq0def] using h
      rw [hspgen] at h2
      apply Set.Subset.antisymm (Set.subset_univ _)
      rw [← _hjAdense.closure_range]
      exact closure_minimal (by simpa using h2) isClosed_closure
    set ξ₀ : StackPoints Z.1.W.toStack := ec.symm (e q0) with hξdef
    have hcoarseξ : coarseOpenPointMap π ξ₀ = q0 := by
      apply EquivLike.injective e
      rw [he π ξ₀, hstk ξ₀]
      simp [hξdef]
    have hξ : closure ({ξ₀} : Set (StackPoints Z.1.W.toStack)) = Set.univ := by
      have h1 : closure ({e q0} : Set (dmFiniteTypeProperStacks.points
          (ofAlgSpace (selectedCoarseDenseAffineOpen (StackOver.twoFibreProduct p g) Z.1).1.left))) = Set.univ := by
        have h := e.image_closure {q0}
        rw [hclq] at h
        simpa [Set.image_univ, (EquivLike.surjective e).range_eq] using h.symm
      have h2 : ec '' closure ({ξ₀} : Set (StackPoints Z.1.W.toStack)) = Set.univ := by
        have h2' : ⇑ec '' closure ({ξ₀} : Set
            (dmFiniteTypeProperStacks.points (Z.1.W.toStackOver (StackOver.twoFibreProduct p g)).X)) = Set.univ := by
          rw [ec.image_closure]
          have h4 : ⇑ec '' ({ξ₀} : Set
              (dmFiniteTypeProperStacks.points (Z.1.W.toStackOver (StackOver.twoFibreProduct p g)).X))
            = {ec ξ₀} := Set.image_singleton
          have h3 : ec ξ₀ = e q0 := by simp [hξdef]
          rw [h4, h3]
          exact h1
        exact h2'
      apply Set.eq_univ_of_forall
      intro a
      have ha : ec a ∈ ec '' closure ({ξ₀} : Set (StackPoints Z.1.W.toStack)) := by
        rw [h2]; exact Set.mem_univ _
      obtain ⟨b, hb, hba⟩ := ha
      exact (EquivLike.injective ec hba ▸ hb)
    have hchartgen : closure ({StackPoints.ofScheme chartCz0 xCz0} :
        Set (StackPoints Z.1.W.toStack)) = Set.univ := by
      have hb0 := hbranch x0
      rw [hx0] at hb0
      obtain ⟨T₀, t₀, x₀, hxgen, hxeq⟩ := hb0
      have hpt : StackPoints.ofScheme
            chartCz0 xCz0 =
          StackPoints.ofScheme t₀ x₀ := by
        apply ClosedSubstack.pointsMap_injective Z.1.W
        have h1 : Z.1.W.pointsMap (StackPoints.ofScheme
              chartCz0 xCz0) =
            StackPoints.ofScheme
              (chartCz0.vcomp
                (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left) xCz0 := by
          rw [← ClosedSubstack.stackPointsMap_inclusionOver (StackOver.twoFibreProduct p g) Z.1.W]
          exact stackPointsMap_ofScheme_comp _ _ _
        have h2 : Z.1.W.pointsMap (StackPoints.ofScheme t₀ x₀) =
            StackPoints.ofScheme (t₀.vcomp (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left) x₀ := by
          rw [← ClosedSubstack.stackPointsMap_inclusionOver (StackOver.twoFibreProduct p g) Z.1.W]
          exact stackPointsMap_ofScheme_comp t₀ _ x₀
        rw [h1, h2]
        obtain ⟨Qz, hapexz, hfstz, hsndz⟩ := hsqCz
        let θz := (TwoCartesianSquareAt.mk Qz hapexz hfstz hsndz).comm
        letI : Category (Pseudofunctor.StrongTrans (schemeStack Cz0).toSchPseudofunctor
            (StackOver.twoFibreProduct p g).X.toSchPseudofunctor) :=
          Pseudofunctor.StrongTrans.homCategory
        have hmod : @Iso _ (Pseudofunctor.StrongTrans.homCategory
            (F := (schemeStack Cz0).toSchPseudofunctor) (G := (StackOver.twoFibreProduct p g).X.toSchPseudofunctor))
            (chartCz0.vcomp (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left)
            ((HodgeAtoms.schemeStackMap (ιCz0 ≫ ιCz)).vcomp rC) := by
          rw [schemeStackMap_comp_eq]
          exact Pseudofunctor.StrongTrans.associator _ _ _ ≪≫
            Bicategory.whiskerLeftIso _ θz ≪≫
            (Pseudofunctor.StrongTrans.associator _ _ _).symm
        exact (StackPoints.ofScheme_eq_of_modification hmod.hom.as xCz0).trans
          ((by
            rw [HodgeAtoms.schemeStackMap_def]
            exact StackPoints.ofScheme_precomp rC (ιCz0 ≫ ιCz) xCz0 :
            StackPoints.ofScheme
              ((HodgeAtoms.schemeStackMap (ιCz0 ≫ ιCz)).vcomp rC) xCz0 =
              StackPoints.ofScheme rC ((ιCz0 ≫ ιCz).base xCz0)).trans
          ((by rw [show (ιCz0 ≫ ιCz).base xCz0 = f.fiberι a x0 from hxCz0] :
            StackPoints.ofScheme rC ((ιCz0 ≫ ιCz).base xCz0) =
              StackPoints.ofScheme rC (f.fiberι a x0)).trans
          (by
            rw [← dmFiniteTypeProperStacks_pointOfScheme,
              ← dmFiniteTypeProperStacks_pointOfScheme]
            exact hxeq.symm :
            StackPoints.ofScheme rC (f.fiberι a x0) =
              StackPoints.ofScheme (t₀.vcomp (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left) x₀)))
      rw [hpt]
      exact hxgen
    have hchartξ : StackPoints.ofScheme
          chartCz0 xCz0 = ξ₀ :=
      rationalCycleBasisT0 (Z.1.W.toStackOver (StackOver.twoFibreProduct p g)) hTprops ξ₀
        (StackPoints.ofScheme chartCz0 xCz0)
        (hchartgen.trans hξ.symm)
    have hcoarse : coarseOpenPointMap π (StackPoints.ofScheme
          chartCz0 xCz0) =
        Points.map jA (schemePoint Az (genericPoint Az)) := by
      rw [hchartξ]
      exact hcoarseξ
    apply schemePoint_injective Az
    apply pointsMap_injective_of_presheaf_isOpenImmersion hjA
    rw [← coarseOpenPointMap_schemeStackMap_ofPresheafHom jA sW xCz0, ← hcoarse]
    refine e.toEquiv.injective ?_
    show e (coarseOpenPointMap φ (StackPoints.ofScheme (schemeStackMap sW) xCz0)) =
      e (coarseOpenPointMap π (StackPoints.ofScheme
        chartCz0 xCz0))
    rw [he φ, he π (StackPoints.ofScheme
      chartCz0 xCz0)]
    obtain ⟨hm⟩ := hsWmod
    have h1raw := StackPoints.ofScheme_eq_of_modification hm xCz0
    rw [stackPointsMap_ofScheme_comp, stackPointsMap_ofScheme_comp]
    have h2iso : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack Cz0).toSchPseudofunctor)
        (G := (ofAlgSpace (selectedCoarseDenseAffineOpen (StackOver.twoFibreProduct p g) Z.1).1.left).toSchPseudofunctor))
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sW ≫ jA))
        ((HodgeAtoms.schemeStackMap sW).vcomp φ) :=
      CategoryTheory.Pseudofunctor.ofPresheafMapComp (yoneda.map sW) jA
    have h2raw := (StackPoints.ofScheme_eq_of_modification
      (Y := ofAlgSpace (selectedCoarseDenseAffineOpen (StackOver.twoFibreProduct p g) Z.1).1.left)
      h2iso.hom.as xCz0).symm
    exact h2raw.trans h1raw.symm
  have hsWdom : IsDominant sW := by
    refine ⟨?_⟩
    intro y
    have hmem : genericPoint Az ∈ Set.range (⇑sW) := ⟨xCz0, hsWgen⟩
    have hclos : closure {genericPoint Az} = Set.univ := by
      have h := genericPoint_spec (α := Az)
      simpa using h.closure_eq
    have hy : y ∈ closure {genericPoint Az} := by
      rw [hclos]
      exact Set.mem_univ y
    exact closure_mono (Set.singleton_subset_iff.mpr hmem) hy
  have hcompat : sW ≫ gcoarse = fCz0 ≫ sV :=
    atlasZPartCoarseChartSquare sW gcoarse fCz0 sV
      (selectedCoarseDenseAffineOpen (StackOver.twoFibreProduct p g) Z.1).2.1.left
      (selectedCoarseDenseAffineOpen Y' T.1).2.1.left
      qT.left fcog.left.hom jA jB hgcomm hjB
      ιCz0 ιAt0 rCz rAt hπf hsWmod hsVmod hfCz0_iso
  have hR1 : (letI : Algebra Az.functionField ((Limits.pullback sW (Az.fromSpecStalk (genericPoint Az))).presheaf.obj (op ⊤)) :=
          ((Scheme.ΓSpecIso Az.functionField).inv ≫
            (Limits.pullback.snd sW (Az.fromSpecStalk (genericPoint Az))).appTop).hom.toAlgebra;
        Module.finrank Az.functionField ((Limits.pullback sW (Az.fromSpecStalk (genericPoint Az))).presheaf.obj (op ⊤))) *
      genericStabilizerOrder (StackOver.twoFibreProduct p g) Z.1 = m * t := by
    have hbr : IsSubstackGenericPointImage (StackOver.twoFibreProduct p g).X Z.1.W
        (dmFiniteTypeProperStacks.pointOfScheme (StackOver.twoFibreProduct p g).X C rC
          (f.fiberι a x0)) := by
      simpa [hx0] using hbranch x0
    obtain ⟨rZ, hrZiso, hrZgen⟩ :=
      atlasWeightedGenericLift Z.1 C (f.fiberι a x0) rC hbr
    have hdegCz : finitePointFiberDegree rCz rZ =
        finitePointFiberDegree rC
          ((HodgeAtoms.schemeStackMap (C.fromSpecResidueField (f.fiberι a x0))).vcomp rC) :=
      atlasZPartInverseImageChartDegree ιCz rCz
        ((Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left) rC hsqCz
        rZ (C.fromSpecResidueField (f.fiberι a x0)) hrZiso
    have hdegCz' : finitePointFiberDegree rCz rZ = m * t := hdegCz.trans (hdegree x0)
    have hne : finitePointFiberDegree rCz rZ ≠ 0 := by
      rw [hdegCz']
      exact (mul_pos hm ht).ne'
    obtain ⟨R, TR, eR, hfinR, -⟩ :=
      exists_nonempty_finite_fiber_of_ne_zero rCz rZ hne
    haveI : IsOpenImmersion ιCz0 := hιCz0
    obtain ⟨τH, hτ⟩ := atlasZPartSourceFactorsThroughOpenCover
      (StackOver.twoFibreProduct p g) Z.1.W ιCz rCz rC hsqCz rZ hrZgen R TR eR
      ιCz0 hCz0cover
    have hopen : finitePointFiberDegree ((HodgeAtoms.schemeStackMap ιCz0).vcomp rCz) rZ =
        finitePointFiberDegree rCz rZ :=
      atlasZPartOpenChartDegree_self ιCz0 rCz rZ R TR eR hfinR τH hτ
    have hgen : closure {StackPoints.ofScheme rZ (IsLocalRing.closedPoint _)} = Set.univ := by
      erw [← dmFiniteTypeProperStacks_pointOfScheme, ← dmFiniteTypeProperStacks_pointsTopology]
      exact hrZgen
    have hrank := genericChart_rank_mul_stabilizer (Y := Z.1) (U := Cz0) (A := Az) (s := sW)
      (a := (HodgeAtoms.schemeStackMap ιCz0).vcomp rCz) haCz0etale jA hjA _hjAdense hsWmod
      hCz0red hAz hsWdom (C.residueField (f.fiberι a x0)) rZ hgen
    rw [hopen, hdegCz'] at hrank
    exact hrank
  have hR2 : (letI : Algebra Bt.functionField ((Limits.pullback sV (Bt.fromSpecStalk (genericPoint Bt))).presheaf.obj (op ⊤)) :=
          ((Scheme.ΓSpecIso Bt.functionField).inv ≫
            (Limits.pullback.snd sV (Bt.fromSpecStalk (genericPoint Bt))).appTop).hom.toAlgebra;
        Module.finrank Bt.functionField ((Limits.pullback sV (Bt.fromSpecStalk (genericPoint Bt))).presheaf.obj (op ⊤))) *
      genericStabilizerOrder Y' T.1 = t := by
    have hdegAt : finitePointFiberDegree rAt rT =
        finitePointFiberDegree rA
          ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA) :=
      atlasZPartInverseImageChartDegree ιAt rAt ((T.1.W.inclusionOver Y').left) rA hsqAt
        rT (A.fromSpecResidueField a) hrTiso
    have hdegAt' : finitePointFiberDegree rAt rT = t := hdegAt.trans hAdeg
    have hne : finitePointFiberDegree rAt rT ≠ 0 := by
      rw [hdegAt']
      exact ne_of_gt ht
    obtain ⟨R, TR, eR, hfinR, -⟩ :=
      exists_nonempty_finite_fiber_of_ne_zero rAt rT hne
    haveI : AlgebraicGeometry.IsClosedImmersion ιAt := _hιAtclosed
    haveI : IsOpenImmersion ιAt0 := hιAt0
    obtain ⟨τH, hτ⟩ := (set_option backward.isDefEq.respectTransparency false in
      atlasZPartSourceFactorsThroughOpen Y' T.1.W ιAt rAt rA hsqAt rT a
        haonly hrTgen R TR eR ιAt0 xAt0 hxAt0)
    have hopen : finitePointFiberDegree ((HodgeAtoms.schemeStackMap ιAt0).vcomp rAt) rT =
        finitePointFiberDegree rAt rT :=
      atlasZPartOpenChartDegree_self ιAt0 rAt rT R TR eR hfinR τH hτ
    have hgen : closure {StackPoints.ofScheme rT (IsLocalRing.closedPoint (A.residueField a))} =
        Set.univ := by
      erw [← dmFiniteTypeProperStacks_pointOfScheme, ← dmFiniteTypeProperStacks_pointsTopology]
      exact hrTgen
    have hrank := genericChart_rank_mul_stabilizer (Y := T.1) (U := At0) (A := Bt) (s := sV)
      (a := (HodgeAtoms.schemeStackMap ιAt0).vcomp rAt) haAt0etale jB hjB _hjBdense hsVmod
      hAt0red hBt hsVdom (A.residueField a) rT hgen
    rw [hopen, hdegAt'] at hrank
    exact hrank
  have hSeq : (letI : Algebra At0.functionField ((Limits.pullback fCz0 (At0.fromSpecStalk (genericPoint At0))).presheaf.obj (op ⊤)) :=
          ((Scheme.ΓSpecIso At0.functionField).inv ≫
            (Limits.pullback.snd fCz0 (At0.fromSpecStalk (genericPoint At0))).appTop).hom.toAlgebra;
        Module.finrank At0.functionField ((Limits.pullback fCz0 (At0.fromSpecStalk (genericPoint At0))).presheaf.obj (op ⊤))) =
      ∑ x : f.fiber a, if branch x = Z then
        (f.fiberToSpecResidueField a).residueDegree x else 0 := by
    exact atlasZPartGenericFibreFinrankSum (K := K) (X := X) (Y := Y) (Y' := Y') (hX := hX) (hY := hY) (hY' := hY') (p := p) (hp := hp) (g := g) (hg := hg) (g' := g') (hg'proj := hg'proj) (hg' := hg') (hX' := hX') (hp' := hp') (k := k) (l := l) (W := W) (T := T) (V := V) (hV := hV) (hT := hT) (q := q) (hqfac := hqfac) (U_W := U_W) (U_V := U_V) (h := h) (hf := hf) (hfl := hfl) (e := e) (aW := aW) (aV := aV) (hred := hred) (hint := hint) (hgenV := hgenV) (hgenW := hgenW) (haV := haV) (haW := haW) (hcommUW := by assumption) (hdegW := hdegW) (h0e := h0e) (H := H) (aH := aH) (ρ := ρ) (m := m) (hm := hm) (haH := haH) (hdegH := hdegH) (hρ := hρ) (hfull := hfull) (eV := eV) (h0eV := h0eV) (he := he) (hdegV := hdegV) (A := A) (C := C) (a := a) (f := f) (hfA := hfA) (hflA := hflA) (branch := branch) (hF := hF) (rA := rA) (rC := rC) (b := b) (φ := φ) (ψ := ψ) (t := t) (pA := pA) (pC := pC) (ht := ht) (hpA := hpA) (hpC := hpC) (hrA := hrA) (hrC := hrC) (hagen := hagen) (haonly := haonly) (hUgen := hUgen) (hφ := hφ) (hfullA := hfullA) (hφa := hφa) (hpull := hpull) (hbgen := hbgen) (hψgen := hψgen) (hψW := hψW) (hrCiso := hrCiso) (hrAiso := hrAiso) (ha := ha) (hbranch := hbranch) (hcomm := hcomm) (hrCcoh := hrCcoh) (hdegree := hdegree) (hAdeg := hAdeg) (Z := Z) (fZ := fZ) (hfZ := hfZ) (x0 := x0) (hx0 := hx0) (qT := qT) (hqTproper := hqTproper) (hqTdense := hqTdense) (hqTcomm := ⟨i1⟩) (d := d) (hd := hd) (rT := rT) (hrTiso := hrTiso) (hrTgen := hrTgen) (Cz := Cz) (ιCz := ιCz) (rCz := rCz) (hsqCz := hsqCz) (hιCzclosed := _hιCzclosed) (At := At) (ιAt := ιAt) (hιAtclosed := _hιAtclosed) (fCz := fCz) (hfCz_eq := hfCz_eq) (At0 := At0) (ιAt0 := ιAt0) (hιAt0 := hιAt0) (xAt0 := xAt0) (hxAt0 := hxAt0) (hAt0int := hAt0int) (hxAt0eq := hxAt0eq) (Cz0 := Cz0) (ιCz0 := ιCz0) (hιCz0 := hιCz0) (fCz0 := fCz0) (hfCz0_eq := hfCz0_eq) (hCz0cover := hCz0cover)
  have htower := atlasZPartTowerAlgebra Cz0 At0 Az Bt fCz0 sW sV gcoarse
    hAt0int hAz hBt hfCz0dom hsWdom hsVdom hgcoarse hfinAz hfinΩ hcompat
    (genericStabilizerOrder (StackOver.twoFibreProduct p g) Z.1)
    (genericStabilizerOrder Y' T.1) m t
    (∑ x : f.fiber a, if branch x = Z then
      (f.fiberToSpecResidueField a).residueDegree x else 0)
    d' hm ht hR1 hR2 hSeq hdeq
  obtain ⟨RZ, j, πZ, hj, hπZeq, hπZfin, hpts, hsurj, hresdeg, hlen1⟩ :=
    atlasChartZPartClosedRep a f hfA branch Z
  obtain ⟨Jf, ιJf, rJf, hjf, hsqJf⟩ :=
    closedSubstackInverseImageSchemeRep Z.1.W (f.fiber a)
      ((HodgeAtoms.schemeStackMap (f.fiberι a)).vcomp rC)
  obtain ⟨hqiso⟩ := hqfac
  obtain ⟨Rrep, erep, hrepEq⟩ := atlasZPartHChartJfRep hX hY hY' p hp g hg g'
    hg'proj hg' hX' hp' k l W T V hV hT q ⟨hqiso⟩ U_W U_V h hf hfl e aW aV hred
    hint hgenV hgenW haV haW (by assumption) hdegW h0e H aH ρ m hm haH hdegH hρ
    hfull eV h0eV he hdegV A C a f hfA hflA branch hF rA rC b φ ψ t pA pC ht hpA
    hpC hrA hrC hagen haonly hUgen hφ hfullA hφa hpull hbgen hψgen hψW hrCiso
    hrAiso ha hbranch hcomm hrCcoh hdegree hAdeg Z fZ hfZ x0 hx0 qT hqTproper hqTdense ⟨i1⟩ rT hrTiso
    hrTgen RZ j πZ hj hπZeq hπZfin hpts hsurj hresdeg hlen1 Jf ιJf hjf rJf hsqJf
  have hpulled : finitePointFiberDegree
        (show StackInGroupoids.Hom (twoFibreProductStack fZ aH) T.1.W.toStack from
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fZ aH).vcomp qT.left) rT =
      πZ.finrank (IsLocalRing.closedPoint (A.residueField a)) := by
    haveI : IsFinite (ιJf ≫ (f.fiberToSpecResidueField a)) := by
      haveI : AlgebraicGeometry.IsClosedImmersion ιJf := hjf
      haveI : IsFinite ιJf := inferInstance
      haveI : IsFinite (f.fiberToSpecResidueField a) :=
        Stacks.AlgebraicGeometry.isFinite_fiberToSpecResidueField f a
      infer_instance
    have hfinrep : IsFinite (yoneda.preimage (erep.hom ≫ Rrep.toBase)) := by
      rw [hrepEq]; infer_instance
    rw [finitePointFiberDegree_eq_of_finiteSpaceRep _ rT Rrep Jf erep hfinrep, hrepEq]
    exact (atlasZPartJfFinrankEq hX hY hY' p hp g hg g' hg'proj hg' hX' hp'
      k l W T V hV hT q ⟨hqiso⟩ U_W U_V h hf hfl e aW aV hred hint hgenV hgenW
      haV haW (by assumption) hdegW h0e H aH ρ m hm haH hdegH hρ hfull eV h0eV he
      hdegV A C a f hfA hflA branch hF rA rC b φ ψ t pA pC ht hpA hpC hrA hrC
      hagen haonly hUgen hφ hfullA hφa hpull hbgen hψgen hψW hrCiso hrAiso ha
      hbranch hcomm Z fZ hfZ x0 hx0 qT hqTproper hqTdense ⟨i1⟩ rT
      hrTiso hrTgen RZ j πZ hj hπZeq hπZfin hpts hsurj hresdeg hlen1 Jf ιJf hjf
      rJf hsqJf)
  have hfinRZ : πZ.finrank (IsLocalRing.closedPoint (A.residueField a)) =
      ∑ x : f.fiber a, if branch x = Z then
        (f.fiberToSpecResidueField a).residueDegree x else 0 := by
    haveI : IsFinite (f.fiberToSpecResidueField a) :=
      Stacks.AlgebraicGeometry.isFinite_fiberToSpecResidueField f a
    haveI : AlgebraicGeometry.IsClosedImmersion j := hj
    have e2 := @Scheme.Hom.finrank_eq_finsum_of_isClosedImmersion _ _ RZ (f.fiber a) _
      πZ hπZfin j hj (f.fiberToSpecResidueField a) hresdeg
      (IsLocalRing.closedPoint (A.residueField a))
    rw [e2]
    rw [finsum_eq_sum_of_fintype]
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
  rw [hd'eq] at htower
  rw [hpulled, hfinRZ]
  exact htower

end HodgeAtoms.Stack
