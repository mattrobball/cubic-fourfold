module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks

import Mathlib.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.lift_field_point
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.map_ofObj
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.finite_presheaf_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.normalization_lift
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comm_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_local_orders_lift_g_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_local_orders_lift_g_theta_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_local_orders_lift_g_theta_of_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_reduced_image_representable.representation_finite.representation_finite_transport.sup_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The descent identification for the scheme lift over an atlas: two lifts of the same map to
`W` from an integral normal scheme to the normalization source of `ν` agree, because they agree
on the dense open pullback of the birational open of `ν` (where `ν` is an isomorphism) and the
source of `ν` is separated over `W` (the diagonal of the finite morphism `ν` is a closed
immersion, so the equalizer of the two lifts is a closed subscheme containing a dense open of a
reduced scheme). This gives `θ`, natural in the test scheme, with its cocycle condition, and
compatible with the map to `W` through `fZ`. -/
@[blueprint "flat_pullback_normalized_divisor_local_orders_lift_g_theta"]
theorem flat_pullback_normalized_divisor_local_orders_lift_g_theta
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack Y)
    (ν : normalizationDatum Y W)
    (Z : IntegralClosedSubstack X)
    (N : normalizationDatum X Z)
    (f : StackOver.Hom X Y)
    (fZ : StackOver.Hom (Z.W.toStackOver X) (W.W.toStackOver Y))
    (hfZmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (fZ.left.vcomp (ClosedSubstack.inclusionOver Y W.W).left)
      ((ClosedSubstack.inclusionOver X Z.W).left.vcomp f.left)))
    (A : SmoothAtlas N.source.X.toSchPseudofunctor)
    (hUnormal : IsNormalScheme A.U) (hUloc : IsLocallyNoetherian A.U)
    (ψ : (schemeStack A.U).toSchPseudofunctor.StrongTrans
      (ν.sourceWhole.W.toStackOver ν.source).X.toSchPseudofunctor)
    (hψW : Nonempty (((ψ ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) ≫
        ν.nu.left : (schemeStack A.U).toSchPseudofunctor ⟶
          (W.W.toStackOver Y).X.toSchPseudofunctor) ≅
      (A.map ≫ N.nu.left ≫ fZ.left)))
    (hgen : ∀ η : genericPoints A.U,
      StackPoints.ofScheme (A.map ≫ N.nu.left ≫ fZ.left) η.val ∈
        Set.range (Classical.choose (points_map_continuous (Y := W.W.toStack)
          ν.birationalOpenMap.left)))
    (κ : (((ψ ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) ≫ ν.nu.left) ≫
        (ClosedSubstack.inclusionOver Y W.W).left :
        (schemeStack A.U).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
      (A.map ≫ N.nu.left ≫ (ClosedSubstack.inclusionOver X Z.W).left ≫ f.left)) :
    ∃ θ : ∀ {T : Scheme.{u}}
        {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))},
        ((A.map.app (.mk (op T))).toFunctor.obj a ≅
          (A.map.app (.mk (op T))).toFunctor.obj b) →
        ((ψ.app (.mk (op T))).toFunctor.obj a ≅
          (ψ.app (.mk (op T))).toFunctor.obj b),
      (∀ {T' T : Scheme.{u}} (g : T' ⟶ T)
        {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
        (e : (A.map.app (.mk (op T))).toFunctor.obj a ≅
          (A.map.app (.mk (op T))).toFunctor.obj b),
        ((Cat.Hom.toNatIso (ψ.naturality g.op.toLoc)).app a).hom ≫
          (((ν.sourceWhole.W.toStackOver ν.source).X.toSchPseudofunctor.map
            g.op.toLoc).toFunctor.map (θ e).hom) =
        (θ ((Cat.Hom.toNatIso (A.map.naturality g.op.toLoc)).app a ≪≫
          ((N.source.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.mapIso e) ≪≫
          ((Cat.Hom.toNatIso (A.map.naturality g.op.toLoc)).app b).symm)).hom ≫
          ((Cat.Hom.toNatIso (ψ.naturality g.op.toLoc)).app b).hom) ∧
      (∀ {T : Scheme.{u}}
        {a b c : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
        (e₁ : (A.map.app (.mk (op T))).toFunctor.obj a ≅
          (A.map.app (.mk (op T))).toFunctor.obj b)
        (e₂ : (A.map.app (.mk (op T))).toFunctor.obj b ≅
          (A.map.app (.mk (op T))).toFunctor.obj c),
        θ (e₁ ≪≫ e₂) = θ e₁ ≪≫ θ e₂) ∧
      (∀ {T : Scheme.{u}}
        {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
        (e : (A.map.app (.mk (op T))).toFunctor.obj a ≅
          (A.map.app (.mk (op T))).toFunctor.obj b),
        ((((ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left ≫ ν.nu.left ≫
            (ClosedSubstack.inclusionOver Y W.W).left).app (.mk (op T))).toFunctor.mapIso
            (θ e)).hom ≫ (κ.hom.as.app (.mk (op T))).toNatTrans.app b =
          (κ.hom.as.app (.mk (op T))).toNatTrans.app a ≫
            (((N.nu.left ≫ (ClosedSubstack.inclusionOver X Z.W).left ≫
              f.left).app (.mk (op T))).toFunctor.mapIso e).hom) := by
  exact flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique
    K W ν Z N f fZ hfZmod A hUnormal hUloc ψ hψW hgen κ
    (fun {B} _ _ _ {X} {W} ν S _ _ qM hgen Φ₁ Φ₂ α₁ α₂ =>
      flat_pullback_normalized_divisor_local_orders_lift_g_theta_unique ν S qM hgen Φ₁ Φ₂ α₁ α₂)

end HodgeAtoms.Stack
