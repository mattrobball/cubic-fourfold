module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.liftOver
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_scheme_test_exists
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stack_base_change_locally_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.groupoid
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_reduced_image_representable.representation_finite.representation_finite_transport.sup_fully_faithful

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The lift of the closed-preimage atlas cone to the base change
`(Z' ×_{V'} U_V) ×_{X ×_Y U_V} Ws` is a fibrewise equivalence. Here, in universe `u`,
`X Y Z' V'` are pseudofunctors on schemes, `Ws As U_V` are schemes, and
`ff : X ⟶ Y`, `tt : S(U_V) ⟶ Y`, `inclZ : Z' ⟶ X`, `inclV : V' ⟶ Y`,
`liftZV : Z' ⟶ V'`, `pV : S(U_V) ⟶ V'`, `pW : S(Ws) ⟶ twoFiberProduct ff tt`,
`pX : S(Ws) ⟶ X` and `sSM : S(As) ⟶ S(Ws)` are strong transformations, where `S(T)` is
the scheme stack of `T` as a pseudofunctor. With `aZ = eA.hom ≫ fst_{inclZ,pX}` and
`bU = (sSM ≫ pW) ≫ snd_{ff,tt}`, `qA` is the lift of `aZ`, `bU` and `e_q` to
`twoFiberProduct liftZV pV`, `hjq : qA ≫ jmap ≅ sSM ≫ pW` is the pasted comparison with
`jmap` the lift defined in the node statement, `hjq_fst` and `hjq_snd` are its two
projection-component equations, and the conclusion is that at every test scheme `b` the
fibre functor of the lift `lift_Q` to `twoFiberProduct jmap pW` assembled from
`eA.inv ≫ qA`, `snd_{inclZ,pX}` and the pasted cell `e_Q` built from `hjq`,
`heAiso.symm` and `eA.counit` is an equivalence, given that `inclZ` and `inclV` are
fibrewise fully faithful. The full list of pasted 2-cell definitions is in the node
statement for `flat_inverse_image_fibre_qa_lift_equiv`. -/
@[blueprint "flat_inverse_image_fibre_qa_lift_equiv"]
theorem flatInverseImageQaLiftEquiv {X Y Z' V' : SchPseudofunctor.{u}} {Ws As U_V : Scheme.{u}}
    (ff : X ⟶ Y) (tt : (schemeStack U_V).toSchPseudofunctor ⟶ Y)
    (inclZ : Z' ⟶ X) (inclV : V' ⟶ Y) (liftZV : Z' ⟶ V')
    (pV : (schemeStack U_V).toSchPseudofunctor ⟶ V')
    (htt : tt = pV ≫ inclV) (hfac : liftZV ≫ inclV = inclZ ≫ ff)
    (pW : (schemeStack Ws).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} ff tt)
    (pX : (schemeStack Ws).toSchPseudofunctor ⟶ X)
    (hpX : pX = pW ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ff tt)
    (sSM : (schemeStack As).toSchPseudofunctor ⟶ (schemeStack Ws).toSchPseudofunctor)
    (eA : Bicategory.Equivalence (schemeStack As).toSchPseudofunctor
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} inclZ pX))
    (heAiso : eA.hom ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} inclZ pX ≅
      sSM)
    (e_q : (eA.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} inclZ pX) ≫ liftZV ≅
      ((sSM ≫ pW) ≫
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ff tt) ≫ pV)
    (η : ((eA.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} inclZ pX) ≫ liftZV) ≫ inclV ≅
      (((sSM ≫ pW) ≫
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ff tt) ≫ pV) ≫ inclV)
    (heq : e_q.hom ▷ inclV = η.hom)
    (hηdef : η = (α_ (eA.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} inclZ pX)
        liftZV inclV) ≪≫
      Bicategory.whiskerLeftIso (eA.hom ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} inclZ pX) (eqToIso hfac) ≪≫
      (α_ (eA.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} inclZ pX) inclZ ff).symm ≪≫
      Bicategory.whiskerRightIso
        ((eqToIso (congrArg (· ≫ inclZ)
            (Eq.refl (eA.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} inclZ pX)))) ≪≫
          (α_ eA.hom (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} inclZ pX) inclZ) ≪≫
          Bicategory.whiskerLeftIso eA.hom (TauCeti.Stack.twoFiberProduct.iso inclZ pX) ≪≫
          (α_ eA.hom (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} inclZ pX) pX).symm) ff ≪≫
      Bicategory.whiskerRightIso (Bicategory.whiskerRightIso heAiso pX) ff ≪≫
      Bicategory.whiskerRightIso
        (Bicategory.whiskerLeftIso (sSM) (eqToIso hpX)) ff ≪≫
        (α_ (sSM)
          (pW ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ff tt) ff) ≪≫
        Bicategory.whiskerLeftIso (sSM)
          (α_ pW (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ff tt) ff) ≪≫
        Bicategory.whiskerLeftIso (sSM)
          (Bicategory.whiskerLeftIso pW (TauCeti.Stack.twoFiberProduct.iso ff tt)) ≪≫
        (α_ (sSM) pW
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ff tt ≫ tt)).symm ≪≫
        (α_ ((sSM) ≫ pW)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ff tt) tt).symm ≪≫
        (eqToIso (congrArg (· ≫ tt)
          (Eq.refl ((sSM ≫ pW) ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ff tt)))) ≪≫
      Bicategory.whiskerLeftIso
        ((sSM ≫ pW) ≫
          TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ff tt) (eqToIso htt) ≪≫
      (α_ ((sSM ≫ pW) ≫
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ff tt) pV inclV).symm)
    (hinclZ : ∀ b : Scheme.{u}ᵒᵖ, ((inclZ.app ⟨b⟩).toFunctor).FullyFaithful)
    (hinclV : ∀ b : Scheme.{u}ᵒᵖ, ((inclV.app ⟨b⟩).toFunctor).FullyFaithful)
    (hjq : (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} liftZV pV
        (eA.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} inclZ pX)
        ((sSM ≫ pW) ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ff tt) e_q) ≫
      (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} ff tt
        ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} liftZV pV) ≫ inclZ)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} liftZV pV)
        ((α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} liftZV pV) inclZ ff) ≪≫
          Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} liftZV pV)
            (eqToIso hfac.symm) ≪≫
          (α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} liftZV pV) liftZV inclV).symm ≪≫
          Bicategory.whiskerRightIso (TauCeti.Stack.twoFiberProduct.iso liftZV pV) inclV ≪≫
          (α_ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} liftZV pV) pV inclV) ≪≫
          Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} liftZV pV)
            (eqToIso htt.symm))) ≅ sSM ≫ pW)
    (hjq_fst : hjq.hom ▷ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ff tt =
      ((α_ (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} liftZV pV
            (eA.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} inclZ pX)
            ((sSM ≫ pW) ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ff tt) e_q)
          (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} ff tt
            ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} liftZV pV) ≫ inclZ)
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} liftZV pV)
            ((α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} liftZV pV) inclZ ff) ≪≫
              Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} liftZV pV)
                (eqToIso hfac.symm) ≪≫
              (α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} liftZV pV) liftZV inclV).symm ≪≫
              Bicategory.whiskerRightIso (TauCeti.Stack.twoFiberProduct.iso liftZV pV) inclV ≪≫
              (α_ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} liftZV pV) pV inclV) ≪≫
              Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} liftZV pV)
                (eqToIso htt.symm)))
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ff tt)) ≪≫
        Bicategory.whiskerLeftIso
          (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} liftZV pV
            (eA.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} inclZ pX)
            ((sSM ≫ pW) ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ff tt) e_q)
          (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} ff tt
            ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} liftZV pV) ≫ inclZ)
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} liftZV pV)
            ((α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} liftZV pV) inclZ ff) ≪≫
              Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} liftZV pV)
                (eqToIso hfac.symm) ≪≫
              (α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} liftZV pV) liftZV inclV).symm ≪≫
              Bicategory.whiskerRightIso (TauCeti.Stack.twoFiberProduct.iso liftZV pV) inclV ≪≫
              (α_ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} liftZV pV) pV inclV) ≪≫
              Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} liftZV pV)
                (eqToIso htt.symm))) ≪≫
        (α_ (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} liftZV pV
            (eA.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} inclZ pX)
            ((sSM ≫ pW) ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ff tt) e_q)
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} liftZV pV) inclZ).symm ≪≫
        Bicategory.whiskerRightIso
          (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} liftZV pV
            (eA.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} inclZ pX)
            ((sSM ≫ pW) ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ff tt) e_q) inclZ ≪≫
        (((α_ eA.hom (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} inclZ pX) inclZ) ≪≫
            Bicategory.whiskerLeftIso eA.hom (TauCeti.Stack.twoFiberProduct.iso inclZ pX) ≪≫
            (α_ eA.hom (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} inclZ pX) pX).symm) ≪≫
          Bicategory.whiskerRightIso heAiso pX) ≪≫
        Bicategory.whiskerLeftIso sSM (eqToIso hpX) ≪≫
        (α_ sSM pW (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ff tt)).symm).hom)
    (hjq_snd : hjq.hom ▷ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ff tt =
      ((α_ (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} liftZV pV
            (eA.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} inclZ pX)
            ((sSM ≫ pW) ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ff tt) e_q)
          (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} ff tt
            ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} liftZV pV) ≫ inclZ)
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} liftZV pV)
            ((α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} liftZV pV) inclZ ff) ≪≫
              Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} liftZV pV)
                (eqToIso hfac.symm) ≪≫
              (α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} liftZV pV) liftZV inclV).symm ≪≫
              Bicategory.whiskerRightIso (TauCeti.Stack.twoFiberProduct.iso liftZV pV) inclV ≪≫
              (α_ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} liftZV pV) pV inclV) ≪≫
              Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} liftZV pV)
                (eqToIso htt.symm)))
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ff tt)) ≪≫
        Bicategory.whiskerLeftIso
          (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} liftZV pV
            (eA.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} inclZ pX)
            ((sSM ≫ pW) ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ff tt) e_q)
          (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} ff tt
            ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} liftZV pV) ≫ inclZ)
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} liftZV pV)
            ((α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} liftZV pV) inclZ ff) ≪≫
              Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} liftZV pV)
                (eqToIso hfac.symm) ≪≫
              (α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} liftZV pV) liftZV inclV).symm ≪≫
              Bicategory.whiskerRightIso (TauCeti.Stack.twoFiberProduct.iso liftZV pV) inclV ≪≫
              (α_ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} liftZV pV) pV inclV) ≪≫
              Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} liftZV pV)
                (eqToIso htt.symm))) ≪≫
        TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} liftZV pV
          (eA.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} inclZ pX)
          ((sSM ≫ pW) ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ff tt) e_q).hom) :
    ∀ b : Scheme.{u}ᵒᵖ,
      ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} ff tt
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} liftZV pV) ≫ inclZ)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} liftZV pV)
          ((α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} liftZV pV) inclZ ff) ≪≫
            Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} liftZV pV)
              (eqToIso hfac.symm) ≪≫
            (α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} liftZV pV) liftZV inclV).symm ≪≫
            Bicategory.whiskerRightIso (TauCeti.Stack.twoFiberProduct.iso liftZV pV) inclV ≪≫
            (α_ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} liftZV pV) pV inclV) ≪≫
            Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} liftZV pV)
              (eqToIso htt.symm)))
        pW
        (eA.inv ≫ TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} liftZV pV
          (eA.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} inclZ pX)
          ((sSM ≫ pW) ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ff tt) e_q)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} inclZ pX)
        ((α_ eA.inv
            (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} liftZV pV
              (eA.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} inclZ pX)
              ((sSM ≫ pW) ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ff tt) e_q)
            (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} ff tt
              ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} liftZV pV) ≫ inclZ)
              (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} liftZV pV)
              ((α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} liftZV pV) inclZ ff) ≪≫
                Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} liftZV pV)
                  (eqToIso hfac.symm) ≪≫
                (α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} liftZV pV) liftZV inclV).symm ≪≫
                Bicategory.whiskerRightIso (TauCeti.Stack.twoFiberProduct.iso liftZV pV) inclV ≪≫
                (α_ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} liftZV pV) pV inclV) ≪≫
                Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} liftZV pV)
                  (eqToIso htt.symm)))) ≪≫
          Bicategory.whiskerLeftIso eA.inv hjq ≪≫
          (α_ eA.inv sSM pW).symm ≪≫
          Bicategory.whiskerRightIso
            (Bicategory.whiskerLeftIso eA.inv heAiso.symm ≪≫
              (α_ eA.inv eA.hom
                (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} inclZ pX)).symm ≪≫
              Bicategory.whiskerRightIso eA.counit
                (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} inclZ pX) ≪≫
              Bicategory.leftUnitor
                (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} inclZ pX)) pW)).app ⟨b⟩).toFunctor.IsEquivalence := by
  intro b
  subst htt
  subst hpX
  subst hηdef
  rw [TauCeti.Stack.twoFiberProduct.lift_app_toFunctor]
  let iZ := (inclZ.app ⟨b⟩).toFunctor
  let iV := (inclV.app ⟨b⟩).toFunctor
  let fb := (ff.app ⟨b⟩).toFunctor
  let lz := (liftZV.app ⟨b⟩).toFunctor
  let pv := (pV.app ⟨b⟩).toFunctor
  let pWb := (pW.app ⟨b⟩).toFunctor
  let sSMb := (sSM.app ⟨b⟩).toFunctor
  let eAh := (eA.hom.app ⟨b⟩).toFunctor
  let eAi := (eA.inv.app ⟨b⟩).toFunctor
  have hfacb : lz ⋙ iV = iZ ⋙ fb := by
    have h := congrArg (fun η => (η.app ⟨b⟩).toFunctor) hfac
    simpa [Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor, lz, iV, iZ, fb] using h
  let fstZV := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} liftZV pV
  let sndZV := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} liftZV pV
  let jmap := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} ff (pV ≫ inclV)
      (fstZV ≫ inclZ) sndZV
      ((α_ fstZV inclZ ff) ≪≫
        Bicategory.whiskerLeftIso fstZV (eqToIso hfac.symm) ≪≫
        (α_ fstZV liftZV inclV).symm ≪≫
        Bicategory.whiskerRightIso (TauCeti.Stack.twoFiberProduct.iso liftZV pV) inclV ≪≫
        (α_ sndZV pV inclV) ≪≫
        Bicategory.whiskerLeftIso sndZV (eqToIso rfl))
  let fstIX := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} inclZ
      (pW ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ff (pV ≫ inclV))
  let sndIX := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} inclZ
      (pW ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ff (pV ≫ inclV))
  let qA := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} liftZV pV
      (eA.hom ≫ fstIX) ((sSM ≫ pW) ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ff (pV ≫ inclV))
      e_q
  let eQ :=
      (α_ eA.inv qA jmap) ≪≫
        Bicategory.whiskerLeftIso eA.inv hjq ≪≫
        (α_ eA.inv sSM pW).symm ≪≫
        Bicategory.whiskerRightIso
          (Bicategory.whiskerLeftIso eA.inv heAiso.symm ≪≫
            (α_ eA.inv eA.hom sndIX).symm ≪≫
            Bicategory.whiskerRightIso eA.counit sndIX ≪≫
            Bicategory.leftUnitor sndIX) pW
  let L := TauCeti.Stack.twoFiberProduct.liftApp.{u + 1, u} jmap pW (eA.inv ≫ qA) sndIX eQ ⟨b⟩
  change L.IsEquivalence
  let ε (q : (TauCeti.Stack.twoFiberProduct.{u + 1, u} inclZ
      (pW ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ff (pV ≫ inclV))).obj ⟨b⟩) :
      eAh.obj (eAi.obj q) ≅ q :=
    { hom := (eA.counit.hom.as.app ⟨b⟩).toNatTrans.app q
      inv := (eA.counit.inv.as.app ⟨b⟩).toNatTrans.app q
      hom_inv_id := congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app q) eA.counit.hom_inv_id
      inv_hom_id := congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app q) eA.counit.inv_hom_id }
  have hε_nat : ∀ {q q' : (TauCeti.Stack.twoFiberProduct.{u + 1, u} inclZ
      (pW ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ff (pV ≫ inclV))).obj ⟨b⟩}
      (φ : q ⟶ q'), eAh.map (eAi.map φ) ≫ (ε q').hom = (ε q).hom ≫ φ :=
    fun φ => (eA.counit.hom.as.app ⟨b⟩).toNatTrans.naturality φ
  let θ (a : (schemeStack As).toSchPseudofunctor.obj ⟨b⟩) :
      (eAh.obj a).snd ≅ sSMb.obj a :=
    { hom := (heAiso.hom.as.app ⟨b⟩).toNatTrans.app a
      inv := (heAiso.inv.as.app ⟨b⟩).toNatTrans.app a
      hom_inv_id := congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app a) heAiso.hom_inv_id
      inv_hom_id := congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app a) heAiso.inv_hom_id }
  have hθ_hom_inv : ∀ a, (θ a).hom ≫ (θ a).inv = 𝟙 _ := fun a => (θ a).hom_inv_id
  have heQ_eq : ∀ q, (L.obj q).iso.hom =
      (hjq.hom.as.app ⟨b⟩).toNatTrans.app (eAi.obj q) ≫
        pWb.map ((θ (eAi.obj q)).inv ≫ (ε q).hom.snd) := by
    intro q
    change 𝟙 _ ≫ (hjq.hom.as.app ⟨b⟩).toNatTrans.app (eAi.obj q) ≫ 𝟙 _ ≫
        pWb.map ((θ (eAi.obj q)).inv ≫ 𝟙 _ ≫ (ε q).hom.snd ≫ 𝟙 _) = _
    simp only [Category.id_comp, Category.comp_id]
  have hejq_fst : ∀ a, ((hjq.hom.as.app ⟨b⟩).toNatTrans.app a).fst =
      (eAh.obj a).iso.hom ≫ (pWb.map (θ a).hom).fst := by
    intro a
    have h := congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app a) hjq_fst
    change ((hjq.hom.as.app ⟨b⟩).toNatTrans.app a).fst =
        𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ iZ.map (𝟙 _) ≫
          (((𝟙 _ ≫ (eAh.obj a).iso.hom ≫ 𝟙 _) ≫ (pWb.map (θ a).hom).fst) ≫ 𝟙 _ ≫ 𝟙 _) at h
    simpa only [iZ.map_id, Category.id_comp, Category.comp_id] using h
  have hejq_snd : ∀ a, ((hjq.hom.as.app ⟨b⟩).toNatTrans.app a).snd = 𝟙 _ := by
    intro a
    have h := congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app a) hjq_snd
    change ((hjq.hom.as.app ⟨b⟩).toNatTrans.app a).snd = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ at h
    simpa only [Category.id_comp] using h
  have heQ_fst : ∀ q, (L.obj q).iso.hom.fst = iZ.map (ε q).hom.fst ≫ q.iso.hom := by
    intro q
    rw [congrArg Limits.CategoricalPullback.Hom.fst (heQ_eq q), Limits.CategoricalPullback.comp_fst,
      hejq_fst, pWb.map_comp, Limits.CategoricalPullback.comp_fst]
    simp only [Category.assoc]
    rw [← Category.assoc (pWb.map (θ (eAi.obj q)).hom).fst, ← Limits.CategoricalPullback.comp_fst,
      ← pWb.map_comp, hθ_hom_inv, pWb.map_id, Limits.CategoricalPullback.id_fst, Category.id_comp]
    exact (ε q).hom.w.symm
  have heQ_snd : ∀ q, (L.obj q).iso.hom.snd =
      (pWb.map ((θ (eAi.obj q)).inv ≫ (ε q).hom.snd)).snd := by
    intro q
    rw [congrArg Limits.CategoricalPullback.Hom.snd (heQ_eq q), Limits.CategoricalPullback.comp_snd,
      hejq_snd]
    erw [Category.id_comp]
  have hJ_iso : ∀ r : (TauCeti.Stack.twoFiberProduct.{u + 1, u} liftZV pV).obj ⟨b⟩,
      ((jmap.app ⟨b⟩).toFunctor.obj r).iso.hom =
        eqToHom (Functor.congr_obj hfacb r.fst).symm ≫ iV.map r.iso.hom := by
    intro r
    have h : ((jmap.app ⟨b⟩).toFunctor.obj r).iso.hom =
        (((α_ fstZV inclZ ff) ≪≫
          Bicategory.whiskerLeftIso fstZV (eqToIso hfac.symm) ≪≫
          (α_ fstZV liftZV inclV).symm ≪≫
          Bicategory.whiskerRightIso (TauCeti.Stack.twoFiberProduct.iso liftZV pV) inclV ≪≫
          (α_ sndZV pV inclV) ≪≫
          Bicategory.whiskerLeftIso sndZV (eqToIso rfl)).hom.as.app ⟨b⟩).toNatTrans.app r := rfl
    rw [h]
    simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerRightIso_hom, Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app, Pseudofunctor.StrongTrans.whiskerRight_as_app,
      Pseudofunctor.StrongTrans.associator_hom_as_app,
      Pseudofunctor.StrongTrans.associator_inv_as_app, eqToIso.hom,
      Pseudofunctor.StrongTrans.eqToHom_as_app,
      TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app,
      Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_app, Cat.associator_inv_app, Cat.eqToHom_app, eqToHom_refl]
    change 𝟙 _ ≫ eqToHom (Functor.congr_obj hfacb r.fst).symm ≫ 𝟙 _ ≫
        iV.map r.iso.hom ≫ 𝟙 _ ≫ 𝟙 _ = _
    simp only [Category.id_comp, Category.comp_id]
  have heq_app : ∀ a,
      iV.map ((e_q.hom.as.app ⟨b⟩).toNatTrans.app a) =
        eqToHom (Functor.congr_obj hfacb (eAh.obj a).fst) ≫
          fb.map (eAh.obj a).iso.hom ≫ fb.map (pWb.map (θ a).hom).fst ≫
            (pWb.obj (sSMb.obj a)).iso.hom := by
    intro a
    have h := congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app a) heq
    simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerRightIso_hom, Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app, Pseudofunctor.StrongTrans.whiskerRight_as_app,
      Pseudofunctor.StrongTrans.associator_hom_as_app,
      Pseudofunctor.StrongTrans.associator_inv_as_app, eqToIso.hom,
      Pseudofunctor.StrongTrans.eqToHom_as_app,
      TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app,
      Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_app, Cat.associator_inv_app, Cat.eqToHom_app, eqToHom_refl] at h
    change iV.map ((e_q.hom.as.app ⟨b⟩).toNatTrans.app a) =
        𝟙 _ ≫ eqToHom (Functor.congr_obj hfacb (eAh.obj a).fst) ≫ 𝟙 _ ≫
          fb.map (𝟙 _ ≫ (𝟙 _ ≫ (eAh.obj a).iso.hom ≫ 𝟙 _)) ≫
          fb.map (pWb.map (θ a).hom).fst ≫
          fb.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ ≫
          (pWb.obj (sSMb.obj a)).iso.hom ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ at h
    simpa only [Category.id_comp, Category.comp_id, fb.map_id, Category.assoc] using h
  refine
    { faithful :=
        { map_injective := by
            intro q q' φ₁ φ₂ h
            apply Limits.CategoricalPullback.hom_ext
            · have h1 := congrArg (fun e : L.obj q ⟶ L.obj q' => e.fst.fst) h
              change (eAh.map (eAi.map φ₁)).fst = (eAh.map (eAi.map φ₂)).fst at h1
              have hn₁ : (eAh.map (eAi.map φ₁)).fst ≫ (ε q').hom.fst = (ε q).hom.fst ≫ φ₁.fst :=
                congrArg Limits.CategoricalPullback.Hom.fst (hε_nat φ₁)
              have hn₂ : (eAh.map (eAi.map φ₂)).fst ≫ (ε q').hom.fst = (ε q).hom.fst ≫ φ₂.fst :=
                congrArg Limits.CategoricalPullback.Hom.fst (hε_nat φ₂)
              have : (ε q).hom.fst ≫ φ₁.fst = (ε q).hom.fst ≫ φ₂.fst := by
                rw [← hn₁, h1, hn₂]
              have hinv : (ε q).inv.fst ≫ (ε q).hom.fst = 𝟙 q.fst := by
                rw [← Limits.CategoricalPullback.comp_fst, (ε q).inv_hom_id,
                  Limits.CategoricalPullback.id_fst]
              calc φ₁.fst = ((ε q).inv.fst ≫ (ε q).hom.fst) ≫ φ₁.fst := by
                    rw [hinv, Category.id_comp]
                _ = (ε q).inv.fst ≫ (ε q).hom.fst ≫ φ₂.fst := by rw [Category.assoc, this]
                _ = φ₂.fst := by rw [← Category.assoc, hinv, Category.id_comp]
            · exact congrArg (fun e : L.obj q ⟶ L.obj q' => e.snd) h }
      full :=
        { map_surjective := by
            intro q q' ψ
            have hinv_q : (ε q).inv.fst ≫ (ε q).hom.fst = 𝟙 q.fst := by
              rw [← Limits.CategoricalPullback.comp_fst, (ε q).inv_hom_id,
                Limits.CategoricalPullback.id_fst]
            have hinv_q' : (ε q').hom.fst ≫ (ε q').inv.fst = 𝟙 (eAh.obj (eAi.obj q')).fst := by
              rw [← Limits.CategoricalPullback.comp_fst, (ε q').hom_inv_id,
                Limits.CategoricalPullback.id_fst]
            let fZ : q.fst ⟶ q'.fst := (ε q).inv.fst ≫ ψ.fst.fst ≫ (ε q').hom.fst
            have hfw : iZ.map fZ ≫ q'.iso.hom = q.iso.hom ≫ (pWb.map ψ.snd).fst := by
              have hψw := congrArg Limits.CategoricalPullback.Hom.fst ψ.w
              calc iZ.map fZ ≫ q'.iso.hom
                  = iZ.map (ε q).inv.fst ≫ iZ.map ψ.fst.fst ≫
                      (iZ.map (ε q').hom.fst ≫ q'.iso.hom) := by
                    simp only [fZ, Functor.map_comp, Category.assoc]
                _ = iZ.map (ε q).inv.fst ≫ (iZ.map ψ.fst.fst ≫ (L.obj q').iso.hom.fst) := by
                    rw [heQ_fst q']
                _ = iZ.map (ε q).inv.fst ≫ ((L.obj q).iso.hom.fst ≫ (pWb.map ψ.snd).fst) := by
                    exact congrArg (iZ.map (ε q).inv.fst ≫ ·) hψw
                _ = (iZ.map (ε q).inv.fst ≫ iZ.map (ε q).hom.fst) ≫
                      q.iso.hom ≫ (pWb.map ψ.snd).fst := by
                    rw [heQ_fst q, Category.assoc, Category.assoc]
                _ = q.iso.hom ≫ (pWb.map ψ.snd).fst := by
                    rw [← Functor.map_comp, hinv_q]
                    erw [iZ.map_id, Category.id_comp]
            let φ : q ⟶ q' := ⟨fZ, ψ.snd, hfw⟩
            refine ⟨φ, ?_⟩
            apply Limits.CategoricalPullback.hom_ext
            · apply Limits.CategoricalPullback.hom_ext
              · change (eAh.map (eAi.map φ)).fst = ψ.fst.fst
                have hn : (eAh.map (eAi.map φ)).fst ≫ (ε q').hom.fst = (ε q).hom.fst ≫ φ.fst :=
                  congrArg Limits.CategoricalPullback.Hom.fst (hε_nat φ)
                calc (eAh.map (eAi.map φ)).fst
                    = (eAh.map (eAi.map φ)).fst ≫ (ε q').hom.fst ≫ (ε q').inv.fst := by
                      rw [hinv_q', Category.comp_id]
                  _ = ((eAh.map (eAi.map φ)).fst ≫ (ε q').hom.fst) ≫ (ε q').inv.fst := by
                      rw [Category.assoc]
                  _ = (ε q).hom.fst ≫ fZ ≫ (ε q').inv.fst := by
                      rw [hn, Category.assoc]
                  _ = ψ.fst.fst := by
                      have hq : (ε q).hom.fst ≫ (ε q).inv.fst = 𝟙 (eAh.obj (eAi.obj q)).fst := by
                        rw [← Limits.CategoricalPullback.comp_fst, (ε q).hom_inv_id,
                          Limits.CategoricalPullback.id_fst]
                      simp only [fZ, Category.assoc]
                      rw [hinv_q']
                      erw [Category.comp_id, ← Category.assoc, hq, Category.id_comp]
              · have hLw := congrArg Limits.CategoricalPullback.Hom.snd (L.map φ).w
                have hψw := congrArg Limits.CategoricalPullback.Hom.snd ψ.w
                have heq' : (L.map φ).fst.snd ≫ (L.obj q').iso.hom.snd =
                    ψ.fst.snd ≫ (L.obj q').iso.hom.snd := by
                  exact hLw.trans hψw.symm
                have hri : (L.obj q').iso.hom.snd ≫ (L.obj q').iso.inv.snd = 𝟙 _ := by
                  rw [← Limits.CategoricalPullback.comp_snd, (L.obj q').iso.hom_inv_id,
                    Limits.CategoricalPullback.id_snd]
                calc (L.map φ).fst.snd
                    = ((L.map φ).fst.snd ≫ (L.obj q').iso.hom.snd) ≫ (L.obj q').iso.inv.snd := by
                      rw [Category.assoc, hri]; erw [Category.comp_id]
                  _ = (ψ.fst.snd ≫ (L.obj q').iso.hom.snd) ≫ (L.obj q').iso.inv.snd := by
                      rw [heq']
                  _ = ψ.fst.snd := by rw [Category.assoc, hri]; erw [Category.comp_id]
            · rfl }
      essSurj :=
        { mem_essImage := by
            intro t
            let q : (TauCeti.Stack.twoFiberProduct.{u + 1, u} inclZ
                (pW ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ff (pV ≫ inclV))).obj ⟨b⟩ :=
              ⟨t.fst.fst, t.snd,
                { hom := t.iso.hom.fst
                  inv := t.iso.inv.fst
                  hom_inv_id := by
                    rw [← Limits.CategoricalPullback.comp_fst, t.iso.hom_inv_id,
                      Limits.CategoricalPullback.id_fst]; rfl
                  inv_hom_id := by
                    rw [← Limits.CategoricalPullback.comp_fst, t.iso.inv_hom_id,
                      Limits.CategoricalPullback.id_fst]; rfl }⟩
            let a := eAi.obj q
            let isoFst : (L.obj q).fst.fst ≅ t.fst.fst :=
              { hom := (ε q).hom.fst
                inv := (ε q).inv.fst
                hom_inv_id := by
                  rw [← Limits.CategoricalPullback.comp_fst, (ε q).hom_inv_id,
                    Limits.CategoricalPullback.id_fst]; rfl
                inv_hom_id := by
                  rw [← Limits.CategoricalPullback.comp_fst, (ε q).inv_hom_id,
                    Limits.CategoricalPullback.id_fst] }
            let isoSnd : (L.obj q).fst.snd ≅ t.fst.snd :=
              { hom := (L.obj q).iso.hom.snd ≫ t.iso.inv.snd
                inv := t.iso.hom.snd ≫ (L.obj q).iso.inv.snd
                hom_inv_id := by
                  rw [Category.assoc, ← Category.assoc t.iso.inv.snd t.iso.hom.snd,
                    ← Limits.CategoricalPullback.comp_snd, t.iso.inv_hom_id,
                    Limits.CategoricalPullback.id_snd, Category.id_comp,
                    ← Limits.CategoricalPullback.comp_snd, (L.obj q).iso.hom_inv_id,
                    Limits.CategoricalPullback.id_snd]; rfl
                inv_hom_id := by
                  rw [Category.assoc, ← Category.assoc (L.obj q).iso.inv.snd (L.obj q).iso.hom.snd,
                    ← Limits.CategoricalPullback.comp_snd, (L.obj q).iso.inv_hom_id,
                    Limits.CategoricalPullback.id_snd, Category.id_comp,
                    ← Limits.CategoricalPullback.comp_snd, t.iso.hom_inv_id,
                    Limits.CategoricalPullback.id_snd]; rfl }
            have hR_w : lz.map isoFst.hom ≫ t.fst.iso.hom =
                (L.obj q).fst.iso.hom ≫ pv.map isoSnd.hom := by
              have hcancel' : t.iso.hom.snd ≫ t.iso.inv.snd = 𝟙 _ := by
                rw [← Limits.CategoricalPullback.comp_snd, t.iso.hom_inv_id,
                  Limits.CategoricalPullback.id_snd]
              suffices hmul :
                  lz.map isoFst.hom ≫ t.fst.iso.hom ≫ pv.map t.iso.hom.snd =
                    (L.obj q).fst.iso.hom ≫ pv.map (L.obj q).iso.hom.snd by
                calc lz.map isoFst.hom ≫ t.fst.iso.hom
                    = (lz.map isoFst.hom ≫ t.fst.iso.hom) ≫
                        pv.map (t.iso.hom.snd ≫ t.iso.inv.snd) := by
                      rw [hcancel']; erw [pv.map_id, Category.comp_id]
                  _ = (lz.map isoFst.hom ≫ t.fst.iso.hom ≫ pv.map t.iso.hom.snd) ≫
                        pv.map t.iso.inv.snd := by
                      simp only [Functor.map_comp, Category.assoc]
                  _ = (L.obj q).fst.iso.hom ≫ pv.map (L.obj q).iso.hom.snd ≫
                        pv.map t.iso.inv.snd := by rw [hmul, Category.assoc]
                  _ = (L.obj q).fst.iso.hom ≫ pv.map isoSnd.hom := by
                      rw [← Functor.map_comp]
              apply (hinclV b).map_injective
              change iV.map _ = iV.map _
              have htw := t.iso.hom.w
              rw [hJ_iso t.fst] at htw
              have htw' : iV.map t.fst.iso.hom ≫ iV.map (pv.map t.iso.hom.snd) =
                  eqToHom (Functor.congr_obj hfacb t.fst.fst) ≫
                    fb.map t.iso.hom.fst ≫ (pWb.obj t.snd).iso.hom := by
                have h1 := congrArg (eqToHom (Functor.congr_obj hfacb t.fst.fst) ≫ ·) htw.symm
                simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
                  Category.id_comp] at h1
                exact h1
              have hnat := Functor.congr_hom hfacb (ε q).hom.fst
              simp only [Functor.comp_map] at hnat
              have hLHS : iV.map (lz.map isoFst.hom ≫ t.fst.iso.hom ≫ pv.map t.iso.hom.snd) =
                  eqToHom (Functor.congr_obj hfacb (eAh.obj a).fst) ≫
                    fb.map (iZ.map (ε q).hom.fst) ≫ fb.map t.iso.hom.fst ≫
                      (pWb.obj t.snd).iso.hom := by
                rw [Functor.map_comp, Functor.map_comp]
                change iV.map (lz.map (ε q).hom.fst) ≫
                    iV.map t.fst.iso.hom ≫ iV.map (pv.map t.iso.hom.snd) = _
                rw [htw', hnat]
                simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
              have hRHS : iV.map ((L.obj q).fst.iso.hom ≫ pv.map (L.obj q).iso.hom.snd) =
                  eqToHom (Functor.congr_obj hfacb (eAh.obj a).fst) ≫
                    fb.map (iZ.map (ε q).hom.fst) ≫ fb.map t.iso.hom.fst ≫
                      (pWb.obj t.snd).iso.hom := by
                rw [Functor.map_comp, heQ_snd q]
                change iV.map ((e_q.hom.as.app ⟨b⟩).toNatTrans.app a) ≫
                    iV.map (pv.map (pWb.map ((θ a).inv ≫ (ε q).hom.snd)).snd) = _
                rw [heq_app a]
                have hpw : fb.map (pWb.map ((θ a).inv ≫ (ε q).hom.snd)).fst ≫
                      (pWb.obj t.snd).iso.hom =
                    (pWb.obj (sSMb.obj a)).iso.hom ≫
                      iV.map (pv.map (pWb.map ((θ a).inv ≫ (ε q).hom.snd)).snd) :=
                  (pWb.map ((θ a).inv ≫ (ε q).hom.snd)).w
                rw [Category.assoc, Category.assoc, Category.assoc, ← hpw,
                  ← Category.assoc (fb.map (pWb.map (θ a).hom).fst),
                  ← fb.map_comp, ← Limits.CategoricalPullback.comp_fst,
                  ← pWb.map_comp, ← Category.assoc (θ a).hom, hθ_hom_inv a, Category.id_comp,
                  ← Category.assoc (fb.map (eAh.obj a).iso.hom),
                  ← fb.map_comp]
                have hεw : iZ.map (ε q).hom.fst ≫ t.iso.hom.fst =
                    (eAh.obj a).iso.hom ≫ (pWb.map (ε q).hom.snd).fst := (ε q).hom.w
                rw [← hεw, fb.map_comp, Category.assoc]
              exact hLHS.trans hRHS.symm
            let isoR : (L.obj q).fst ≅ t.fst :=
              Limits.CategoricalPullback.mkIso isoFst isoSnd hR_w
            refine ⟨q, ⟨Limits.CategoricalPullback.mkIso isoR (Iso.refl t.snd) ?_⟩⟩
            apply Limits.CategoricalPullback.hom_ext
            · erw [Limits.CategoricalPullback.comp_fst, Limits.CategoricalPullback.comp_fst,
                Iso.refl_hom, pWb.map_id, Limits.CategoricalPullback.id_fst, Category.comp_id]
              exact (heQ_fst q).symm
            · erw [Limits.CategoricalPullback.comp_snd, Iso.refl_hom, pWb.map_id, Category.comp_id]
              change ((L.obj q).iso.hom.snd ≫ t.iso.inv.snd) ≫ t.iso.hom.snd =
                (L.obj q).iso.hom.snd
              rw [Category.assoc, ← Limits.CategoricalPullback.comp_snd, t.iso.inv_hom_id,
                Limits.CategoricalPullback.id_snd]
              erw [Category.comp_id] } }

end HodgeAtoms.Stack
