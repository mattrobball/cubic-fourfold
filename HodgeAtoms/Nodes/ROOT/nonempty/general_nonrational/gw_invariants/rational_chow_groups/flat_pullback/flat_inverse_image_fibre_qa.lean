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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.flat_inverse_image_fibre_qa_lift_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_reduced_image_representable.representation_finite.representation_finite_transport.sup_fully_faithful

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- The pasted isomorphism over the common target of two pseudofunctors induced by an
atlas of a 2-fibre product, a closed-substack pullback equivalence over the first
factor, and a lift of the first factor through a closed substack of the target. -/
noncomputable def flatInverseImageηIso {F G H Z' V' : SchPseudofunctor.{u}} {Ws As : Scheme.{u}}
    (ff : F ⟶ G) (tt : H ⟶ G)
    (pW : (schemeStack Ws).toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} ff tt)
    (_iAs : As ⟶ Ws)
    (sSM : (schemeStack As).toSchPseudofunctor ⟶ (schemeStack Ws).toSchPseudofunctor)
    (pX : (schemeStack Ws).toSchPseudofunctor ⟶ F)
    (hpX : pX = pW ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ff tt)
    (inclZ : Z' ⟶ F) (inclV : V' ⟶ G) (liftZV : Z' ⟶ V') (pV : H ⟶ V')
    (htt : tt = pV ≫ inclV)
    (hfac : liftZV ≫ inclV = inclZ ≫ ff)
    (eA : Bicategory.Equivalence (schemeStack As).toSchPseudofunctor
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} inclZ pX))
    (heAiso : eA.hom ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} inclZ pX ≅ sSM)
    (aZ : (schemeStack As).toSchPseudofunctor ⟶ Z')
    (haZ : aZ = eA.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} inclZ pX)
    (bU : (schemeStack As).toSchPseudofunctor ⟶ H)
    (hbU : bU = (sSM ≫ pW) ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ff tt) :
    (aZ ≫ liftZV) ≫ inclV ≅ (bU ≫ pV) ≫ inclV := by
  have haZincl : aZ ≫ inclZ ≅
      (eA.hom ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} inclZ pX) ≫ pX :=
    (eqToIso (congrArg (· ≫ inclZ) haZ)) ≪≫
      (α_ eA.hom (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} inclZ pX) inclZ) ≪≫
      Bicategory.whiskerLeftIso eA.hom (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} inclZ pX) ≪≫
      (α_ eA.hom (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} inclZ pX) pX).symm
  have hmid : (sSM ≫ pX) ≫ ff ≅ bU ≫ (pV ≫ inclV) :=
    (Bicategory.whiskerRightIso (Bicategory.whiskerLeftIso sSM (eqToIso hpX)) ff) ≪≫
      (α_ sSM (pW ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ff tt) ff) ≪≫
      Bicategory.whiskerLeftIso sSM
        (α_ pW (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ff tt) ff) ≪≫
      Bicategory.whiskerLeftIso sSM
        (Bicategory.whiskerLeftIso pW (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} ff tt)) ≪≫
      (α_ sSM pW (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ff tt ≫ tt)).symm ≪≫
      (α_ (sSM ≫ pW) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ff tt) tt).symm ≪≫
      (eqToIso (congrArg (· ≫ tt) hbU.symm)) ≪≫
      Bicategory.whiskerLeftIso bU (eqToIso htt)
  refine (α_ aZ liftZV inclV) ≪≫
    Bicategory.whiskerLeftIso aZ (eqToIso hfac) ≪≫
    (α_ aZ inclZ ff).symm ≪≫
    Bicategory.whiskerRightIso haZincl ff ≪≫
    Bicategory.whiskerRightIso (Bicategory.whiskerRightIso heAiso pX) ff ≪≫
    hmid ≪≫ (α_ bU pV inclV).symm

set_option backward.isDefEq.respectTransparency false in
/-- A scheme map into a scheme stack, composed with a map into a fibre product and
projected to the second factor, is the scheme-stack map of the composite with the
scheme map read off by Yoneda. -/
theorem flatInverseImageBUiso {P : SchPseudofunctor.{u}} {Ws As U : Scheme.{u}}
    (pW : (schemeStack Ws).toSchPseudofunctor ⟶ P)
    (sndU : P ⟶ (schemeStack U).toSchPseudofunctor)
    (iAs : As ⟶ Ws)
    (sSMi : (schemeStack As).toSchPseudofunctor ⟶ (schemeStack Ws).toSchPseudofunctor)
    (hsSMi : sSMi = HodgeAtoms.schemeStackMap iAs) :
    Nonempty (((sSMi ≫ pW) ≫ sndU) ≅
      HodgeAtoms.schemeStackMap (iAs ≫ yoneda.preimage (homOfStrongTrans (pW ≫ sndU)))) := by
  obtain ⟨α, hα⟩ := CategoryTheory.Pseudofunctor.exists_eq_ofPresheafMap (pW ≫ sndU)
  have hαeq : α = yoneda.map (yoneda.preimage (homOfStrongTrans (pW ≫ sndU))) := by
    have h3 : homOfStrongTrans (CategoryTheory.Pseudofunctor.ofPresheafMap α) = α := by
      ext c x
      exact homOfStrongTrans_app _ c x
    rw [← h3, ← hα]
    exact (yoneda.map_preimage _).symm
  refine ⟨(α_ sSMi pW sndU).trans ?_⟩
  calc sSMi ≫ (pW ≫ sndU) ≅ sSMi ≫ CategoryTheory.Pseudofunctor.ofPresheafMap α :=
        Bicategory.whiskerLeftIso sSMi (eqToIso hα)
    _ ≅ HodgeAtoms.schemeStackMap (iAs ≫ yoneda.preimage (homOfStrongTrans (pW ≫ sndU))) := by
        rw [hsSMi, HodgeAtoms.schemeStackMap_def iAs, hαeq,
          HodgeAtoms.schemeStackMap_def (iAs ≫ yoneda.preimage (homOfStrongTrans (pW ≫ sndU))),
          yoneda.map_comp]
        exact (CategoryTheory.Pseudofunctor.ofPresheafMapComp.{u + 1} (yoneda.map iAs)
          (yoneda.map (yoneda.preimage (homOfStrongTrans (pW ≫ sndU))))).symm

set_option backward.isDefEq.respectTransparency false in
/-- Representability of the lift `qA` by pasting of 2-fibre products, abstractly:
given pseudofunctors `X, Y, Z', V'` and schemes `Ws, As, U_V` in universe `u`, maps
`ff, tt, inclZ, inclV, liftZV, pV` with `tt = pV ≫ inclV` and
`liftZV ≫ inclV = inclZ ≫ ff`, a map `pW` to the 2-fibre product of `ff` and `tt`
with `pX = pW ≫ fst ff tt`, a scheme-stack map `sSM = schemeStackMap iAs`, an
equivalence `eA` from the scheme stack of `As` to the 2-fibre product of `inclZ`
and `pX` with `heAiso : eA.hom ≫ snd inclZ pX ≅ sSM`, the comparison `e_q` defining
the lift `qA` to the 2-fibre product of `liftZV` and `pV`, its pasted comparison
`η` over `Y` with `e_q.hom ▷ inclV = η.hom`, `Z'` groupoid-valued, and the fibre
functors of `inclZ` and `inclV` fully faithful, `qA` is representable with any
property `P` that `pW` has, since `As` is equivalent over the 2-fibre product of
`liftZV` and `pV` to the base change of `pW`. -/
theorem flatInverseImageQaRepresentable {X Y Z' V' : SchPseudofunctor.{u}} {Ws As U_V : Scheme.{u}}
    (ff : X ⟶ Y) (tt : (schemeStack U_V).toSchPseudofunctor ⟶ Y)
    (inclZ : Z' ⟶ X) (inclV : V' ⟶ Y) (liftZV : Z' ⟶ V')
    (pV : (schemeStack U_V).toSchPseudofunctor ⟶ V')
    (htt : tt = pV ≫ inclV) (hfac : liftZV ≫ inclV = inclZ ≫ ff)
    (pW : (schemeStack Ws).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} ff tt)
    (pX : (schemeStack Ws).toSchPseudofunctor ⟶ X)
    (hpX : pX = pW ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ff tt)
    (iAs : As ⟶ Ws)
    (sSM : (schemeStack As).toSchPseudofunctor ⟶ (schemeStack Ws).toSchPseudofunctor)
    (hsSM : sSM = HodgeAtoms.schemeStackMap iAs)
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
    (hZ' : IsGroupoidValued Z')
    (hinclZ : ∀ b : Scheme.{u}ᵒᵖ, ((inclZ.app ⟨b⟩).toFunctor).FullyFaithful)
    (hinclV : ∀ b : Scheme.{u}ᵒᵖ, ((inclV.app ⟨b⟩).toFunctor).FullyFaithful)
    {P : BaseHomProperty.{u}} (hpW : IsRepresentableWith P pW) :
    IsRepresentableWith P
      (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} liftZV pV
        (eA.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} inclZ pX)
        ((sSM ≫ pW) ≫
          TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ff tt) e_q) := by
  classical
  let fstR := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} liftZV pV
  let sndR := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} liftZV pV
  let fstP := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ff tt
  let sndP := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ff tt
  let fstQ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} inclZ pX
  let sndQ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} inclZ pX
  let aZ := eA.hom ≫ fstQ
  let bU := (sSM ≫ pW) ≫ sndP
  let qA := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} liftZV pV aZ bU e_q
  let haZincl : aZ ≫ inclZ ≅ (eA.hom ≫ sndQ) ≫ pX :=
    (α_ eA.hom fstQ inclZ) ≪≫
      Bicategory.whiskerLeftIso eA.hom (TauCeti.Stack.twoFiberProduct.iso inclZ pX) ≪≫
      (α_ eA.hom sndQ pX).symm
  let h1iso : aZ ≫ inclZ ≅ sSM ≫ pX :=
    haZincl ≪≫ Bicategory.whiskerRightIso heAiso pX
  let e_j : (fstR ≫ inclZ) ≫ ff ≅ sndR ≫ tt :=
    (α_ fstR inclZ ff) ≪≫ Bicategory.whiskerLeftIso fstR (eqToIso hfac.symm) ≪≫
      (α_ fstR liftZV inclV).symm ≪≫
      Bicategory.whiskerRightIso (TauCeti.Stack.twoFiberProduct.iso liftZV pV) inclV ≪≫
      (α_ sndR pV inclV) ≪≫ Bicategory.whiskerLeftIso sndR (eqToIso htt.symm)
  let jmap := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} ff tt (fstR ≫ inclZ) sndR e_j
  let e1 : (qA ≫ jmap) ≫ fstP ≅ (sSM ≫ pW) ≫ fstP :=
    (α_ qA jmap fstP) ≪≫
      Bicategory.whiskerLeftIso qA
        (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} ff tt (fstR ≫ inclZ) sndR e_j) ≪≫
      (α_ qA fstR inclZ).symm ≪≫
      Bicategory.whiskerRightIso
        (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} liftZV pV aZ bU e_q) inclZ ≪≫
      h1iso ≪≫ Bicategory.whiskerLeftIso sSM (eqToIso hpX) ≪≫ (α_ sSM pW fstP).symm
  let e2 : (qA ≫ jmap) ≫ sndP ≅ (sSM ≫ pW) ≫ sndP :=
    (α_ qA jmap sndP) ≪≫
      Bicategory.whiskerLeftIso qA
        (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} ff tt (fstR ≫ inclZ) sndR e_j) ≪≫
      TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} liftZV pV aZ bU e_q
  have hejcomp : ∀ (b : Scheme.{u}ᵒᵖ)
      (r : (TauCeti.Stack.twoFiberProduct.{u + 1, u} liftZV pV).obj ⟨b⟩),
      (e_j.hom.as.app ⟨b⟩).toNatTrans.app r =
        eqToHom (congrArg (fun q : Z' ⟶ Y => (q.app ⟨b⟩).toFunctor.obj r.fst) hfac.symm) ≫
          (inclV.app ⟨b⟩).toFunctor.map (r.iso.hom) ≫
          eqToHom (congrArg (fun q : (schemeStack U_V).toSchPseudofunctor ⟶ Y =>
            (q.app ⟨b⟩).toFunctor.obj r.snd) htt.symm) := by
    intro b r
    simp only [e_j, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerRightIso_hom,
      Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app,
      Pseudofunctor.StrongTrans.whiskerRight_as_app,
      Pseudofunctor.StrongTrans.associator_hom_as_app,
      Pseudofunctor.StrongTrans.associator_inv_as_app,
      CategoryTheory.eqToIso.hom, Pseudofunctor.StrongTrans.eqToHom_as_app,
      TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app,
      CategoryTheory.Cat.Hom₂.comp_app, CategoryTheory.Cat.whiskerLeft_app,
      CategoryTheory.Cat.whiskerRight_app, CategoryTheory.Cat.associator_hom_app,
      CategoryTheory.Cat.associator_inv_app, CategoryTheory.Cat.eqToHom_app,
      Category.id_comp, Category.comp_id]
    change 𝟙 _ ≫ eqToHom _ ≫ 𝟙 _ ≫ (inclV.app ⟨b⟩).toFunctor.map r.iso.hom ≫ 𝟙 _ ≫
        eqToHom _ =
      eqToHom _ ≫ (inclV.app ⟨b⟩).toFunctor.map r.iso.hom ≫ eqToHom _
    simp only [Category.id_comp, Category.comp_id, Category.assoc]
  have he1comp : ∀ (b : Scheme.{u}ᵒᵖ) (x : (schemeStack As).toSchPseudofunctor.obj ⟨b⟩),
      (e1.hom.as.app ⟨b⟩).toNatTrans.app x =
        ((eA.hom.app ⟨b⟩).toFunctor.obj x).iso.hom ≫
          (pX.app ⟨b⟩).toFunctor.map ((heAiso.hom.as.app ⟨b⟩).toNatTrans.app x) ≫
          eqToHom (congrArg (fun q : (schemeStack Ws).toSchPseudofunctor ⟶ X =>
            ((sSM ≫ q).app ⟨b⟩).toFunctor.obj x) hpX) := by
    intro b x
    simp only [e1, haZincl, h1iso, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerRightIso_hom,
      Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app,
      Pseudofunctor.StrongTrans.whiskerRight_as_app,
      Pseudofunctor.StrongTrans.associator_hom_as_app,
      Pseudofunctor.StrongTrans.associator_inv_as_app,
      CategoryTheory.eqToIso.hom, Pseudofunctor.StrongTrans.eqToHom_as_app,
      TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app,
      CategoryTheory.Cat.Hom₂.comp_app, CategoryTheory.Cat.whiskerLeft_app,
      CategoryTheory.Cat.whiskerRight_app, CategoryTheory.Cat.associator_hom_app,
      CategoryTheory.Cat.associator_inv_app, CategoryTheory.Cat.eqToHom_app,
      TauCeti.Stack.twoFiberProduct.liftCompFst,
      Pseudofunctor.StrongTrans.isoMk_hom_as_app, CategoryTheory.Iso.refl_hom,
      Category.id_comp, Category.comp_id, Functor.map_comp, Category.assoc]
    change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ (inclZ.app ⟨b⟩).toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫
        ((eA.hom.app ⟨b⟩).toFunctor.obj x).iso.hom ≫ 𝟙 _ ≫
        (pX.app ⟨b⟩).toFunctor.map ((heAiso.hom.as.app ⟨b⟩).toNatTrans.app x) ≫
        eqToHom _ ≫ 𝟙 _ =
      ((eA.hom.app ⟨b⟩).toFunctor.obj x).iso.hom ≫
        (pX.app ⟨b⟩).toFunctor.map ((heAiso.hom.as.app ⟨b⟩).toNatTrans.app x) ≫
        eqToHom _
    simp only [Functor.map_id, Category.id_comp, Category.comp_id, Category.assoc]
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
  have he2comp : ∀ (b : Scheme.{u}ᵒᵖ) (x : (schemeStack As).toSchPseudofunctor.obj ⟨b⟩),
      (e2.hom.as.app ⟨b⟩).toNatTrans.app x = 𝟙 ((bU.app ⟨b⟩).toFunctor.obj x) := by
    intro b x
    simp only [e2, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerRightIso_hom,
      Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app,
      Pseudofunctor.StrongTrans.whiskerRight_as_app,
      Pseudofunctor.StrongTrans.associator_hom_as_app,
      Pseudofunctor.StrongTrans.associator_inv_as_app,
      CategoryTheory.Cat.Hom₂.comp_app, CategoryTheory.Cat.whiskerLeft_app,
      CategoryTheory.Cat.whiskerRight_app, CategoryTheory.Cat.associator_hom_app,
      CategoryTheory.Cat.associator_inv_app, CategoryTheory.Cat.eqToHom_app,
      TauCeti.Stack.twoFiberProduct.liftCompSnd,
      Pseudofunctor.StrongTrans.isoMk_hom_as_app, CategoryTheory.Iso.refl_hom,
      Category.id_comp, Category.comp_id]
    change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 ((bU.app ⟨b⟩).toFunctor.obj x)
    simp only [Category.id_comp, Category.comp_id]
  have hηcomp : ∀ (b : Scheme.{u}ᵒᵖ) (x : (schemeStack As).toSchPseudofunctor.obj ⟨b⟩),
      (inclV.app ⟨b⟩).toFunctor.map ((e_q.hom.as.app ⟨b⟩).toNatTrans.app x) =
        eqToHom (congrArg (fun q : Z' ⟶ Y => (q.app ⟨b⟩).toFunctor.obj
          (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} inclZ pX).app ⟨b⟩).toFunctor.obj
            ((eA.hom.app ⟨b⟩).toFunctor.obj x))) hfac) ≫
        (ff.app ⟨b⟩).toFunctor.map (((eA.hom.app ⟨b⟩).toFunctor.obj x).iso.hom) ≫
          (ff.app ⟨b⟩).toFunctor.map ((pX.app ⟨b⟩).toFunctor.map
            ((heAiso.hom.as.app ⟨b⟩).toNatTrans.app x)) ≫
          eqToHom (congrArg (fun q : (schemeStack Ws).toSchPseudofunctor ⟶ X =>
            (ff.app ⟨b⟩).toFunctor.obj (((sSM ≫ q).app ⟨b⟩).toFunctor.obj x)) hpX) ≫
          ((pW.app ⟨b⟩).toFunctor.obj ((sSM.app ⟨b⟩).toFunctor.obj x)).iso.hom ≫
          eqToHom (congrArg (fun q : (schemeStack U_V).toSchPseudofunctor ⟶ Y =>
            (q.app ⟨b⟩).toFunctor.obj ((bU.app ⟨b⟩).toFunctor.obj x)) htt) := by
    intro b x
    have h1 := congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app x) heq
    have h2 := congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app x) (congrArg Iso.hom hηdef)
    simp only [Pseudofunctor.StrongTrans.whiskerRight_as_app,
      Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
      Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app,
      Pseudofunctor.StrongTrans.associator_hom_as_app,
      Pseudofunctor.StrongTrans.associator_inv_as_app,
      CategoryTheory.eqToIso.hom, Pseudofunctor.StrongTrans.eqToHom_as_app,
      TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app,
      CategoryTheory.Cat.Hom₂.comp_app, CategoryTheory.Cat.whiskerLeft_app,
      CategoryTheory.Cat.whiskerRight_app, CategoryTheory.Cat.associator_hom_app,
      CategoryTheory.Cat.associator_inv_app,
      Category.id_comp, Category.comp_id] at h1 h2
    rw [h1, h2]
    simp [Functor.map_comp, eqToHom_trans, eqToHom_refl, Category.assoc, eqToHom_map]
  let hjq : qA ≫ jmap ≅ sSM ≫ pW :=
    TauCeti.Stack.twoFiberProduct.isoMk ff tt e1 e2 (by
      ext b x
      obtain ⟨b⟩ := b
      simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app,
        Pseudofunctor.StrongTrans.whiskerLeft_as_app,
        Pseudofunctor.StrongTrans.whiskerRight_as_app,
        Pseudofunctor.StrongTrans.associator_hom_as_app,
        Pseudofunctor.StrongTrans.associator_inv_as_app,
        CategoryTheory.Cat.Hom₂.comp_app, CategoryTheory.Cat.whiskerLeft_app,
        CategoryTheory.Cat.whiskerRight_app, CategoryTheory.Cat.associator_hom_app,
        CategoryTheory.Cat.associator_inv_app, Category.id_comp, Category.comp_id]
      rw [he1comp b x, he2comp b x]
      simp only [Functor.comp_obj,
        TauCeti.Stack.twoFiberProduct.liftApp_obj_iso,
        TauCeti.Stack.twoFiberProduct.liftIso_hom, Functor.map_id, Category.comp_id,
        TauCeti.Stack.twoFiberProduct.liftApp_obj_fst,
        TauCeti.Stack.twoFiberProduct.liftApp_obj_snd,
        TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app]
      change _ = eqToHom _ ≫
          (e_j.hom.as.app ⟨b⟩).toNatTrans.app ((qA.app ⟨b⟩).toFunctor.obj x) ≫ eqToHom _ ≫
          (tt.app ⟨b⟩).toFunctor.map (𝟙 ((bU.app ⟨b⟩).toFunctor.obj x))
      rw [hejcomp b ((qA.app ⟨b⟩).toFunctor.obj x)]
      change _ = eqToHom _ ≫ (eqToHom _ ≫
          (inclV.app ⟨b⟩).toFunctor.map ((e_q.hom.as.app ⟨b⟩).toNatTrans.app x) ≫
          eqToHom _) ≫ eqToHom _ ≫
        (tt.app ⟨b⟩).toFunctor.map (𝟙 ((bU.app ⟨b⟩).toFunctor.obj x))
      rw [hηcomp b x]
      simp [Functor.map_comp, eqToHom_trans, eqToHom_refl, Category.assoc, eqToHom_map,
        TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app, Functor.comp_obj] <;> rfl)
  let heAinv_sms : eA.inv ≫ sSM ≅ sndQ :=
    Bicategory.whiskerLeftIso eA.inv heAiso.symm ≪≫ (α_ eA.inv eA.hom sndQ).symm ≪≫
      Bicategory.whiskerRightIso eA.counit sndQ ≪≫ Bicategory.leftUnitor sndQ
  let e_Q : (eA.inv ≫ qA) ≫ jmap ≅ sndQ ≫ pW :=
    (α_ eA.inv qA jmap) ≪≫ Bicategory.whiskerLeftIso eA.inv hjq ≪≫
      (α_ eA.inv (sSM) pW).symm ≪≫
      Bicategory.whiskerRightIso heAinv_sms pW
  let lift_Q := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} jmap pW (eA.inv ≫ qA) sndQ e_Q
  let a_map := eA.hom ≫ lift_Q
  have ha_fst : a_map ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} jmap pW ≅ qA :=
    (α_ eA.hom lift_Q (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} jmap pW)) ≪≫
      Bicategory.whiskerLeftIso eA.hom
        (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} jmap pW (eA.inv ≫ qA) sndQ e_Q) ≪≫
      (α_ eA.hom eA.inv qA).symm ≪≫ Bicategory.whiskerRightIso eA.unit.symm qA ≪≫
      Bicategory.leftUnitor qA
  have hliftEquiv : ∀ b : Scheme.{u}ᵒᵖ, ((lift_Q.app ⟨b⟩).toFunctor).IsEquivalence := by
    intro b
    simpa only [lift_Q, e_Q, heAinv_sms, jmap, qA, fstR, sndR, fstP, sndP, fstQ, sndQ, aZ, bU]
      using flatInverseImageQaLiftEquiv ff tt inclZ inclV liftZV pV htt hfac pW pX hpX
        sSM eA heAiso e_q η heq hηdef hinclZ hinclV hjq
        (by simp [hjq, e1, e2, e_j, jmap, qA, haZincl, h1iso, fstR, sndR, fstP, sndP, fstQ, sndQ, aZ, bU])
        (by simp [hjq, e1, e2, e_j, jmap, qA, haZincl, h1iso, fstR, sndR, fstP, sndP, fstQ, sndQ, aZ, bU]) b
  haveI : ∀ b : Scheme.{u}ᵒᵖ, ((a_map.app ⟨b⟩).toFunctor).IsEquivalence := fun b => by
    haveI := hliftEquiv b
    haveI : ((eA.hom.app ⟨b⟩).toFunctor).IsEquivalence :=
      Bicategory.Equivalence.isEquivalence_hom_app eA ⟨b⟩
    show (((eA.hom.app ⟨b⟩).toFunctor) ⋙ ((lift_Q.app ⟨b⟩).toFunctor)).IsEquivalence
    infer_instance
  let e_dom := a_map.equivalenceOfIsEquivalence
  have ha_dom : e_dom.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} jmap pW ≅ qA :=
    (eqToIso (congrArg (· ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} jmap pW)
      (Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom a_map))) ≪≫ ha_fst
  have hRgp : IsGroupoidValued (TauCeti.Stack.twoFiberProduct.{u + 1, u} liftZV pV) :=
    fun T => twoFibreProduct_isGroupoid.{u, u + 1, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) liftZV pV hZ' (schemeStack U_V).isGroupoid T
  have hWgp : IsGroupoidValued (schemeStack Ws).toSchPseudofunctor :=
    (schemeStack Ws).isGroupoid
  have hfst : IsRepresentableWith P
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} jmap pW) :=
    twoFiberProductFst_isRepresentableWith_gen jmap pW hRgp hWgp hpW
  exact isRepresentableWith_of_iso ha_dom (hfst.comp_equivalence e_dom)

set_option backward.isDefEq.respectTransparency false in
/-- Closed preimage of an inverse-image component in a fibre-product atlas: given an
étale surjective atlas `pW` of `X ×_Y U_V` with scheme projection `φ`, the closed
subscheme `A` cut out by `Z` carries an étale surjective representable atlas `qA` of
`Z ×_V U_V` whose second projection is `i ≫ φ`, and `i ≫ φ` is locally of finite type. -/
@[blueprint "flat_inverse_image_fibre_qa"]
theorem flat_inverse_image_fibre_qa
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y)
    (V : IntegralClosedSubstack Y) (Z : IntegralClosedSubstack X)
    (hZ : IsInverseImageComponent f V Z)
    (U_V : Scheme.{u}) (p_V : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (tY : (schemeStack U_V).toSchPseudofunctor ⟶ Y.toOver.left.toSchPseudofunctor)
    (htt : tY = p_V ≫ (V.W.inclusionOver Y).left)
    (Ws : Scheme.{u})
    (pW : (schemeStack Ws).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f.left tY))
    (hpE : IsRepresentableWith (HoldsViaSome @Etale) pW)
    (hpS : IsRepresentableWith (HoldsViaSome @Surjective) pW)
    (φ : Ws ⟶ U_V)
    (hφdef : φ = yoneda.preimage (homOfStrongTrans (X := yoneda.obj Ws) (Y := yoneda.obj U_V)
      (pW.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left tY)))) :
    ∃ (As : Scheme.{u}) (i : As ⟶ Ws) (ψ : As ⟶ U_V)
      (qA : StackInGroupoids.Hom (schemeStack As)
        (twoFibreProductStack
          (ClosedSubstack.liftOver Z.W V.W f (by
            intro T w
            exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj w.property)).left
          p_V)),
      AlgebraicGeometry.IsClosedImmersion i ∧ i ≫ φ = ψ ∧ LocallyOfFiniteType ψ ∧
      IsRepresentableWith (HoldsViaSome @Etale) qA ∧
      IsRepresentableWith (HoldsViaSome @Surjective) qA ∧
      Nonempty (qA ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (ClosedSubstack.liftOver Z.W V.W f (by
            intro T w
            exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj
              w.property)).left
          p_V ≅ schemeStackMap ψ) := by
  classical
  let liftZV : StackInGroupoids.Hom Z.W.toStack V.W.toStack :=
    (ClosedSubstack.liftOver Z.W V.W f (by
      intro T w
      exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj
        w.property)).left
  let pX : (schemeStack Ws).toSchPseudofunctor ⟶ X.toOver.left.toSchPseudofunctor :=
    pW ≫ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left tY)
  obtain ⟨J, eA, heA⟩ :=
    HodgeAtoms.IntrinsicConeDescent.closedSubstack_etale_descent_scheme_test_exists
      (Z.W) Ws pX
  let As : Scheme.{u} := J.subscheme
  let iAs : As ⟶ Ws := J.subschemeι
  have hiAs : AlgebraicGeometry.IsClosedImmersion iAs := inferInstance
  let inclZ : Z.W.toStack.toSchPseudofunctor ⟶ X.toOver.left.toSchPseudofunctor :=
    (Z.W.inclusionOver X).left
  let inclV : V.W.toStack.toSchPseudofunctor ⟶ Y.toOver.left.toSchPseudofunctor :=
    (V.W.inclusionOver Y).left
  let aZ : (schemeStack As).toSchPseudofunctor ⟶ Z.W.toStack.toSchPseudofunctor :=
    eA.hom ≫ TauCeti.Stack.twoFiberProduct.fst _ pX
  let bU : (schemeStack As).toSchPseudofunctor ⟶ (schemeStack U_V).toSchPseudofunctor :=
    ((HodgeAtoms.schemeStackMap iAs) ≫ pW) ≫
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left tY
  have hfac : liftZV ≫ inclV = inclZ ≫ f.left :=
    V.W.lift_comp_inclusion _ _
  obtain ⟨heAiso⟩ := heA
  let ηY : (aZ ≫ liftZV) ≫ inclV ≅ (bU ≫ p_V) ≫ inclV :=
    flatInverseImageηIso f.left tY pW iAs (HodgeAtoms.schemeStackMap iAs) pX rfl
      inclZ inclV liftZV p_V htt hfac eA heAiso aZ rfl bU rfl
  obtain ⟨e_q, _heq⟩ := liftModification_closedSubstack Y V.W (aZ ≫ liftZV) (bU ≫ p_V) ηY
  let qA : StackInGroupoids.Hom (schemeStack As)
      (twoFibreProductStack
        (ClosedSubstack.liftOver Z.W V.W f (by
          intro T w
          exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj
            w.property)).left
        p_V) :=
    TauCeti.Stack.twoFiberProduct.lift liftZV p_V aZ bU e_q
  -- The second projection of `qA` is the scheme map `iAs ≫ φ`.
  have hbUiso : Nonempty (bU ≅ HodgeAtoms.schemeStackMap (iAs ≫ φ)) := by
    obtain ⟨hiso⟩ := flatInverseImageBUiso pW
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left tY) iAs
      (HodgeAtoms.schemeStackMap iAs) rfl
    refine ⟨hiso.trans (eqToIso ?_)⟩
    exact congrArg HodgeAtoms.schemeStackMap (congrArg (fun ψ => iAs ≫ ψ) hφdef.symm)
  have hφiso : qA ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} liftZV p_V ≅
      HodgeAtoms.schemeStackMap (iAs ≫ φ) :=
    (TauCeti.Stack.twoFiberProduct.liftCompSnd liftZV p_V aZ bU e_q).trans hbUiso.some
  -- Representability of `qA` by pasting of 2-fibre products, via the abstract helper.
  have hqA_rep : ∀ {P : BaseHomProperty.{u}}, IsRepresentableWith P pW →
      IsRepresentableWith P qA := fun {P} hp =>
    flatInverseImageQaRepresentable f.left tY inclZ inclV liftZV p_V htt hfac pW pX rfl
      iAs (HodgeAtoms.schemeStackMap iAs) rfl eA heAiso e_q
        (flatInverseImageηIso f.left tY pW iAs (HodgeAtoms.schemeStackMap iAs) pX rfl
          inclZ inclV liftZV p_V htt hfac eA heAiso
          (eA.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} inclZ pX) rfl
          ((HodgeAtoms.schemeStackMap iAs ≫ pW) ≫
            TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left tY) rfl) _heq (by
        ext b x
        simp only [flatInverseImageηIso, Iso.trans_hom, Bicategory.whiskerLeftIso_hom,
          Bicategory.whiskerRightIso_hom,
          Pseudofunctor.StrongTrans.homCategory_comp_as_app,
          Pseudofunctor.StrongTrans.whiskerLeft_as_app,
          Pseudofunctor.StrongTrans.whiskerRight_as_app,
          Pseudofunctor.StrongTrans.associator_hom_as_app, CategoryTheory.eqToIso.hom,
          Pseudofunctor.StrongTrans.eqToHom_as_app, eqToHom_refl, Category.assoc])
      Z.W.toStack.isGroupoid (closedSubstack_inclusionOver_fullyFaithful X Z.W)
        (closedSubstack_inclusionOver_fullyFaithful Y V.W) hp
  have hqAE : IsRepresentableWith (HoldsViaSome @Etale) qA := hqA_rep hpE
  have hqAS : IsRepresentableWith (HoldsViaSome @Surjective) qA := hqA_rep hpS
  -- `iAs ≫ φ` is locally of finite type, by the atlas criterion for `Z ×_V U_V`.
  have hEtaleToSmooth : ∀ {F : SchPseudofunctor.{u}} {U' : Scheme.{u}}
      (q : (schemeStack U').toSchPseudofunctor.StrongTrans F),
      IsRepresentableWith (HoldsViaSome @Etale) q →
      IsRepresentableWith (HoldsViaSome @Smooth) q := by
    intro F U' q ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun T' t' => ?_⟩
    obtain ⟨R, π, hπ⟩ := h3 T' t'
    exact ⟨R, π, by have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ; infer_instance⟩
  have hψLFT : LocallyOfFiniteType (iAs ≫ φ) := by
    let ΨZ : StackOver U_V :=
      ⟨twoFibreProductStack liftZV p_V, TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} liftZV p_V⟩
    have hZprops := closedSubstack_inherits_stack_properties X Z
    obtain ⟨hZdm, _hZsep, hZft⟩ := hZprops
    obtain ⟨A0Z, _hAqc, hlftA0Z⟩ := hZft.exists_atlas
    have hZlft : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack (Z.W.toStackOver X) :=
      ⟨hZft.isAlgebraicStack, A0Z, hlftA0Z⟩
    have hVprops := closedSubstack_inherits_stack_properties Y V
    have hΨlft : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack ΨZ := by
      simpa [ΨZ] using
        (stackBaseChange_locallyOfFiniteType
          (ClosedSubstack.liftOver Z.W V.W f (by
            intro T w
            exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj w.property))
          hZlft hVprops.1.isAlgebraicStack p_V)
    let AU : SmoothAtlas ΨZ.X.toSchPseudofunctor :=
      { U := As
        map := qA
        isSmooth := hEtaleToSmooth qA hqAE
        isSurjective := hqAS }
    have hlftΨ : LocallyOfFiniteType (ΨZ.atlasStr AU) :=
      (finite_type_atlas_criterion ΨZ hΨlft.1).1.mpr hΨlft AU
    have hatlas : ΨZ.atlasStr AU = iAs ≫ φ := by
      have hmap : yoneda.map (iAs ≫ φ) =
          homOfStrongTrans (qA ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} liftZV p_V) := by
        have e1 : homOfStrongTrans
            (qA ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} liftZV p_V) =
            homOfStrongTrans (HodgeAtoms.schemeStackMap (iAs ≫ φ)) :=
          homOfStrongTrans_functorial.2.2 hφiso
        rw [e1]
        have hHomOf : ∀ {P Q : Scheme.{u}} (f : P ⟶ Q),
            homOfStrongTrans (HodgeAtoms.schemeStackMap f) = yoneda.map f := by
          intro P Q f
          rw [HodgeAtoms.schemeStackMap_def]
          ext c x
          exact homOfStrongTrans_app _ c x
        rw [hHomOf]
      have h := congrArg (fun τ : yoneda.obj As ⟶ yoneda.obj U_V =>
        (τ.app (op As)) (𝟙 As)) hmap
      change 𝟙 As ≫ (iAs ≫ φ) = ΨZ.atlasStr AU at h
      rw [Category.id_comp] at h
      exact h.symm
    exact hatlas ▸ hlftΨ
  exact ⟨As, iAs, iAs ≫ φ, qA, hiAs, rfl, hψLFT, hqAE, hqAS, ⟨hφiso⟩⟩

end HodgeAtoms.Stack
