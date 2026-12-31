module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_transport
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_transport_composite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_identity
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.two_fiber_product_pi1_fully_faithful
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_trivialization
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- Let `π` be fully faithful on fibres and let `p` be `π` preceded by an equivalence `k`. Then
the first projection of `F ×_Z W` is an equivalence, and the resulting transport `F ⟶ W` is an
equivalence over `Z`. -/
theorem StackOver.twoFibreProductTransport_of_fullyFaithful {S : Scheme.{u}}
    {F Z W : StackOver S} (π : StackOver.Hom F Z) (p : StackOver.Hom W Z)
    (hπ : ∀ b : Scheme.{u}ᵒᵖ,
      (π.left.app ⟨b⟩).toFunctor.Full ∧ (π.left.app ⟨b⟩).toFunctor.Faithful)
    (k : StackInGroupoids.Hom W.X F.X) (hk : k.IsFiberwiseEquiv)
    (i : Pseudofunctor.StrongTrans.Modification (k.vcomp π.left) p.left)
    (hi : ∀ U, IsIso (i.app U)) :
    (∀ U, ((StackOver.twoFibreProductFst π p).left.app U).toFunctor.IsEquivalence) ∧
    (∀ h : ∀ U, ((StackOver.twoFibreProductFst π p).left.app U).toFunctor.IsEquivalence,
      let e := StackOver.twoFibreProductTransport π p h
      e.left.IsFiberwiseEquiv ∧ IsProperStack e.left ∧
      (∃ comm : Pseudofunctor.StrongTrans.Modification (e.left.vcomp p.left) π.left,
        ∀ U, IsIso (comm.app U))) := by
  have hk' : ∀ U, (k.app U).toFunctor.IsEquivalence :=
    fun U => (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).1 hk U.as.unop
  have hπ' : ∀ U, (π.left.app U).toFunctor.Full ∧ (π.left.app U).toFunctor.Faithful :=
    fun U => hπ U.as
  have I : ∀ U, (k.app U).toFunctor ⋙ (π.left.app U).toFunctor ≅ (p.left.app U).toFunctor :=
    fun U => Cat.Hom.toNatIso (@asIso _ _ _ _ (i.app U) (hi U))
  have hp : ∀ U, (p.left.app U).toFunctor.Full ∧ (p.left.app U).toFunctor.Faithful := by
    intro U
    have := hk' U
    have := (hπ' U).1
    have := (hπ' U).2
    have ffπ := Functor.FullyFaithful.ofFullyFaithful (π.left.app U).toFunctor
    have ffk := Functor.FullyFaithful.ofFullyFaithful (k.app U).toFunctor
    have ff := (ffk.comp ffπ).ofIso (I U)
    exact ⟨ff.full, ff.faithful⟩
  refine ⟨fun U => ?_, fun h => ?_⟩
  · change (CategoricalPullback.π₁ (π.left.app U).toFunctor (p.left.app U).toFunctor).IsEquivalence
    have := hk' U
    have := (hp U).1
    have := (hp U).2
    have hff := twoFiberProduct_pi1_fullyFaithful (π.left.app U).toFunctor
      (p.left.app U).toFunctor (Functor.FullyFaithful.ofFullyFaithful _)
    have : (CategoricalPullback.π₁ (π.left.app U).toFunctor
        (p.left.app U).toFunctor).EssSurj := by
      refine ⟨fun x => ?_⟩
      let y := (k.app U).toFunctor.objPreimage x
      let ε := (k.app U).toFunctor.objObjPreimageIso x
      exact ⟨⟨x, y, (π.left.app U).toFunctor.mapIso ε.symm ≪≫ (I U).app y⟩, ⟨Iso.refl _⟩⟩
    have := hff.1
    have := hff.2
    exact { }
  · intro e
    have J : ∀ U, (e.left.app U).toFunctor ⋙ (p.left.app U).toFunctor ≅
        (π.left.app U).toFunctor := fun U =>
      Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
        (StackOver.twoFibreProductTransportCompIso π p h) U)
    have he : ∀ U, (e.left.app U).toFunctor.IsEquivalence := by
      intro U
      have := hk' U
      have := (hπ' U).1
      have := (hπ' U).2
      have := (hp U).1
      have := (hp U).2
      have : (e.left.app U).toFunctor.Faithful := Functor.Faithful.of_comp_iso (J U)
      have : (e.left.app U).toFunctor.Full := Functor.Full.of_comp_faithful_iso (J U)
      have : (e.left.app U).toFunctor.EssSurj := by
        refine ⟨fun w => ⟨(k.app U).toFunctor.obj w, ⟨?_⟩⟩⟩
        exact (p.left.app U).toFunctor.preimageIso ((J U).app _ ≪≫ (I U).app w)
      exact { }
    have hfe : e.left.IsFiberwiseEquiv :=
      (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).2 fun T => he _
    refine ⟨hfe, IsRepresentableWith.of_fiberwiseEquiv e.left hfe IsProperHom
      (fun T => isProperHom_id T), ?_⟩
    let θ := StackOver.twoFibreProductTransportCompIso π p h
    exact ⟨θ.hom.as, fun U => ⟨θ.inv.as.app U,
      congrArg (fun x => x.as.app U) θ.hom_inv_id, congrArg (fun x => x.as.app U) θ.inv_hom_id⟩⟩

/-- The comparison of `M_a(Z) ×_{M_a(Y)} M_a(X)` with `M_a(W)`, for a closed immersion
`M_a(X) ⟶ M_a(Y)` and a 2-Cartesian square of quotients with apex `[W/G]`. -/
theorem stackActionMixedQuotientMapAlong_comparison {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {C : StackOver S} (c : StackOver.Hom C (quotientStackOver G.X (Over.mk (𝟙 S))))
    (X Y Z W : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (AZ : CoherentGroupPresheafAction (yonedaGrp.obj G) Z.val)
    (AW : CoherentGroupPresheafAction (yonedaGrp.obj G) W.val)
    (f : A.action ⟶ D.action) (g : AZ.action ⟶ D.action) (r : AW.action ⟶ AZ.action)
    (hq : ∃ q : StackInGroupoids.Hom (stackActionQuotient G W AW).X
        (stackActionQuotient G X A).X,
      IsTwoCartesian q (stackActionQuotientMap G W Z AW AZ r).left
        (stackActionQuotientMap G X Y A D f).left (stackActionQuotientMap G Z Y AZ D g).left)
    (hm : IsClosedImmersion (stackActionMixedQuotientMapAlong G X A c Y D f).left) :
    let g_a := stackActionMixedQuotientMapAlong G Z AZ c Y D g
    let p := stackActionMixedQuotientMapAlong G W AW c Z AZ r
    let m := stackActionMixedQuotientMapAlong G X A c Y D f
    let π := StackOver.twoFibreProductFst g_a m
    (∀ U, ((StackOver.twoFibreProductFst π p).left.app U).toFunctor.IsEquivalence) ∧
    (∀ hπ : ∀ U, ((StackOver.twoFibreProductFst π p).left.app U).toFunctor.IsEquivalence,
      let e := StackOver.twoFibreProductTransport π p hπ
      e.left.IsFiberwiseEquiv ∧ IsProperStack e.left ∧
      (∃ comm : Pseudofunctor.StrongTrans.Modification (e.left.vcomp p.left) π.left,
        ∀ U, IsIso (comm.app U))) := by
  intro g_a p m π
  obtain ⟨q, hq⟩ := hq
  have sm := stackActionMixedQuotientMapAlong_isTwoCartesian G X A c Y D f
  have sg := stackActionMixedQuotientMapAlong_isTwoCartesian G Z AZ c Y D g
  have sp := stackActionMixedQuotientMapAlong_isTwoCartesian G W AW c Z AZ r
  have sF := stackTwoFibreProductCartesianCell_isTwoCartesian g_a.left m.left
  have hF := isTwoCartesian_paste_left (isTwoCartesian_swap sm) (isTwoCartesian_swap sF) rfl rfl
  have hW := isTwoCartesian_paste_left hq (isTwoCartesian_swap sp) rfl rfl
  obtain ⟨cell⟩ := IsTwoCartesian.twoCell sg
  have hF' := isTwoCartesian_of_iso_bottom cell hF
  obtain ⟨k, hk, ⟨i, hi⟩, -⟩ := exists_apex_equivalence_both_edges hW hF'
  have hπc : IsClosedImmersion π.left :=
    isRepresentableWith_fst_of_isTwoCartesian sF hm
  exact StackOver.twoFibreProductTransport_of_fullyFaithful π p
    (fun b => ⟨(isClosedImmersion_fibrewise_fullyFaithful π.left hπc b.unop).2,
      (isClosedImmersion_fibrewise_fullyFaithful π.left hπc b.unop).1⟩) k
    ((StackInGroupoids.Hom.isFiberwiseEquiv_iff _).2 fun T => hk _) i hi

end HodgeAtoms.Stack
