module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp_uc.composite_representation_of_representable
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_separated.cancel_ff.representable_cancel
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The restriction of a finite representable stack morphism to compatible integral closed
substacks is representable by algebraic spaces. -/
@[blueprint "stack_finite_fiber_degree_reduced_image_representable_as_space"]
theorem finitePointFiberDegree_reduced_image_representable_asSpace {B : Scheme.{u}}
    {S X : StackOver B}
    (p : StackOver.Hom S X)
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (hfac : Nonempty (((show W.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
        q.left) ≫
        (show V.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (V.W.inclusionOver X).left)) ≅
      (show W.W.toStack.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor from
        (W.W.inclusionOver S).left) ≫
        (show S.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from p.left)))
    (hfin : IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z ⟶ yoneda.obj T) =>
        MorphismProperty.map (@IsFinite.{u}) yoneda q)
      p.left) :
    IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (f : Z ⟶ yoneda.obj T) => True)
      q.left := by
  classical
  -- Abbreviations for the inclusions and maps
  let iW : W.W.toStack.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor := (W.W.inclusionOver S).left
  let iV : V.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor := (V.W.inclusionOver X).left
  -- Representability with True for p obtained by weakening Finite
  have hrep_p_true : IsRepresentableWith (fun _ _ _ => True) p.left := by
    obtain ⟨hS, hX, hrep⟩ := hfin
    refine ⟨hS, hX, fun T t => ?_⟩
    obtain ⟨R, -⟩ := hrep T t
    exact ⟨R, trivial⟩
  -- Representability with True for the closed inclusions from IsClosedImmersion
  have hrep_iW_true : IsRepresentableWith (fun _ _ _ => True) iW := by
    have hi : IsClosedImmersion iW := W.W.isClosedImmersion
    obtain ⟨hW, hS, hrep⟩ := hi
    refine ⟨hW, hS, fun T t => ?_⟩
    obtain ⟨R, -⟩ := hrep T t
    exact ⟨R, trivial⟩
  have hrep_iV_true : IsRepresentableWith (fun _ _ _ => True) iV := by
    have hi : IsClosedImmersion iV := V.W.isClosedImmersion
    obtain ⟨hV, hX, hrep⟩ := hi
    refine ⟨hV, hX, fun T t => ?_⟩
    obtain ⟨R, -⟩ := hrep T t
    exact ⟨R, trivial⟩
  -- Composition iW >> p is representable with True
  have hrep_comp : IsRepresentableWith (fun _ _ _ => True) (iW ≫ p.left) := by
    have hW := hrep_iW_true.1
    have hX := hrep_p_true.2.1
    have hrep_p := hrep_p_true.2.2
    refine ⟨hW, hX, fun T t => ?_⟩
    obtain ⟨R, -⟩ := hrep_p T t
    obtain ⟨Q⟩ := compositeRepresentation_of_representable iW p.left hrep_iW_true T t R
    exact ⟨Q, trivial⟩
  -- Transport of representability along the compatibility isomorphism
  obtain ⟨e⟩ := hfac
  have hrep_qiV : IsRepresentableWith (fun _ _ _ => True) (q.left ≫ iV) :=
    isRepresentableWith_of_iso e.symm hrep_comp
  -- Cancellation of the fibrewise fully faithful closed inclusion
  have hG : IsGroupoidValued V.W.toStack.toSchPseudofunctor := hrep_iV_true.1
  have hg : ∀ (T : Scheme.{u}),
      ((iV.app ⟨Opposite.op T⟩).toFunctor.Full ∧ (iV.app ⟨Opposite.op T⟩).toFunctor.Faithful) := by
    intro T
    have heq : (iV.app ⟨Opposite.op T⟩).toFunctor = (V.W.objects.prop ⟨Opposite.op T⟩).ι := rfl
    rw [heq]
    have hFF := CategoryTheory.ObjectProperty.fullyFaithfulι (P := V.W.objects.prop ⟨Opposite.op T⟩)
    exact ⟨hFF.full, hFF.faithful⟩
  exact isRepresentableWith_of_comp_fullyFaithful q.left iV hG hg hrep_qiV

end HodgeAtoms.Stack
