module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_effectivity_morphism_identifies.exists_iso_lift_of_fibrewiseFF
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_effectivity_saturated_image_closed_substack
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open_public.fullSubstackLift
public import TauCeti.CategoryTheory.Sites.Descent.StrongTrans
public import Mathlib.CategoryTheory.ObjectProperty.Equivalence
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local instance morphismStrongTransHomCategory {X Y : SchPseudofunctor.{u}} :
    Category (Pseudofunctor.StrongTrans X Y) :=
  Bicategory.homCategory X Y

/-- Uniqueness of a 2-isomorphism between equivalences over a closed immersion. -/
theorem test_unique_iso
    {C₁ C₂ N : StackInGroupoids.{u}}
    (incl₁ : StackInGroupoids.Hom C₁ N)
    (incl₂ : StackInGroupoids.Hom C₂ N)
    (h₂ : IsClosedImmersion incl₂)
    (e e₂ : Bicategory.Equivalence C₁.toSchPseudofunctor C₂.toSchPseudofunctor)
    (overN : e.hom ≫ incl₂ ≅ incl₁)
    (overN₂ : e₂.hom ≫ incl₂ ≅ incl₁) :
    ∃! (θ : e.hom ≅ e₂.hom),
      Bicategory.whiskerRightIso θ incl₂ ≪≫ overN₂ = overN := by
  let ηiso : e.hom ≫ incl₂ ≅ e₂.hom ≫ incl₂ := overN ≪≫ overN₂.symm
  obtain ⟨η, hη⟩ := HodgeAtoms.IntrinsicConeDescent.exists_iso_lift_of_fibrewiseFF
    incl₂ (fun b => by
      have h := isClosedImmersion_fibrewise_fullyFaithful incl₂ h₂ b.as.unop
      exact ⟨h.2, h.1⟩) ηiso
  have hηiso : Bicategory.whiskerRightIso η incl₂ = ηiso := by
    apply Iso.ext
    exact hη
  have hη' : Bicategory.whiskerRightIso η incl₂ ≪≫ overN₂ = overN := by
    rw [hηiso]
    apply Iso.ext
    simp [ηiso, Category.assoc]
  refine ⟨η, hη', ?_⟩
  intro θ hθ
  have hcancel : Bicategory.whiskerRightIso θ incl₂ =
      Bicategory.whiskerRightIso η incl₂ := by
    apply Iso.ext
    have h1 := congrArg (fun α : (e.hom ≫ incl₂) ≅ incl₁ => α.hom) hθ
    have h2 := congrArg (fun α : (e.hom ≫ incl₂) ≅ incl₁ => α.hom) hη'
    apply (cancel_mono overN₂.hom).mp
    exact h1.trans h2.symm
  apply Iso.ext
  apply CategoryTheory.Pseudofunctor.StrongTrans.homCategory.ext
  intro b
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext k
  have hff := isClosedImmersion_fibrewise_fullyFaithful incl₂ h₂ b.as.unop
  haveI : (incl₂.app b).toFunctor.Faithful := hff.1
  haveI : (incl₂.app b).toFunctor.Full := hff.2
  apply (incl₂.app b).toFunctor.map_injective
  have hcomp := congrArg
    (fun α : (e.hom ≫ incl₂) ≅ (e₂.hom ≫ incl₂) =>
      (α.hom.as.app b).toNatTrans.app k) hcancel
  exact hcomp

end HodgeAtoms.Stack
