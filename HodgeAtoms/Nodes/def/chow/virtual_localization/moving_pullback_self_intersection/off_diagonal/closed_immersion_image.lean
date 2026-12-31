module

public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_fiberwise_lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_effectivity_saturated_image_closed_substack

/-!
# The image of a closed immersion of stacks

A closed immersion of stacks over a base is an equivalence onto a closed substack of its target.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A closed immersion `f : Y ⟶ Z` of stacks over `B` factors as an equivalence from `Y` to a closed
substack `S` of `Z` followed by the inclusion of `S`. An object of `Z` lies in `S` exactly when it is
isomorphic to the image of an object of `Y`. -/
theorem closedSubstack_of_stackClosedImmersion
    {B : Scheme.{u}} {Y Z : StackOver B} (f : StackOver.Hom Y Z)
    (hf : IsClosedImmersion f.left) :
    ∃ (S : ClosedSubstack Z.X) (e : StackOver.Hom Y (S.toStackOver Z)),
      e.left.IsFiberwiseEquiv ∧
      @CategoryStruct.comp (Over (schemeStack B)) _ Y.toOver (S.toStackOver Z).toOver Z.toOver e
        (S.inclusionOver Z) = f ∧
      ∀ (T : Scheme.{u}) (z : Z.X.toSchPseudofunctor.obj ⟨op T⟩),
        S.objects.prop ⟨op T⟩ z ↔ ∃ y : Y.X.toSchPseudofunctor.obj ⟨op T⟩,
          Nonempty ((f.left.app ⟨op T⟩).toFunctor.obj y ≅ z) := by
  obtain ⟨S, hS⟩ :=
    HodgeAtoms.IntrinsicConeDescent.closedSubstack_etale_descent_effectivity_saturated_image_closed_substack
      f.left hf
  have hmem : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (z : Z.X.toSchPseudofunctor.obj T),
      S.objects.prop T z ↔ (f.left.app T).toFunctor.essImage z := fun T z =>
    (iff_of_eq (congrArg (fun P => P.prop T z) hS)).trans (saturatedImage_prop_iff f.left T z)
  have hin : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (y : Y.X.toSchPseudofunctor.obj T),
      S.objects.prop T ((f.left.app T).toFunctor.obj y) := fun T y =>
    (hmem T _).mpr (Functor.obj_mem_essImage _ y)
  have hff := fun T : Scheme.{u} => isClosedImmersion_fibrewise_fullyFaithful f.left hf T
  refine ⟨S, S.liftOverStack f hin, ?_, Over.OverMorphism.ext (S.liftOverStack_comp f hin),
    fun T z => hmem ⟨op T⟩ z⟩
  exact S.liftOverStack_isFiberwiseEquiv f hin (fun T => (hff T.as.unop).2)
    (fun T => (hff T.as.unop).1) (fun T x hx => (hmem T x).mp hx)

end HodgeAtoms.Stack
