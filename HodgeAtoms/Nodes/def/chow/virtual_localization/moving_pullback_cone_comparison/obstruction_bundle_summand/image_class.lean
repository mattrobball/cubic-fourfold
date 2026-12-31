module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.image_class.closed_substack_push
import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.closed_substack_finite
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_immersion_composition_on_stacks
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.fundamental_cycle_pushforward_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_fiberwise_lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.closed_substack_inclusion_proper

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option autoImplicit false

/-- Let `z : V ⟶ W` be a closed immersion and let `C'` be the image of a closed substack `C` of `V`:
`C` is the inverse image of `C'` and every object of `C'` comes from `V`. Then the fundamental class
of `C` pushes forward to that of `C'`. -/
theorem chowProperPushforward_fundamentalClass_of_image {k : Type} [Field k]
    {V W : StackOver (Spec (CommRingCat.of k))}
    (hV : IsSeparatedDMFiniteType V) (hW : IsSeparatedDMFiniteType W)
    (z : StackOver.Hom V W) (hz : IsClosedImmersion z.left)
    (hp : IsProperMorphismDMStacks hV hW z)
    (C : ClosedSubstack V.X) (C' : ClosedSubstack W.X)
    (hC : C'.inverseImage z.left = C)
    (himage : ∀ T y, C'.objects.prop T y →
      ∃ x, Nonempty ((z.left.app T).toFunctor.obj x ≅ y)) (d : ℤ) :
    closedSubstackFundamentalChowClass W hW C' d =
      chowProperPushforward k d hV hW z hp (closedSubstackFundamentalChowClass V hV C d) := by
  have hCs := isSeparatedDMFiniteType_closedSubstack V hV C
  have hCs' := isSeparatedDMFiniteType_closedSubstack W hW C'
  have hi := closedSubstack_inclusionOver_isProper hV C hCs
  have hi' := closedSubstack_inclusionOver_isProper hW C' hCs'
  let g : StackOver.Hom (C.toStackOver V) W :=
    @CategoryStruct.comp (Over (schemeStack (Spec (CommRingCat.of k)))) _
      (C.toStackOver V).toOver V.toOver W.toOver (C.inclusionOver V) z
  have hg : IsClosedImmersion g.left :=
    closedImmersionCompositionOnStacks (C.inclusionOver V).left z.left C.isClosedImmersion hz
  have hff := fun T : Scheme.{0} => isClosedImmersion_fibrewise_fullyFaithful g.left hg T
  have hmem : ∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : V.X.toSchPseudofunctor.obj T),
      C.objects.prop T x ↔ C'.objects.prop T ((z.left.app T).toFunctor.obj x) := by
    intro T x
    rw [← hC]
    exact ClosedSubstack.mem_inverseImage_iff C' z.left T x
  have hin : ∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (x : (C.toStackOver V).X.toSchPseudofunctor.obj T),
      C'.objects.prop T ((g.left.app T).toFunctor.obj x) := fun T x =>
    (hmem T x.obj).mp x.property
  let e : StackOver.Hom (C.toStackOver V) (C'.toStackOver W) := C'.liftOverStack g hin
  have he : e.left.IsFiberwiseEquiv := by
    refine C'.liftOverStack_isFiberwiseEquiv g hin (fun T => (hff T.as.unop).2)
      (fun T => (hff T.as.unop).1) fun T y hy => ?_
    obtain ⟨x, ⟨i⟩⟩ := himage T y hy
    haveI := C'.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms T
    exact ⟨⟨x, (hmem T x).mpr ((C'.objects.prop T).prop_of_iso i.symm hy)⟩, ⟨i⟩⟩
  have hep : IsProperMorphismDMStacks hCs hCs' e :=
    (equiv_isProper_flat_pureDimensionZero hCs hCs' e he).1
  have hgp : IsProperMorphismDMStacks hCs hW g := dmStackProperComposition hCs hV hW _ z hi hp
  have h1 := chowProperPushforward_comp_eq_of_iso hCs hV hW (C.inclusionOver V) z g hi hp hgp
    ⟨Iso.refl _⟩ d
  have h2 := chowProperPushforward_comp_eq_of_iso hCs hCs' hW e (C'.inclusionOver W) g hep hi' hgp
    ⟨eqToIso (C'.liftOverStack_comp g hin)⟩ d
  have htop : chowProperPushforward k d hCs hCs' e hep
      (closedSubstackFundamentalChowClass (C.toStackOver V) hCs
        (top_isClosedSubstack (C.toStackOver V).X).choose d) =
      closedSubstackFundamentalChowClass (C'.toStackOver W) hCs'
        (top_isClosedSubstack (C'.toStackOver W).X).choose d :=
    (chowProperPushforward_cycleClass hCs hCs' e hep d _).trans
      (congrArg (fun c => (rationalChowQuotientComparison (C'.toStackOver W) hCs' d).exists.choose
          (Submodule.Quotient.mk c))
        (closedSubstackFundamentalCycle_pushforward_iso hCs hCs' e hep he d))
  rw [closedSubstackFundamentalChowClass_eq_push_top hW C' hCs' hi' d,
    closedSubstackFundamentalChowClass_eq_push_top hV C hCs hi d, ← htop]
  exact (LinearMap.congr_fun h2 _).symm.trans (LinearMap.congr_fun h1 _)

end HodgeAtoms.Stack
