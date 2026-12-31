module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.image_class
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.off_diagonal.closed_immersion_image
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_immersion_composition_on_stacks
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.precomp_equiv_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_base_cone_grading_public.ChartwiseTranslationQuotient.of_subcone_charts.api

import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Transport a closed substack along a closed immersion followed by an equivalence,
keeping both its scheme-theoretic inverse image and its Chow class. -/
theorem coneSpecialization_imageClass {k : Type} [Field k]
    {C V W : StackOver (Spec (CommRingCat.of k))}
    (hC : IsSeparatedDMFiniteType C) (hV : IsSeparatedDMFiniteType V) (hW : IsSeparatedDMFiniteType W)
    (i : StackOver.Hom C V) (hi : IsClosedImmersion i.left) (pi : IsProperMorphismDMStacks hC hV i)
    (a : StackOver.Hom V W) (ha : a.left.IsFiberwiseEquiv) (pa : IsProperMorphismDMStacks hV hW a)
    (A : ClosedSubstack C.X) :
    ∃ B : ClosedSubstack W.X, B.inverseImage (i.left.vcomp a.left) = A ∧
      (∀ T y, B.objects.prop T y → ∃ x, Nonempty (((i.left.vcomp a.left).app T).toFunctor.obj x ≅ y)) ∧
      ∀ d : ℤ, closedSubstackFundamentalChowClass W hW B d =
        chowProperPushforward k d hV hW a pa (chowProperPushforward k d hC hV i pi
          (closedSubstackFundamentalChowClass C hC A d)) := by
  let z : StackOver.Hom C W := @CategoryStruct.comp (Over (schemeStack (Spec (CommRingCat.of k)))) _
    C.toOver V.toOver W.toOver i a
  have hac : IsClosedImmersion a.left :=
    (isClosedImmersion_iff_isRepresentableWith _).mpr
      (isRepresentableWith_of_iso (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) a.left)
        ((isClosedImmersion_iff_isRepresentableWith _).mp
          (IsClosedImmersion.precomp_fiberwiseEquiv a.left ha _ (isClosedImmersion_id W.X))))
  have hz : IsClosedImmersion z.left := closedImmersionCompositionOnStacks i.left a.left hi hac
  have pz := dmStackProperComposition hC hV hW i a pi pa
  let g : StackOver.Hom (A.toStackOver C) W :=
    @CategoryStruct.comp (Over (schemeStack (Spec (CommRingCat.of k)))) _
      (A.toStackOver C).toOver C.toOver W.toOver (A.inclusionOver C) z
  obtain ⟨B, _, _, _, hB⟩ := closedSubstack_of_stackClosedImmersion g
    (closedImmersionCompositionOnStacks _ _ A.isClosedImmersion hz)
  have him : ∀ T y, B.objects.prop T y → ∃ x, Nonempty ((z.left.app T).toFunctor.obj x ≅ y) := by
    intro T y hy
    obtain ⟨x, hx⟩ := (hB T.as.unop y).mp hy
    exact ⟨x.obj, hx⟩
  have heq : B.inverseImage z.left = A := by
    apply le_antisymm
    · intro T x hx
      obtain ⟨y, ⟨e⟩⟩ := (hB T.as.unop _).mp ((ClosedSubstack.mem_inverseImage_iff B z.left T x).mp hx)
      obtain ⟨h₁, h₂⟩ := isClosedImmersion_fibrewise_fullyFaithful z.left hz T.as.unop
      have := A.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms T
      exact (A.objects.prop T).prop_of_iso
        ((z.left.app T).toFunctor.preimageIso (X := y.obj) (Y := x) e) y.property
    · intro T x hx
      exact (ClosedSubstack.mem_inverseImage_iff B z.left T x).mpr
        ((hB T.as.unop _).mpr ⟨⟨x, hx⟩, ⟨Iso.refl _⟩⟩)
  refine ⟨B, heq, him, fun d => ?_⟩
  exact (chowProperPushforward_fundamentalClass_of_image hC hW z hz pz A B heq him d).trans
    (LinearMap.congr_fun (chowProperPushforward_comp_eq_of_iso hC hV hW i a z pi pa pz
      ⟨Iso.refl _⟩ d) _)

end HodgeAtoms.Stack
