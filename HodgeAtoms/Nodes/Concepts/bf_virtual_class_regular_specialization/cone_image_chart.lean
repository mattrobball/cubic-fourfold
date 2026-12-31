module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.image_class
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_immersion_composition_on_stacks
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_fiberwise_lift.api
public section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- A chart for a closed substack followed by a closed immersion charts
its image, provided the defining substack pulls back and every image object lifts. -/
theorem coneSpecialization_imageChart {k : Type} [Field k]
    {V W : StackOver (Spec (CommRingCat.of k))}
    (z : StackOver.Hom V W) (hz : IsClosedImmersion z.left)
    (C : ClosedSubstack V.X) (C' : ClosedSubstack W.X)
    (hC : C'.inverseImage z.left = C)
    (himage : ∀ T y, C'.objects.prop T y →
      ∃ x, Nonempty ((z.left.app T).toFunctor.obj x ≅ y))
    {P U : StackInGroupoids.{0}} {q : StackInGroupoids.Hom P C.toStack}
    {l : StackInGroupoids.Hom P U} {b : StackInGroupoids.Hom U W.X}
    (sq : IsTwoCartesian q l ((C.inclusionOver V).left.vcomp z.left) b) :
    ∃ q' : StackInGroupoids.Hom P C'.toStack, IsTwoCartesian q' l (C'.inclusionOver W).left b := by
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
    have := C'.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms T
    exact ⟨⟨x, (hmem T x).mpr ((C'.objects.prop T).prop_of_iso i.symm hy)⟩, ⟨i⟩⟩
  let idW : StackInGroupoids.Hom W.X W.X := Pseudofunctor.StrongTrans.id W.X.toSchPseudofunctor
  have h : IsTwoCartesian e.left g.left (C'.inclusionOver W).left idW := by
    have iso : @Iso _ Pseudofunctor.StrongTrans.homCategory
        (e.left.vcomp (C'.inclusionOver W).left) (g.left.vcomp idW) :=
      (eqToIso (C'.liftOverStack_comp g hin)) ≪≫
        (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) g.left).symm
    refine isTwoCartesian_of_isFiberwiseEquiv he (StackInGroupoids.Hom.isFiberwiseEquiv_id W.X)
      iso.hom.as ?_
    intro T
    rw [← Pseudofunctor.StrongTrans.isoApp_hom]
    infer_instance
  exact ⟨q.vcomp e.left, isTwoCartesian_of_iso_bottom
    (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) b)
      (isTwoCartesian_paste_left h sq rfl rfl)⟩

end HodgeAtoms.Stack
