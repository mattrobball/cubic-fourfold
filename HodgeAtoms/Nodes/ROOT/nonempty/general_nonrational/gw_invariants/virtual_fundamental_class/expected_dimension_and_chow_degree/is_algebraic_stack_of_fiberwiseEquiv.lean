module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.def.stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.etale_chart
import HodgeAtoms.Nodes.def.stack_layer.representable_with
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.atlas_facts

/-! # Algebraicity of a fiberwise-equivalent source stack

If a morphism of stacks in groupoids `e : X ⟶ Y` is a fiberwise equivalence and `Y` is an
algebraic stack, then `X` is an algebraic stack: maps from schemes to `X` are representable
by cancelling `e` on the right, and a smooth atlas of `Y` lifts through `e` to a smooth atlas
of `X`. -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- If `e : X ⟶ Y` is a fiberwise equivalence of stacks in groupoids and `Y` is an algebraic
stack, then `X` is an algebraic stack. -/
@[blueprint "expected_dimension_and_chow_degree.isAlgebraicStack_of_fiberwiseEquiv"]
theorem isAlgebraicStack_of_fiberwiseEquiv {X Y : StackInGroupoids.{u}}
    (e : StackInGroupoids.Hom X Y) (he : e.IsFiberwiseEquiv)
    (hY : IsAlgebraicStack Y) : IsAlgebraicStack X where
  diagonal := fun T a =>
    isRepresentableWith_of_postcomp_fiberwiseEquiv a e he
      (hY.diagonal T (a.vcomp e))
  nonempty_smoothAtlas := by
    obtain ⟨A⟩ := hY.nonempty_smoothAtlas
    obtain ⟨L', ⟨hL'⟩⟩ := exists_lift_of_isFiberwiseEquiv e he A.U A.map
    have hsmComp : IsRepresentableWith (HoldsViaSome @Smooth) (L'.vcomp e) :=
      isRepresentableWith_of_iso hL'.symm A.isSmooth
    have hsm : IsRepresentableWith (HoldsViaSome @Smooth) L' :=
      isRepresentableWith_of_postcomp_fiberwiseEquiv L' e he hsmComp
    have hsurjComp : IsRepresentableWith (HoldsViaSome @Surjective) (L'.vcomp e) :=
      isRepresentableWith_of_iso hL'.symm A.isSurjective
    have hsurj : IsRepresentableWith (HoldsViaSome @Surjective) L' :=
      isRepresentableWith_of_postcomp_fiberwiseEquiv L' e he hsurjComp
    exact ⟨{ U := A.U, map := L', isSmooth := hsm, isSurjective := hsurj }⟩

end HodgeAtoms.Stack
