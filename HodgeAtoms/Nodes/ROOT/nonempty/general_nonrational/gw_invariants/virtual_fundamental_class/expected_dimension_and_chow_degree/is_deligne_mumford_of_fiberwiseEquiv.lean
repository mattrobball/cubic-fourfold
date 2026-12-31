module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.def.stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.etale_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.is_algebraic_stack_of_fiberwiseEquiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.atlas_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso

/-! # Deligne–Mumford-ness of a fiberwise-equivalent source stack

If a morphism of stacks in groupoids `e : X ⟶ Y` is a fiberwise equivalence and `Y` is a
Deligne–Mumford stack, then `X` is a Deligne–Mumford stack: the algebraicity transports by
`isAlgebraicStack_of_fiberwiseEquiv`, and an étale atlas of `Y` lifts through `e` to an étale
atlas of `X`. -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- If `e : X ⟶ Y` is a fiberwise equivalence of stacks in groupoids and `Y` is a
Deligne–Mumford stack, then `X` is a Deligne–Mumford stack. -/
@[blueprint "expected_dimension_and_chow_degree.isDeligneMumford_of_fiberwiseEquiv"]
theorem isDeligneMumford_of_fiberwiseEquiv {X Y : StackInGroupoids.{u}}
    (e : StackInGroupoids.Hom X Y) (he : e.IsFiberwiseEquiv)
    (hY : IsDeligneMumford Y) : IsDeligneMumford X where
  isAlgebraicStack := isAlgebraicStack_of_fiberwiseEquiv e he hY.isAlgebraicStack
  exists_etale_atlas := by
    obtain ⟨V, a, haEt, haSurj⟩ := hY.exists_etale_atlas
    obtain ⟨L', ⟨hL'⟩⟩ := exists_lift_of_isFiberwiseEquiv e he V a
    have hEtComp : IsRepresentableWith (HoldsViaSome @Etale) (L'.vcomp e) :=
      isRepresentableWith_of_iso hL'.symm haEt
    have hEt : IsRepresentableWith (HoldsViaSome @Etale) L' :=
      isRepresentableWith_of_postcomp_fiberwiseEquiv L' e he hEtComp
    have hSurjComp : IsRepresentableWith (HoldsViaSome @Surjective) (L'.vcomp e) :=
      isRepresentableWith_of_iso hL'.symm haSurj
    have hSurj : IsRepresentableWith (HoldsViaSome @Surjective) L' :=
      isRepresentableWith_of_postcomp_fiberwiseEquiv L' e he hSurjComp
    exact ⟨V, L', hEt, hSurj⟩

end HodgeAtoms.Stack
