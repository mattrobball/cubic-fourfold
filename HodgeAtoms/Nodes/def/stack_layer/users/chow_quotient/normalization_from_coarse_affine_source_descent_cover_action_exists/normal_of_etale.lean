module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import StacksFrontier.AlgebraicGeometry.Morphisms.WeaklyEtale.Normal
import StacksFrontier.AlgebraicGeometry.Morphisms.WeaklyEtale.Examples

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The source of an étale morphism to a normal scheme is normal (Stacks Project, Tag 0950, via
`AlgebraicGeometry.isNormal_of_weaklyEtale` of StacksFrontier; an étale morphism is weakly étale). -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_action_exists.normal_of_etale"]
theorem isNormalScheme_of_etale {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] [IsNormalScheme Y] :
    IsNormalScheme X := by
  have : Stacks.AlgebraicGeometry.IsNormal Y :=
    ⟨fun y => inferInstance, fun y => inferInstance⟩
  have : WeaklyEtale f := Stacks.AlgebraicGeometry.WeaklyEtale.of_etale f
  have hX : Stacks.AlgebraicGeometry.IsNormal X := Stacks.AlgebraicGeometry.isNormal_of_weaklyEtale f
  exact ⟨fun x => hX.stalk_isDomain x, fun x => hX.stalk_normal x⟩

end HodgeAtoms.Stack
