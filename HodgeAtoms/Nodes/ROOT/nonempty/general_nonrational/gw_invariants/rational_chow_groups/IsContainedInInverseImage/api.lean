module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage
import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Characterization of `IsContainedInInverseImage` as the fibrewise inclusion of object properties. -/
theorem isContainedInInverseImage_iff {X Y : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X Y)
    (V : ClosedSubstack Y) (Z : ClosedSubstack X) :
    IsContainedInInverseImage f V Z ↔
      Z.objects.prop ≤ (HodgeAtoms.Stack.inverseImage f V.objects).prop := by
  unfold IsContainedInInverseImage
  rfl

/-- If `Z` is contained in the inverse image of `V` under `f`, then the image under `f` of any
object satisfying `Z`'s property satisfies `V`'s property. -/
theorem isContainedInInverseImage_apply {X Y : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X Y}
    {V : ClosedSubstack Y} {Z : ClosedSubstack X}
    (h : IsContainedInInverseImage f V Z) (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x : X.toSchPseudofunctor.obj T) (hx : Z.objects.prop T x) :
    V.objects.prop T ((f.app T).toFunctor.obj x) :=
  (inverseImage_prop_iff f V.objects T x).mp
    ((isContainedInInverseImage_iff f V Z).mp h T x hx)

end HodgeAtoms.Stack
