module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.substack_generic_point_image
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.substack_generic_point_image

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
universe u

/-- A witnessed generic image is exactly an image of a scheme point generic in the substack. -/
theorem isSubstackGenericPointImage_iff (X : StackInGroupoids.{u}) (W : ClosedSubstack X)
    (y : dmFiniteTypeProperStacks.points X) :
    letI : W.objects.IsClosedUnderMapObj := W.isClosedUnderMapObj
    IsSubstackGenericPointImage X W y ↔
      ∃ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W.toStack) (x : T),
        @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology W.toStack)
          (dmFiniteTypeProperStacks.pointOfScheme W.toStack T t x) Set.univ ∧
        dmFiniteTypeProperStacks.pointOfScheme X T (t.vcomp W.objects.ι) x = y := by
  rfl

end HodgeAtoms.Stack
