module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The base-change projection of the realization bundle sends the class of a field-valued
point of the 2-fibre product stack to the class, in the points of `T`, of its image field
point under the second projection. -/
theorem dmFiniteTypeProperStacks_baseChangePointsProjection_mk {B : Scheme.{u}}
    (𝒳 : StackOver B) (T : Over B)
    (a : StackFieldPoint
      (twoFibreProductStack 𝒳.toBase (HodgeAtoms.schemeStackMap T.hom)).toSchPseudofunctor) :
    dmFiniteTypeProperStacks.baseChangePointsProjection 𝒳 T
        (StackPoints.mk a : dmFiniteTypeProperStacks.baseChangePoints 𝒳 T) =
      Points.mk ⟨a.S, a.isSpecOfField,
        pt (yoneda.obj T.left)
          (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} 𝒳.toBase
            (HodgeAtoms.schemeStackMap T.hom)).app
              (.mk (op a.S))).toFunctor.obj
            (show (TauCeti.Stack.twoFiberProduct.{u + 1, u} 𝒳.toBase
                (HodgeAtoms.schemeStackMap T.hom)).obj
                (.mk (op a.S)) from a.x))⟩ := by
  rfl

end HodgeAtoms.Stack
