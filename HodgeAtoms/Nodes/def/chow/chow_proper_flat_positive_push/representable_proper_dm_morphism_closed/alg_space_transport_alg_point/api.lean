module

public import HodgeAtoms.Nodes.«def».chow.chow_proper_flat_positive_push.representable_proper_dm_morphism_closed.alg_space_transport_alg_point
import all HodgeAtoms.Nodes.«def».chow.chow_proper_flat_positive_push.representable_proper_dm_morphism_closed.alg_space_transport_alg_point

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Evaluating `algSpaceToStackPoint A` on the point represented by a field-valued point `a`
yields the quotient class of the lifted discrete stack field point. -/
theorem algSpaceToStackPoint_mk (A : AlgSpace.{u}) (a : FieldPoint A.obj) :
    algSpaceToStackPoint A (Points.mk a) =
      (Quot.mk _
        (⟨a.S, a.isSpecOfField,
          (⟨⟨a.x⟩⟩ : ULift.{u + 1} (Discrete (A.obj.obj (op a.S))))⟩ :
          StackFieldPoint (ofAlgSpace A).toSchPseudofunctor) :
        dmFiniteTypeProperStacks.points (ofAlgSpace A)) := by
  unfold algSpaceToStackPoint
  exact Points.lift_mk _ _ a

end HodgeAtoms.Stack
