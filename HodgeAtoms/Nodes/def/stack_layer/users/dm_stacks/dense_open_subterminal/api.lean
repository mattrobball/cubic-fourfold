module

public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dense_open_subterminal
import all HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dense_open_subterminal

public section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Membership in the dense-open subterminal presheaf is exactly the pointwise condition on an
étale object. -/
@[blueprint "HodgeAtoms.Stack.denseOpenSubterminal_obj_iff"]
theorem denseOpenSubterminal_obj_iff {X : StackInGroupoids.{u}}
    (A : Set (dmFiniteTypeProperStacks.points X))
    (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    Nonempty ((denseOpenSubterminal X A).obj (op W)) ↔
      ∀ (T : AlgebraicGeometry.Scheme.{u})
        (g : AlgSpace.ofScheme.obj T ⟶ W.V) (t : T),
        dmFiniteTypeProperStacks.pointOfScheme X T
          (Pseudofunctor.StrongTrans.vcomp
            (HodgeAtoms.Stack.ofPresheafHom g.hom) W.v) t ∈ A := by
  constructor
  · rintro ⟨h⟩
    exact h.down.down
  · intro h
    exact ⟨⟨⟨h⟩⟩⟩

end HodgeAtoms.Stack
