module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.torus_fixed_diagram
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.stackActionQuotientProjection
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_descent_transport
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_is_stack
import Mathlib.Data.Fintype.Order

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory MonObj

universe u

namespace HodgeAtoms.Stack

/-- A pseudofunctor presenting the equivariant torsor category over the scheme slice is
an fppf stack in groupoids. -/
@[blueprint "stack_action_quotient_descent"]
theorem stackActionQuotient_isStack {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (e : F.CoGrothendieck ≌ StackActionQuotientTotal G A)
    (he : e.functor ⋙ stackActionQuotientProjection G A =
      Pseudofunctor.CoGrothendieck.forget F) :
    (∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)) ∧
      F.IsStack (Scheme.fppfTopology.over S) := by
  obtain ⟨hgrp, hstack⟩ := stackActionQuotientTotal_isStack_and_isGroupoid G X A
  exact transport_isStack_of_equivalence_forget_eq e he hgrp hstack

end HodgeAtoms.Stack
