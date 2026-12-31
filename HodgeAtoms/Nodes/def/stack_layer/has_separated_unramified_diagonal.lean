module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
import HodgeAtoms.Nodes.«def».stack_layer.relative_stack_diagonal
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.def.stack_layer.representable_with
import HodgeAtoms.Nodes.def.stack_layer.separated_space_hom
import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The property that the relative diagonal of a morphism of stacks is representable by
algebraic spaces with separated projections and is unramified after an étale presentation. -/
def HasSeparatedUnramifiedDiagonal {X S : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom X S) : Prop := by
  let d : StackInGroupoids.Hom X (twoFibreProductStack p p) :=
    relativeStackDiagonal.{u, u + 1} (C := Scheme.{u})
      (X := X.toSchPseudofunctor) (Y := S.toSchPseudofunctor) p
  exact IsRepresentableWith (fun _ _ q => IsSeparatedHom q ∧ HoldsViaSome @Unramified q) d

end HodgeAtoms.Stack
