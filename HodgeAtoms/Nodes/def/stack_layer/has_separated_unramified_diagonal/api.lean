module

public import HodgeAtoms.Nodes.«def».stack_layer.has_separated_unramified_diagonal
public import HodgeAtoms.Nodes.«def».stack_layer.relative_stack_diagonal
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.def.stack_layer.representable_with
public import HodgeAtoms.Nodes.def.stack_layer.separated_space_hom
public import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic
import all HodgeAtoms.Nodes.«def».stack_layer.has_separated_unramified_diagonal

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Unfold `HasSeparatedUnramifiedDiagonal` as representability of the relative diagonal with
separated projections and unramified composites from étale presentations. -/
theorem hasSeparatedUnramifiedDiagonal_iff {X S : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom X S) :
    HasSeparatedUnramifiedDiagonal p ↔
      let d : StackInGroupoids.Hom X (twoFibreProductStack p p) :=
        relativeStackDiagonal.{u, u + 1} (C := Scheme.{u})
          (X := X.toSchPseudofunctor) (Y := S.toSchPseudofunctor) p
      IsRepresentableWith (fun _ _ q => IsSeparatedHom q ∧ HoldsViaSome @Unramified q) d := by
  rfl

end HodgeAtoms.Stack
