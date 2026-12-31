module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import Mathlib.AlgebraicGeometry.OpenImmersion

/-! # Representable open immersions of stacks

For pseudofunctors on all schemes (any universe, no base), a morphism whose 2-fibre product with
every scheme is represented by a scheme, with projection an open immersion.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A morphism `f : Y ⟶ X` of stacks is a representable open immersion when, for every scheme
`T` and every `t : h_T ⟶ X`, the 2-fibre product `Y ×_X h_T` is represented by an algebraic space
that is (isomorphic to) the functor of points of a scheme `U`, and the projection `U ⟶ T` is an
open immersion of schemes. -/
@[blueprint "def.stack_layer.users.concepts.representable_open_immersion"]
def representableOpenImmersion (X Y : SchPseudofunctor.{u}) (f : Y.StrongTrans X) : Prop :=
  IsRepresentableWith
    (fun Z _ q => ∃ (U : Scheme.{u}) (e : Z ≅ yoneda.obj U),
      IsOpenImmersion (yoneda.preimage (e.inv ≫ q)))
    f

end HodgeAtoms.Stack
