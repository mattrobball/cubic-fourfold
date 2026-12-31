module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.scheme_point_etale_fiber_value

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false

/-- Two values of the fiber of a scheme-valued point over an étale chart are equal if their
chart points are equal and their isomorphisms agree after transport along that equality. -/
@[blueprint "stack_etale_scheme_point_fiber_value_ext"]
theorem geometricPointEtaleFiberValue_ext {X : StackInGroupoids.{u}} {T : Scheme.{u}}
    {x : StackInGroupoids.Hom (schemeStack T) X}
    {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {z₁ z₂ : geometricPointEtaleFiberValue x W}
    (hsnd : z₁.snd = z₂.snd)
    (hiso : z₁.iso.hom ≫ (W.v.app ⟨op T⟩).toFunctor.map (eqToHom hsnd) = z₂.iso.hom) :
    z₁ = z₂ := by
  cases z₁ with | mk a₁ b₁ e₁ =>
  cases z₂ with | mk a₂ b₂ e₂ =>
  dsimp at hsnd hiso
  cases a₁ with | mk u₁ =>
  cases a₂ with | mk u₂ =>
  cases u₁; cases u₂
  subst hsnd
  rw [eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id] at hiso
  congr 1
  exact Iso.ext hiso

end HodgeAtoms.Stack
