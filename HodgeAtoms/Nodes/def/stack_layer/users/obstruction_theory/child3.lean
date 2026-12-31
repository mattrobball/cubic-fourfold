module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_object_site
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom

/-!
# The map from a stored scheme chart to a represented base

New-layer restatement (pseudofunctors on all schemes of a universe `u`, no base) of the old
`schemeChartToBase` (stated there for presheaves on schemes over `Spec ℂ` at universe 0, with a
map of presheaves to the represented base; nothing in it uses the complex numbers). Here `X` is
any pseudofunctor on schemes and the map to the scheme `Z` is a morphism to its stack `h_Z`; a map
of presheaves is the special case of the discrete pseudofunctor of the presheaf.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For a scheme object `A` of `X_et` with stored chart scheme `A.U` and a morphism
`g : X ⟶ h_Z` to the stack of a scheme `Z`, the morphism of schemes `A.U ⟶ Z` underlying the
composite `h_{A.U} ⟶ X ⟶ h_Z` of the natural map of the chart to `X` with `g`. -/
@[blueprint "def.stack_layer.users.obstruction_theory.child3"]
def schemeChartToBase {X : SchPseudofunctor.{u}} (A : SchemeChartEtaleObjectData X)
    {Z : Scheme.{u}} (g : X.StrongTrans (schemeStack Z).toSchPseudofunctor) : A.U ⟶ Z :=
  yoneda.preimage (homOfStrongTrans (X := yoneda.obj A.U) (Y := yoneda.obj Z) (A.toX.vcomp g))

end HodgeAtoms.Stack
