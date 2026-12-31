module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.representation_exists

/-!
# A chosen algebraic-space representation of a base change of a morphism of `X_et`

New-layer restatement (over all schemes of a universe `u`, no base) of the old
`etaleSiteHomRepresentation` (stated there over `Spec ℂ` at universe 0; nothing in it uses the
complex numbers).
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- For a morphism `f : U ⟶ V` of `X_et`, a scheme `T` and a morphism `t : h_T ⟶ h_{V}`, a
chosen representation by an algebraic space of the 2-fibre product of the stack morphism
`h_φ : h_U ⟶ h_V` induced by the underlying map `φ` of `f` with `t`, chosen from
`representation_exists`. -/
@[blueprint "def.stack_layer.users.relative_duality.representation"]
def etaleSiteHomRepresentation {X : SchPseudofunctor.{u}} (U V : AlgebraicSpaceEtaleObject X)
    (f : U ⟶ V) (T : Scheme.{u})
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans (ofAlgSpace V.V).toSchPseudofunctor) :
    SpaceRep
      (show StackInGroupoids.Hom (ofAlgSpace U.V) (ofAlgSpace V.V) from
        HodgeAtoms.Stack.ofPresheafHom (EtaleSiteHom.φ f).hom) t :=
  Classical.choice (private_decl% (representation_exists U V f T t))

end HodgeAtoms.Stack
