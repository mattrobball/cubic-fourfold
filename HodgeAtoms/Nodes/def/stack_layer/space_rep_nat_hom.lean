module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import TauCeti.CategoryTheory.Sites.Descent.Discrete

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For an algebraic-space representation `R` of a 2-fibre product `F ×_G h_T`, a morphism of
schemes `u : W ⟶ W'`, and points `x ∈ R.space(W)` and `x' ∈ R.space(W')` satisfying
`x = R.space(u)(x')`, the induced morphism in the fibre of `F ×_G h_T` over `W` from
`R.equiv(W)(x)` to the restriction along `u` of `R.equiv(W')(x')`, obtained by applying
`R.equiv(W)` to the equality morphism in the discrete fibre and composing with the naturality
isomorphism `R.naturality(u)`. -/
@[blueprint "def.stack_layer.space_rep_nat_hom"]
noncomputable def SpaceRep.natHom {F G : SchPseudofunctor.{u}} {f : F.StrongTrans G}
    {T : Scheme.{u}} {t : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    (R : SpaceRep f t) {W W' : Scheme.{u}} (u : W ⟶ W')
    {x : R.space.obj (op W)} {x' : R.space.obj (op W')} (hx : x = R.space.map u.op x') :
    (R.equiv (op W)).obj (show ULift.{u + 1} (Discrete (R.space.obj (op W))) from ⟨⟨x⟩⟩) ⟶
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t u.op).obj
        ((R.equiv (op W')).obj
          (show ULift.{u + 1} (Discrete (R.space.obj (op W'))) from ⟨⟨x'⟩⟩)) :=
  (R.equiv (op W)).map (homOfEq R.space (hx.trans
    (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj (P := R.space) u.op.toLoc
      (show ULift.{u + 1} (Discrete (R.space.obj (op W'))) from ⟨⟨x'⟩⟩)).symm)) ≫
  (R.naturality u.op).hom.app
    (show ULift.{u + 1} (Discrete (R.space.obj (op W'))) from ⟨⟨x'⟩⟩)

end HodgeAtoms.Stack
