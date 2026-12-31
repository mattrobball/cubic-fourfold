module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child2
public import HodgeAtoms.Nodes.def.stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.def.stack_layer.space_representation
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom

/-! # Morphisms of schemes as morphisms of stacks: étaleness and representing spaces

New-layer restatement (all schemes of a universe `u`, no base) of the old node
`…scheme_etale_comparison.representable_morphism_etale_iff.child1` (stated there for schemes over
`Spec ℂ`): it pairs its two children.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- For every morphism of schemes `g : X ⟶ T`, `HoldsViaSome @Etale (yoneda.map g)` holds if and
only if `g` is étale. Moreover, for every morphism of schemes `t : T' ⟶ T` and every
representation `R` of the 2-fibre product of the induced maps of discrete stacks `h_X ⟶ h_T` and
`h_{T'} ⟶ h_T` by an algebraic space, the representing space is isomorphic to the functor of
points of the scheme pullback `X ×_T T'`. -/
@[blueprint "def.stack_layer.users.obstruction_theory.child1"]
theorem holdsViaSome_etale_iff_schemePullback :
    (∀ {X T : Scheme.{u}} (g : X ⟶ T), HoldsViaSome @Etale (yoneda.map g) ↔ Etale g) ∧
    (∀ {X T T' : Scheme.{u}} (g : X ⟶ T) (t : T' ⟶ T)
      (R : SpaceRep (HodgeAtoms.Stack.ofPresheafHom (yoneda.map g))
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map t))),
      Nonempty (R.space ≅ yoneda.obj (pullback g t))) :=
  ⟨holdsViaSome_etale_iff_scheme_etale_component,
    scheme_pullback_represents_every_space_representation_component⟩

end HodgeAtoms.Stack
