module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_object_site_public.schemeObjectSite
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_locally_small

/-!
# The scheme-object étale site of an algebraic space is locally small

For `X : AlgSpace.{u}`, the category underlying `schemeObjectSite (ofAlgSpace X).toSchPseudofunctor`
(the induced category on scheme objects with charts) is locally `u`-small. This is the input that
makes `StructuredArrow Y G.op` essentially `u`-small for every essentially `u`-small `G` and every
`Y`, hence gives limits in `AddCommGrpCat.{u}` of that shape.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The category underlying the scheme-object étale site of an algebraic space `X` is locally
`u`-small: a morphism there is an `EtaleSiteHom`, its algebraic-space component `φ` determines
it (the pointwise isomorphisms `α` live in the discrete fibres of `ofAlgSpace X`, so they are
forced), and algebraic-space hom-types are `u`-small. -/
@[blueprint "def.stack_layer.users.obstruction_theory.scheme_object_site_locally_small"]
instance schemeObjectSite_locallySmall (X : AlgSpace.{u}) :
    LocallySmall.{u} (InducedCategory
      (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)) where
  hom_small A B := by
    have : Small.{u} (A.object.V ⟶ B.object.V) := LocallySmall.hom_small _ _
    refine small_of_injective (f := fun f : A ⟶ B => f.hom.φ) ?_
    intro f g hφ
    apply InducedCategory.hom_ext
    apply EtaleSiteHom.ext_α hφ
    intro T x
    have key : ∀ {D : Type (u + 1)} [Category.{u} D] [IsDiscrete D] {a b c : D}
        (p : a ⟶ b) (q : a ⟶ c), HEq p q := by
      intro D _ _ a b c p q
      have hb : b = c :=
        (IsDiscrete.eq_of_hom p).symm.trans (IsDiscrete.eq_of_hom q)
      subst hb
      exact heq_of_eq (Subsingleton.elim p q)
    exact key (f.hom.α T x).hom (g.hom.α T x).hom

end HodgeAtoms.Stack
