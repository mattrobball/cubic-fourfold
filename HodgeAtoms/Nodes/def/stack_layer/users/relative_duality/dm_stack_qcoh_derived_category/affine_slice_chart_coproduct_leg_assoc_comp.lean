module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- On each test scheme the associator for the inverse presentation of `W' k`,
the leg `ι k` and the structural map of `V` acts by the identity at every point of `A k`. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_chart_coproduct_leg_assoc_comp"]
theorem leg_cs5 (X : StackInGroupoids.{u})
    {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor P)
    (K : Type*) (W' : K → Over U) (A : K → Scheme.{u})
    (e : ∀ k, (W' k).left.V ≅ AlgSpace.ofScheme.obj (A k))
    (V : Over U) (ι : ∀ k, W' k ⟶ V)
    (k : K) (T : Scheme.{u}) (s : T ⟶ A k) :
    ((@Bicategory.associator SchPseudofunctor.{u} _
      (schemeStack (A k)).toSchPseudofunctor (ofAlgSpace (W' k).left.V).toSchPseudofunctor
      (ofAlgSpace V.left.V).toSchPseudofunctor X.toSchPseudofunctor
      (Pseudofunctor.ofPresheafMap (e k).inv.hom)
      (Pseudofunctor.ofPresheafMap (EtaleSiteHom.φ (ι k).left).hom)
      V.left.v).hom.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk s)) = 𝟙 _ := by
  exact Functor.associator_hom_app
    ((Pseudofunctor.ofPresheafMap (e k).inv.hom).app ⟨op T⟩).toFunctor
    ((Pseudofunctor.ofPresheafMap (EtaleSiteHom.φ (ι k).left).hom).app ⟨op T⟩).toFunctor
    (V.left.v.app ⟨op T⟩).toFunctor (ULift.up (Discrete.mk s))

end HodgeAtoms.Stack
