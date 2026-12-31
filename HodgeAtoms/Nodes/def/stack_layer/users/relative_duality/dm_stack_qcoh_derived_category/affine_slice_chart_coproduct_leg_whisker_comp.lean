module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import TauCeti.CategoryTheory.Sites.Descent.Discrete

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The forward comparison for the inverse presentation followed by the leg,
right-whiskered by the structure map of `V`, acts by the identity at every
`T`-point of `A k`. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_chart_coproduct_leg_whisker_comp"]
theorem leg_cs4 (X : StackInGroupoids.{u})
    {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor P)
    (K : Type*) (W' : K → Over U) (A : K → Scheme.{u})
    (e : ∀ k, (W' k).left.V ≅ AlgSpace.ofScheme.obj (A k))
    (V : Over U) (ι : ∀ k, W' k ⟶ V) (k : K) (T : Scheme.{u})
    (s : T ⟶ A k) :
    (((@Bicategory.whiskerRightIso SchPseudofunctor.{u} _ _ _ _ _ _
      (CategoryTheory.Pseudofunctor.ofPresheafMapComp (e k).inv.hom
        (EtaleSiteHom.φ (ι k).left).hom) V.left.v).hom.as.app
      ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk s))) = 𝟙 _ := by
  -- The comparison is the identity in the discrete fibre of V.
  -- Right whiskering applies the functor v_T to this arrow.
  exact (V.left.v.app ⟨op T⟩).toFunctor.map_id
    (ULift.up (Discrete.mk
      ((EtaleSiteHom.φ (ι k).left).hom.app (op T) ((e k).inv.hom.app (op T) s))))

end HodgeAtoms.Stack
