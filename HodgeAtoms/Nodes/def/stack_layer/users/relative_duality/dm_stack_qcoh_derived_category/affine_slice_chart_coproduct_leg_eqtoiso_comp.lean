module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
public import Mathlib.AlgebraicGeometry.Limits

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- At a point `s` of the summand, the right whiskering of the isomorphism induced
by `hpre` with the structural map of `V` has forward component equal to the image
of the point equality under the structural functor. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_chart_coproduct_leg_eqtoiso_comp"]
theorem leg_cs3 (X : StackInGroupoids.{u})
    {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor P)
    (K : Type*) (W' : K → Over U) (A : K → Scheme.{u}) [Limits.HasCoproduct A]
    (e : ∀ k, (W' k).left.V ≅ AlgSpace.ofScheme.obj (A k))
    (V : Over U) (ι : ∀ k, W' k ⟶ V) (ψ : V.left.V ≅ AlgSpace.ofScheme.obj (∐ A))
    (k : K) (hpre : yoneda.map (Limits.Sigma.ι A k) ≫ ψ.inv.hom =
      (e k).inv.hom ≫ (EtaleSiteHom.φ (ι k).left).hom)
    (T : Scheme.{u}ᵒᵖ) (s : T.unop ⟶ A k) :
    let hpt : ψ.inv.hom.app T (s ≫ Limits.Sigma.ι A k) =
        (EtaleSiteHom.φ (ι k).left).hom.app T ((e k).inv.hom.app T s) :=
      congrArg (fun g => g.app T s) hpre
    (((@Bicategory.whiskerRightIso SchPseudofunctor.{u} _ _ _ _ _ _
      (eqToIso (congrArg CategoryTheory.Pseudofunctor.ofPresheafMap hpre))
      V.left.v).hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
    (V.left.v.app ⟨T⟩).toFunctor.map
      (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) hpt)) := by
  intro hpt
  refine congrArg (V.left.v.app ⟨T⟩).toFunctor.map ?_
  exact Discrete.hom_eq

end HodgeAtoms.Stack
