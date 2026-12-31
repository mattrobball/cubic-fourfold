module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
public import TauCeti.AlgebraicGeometry.Stack.Yoneda
public import Mathlib.AlgebraicGeometry.Limits

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory
/-- The inverse of the right whiskering of the equality-induced isomorphism for the
second precomposition equation `hpre2`: on underlying presheaves
`yoneda.map (Sigma.ι A k) ≫ θ.hom = (e k).inv.hom ≫ (EtaleSiteHom.φ (f k).left).hom`,
i.e. `θ` after the coproduct inclusion equals the `f k` presheaf map after the inverse
of `e k`. Applying `Pseudofunctor.ofPresheafMap` to both sides gives two strong
transformations between discrete pseudofunctors; `eqToIso` of the resulting equality is
the isomorphism `H` between them, and `Bicategory.whiskerRightIso H Z.left.v` right-whiskers
`H` by the structural strong transformation `Z.left.v` of `Z`. At a scheme `T`
(in the opposite category), a point `x` of `(W' k).left.V` over `T`, and the resulting
point `s = (e k).hom.hom.app T x` of `A k` over `T`, the inverse component equals the
image under `Z.left.v` at `T` of `eqToHom` for the reversed point equality `hpt2.symm`,
from the `f k`-side point to the `θ`-side point. For a reflexive `hpre2 k` both inverse
components are identities; in general reversing the point equality gives the direction
of the inverse. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_chart_coproduct_leg_eqtoiso_comp_inv"]
theorem leg_cs3p (X : StackInGroupoids.{u})
    {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor P)
    (K : Type*) (W' : K → Over U) (A : K → Scheme.{u}) [Limits.HasCoproduct A]
    (e : ∀ k, (W' k).left.V ≅ AlgSpace.ofScheme.obj (A k))
    (Z : Over U) (f : ∀ k, W' k ⟶ Z)
    (θ : AlgSpace.ofScheme.obj (∐ A) ⟶ Z.left.V)
    (hpre2 : ∀ k, (yoneda.map (Limits.Sigma.ι A k)) ≫ θ.hom =
      (e k).inv.hom ≫ (EtaleSiteHom.φ (f k).left).hom)
    (k : K) (T : Scheme.{u}ᵒᵖ) (x : (W' k).left.V.obj.obj T)
    (hpt2 : θ.hom.app T ((e k).hom.hom.app T x ≫ Limits.Sigma.ι A k) =
      (EtaleSiteHom.φ (f k).left).hom.app T
        ((e k).inv.hom.app T ((e k).hom.hom.app T x))) :
    (((@Bicategory.whiskerRightIso SchPseudofunctor.{u} _
        (schemeStack (A k)).toSchPseudofunctor
        (ofAlgSpace Z.left.V).toSchPseudofunctor X.toSchPseudofunctor _ _
        (eqToIso (congrArg CategoryTheory.Pseudofunctor.ofPresheafMap (hpre2 k)))
        Z.left.v).inv.as.app
      ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk ((e k).hom.hom.app T x)))) =
    (Z.left.v.app ⟨T⟩).toFunctor.map
      (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) hpt2.symm)) := by
  refine congrArg (Z.left.v.app ⟨T⟩).toFunctor.map ?_
  exact Discrete.hom_eq

end HodgeAtoms.Stack
