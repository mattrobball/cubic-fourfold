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
/-- For `s : (yoneda.obj (A k)).obj T`, i.e. `s ∈ A_k(T)`, the `T`-component at
`ULift.up (Discrete.mk s)` of the inverse of the canonical `SchPseudofunctor`
associator for `schemeStackMap (Limits.Sigma.ι A k)`,
`Pseudofunctor.ofPresheafMap ψ.inv.hom` (the presentation inverse `ψ⁻¹`) and the
structural chart map `V.left.v` is the identity. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_chart_coproduct_leg_assoc_inv_comp"]
theorem leg_hA (X : StackInGroupoids.{u})
    {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor P)
    (K : Type*) (W' : K → Over U) (A : K → Scheme.{u})
    [Limits.HasCoproduct A]
    (e : ∀ k, (W' k).left.V ≅ AlgSpace.ofScheme.obj (A k))
    (V : Over U) (ι : ∀ k, W' k ⟶ V)
    (ψ : V.left.V ≅ AlgSpace.ofScheme.obj (∐ A))
    (Z : Over U) (f : ∀ k, W' k ⟶ Z)
    (θ : AlgSpace.ofScheme.obj (∐ A) ⟶ Z.left.V)
    (hpre1 : ∀ k, (yoneda.map (Limits.Sigma.ι A k)) ≫ ψ.inv.hom =
      (e k).inv.hom ≫ (EtaleSiteHom.φ (ι k).left).hom)
    (hpre2 : ∀ k, (yoneda.map (Limits.Sigma.ι A k)) ≫ θ.hom =
      (e k).inv.hom ≫ (EtaleSiteHom.φ (f k).left).hom)
    (k : K) (T : Scheme.{u}ᵒᵖ) (s : (yoneda.obj (A k)).obj T) :
    (((@Bicategory.associator SchPseudofunctor.{u} _
      (schemeStack (A k)).toSchPseudofunctor
      (schemeStack (∐ A)).toSchPseudofunctor
      (ofAlgSpace V.left.V).toSchPseudofunctor X.toSchPseudofunctor
      (schemeStackMap (Limits.Sigma.ι A k))
      (CategoryTheory.Pseudofunctor.ofPresheafMap ψ.inv.hom)
      V.left.v).inv.as.app
      ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk s))) = 𝟙 _ := by
  rfl

end HodgeAtoms.Stack
