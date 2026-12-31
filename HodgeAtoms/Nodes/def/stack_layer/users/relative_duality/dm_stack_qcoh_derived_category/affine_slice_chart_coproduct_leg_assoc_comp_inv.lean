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

/-- The canonical pointwise associator for the inverse presentation, the underlying
map of `f k`, and the structure map of `Z` has inverse with identity component
at every `T`-valued point of `A k`. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_chart_coproduct_leg_assoc_comp_inv"]
theorem leg_cs5p (X : StackInGroupoids.{u})
    {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor P)
    (K : Type*) (W' : K → Over U) (A : K → Scheme.{u}) [Limits.HasCoproduct A]
    (e : ∀ k, (W' k).left.V ≅ AlgSpace.ofScheme.obj (A k))
    (V : Over U) (ι : ∀ k, W' k ⟶ V) (ψ : V.left.V ≅ AlgSpace.ofScheme.obj (∐ A))
    (Z : Over U) (f : ∀ k, W' k ⟶ Z)
    (θ : AlgSpace.ofScheme.obj (∐ A) ⟶ Z.left.V)
    (_hpre1 : ∀ k, yoneda.map (Limits.Sigma.ι A k) ≫ ψ.inv.hom =
      (e k).inv.hom ≫ (EtaleSiteHom.φ (ι k).left).hom)
    (_hpre2 : ∀ k, yoneda.map (Limits.Sigma.ι A k) ≫ θ.hom =
      (e k).inv.hom ≫ (EtaleSiteHom.φ (f k).left).hom)
    (k : K) (T : Scheme.{u}) (s : T ⟶ A k) :
    ((Pseudofunctor.StrongTrans.associator
      (Pseudofunctor.ofPresheafMap (e k).inv.hom)
      (Pseudofunctor.ofPresheafMap (EtaleSiteHom.φ (f k).left).hom)
      Z.left.v).inv.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk s)) = 𝟙 _ := by
  -- At T this is the inverse functor associator, whose components are identities.
  rfl

end HodgeAtoms.Stack
