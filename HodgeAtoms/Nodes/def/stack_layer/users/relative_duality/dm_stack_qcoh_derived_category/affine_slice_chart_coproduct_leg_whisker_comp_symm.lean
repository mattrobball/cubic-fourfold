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

/-- For every `s : T ⟶ A k`, the inverse composition comparison for the presheaf
maps induced by the coproduct inclusion and by `ψ.inv`, right-whiskered by the
chart map of `V`, has identity component at `s`. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_chart_coproduct_leg_whisker_comp_symm"]
theorem leg_cs2 (X : StackInGroupoids.{u})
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
    ((@Bicategory.whiskerRightIso SchPseudofunctor.{u} _ _ _ _ _ _
      (CategoryTheory.Pseudofunctor.ofPresheafMapComp
        (yoneda.map (Limits.Sigma.ι A k)) ψ.inv.hom).symm V.left.v).hom.as.app
      ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk s)) = 𝟙 _ := by
  exact (V.left.v.app ⟨op T⟩).toFunctor.map_id
    (ULift.up (Discrete.mk (ψ.inv.hom.app (op T) (s ≫ Limits.Sigma.ι A k))))

end HodgeAtoms.Stack
